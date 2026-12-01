import json
import shutil
import sqlite3
import subprocess
from pathlib import Path

import pytest

from lean2graph.cache.cache import ModuleCache
from lean2graph.store.sqlite_store import RawStore
from lean2graph.extract.pass_b import PassBExtractor


def test_store_raw_tactic_and_partial_assignment(tmp_path: Path) -> None:
    path = tmp_path / "facts.sqlite"
    with RawStore(path) as store:
        store.put_tactic(
            "project-test",
            "Main",
            {
                "ordinal": 3,
                "syntax_kind": "Lean.Parser.Tactic.simp",
                "tactic_text": "simp [h]",
                "range": {"start": {"line": 1, "column": 0}},
                "synthetic_syntax": False,
                "goals_before": [
                    {
                        "mvar_id": "_uniq.1",
                        "target_pretty": "p",
                        "target_expr_id": "expr:test:goal",
                        "target_expr_raw": "raw goal",
                        "locals": [],
                    }
                ],
                "goals_after": [],
                "assignments": [
                    {
                        "mvar_id": "_uniq.1",
                        "kind": "direct",
                        "expr_pretty": "h",
                        "expr_id": "expr:test:proof",
                        "expr_raw": "raw proof",
                        "used_fvars": [
                            {
                                "fvar_id": "f-h",
                                "user_name": "h",
                                "type_expr_raw": "raw type",
                            }
                        ],
                    }
                ],
            },
        )
    connection = sqlite3.connect(path)
    assert connection.execute("select count(*) from tactic_node").fetchone()[0] == 1
    assert connection.execute("select count(*) from mvar_assignment").fetchone()[0] == 1
    assert connection.execute("select count(*) from step").fetchone()[0] == 1
    assert connection.execute("select count(*) from expr_node").fetchone()[0] == 2
    tactic_payload = json.loads(
        connection.execute("select payload_json from tactic_node").fetchone()[0]
    )
    assignment = tactic_payload["assignments"][0]
    assert "expr_raw" not in assignment
    assert assignment["used_fvars"] == [{"fvar_id": "f-h", "user_name": "h"}]
    expression_payload = json.loads(
        connection.execute(
            "select payload_json from expr_node where id = 'expr:test:proof'"
        ).fetchone()[0]
    )
    assert expression_payload["raw_expression"] == "raw proof"
    connection.close()


def test_pass_b_streams_output_and_resumes_from_record_cache(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = tmp_path / "project"
    root.mkdir()
    (root / "Main.lean").write_text("theorem main : True := True.intro\n", encoding="utf-8")
    exporter = tmp_path / "PassB.lean"
    exporter.write_text("-- test exporter\n", encoding="utf-8")
    records = [
        {
            "record": "tactic",
            "ordinal": 0,
            "record_index": 0,
            "assignments": [],
            "goals_before": [],
            "goals_after": [],
        },
        {
            "record": "term",
            "ordinal": 1,
            "record_index": 0,
            "expr_id": "expr:test:term",
            "expr_raw": "raw term",
            "expr_pretty": "True.intro",
        },
    ]
    calls = 0

    def fake_run(command, *, stdout, **_kwargs):
        nonlocal calls
        calls += 1
        assert _kwargs["cwd"] == root
        assert _kwargs["timeout"] == 300
        assert _kwargs["stderr"] is not None
        stdout.write(
            b"".join(
                json.dumps(record).encode("utf-8") + b"\n"
                for record in records
            )
        )
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr("lean2graph.extract.pass_b.subprocess.run", fake_run)
    with ModuleCache(tmp_path / "module-cache.sqlite") as cache:
        with RawStore(tmp_path / "facts.sqlite") as store:
            extractor = PassBExtractor(exporter)
            first = extractor.run(
                root=root,
                project_id="project-test",
                store=store,
                cache=cache,
                toolchain="leanprover/lean4:v4.36.0",
            )
            store.clear_infotree_module("project-test", "Main")
            cache_hits: list[str] = []
            resumed = extractor.run(
                root=root,
                project_id="project-test",
                store=store,
                cache=cache,
                toolchain="leanprover/lean4:v4.36.0",
                resume=True,
                cache_hits=cache_hits,
            )

    assert first == resumed == {"tactic": 1, "term": 1, "macro": 0, "error": 0}
    assert calls == 1
    assert cache_hits == ["Main.lean"]


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("lake") is None,
    reason="Lean toolchain is not available",
)
def test_pass_b_fixture(tmp_path: Path) -> None:
    root = Path(__file__).parent / "fixtures" / "m0_have_exact"
    exporter = Path(__file__).parents[1] / "lean2graph" / "lean_exporter" / "PassB.lean"
    with RawStore(tmp_path / "facts.sqlite") as store:
        counts = PassBExtractor(exporter).run(
            root=root,
            project_id="project-spike",
            store=store,
            timeout_seconds=300,
        )
    assert counts["tactic"] > 0
    assert counts["term"] > 0
    assert counts["macro"] > 0
