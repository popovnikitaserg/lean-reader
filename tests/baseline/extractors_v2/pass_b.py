from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path
from typing import BinaryIO
from lean2graph.cache.cache import ModuleCache
from lean2graph.logging_utils import log_event

from lean2graph.store.sqlite_store import RawStore


class PassBExtractor:
    def __init__(self, exporter: Path) -> None:
        self.exporter = exporter

    def module_name(self, root: Path, source: Path) -> str:
        rel = source.relative_to(root)
        if rel.suffix == ".lean":
            rel = rel.with_suffix("")
        return ".".join(rel.parts)

    def run(
        self,
        *,
        root: Path,
        project_id: str,
        store: RawStore,
        timeout_seconds: int = 300,
        cache: ModuleCache | None = None,
        toolchain: str | None = None,
        resume: bool = False,
        cache_hits: list[str] | None = None,
        only_module: str | None = None,
        only_decl: str | None = None,
    ) -> dict[str, int]:
        counts = {"tactic": 0, "term": 0, "macro": 0, "error": 0}
        sources = sorted(
            p
            for p in root.rglob("*.lean")
            if ".lake" not in p.parts and p.name != "lakefile.lean"
        )
        for source in sources:
            module = self.module_name(root, source)
            if only_module and module != only_module:
                continue
            log_event("pass_b_module_start", project_id=project_id, module=module)
            store.clear_infotree_module(project_id, module)
            cache_key = (
                cache.key(
                    source=source,
                    toolchain=toolchain,
                    exporter=self.exporter,
                    pass_name="pass_b",
                )
                if cache is not None
                else None
            )
            streamed_records = (
                cache.iter_stream_records(cache_key)
                if cache is not None and cache_key
                else None
            )
            if resume and streamed_records is not None:
                log_event("pass_b_cache_hit", project_id=project_id, module=module)
                for record in streamed_records:
                    kind = record.get("record")
                    if kind == "tactic":
                        store.put_tactic(project_id, module, record)
                        counts["tactic"] += 1
                    elif kind in {"term", "macro"}:
                        store.put_infotree_record(project_id, module, record)
                        counts[kind] += 1
                    elif kind == "error":
                        store.put_error(project_id, "declaration", module, record["message"])
                        counts["error"] += 1
                if cache_hits is not None:
                    cache_hits.append(str(source.relative_to(root)))
                continue

            if cache is not None and cache_key:
                cache.begin_stream(cache_key, "pass_b")
            command = [
                "lake",
                "env",
                "lean",
                "--run",
                str(self.exporter),
                project_id,
                module,
                str(source),
            ]
            with tempfile.TemporaryFile() as stdout_file, tempfile.TemporaryFile() as stderr_file:
                try:
                    result = subprocess.run(
                        command,
                        cwd=root,
                        stdout=stdout_file,
                        stderr=stderr_file,
                        timeout=timeout_seconds,
                    )
                except subprocess.TimeoutExpired:
                    store.put_error(project_id, "module", module, "Pass B module timeout")
                    counts["error"] += 1
                    log_event("pass_b_module_timeout", project_id=project_id, module=module)
                    continue

                def read_tail(file: BinaryIO) -> str:
                    file.seek(0, 2)
                    size = file.tell()
                    file.seek(max(0, size - 64 * 1024))
                    return file.read().decode("utf-8", errors="replace").strip()

                if result.returncode != 0:
                    message = "\n".join(
                        part
                        for part in (read_tail(stderr_file), read_tail(stdout_file))
                        if part
                    )
                    store.put_error(
                        project_id,
                        "module",
                        module,
                        message or f"Pass B exporter exited with {result.returncode}",
                    )
                    counts["error"] += 1
                    log_event(
                        "pass_b_module_failed",
                        project_id=project_id,
                        module=module,
                        returncode=result.returncode,
                        message=message[-4000:],
                    )
                    continue

                stdout_file.seek(0)
                cache_records: list[dict] = []
                cached_count = 0
                for line in stdout_file:
                    if not line.startswith(b"{"):
                        continue
                    try:
                        record = json.loads(line)
                    except json.JSONDecodeError as exc:
                        store.put_error(project_id, "jsonl", module, str(exc))
                        counts["error"] += 1
                        continue
                    kind = record.get("record")
                    if kind == "tactic":
                        store.put_tactic(project_id, module, record)
                        counts["tactic"] += 1
                    elif kind in {"term", "macro"}:
                        store.put_infotree_record(project_id, module, record)
                        counts[kind] += 1
                    elif kind == "error":
                        store.put_error(project_id, "declaration", module, record["message"])
                        counts["error"] += 1
                    if cache is not None and cache_key:
                        cache_records.append(record)
                        if len(cache_records) == 64:
                            cache.append_stream_records(cache_key, cached_count, cache_records)
                            cached_count += len(cache_records)
                            cache_records.clear()
                if cache is not None and cache_key:
                    if cache_records:
                        cache.append_stream_records(cache_key, cached_count, cache_records)
                    cache.complete_stream(cache_key)
            log_event(
                "pass_b_module_complete",
                project_id=project_id,
                module=module,
                tactic_records=counts["tactic"],
                term_records=counts["term"],
                macro_records=counts["macro"],
            )
        store.connection.commit()
        return counts
