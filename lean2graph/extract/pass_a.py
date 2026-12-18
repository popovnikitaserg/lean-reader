from __future__ import annotations

import hashlib
import json
import os
import signal
import subprocess
import tempfile
from pathlib import Path
from typing import BinaryIO

from lean2graph.store.sqlite_store import RawStore
from lean2graph.cache.cache import ModuleCache
from lean2graph.logging_utils import log_event


class PassAExtractor:
    def __init__(self, exporter: Path) -> None:
        self.exporter = exporter

    def module_name(self, root: Path, source: Path) -> str:
        for lakefile in (root / "lakefile.toml", root / "lakefile.lean"):
            if lakefile.is_file():
                text = lakefile.read_text(encoding="utf-8", errors="replace")
                match = __import__("re").search(r"srcDir\s*[=:]\s*[\"']([^\"']+)", text)
                if match:
                    rel_source = source.relative_to(root)
                    src_dir = match.group(1).strip("/\\")
                    parts = rel_source.parts
                    if parts and parts[0] == src_dir:
                        parts = parts[1:]
                    rel_source = Path(*parts)
                    if rel_source.suffix == ".lean":
                        rel_source = rel_source.with_suffix("")
                    return ".".join(rel_source.parts)
        rel = source.relative_to(root)
        if rel.suffix == ".lean":
            rel = rel.with_suffix("")
        return ".".join(rel.parts)

    @staticmethod
    def enrich_axioms(records: list[dict]) -> list[dict]:
        declarations = {
            record["name"]: record
            for record in records
            if record.get("record") == "declaration"
        }
        direct_dependencies = {
            name: {
                ref["const_name"]
                for ref in record.get("const_refs", [])
                if isinstance(ref, dict)
            }
            for name, record in declarations.items()
        }
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        axiom_cache: dict[str, set[str]] = {}
        visiting: set[str] = set()

        def collect(name: str) -> set[str]:
            if name in axiom_cache:
                return axiom_cache[name]
            if name in visiting:
                return set()
            visiting.add(name)
            record = declarations.get(name)
            axioms = set(record.get("axioms_direct", record.get("axioms", []))) if record else set()
            for dependency in direct_dependencies.get(name, set()):
                dep_record = declarations.get(dependency)
                if dep_record:
                    axioms.update(collect(dependency))
            visiting.remove(name)
            axiom_cache[name] = axioms
            return axioms

        for name, record in declarations.items():
            direct = set(record.get("axioms_direct", record.get("axioms", [])))
            transitive = collect(name)
            nonstandard = sorted(transitive - allowed)
            witnesses: list[list[str]] = []
            for axiom in nonstandard:
                queue: list[list[str]] = [[name]]
                seen = {name}
                witness: list[str] | None = None
                while queue:
                    path = queue.pop(0)
                    current = path[-1]
                    current_record = declarations.get(current)
                    if current_record and axiom in set(
                        current_record.get(
                            "axioms_direct",
                            current_record.get("axioms", []),
                        )
                    ):
                        witness = [*path, axiom]
                        break
                    for dependency in sorted(direct_dependencies.get(current, set())):
                        if dependency not in seen and dependency in declarations:
                            seen.add(dependency)
                            queue.append([*path, dependency])
                witnesses.append(witness or [name, axiom])
            record["axioms_direct"] = sorted(direct)
            record["axioms_transitive"] = sorted(transitive)
            record["axioms"] = sorted(direct)
            record["has_sorry"] = "sorryAx" in transitive
            record["uses_native_decide"] = bool(
                {"Lean.ofReduceBool", "Lean.trustCompiler"} & transitive
            )
            record["nonstandard_axioms"] = nonstandard
            record["axiom_witness"] = witnesses
            record["aux_parent"] = None
            record["aux_kind"] = None
            is_aux = bool(record.get("is_auxiliary") or record.get("is_matcher") or record.get("is_private"))
            if is_aux or name.startswith("_private.") or any(
                suffix in name
                for suffix in ("._proof_", "._simp_", ".proof_", ".eq_", ".match_", "._unfold", "._sunfold")
            ):
                kind = "other"
                if "_proof_" in name or name.startswith("_proof_"):
                    kind = "proof"
                elif "_simp_" in name:
                    kind = "simp"
                elif ".eq_" in name or "eq_def" in name:
                    kind = "eq"
                elif ".match_" in name:
                    kind = "match"
                elif "_unfold" in name or "_sunfold" in name:
                    kind = "unfold"
                record["aux_kind"] = kind
                candidates: set[str] = set()
                for marker in ("._proof_", ".proof_", "._simp_", ".eq_", ".match_", "._unfold", "._sunfold"):
                    if marker in name:
                        candidate = name.split(marker, 1)[0]
                        candidates.add(candidate)
                candidates.update(
                    candidate
                    for candidate in declarations
                    if candidate != name and name.startswith(candidate + ".")
                )
                existing = sorted(candidate for candidate in candidates if candidate in declarations)
                record["aux_parent"] = existing[0] if existing else None
                record["aux_statement_pretty"] = record.get("type_pretty", "")
        return records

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
    ) -> list[dict]:
        records: list[dict] = []
        sources = sorted(
            p
            for p in root.rglob("*.lean")
            if ".lake" not in p.parts and p.name != "lakefile.lean"
        )
        for source in sources:
            module = self.module_name(root, source)
            if only_module and module != only_module:
                continue
            log_event("pass_a_module_start", project_id=project_id, module=module)
            store.put_module(project_id, module, str(source.relative_to(root)))
            content = source.read_text(encoding="utf-8", errors="replace")
            store.put_source(
                project_id,
                str(source.relative_to(root)),
                hashlib.sha256(source.read_bytes()).hexdigest(),
                content,
            )
            cache_key = (
                cache.key(
                    source=source,
                    toolchain=toolchain,
                    exporter=self.exporter,
                    pass_name="pass_a",
                )
                if cache is not None
                else None
            )
            cached_records = cache.get(cache_key) if cache is not None and cache_key else None
            if resume and cached_records is not None:
                log_event("pass_a_cache_hit", project_id=project_id, module=module)
                records.extend(cached_records)
                for record in cached_records:
                    if record.get("record") == "declaration":
                        if only_decl and record.get("name") != only_decl:
                            continue
                        store.put_declaration(project_id, module, record)
                if cache_hits is not None:
                    cache_hits.append(str(source.relative_to(root)))
                continue
            result_records: list[dict] = []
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
                        start_new_session=True,
                    )
                except subprocess.TimeoutExpired:
                    if "result" in locals() and getattr(result, "pid", None):
                        try:
                            os.killpg(result.pid, signal.SIGKILL)
                        except (ProcessLookupError, PermissionError):
                            pass
                    store.put_error(project_id, "module", module, "module timeout")
                    log_event("pass_a_module_timeout", project_id=project_id, module=module)
                    continue

                def read_tail(file: BinaryIO) -> str:
                    file.seek(0, 2)
                    size = file.tell()
                    file.seek(max(0, size - 64 * 1024))
                    return file.read().decode("utf-8", errors="replace").strip()

                stdout_file.seek(0)
                module_records: list[dict] = []
                for line in stdout_file:
                    if not line.startswith(b"{"):
                        continue
                    try:
                        record = json.loads(line)
                    except json.JSONDecodeError as exc:
                        store.put_error(project_id, "jsonl", module, str(exc))
                        continue
                    if record.get("record") == "declaration":
                        record["axioms"] = record.get("axioms", [])
                        record["const_refs"] = record.get("const_refs", [])
                        if only_decl and record.get("name") != only_decl:
                            continue
                        result_records.append(record)
                        module_records.append(record)
                    elif record.get("record") == "error":
                        store.put_error(project_id, "declaration", module, record["message"])
                        result_records.append(record)
                    elif record.get("record") == "warning":
                        store.put_warning(
                            project_id,
                            module,
                            record.get("declaration"),
                            record.get("message", ""),
                            record.get("severity", "warning"),
                            record.get("kind", "other"),
                            record.get("range"),
                        )
                        result_records.append(record)
                module_records = self.enrich_axioms(module_records)
                for record in module_records:
                    store.put_declaration(project_id, module, record)
                    records.append(record)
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
                        f"partial; {message or f'Lean exporter exited with {result.returncode}'}",
                    )
                    log_event(
                        "pass_a_module_partial",
                        project_id=project_id,
                        module=module,
                        returncode=result.returncode,
                        records=len(module_records),
                        message=message[-4000:],
                    )
            if cache is not None and cache_key and result.returncode == 0:
                cache.put(cache_key, "pass_a", result_records)
            log_event(
                "pass_a_module_complete",
                project_id=project_id,
                module=module,
                declarations=len([r for r in result_records if r.get("record") == "declaration"]),
            )
        store.connection.commit()
        return records
