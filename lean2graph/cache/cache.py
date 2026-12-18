from __future__ import annotations

import hashlib
import json
import sqlite3
from collections.abc import Iterable, Iterator
from pathlib import Path


class ModuleCache:
    SCHEMA_VERSION = "m8-1"
    STREAM_SCHEMA_VERSION = "pass-b-stream-v3"

    def __init__(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        self.connection = sqlite3.connect(path)
        self.connection.execute(
            """
            CREATE TABLE IF NOT EXISTS module_cache (
                key TEXT PRIMARY KEY,
                pass_name TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        self.connection.executescript(
            """
            CREATE TABLE IF NOT EXISTS module_cache_stream (
                key TEXT PRIMARY KEY,
                pass_name TEXT NOT NULL,
                complete INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS module_cache_record (
                key TEXT NOT NULL,
                record_index INTEGER NOT NULL,
                payload_json TEXT NOT NULL,
                PRIMARY KEY (key, record_index)
            );
            """
        )
        self.connection.commit()

    def close(self) -> None:
        self.connection.close()

    def __enter__(self) -> "ModuleCache":
        return self

    def __exit__(self, *args: object) -> None:
        self.close()

    def key(
        self,
        *,
        source: Path,
        toolchain: str | None,
        exporter: Path,
        pass_name: str,
        dependency_files: Iterable[Path] | None = None,
        lake_manifest: Path | None = None,
    ) -> str:
        digest = hashlib.sha256()
        digest.update(source.read_bytes())
        digest.update((toolchain or "none").encode("utf-8"))
        digest.update(exporter.read_bytes())
        for dependency in sorted(dependency_files or (), key=lambda path: str(path)):
            if dependency.is_file():
                digest.update(str(dependency).encode("utf-8"))
                digest.update(dependency.read_bytes())
        if lake_manifest is not None and lake_manifest.is_file():
            digest.update(b"lake-manifest:")
            digest.update(lake_manifest.read_bytes())
        digest.update(self.SCHEMA_VERSION.encode("ascii"))
        digest.update(pass_name.encode("utf-8"))
        if pass_name == "pass_b":
            digest.update(self.STREAM_SCHEMA_VERSION.encode("ascii"))
        return digest.hexdigest()

    def get(self, key: str) -> list[dict] | None:
        row = self.connection.execute(
            "SELECT payload_json FROM module_cache WHERE key = ?",
            (key,),
        ).fetchone()
        if row is None:
            return None
        data = json.loads(row[0])
        return data if isinstance(data, list) else None

    def put(self, key: str, pass_name: str, payload: list[dict]) -> None:
        self.connection.execute(
            "INSERT OR REPLACE INTO module_cache(key, pass_name, payload_json) VALUES (?, ?, ?)",
            (key, pass_name, json.dumps(payload, ensure_ascii=False, sort_keys=True)),
        )
        self.connection.commit()

    def begin_stream(self, key: str, pass_name: str) -> None:
        self.connection.execute("DELETE FROM module_cache_record WHERE key = ?", (key,))
        self.connection.execute(
            "INSERT OR REPLACE INTO module_cache_stream(key, pass_name, complete) "
            "VALUES (?, ?, 0)",
            (key, pass_name),
        )
        self.connection.commit()

    def append_stream_records(
        self,
        key: str,
        start_index: int,
        records: Iterable[dict],
    ) -> None:
        self.connection.executemany(
            "INSERT INTO module_cache_record(key, record_index, payload_json) "
            "VALUES (?, ?, ?)",
            (
                (key, start_index + offset, json.dumps(record, ensure_ascii=False, sort_keys=True))
                for offset, record in enumerate(records)
            ),
        )
        self.connection.commit()

    def complete_stream(self, key: str) -> None:
        self.connection.execute(
            "UPDATE module_cache_stream SET complete = 1 WHERE key = ?",
            (key,),
        )
        self.connection.commit()

    def abort_stream(self, key: str) -> None:
        self.connection.execute("DELETE FROM module_cache_record WHERE key = ?", (key,))
        self.connection.execute(
            "UPDATE module_cache_stream SET complete = 0 WHERE key = ?",
            (key,),
        )
        self.connection.commit()

    def iter_stream_records(self, key: str) -> Iterator[dict] | None:
        row = self.connection.execute(
            "SELECT complete FROM module_cache_stream WHERE key = ?",
            (key,),
        ).fetchone()
        if row is None or not row[0]:
            return None
        return (
            json.loads(record[0])
            for record in self.connection.execute(
                "SELECT payload_json FROM module_cache_record "
                "WHERE key = ? ORDER BY record_index",
                (key,),
            )
        )
