"""Explicit disk-backed full-profile extraction; checkpoints are never reports.

The ordinary inventory API is unchanged. This module retains complete records in
SQLite and streams the same logical JSON. There is deliberately no resume API.
"""

from collections.abc import Mapping, MutableMapping, Sequence
from contextlib import ExitStack, contextmanager
import copy
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import sqlite3
import stat
import sys
import tempfile

from .extract import InventoryError, Source, _arguments, _inventory, digest


_canonical_json = json.JSONEncoder(sort_keys=True, separators=(",", ":"), allow_nan=False).encode


class DurableError(InventoryError):
    pass


def implementation_identity():
    root = Path(__file__).resolve().parents[1]
    # These are the complete installed Python implementation surfaces consumed
    # by extraction, storage and explicit annotation/coverage access.
    return {"python": sys.version, "sqlite": sqlite3.sqlite_version,
            "modules": [{"module": str(p.relative_to(root)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                        for package in ("inventory", "contracts", "coverage")
                        for p in sorted((root / package).rglob("*.py"))]}


class _Array:
    def __init__(self, values):
        self.values = values


def _small_string_object(value):
    # Encode dependency records in one call. Even at 12 escaped bytes per
    # character, the keys and values together occupy at most 48 KiB.
    if type(value) is not dict or len(value) > 8:
        return False
    for key, item in value.items():
        if type(key) is not str or type(item) is not str or len(key) > 256 or len(item) > 256:
            return False
    return True


def canonical_chunks(value):
    """Stream compact, sorted JSON with ASCII escapes and finite numbers.

    In addition to ordinary lists and tuples, only _DiskList and _Array
    represent JSON arrays. Arbitrary lazy mappings/objects are not accepted.
    Chunk boundaries need not coincide with individual JSON tokens.
    """
    if isinstance(value, dict):
        if _small_string_object(value):
            yield _canonical_json(value).encode()
            return
        yield b"{"
        for index, key in enumerate(sorted(value)):
            if not isinstance(key, str):
                raise DurableError("JSON object keys must be strings")
            if index:
                yield b","
            yield _canonical_json(key).encode()
            yield b":"
            yield from canonical_chunks(value[key])
        yield b"}"
    elif isinstance(value, (list, tuple, _DiskList, _Array)):
        yield b"["
        values = value.values if isinstance(value, _Array) else value
        for index, item in enumerate(values):
            if index:
                yield b","
            yield from canonical_chunks(item)
        yield b"]"
    elif value is None or isinstance(value, (str, bool, int, float)):
        yield _canonical_json(value).encode()
    else:
        raise DurableError("not a supported logical JSON value")


def _buffered_chunks(value):
    # Copy tokens as they arrive so a batch of small fields does not keep
    # thousands of individual bytes objects alive until the next write.
    buffer = io.BytesIO()
    for chunk in canonical_chunks(value):
        buffer.write(chunk)
        if buffer.tell() >= 65536:
            yield buffer.getvalue()
            buffer = io.BytesIO()
    if buffer.tell():
        yield buffer.getvalue()


def stream_digest(value):
    result = hashlib.sha256()
    for chunk in _buffered_chunks(value):
        result.update(chunk)
    return result.hexdigest()


def _file_hash(path):
    with _regular(path) as stream:
        result = hashlib.sha256()
        while chunk := stream.read(1024 * 1024):
            result.update(chunk)
        return result.hexdigest()


def _file_identity(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_nlink,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def _check_file(path, fd, before):
    if (_file_identity(os.fstat(fd)) != _file_identity(before)
            or _file_identity(os.stat(path, follow_symlinks=False)) != _file_identity(before)):
        raise DurableError("durable artifact changed while reading")


@contextmanager
def _regular(path):
    with _regular_with_identity(path) as (stream, _):
        yield stream


@contextmanager
def _regular_with_identity(path):
    path = Path(path).absolute()
    if path.resolve(strict=True) != path:
        raise DurableError("durable artifact paths must not contain symlinks")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
            raise DurableError("durable artifact must be a regular, unaliased file")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            yield stream, before
        _check_file(path, fd, before)
    finally:
        os.close(fd)


def _decode_record(payload, expected):
    if hashlib.sha256(payload.encode()).hexdigest() != expected:
        raise DurableError("corrupt durable journal record")
    return json.loads(payload)


class _Database:
    def __init__(self, path, *, readonly=False):
        self.path = Path(path)
        self.readonly = readonly
        self.guard = None
        if readonly:
            self.guard = _regular_with_identity(self.path)
            stream, self._before = self.guard.__enter__()
            try:
                self._fd = stream.fileno()
                self.connection = sqlite3.connect(f"file:/proc/self/fd/{self._fd}?mode=ro&immutable=1", uri=True)
                self.connection.execute("PRAGMA query_only=ON")
            except BaseException:
                self.guard.__exit__(None, None, None)
                raise
        else:
            fd = os.open(self.path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
            os.close(fd)
            self.connection = sqlite3.connect(self.path)
            self.connection.execute("PRAGMA journal_mode=DELETE")
            self.connection.execute("PRAGMA synchronous=FULL")
            self.connection.execute("CREATE TABLE records (collection TEXT, key TEXT, payload TEXT, sha TEXT, PRIMARY KEY(collection,key))")
        self.connection.execute("PRAGMA cache_size=-8192")

    def check_current(self):
        if self.guard is None:
            raise DurableError("durable database reader is not open")
        _check_file(self.path, self._fd, self._before)

    def put(self, collection, key, value):
        payload = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
        self.connection.execute("INSERT OR REPLACE INTO records VALUES(?,?,?,?)",
                                (collection, key, payload, hashlib.sha256(payload.encode()).hexdigest()))

    def get(self, collection, key):
        row = self.connection.execute("SELECT payload,sha FROM records WHERE collection=? AND key=?", (collection, key)).fetchone()
        if row is None:
            raise KeyError(key)
        return _decode_record(*row)

    @contextmanager
    def readonly_rows(self, collection):
        cursor = self.connection.execute(
            "SELECT key,payload,sha FROM records WHERE collection=? ORDER BY key", (collection,))
        try:
            yield cursor
        finally:
            # A suspended iterator can outlive its reader.
            if self.guard is not None:
                cursor.close()

    def keys(self, collection):
        # Finalization updates payloads while traversing canonical keys. Do not
        # leave a mutable-table SELECT cursor active across those updates.
        previous = ""
        while True:
            rows = self.connection.execute(
                "SELECT key FROM records WHERE collection=? AND key>? ORDER BY key LIMIT 128",
                (collection, previous)).fetchall()
            if not rows:
                return
            previous = rows[-1][0]
            for row in rows:
                yield row[0]

    def move_to_array(self, source, destination):
        # Finalization no longer needs the ID index. Reuse its rows in
        # canonical key order, keeping each payload and its original checksum.
        # keys() closes each page cursor before we update that page.
        count = self.count(source)
        moved = self.connection.executemany(
            "UPDATE records SET collection=?, key=? WHERE collection=? AND key=?",
            ((destination, f"{index:09d}", source, key)
             for index, key in enumerate(self.keys(source))))
        if moved.rowcount != count:
            raise DurableError("incomplete durable function transfer")

    def count(self, collection):
        return self.connection.execute("SELECT count(*) FROM records WHERE collection=?", (collection,)).fetchone()[0]

    def close(self):
        try:
            self.connection.close()
        finally:
            if self.guard is not None:
                guard, self.guard = self.guard, None
                guard.__exit__(None, None, None)


class _DiskMap(MutableMapping):
    def __init__(self, database, collection):
        self.database, self.collection = database, collection

    @staticmethod
    def key(key):
        return json.dumps(key, separators=(",", ":"))

    def __getitem__(self, key):
        return self.database.get(self.collection, self.key(key))

    def __setitem__(self, key, value):
        self.database.put(self.collection, self.key(key), value)

    def __delitem__(self, key):
        if key not in self:
            raise KeyError(key)
        self.database.connection.execute("DELETE FROM records WHERE collection=? AND key=?", (self.collection, self.key(key)))
        self.database.connection.commit()

    def __iter__(self):
        for key in self.database.keys(self.collection):
            yield json.loads(key)

    def __len__(self):
        return self.database.count(self.collection)


class _DiskEntries(_DiskMap):
    def __init__(self, database, collection):
        super().__init__(database, collection)
        self.defaulted_declarations = _DiskMap(database, collection + ":defaulted")


class _DiskList(Sequence):
    def __init__(self, database, collection):
        self.database, self.collection = database, collection
        self.pending = None
        self.length = database.count(collection)

    def flush(self):
        if self.pending is not None:
            index, value = self.pending
            self.database.put(self.collection, f"{index:09d}", value)
            self.pending = None

    def append(self, value):
        self.flush()
        self.pending = (self.length, value)
        self.length += 1

    def __len__(self):
        return self.length

    def __getitem__(self, index):
        if not isinstance(index, int):
            raise TypeError("durable array requires an integer index")
        if index < 0:
            index += self.length
        if not 0 <= index < self.length:
            raise IndexError(index)
        self.flush()
        return self.database.get(self.collection, f"{index:09d}")

    def __setitem__(self, index, value):
        self[index]  # bounds and pending write
        self.database.put(self.collection, f"{index:09d}", value)

    def __iter__(self):
        self.flush()
        visited = 0

        def check_key(key):
            nonlocal visited
            if key != f"{visited:09d}":
                raise DurableError("durable array journal order is invalid")
            visited += 1

        if self.database.readonly:
            def decode(row):
                key, payload, expected = row
                check_key(key)
                return _decode_record(payload, expected)

            # Drop the raw payload before yielding a potentially large TU.
            with self.database.readonly_rows(self.collection) as rows:
                yield from map(decode, rows)
        else:
            # Finalization rewrites rows between yields. Fetch each value live.
            for key in self.database.keys(self.collection):
                check_key(key)
                yield self.database.get(self.collection, key)
        if self.database.count(self.collection) != self.length or visited != self.length:
            raise DurableError("durable array journal length changed")


class _Storage:
    digest = staticmethod(stream_digest)

    def __init__(self, database):
        self.database = database
        self.lists = []

    @staticmethod
    def array_digest(values):
        return stream_digest(_Array(values))

    def array(self, name):
        result = _DiskList(self.database, name)
        self.lists.append(result)
        return result

    def profile(self, identifier, result):
        result["translation_units"] = self.array(identifier + ":translation_units")
        return (_DiskEntries(self.database, identifier + ":entries"),
                _DiskMap(self.database, identifier + ":dependencies"))

    def functions(self, identifier, entries):
        collection = identifier + ":functions"
        self.database.move_to_array(entries.collection, collection)
        return self.array(collection)

    def checkpoint(self):
        for value in self.lists:
            value.flush()
        self.database.connection.commit()

    flush = checkpoint


def _atomic_json(path, value):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump(value, stream, sort_keys=True, indent=2, allow_nan=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def inventory_durable(directory, source_root, compilation_database, profiles, toolchain_lock, **options):
    """Create a new, nonresumable extraction directory and atomic full report.

    On failure an incomplete journal remains, with no completed manifest. A
    semantically unsupported inventory is retained as a failed full report;
    explicit consumers still reject it, exactly as ordinary lint does.
    """
    directory = Path(directory).absolute()
    if directory.parent.resolve(strict=True) != directory.parent:
        raise DurableError("durable output parent must not contain symlinks")
    directory.mkdir(mode=0o700)  # exclusive: never reset an old run
    identity = implementation_identity()
    input_paths = {"commands": Path(compilation_database).absolute(),
                   "profiles": Path(profiles).absolute(), "lock": Path(toolchain_lock).absolute()}
    guards = ExitStack()
    try:
        raw_inputs = {key: guards.enter_context(_regular(path)).read() for key, path in input_paths.items()}
        inputs = {key: json.loads(value) for key, value in raw_inputs.items()}
        input_files = {key: {"path": str(input_paths[key]), "sha256": hashlib.sha256(value).hexdigest()}
                       for key, value in raw_inputs.items()}
        _atomic_json(directory / "incomplete.json", {"status": "incomplete", "implementation": identity,
                                                   "inputs": inputs, "input_files": input_files})
        database = _Database(directory / "records.sqlite")
    except BaseException:
        guards.close()
        raise
    storage = _Storage(database)
    try:
        report = _inventory(source_root, compilation_database, profiles, toolchain_lock, _storage=storage, **options)
        storage.flush()
        if (any(_file_hash(input_paths[key]) != value["sha256"] for key, value in input_files.items())
                or implementation_identity() != identity):
            raise DurableError("durable extraction inputs or implementation changed")
        metadata = {key: value for key, value in report.items() if key != "profiles"}
        metadata["profiles"] = []
        collections = {}
        for profile in report["profiles"]:
            copied = dict(profile)
            for key in ("functions", "translation_units"):
                value = profile[key]
                if isinstance(value, _DiskList):
                    collections[profile["id"] + ":" + key] = len(value)
                    copied[key] = None
            metadata["profiles"].append(copied)
        temporary = directory / "inventory.json.gz.partial"
        logical_hash = hashlib.sha256()
        with temporary.open("xb") as raw:
            with gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as stream:
                for chunk in _buffered_chunks(report):
                    stream.write(chunk)
                    logical_hash.update(chunk)
            raw.flush()
            os.fsync(raw.fileno())
        os.replace(temporary, directory / "inventory.json.gz")
        database.close()
        database = None
        manifest = {"schema_version": 1, "kind": "durable-source-inventory", "implementation": identity,
                    "inputs": inputs, "input_files": input_files, "report": metadata, "collections": collections,
                    "logical_report_sha256": logical_hash.hexdigest(),
                    "files": {name: _file_hash(directory / name) for name in ("records.sqlite", "inventory.json.gz", "incomplete.json")}}
        manifest["fingerprint"] = digest(manifest)
        # The held regular-file guards also reject mutate/restore windows via
        # inode/ctime checks before making any completed artifact authoritative.
        guards.close()
        if implementation_identity() != identity:
            raise DurableError("durable installed implementation changed before publication")
        _atomic_json(directory / "manifest.json", manifest)
        return directory / "manifest.json"
    finally:
        try:
            if database is not None:
                storage.flush()
                database.close()
        finally:
            guards.close()


def _observe_functions(functions, position, order_errors):
    # Finish hashing even malformed entries. Report their first error only
    # after the archive and profile fingerprint have been verified.
    previous = None
    error = None
    for entry in functions:
        if error is None:
            try:
                identifier = entry["id"]
                if not isinstance(identifier, str) or (previous is not None and identifier <= previous):
                    raise DurableError("duplicate or unordered canonical function identity")
                previous = identifier
            except (KeyError, TypeError, DurableError) as exc:
                error = exc.with_traceback(None)
        yield entry
    order_errors[position] = error


class DurableInventory:
    """Explicit validated access; no current-source or native replay is waived."""

    def __init__(self, directory):
        self.directory = Path(directory).absolute()
        self.database = None
        with _regular(self.directory / "manifest.json") as stream:
            raw_manifest = stream.read()
        self.manifest = json.loads(raw_manifest)
        m = self.manifest
        if (m.get("kind") != "durable-source-inventory" or m.get("schema_version") != 1
                or m.get("fingerprint") != digest({k: v for k, v in m.items() if k != "fingerprint"})
                or m.get("implementation") != implementation_identity()
                or set(m.get("files", {})) != {"records.sqlite", "inventory.json.gz", "incomplete.json"}):
            raise DurableError("invalid or stale durable inventory manifest")
        self.manifest_hash = hashlib.sha256(raw_manifest).hexdigest()
        self.check_current()
        try:
            self.database = _Database(self.directory / "records.sqlite", readonly=True)
            if self.database.connection.execute("PRAGMA integrity_check").fetchone() != ("ok",):
                raise DurableError("durable database integrity failure")
            self.report = json.loads(json.dumps(m["report"]))
            observed = {}
            order_errors = {}
            # Only the digest view consumes one-shot iterators. Keep the report
            # backed by the original arrays for projection and indexed reads.
            digest_profiles = copy.copy(self.report["profiles"])
            for position, profile in enumerate(self.report["profiles"]):
                for key in ("functions", "translation_units"):
                    if profile[key] is None:
                        name = profile["id"] + ":" + key
                        value = _DiskList(self.database, name)
                        if len(value) != m["collections"].get(name):
                            raise DurableError("durable journal count mismatch")
                        observed[name] = len(value)
                        profile[key] = value
                functions = profile["functions"]
                if profile.get("status") == "inventoried" and isinstance(functions, _DiskList):
                    checked = _observe_functions(functions, position, order_errors)
                    digest_profiles[position] = {**profile, "functions": _Array(checked)}
            digest_report = {**self.report, "profiles": digest_profiles}
            if observed != m["collections"] or stream_digest(digest_report) != m["logical_report_sha256"]:
                raise DurableError("durable logical report mismatch")
            archive_hash = hashlib.sha256()
            with _regular(self.directory / "inventory.json.gz") as raw:
                with gzip.GzipFile(fileobj=raw) as stream:
                    while chunk := stream.read(1024 * 1024):
                        archive_hash.update(chunk)
            if archive_hash.hexdigest() != m["logical_report_sha256"]:
                raise DurableError("durable full JSON archive differs from records")
            self._validate_profiles(order_errors=order_errors)
            self.check_current()
        except BaseException:
            self.close()
            raise

    def _validate_profiles(self, *, commands_only=False, order_errors=None):
        report, inputs = self.report, self.manifest["inputs"]
        if (report.get("kind") != "source-inventory" or report.get("schema_version") != 1
                or not isinstance(report.get("source_root"), str)
                or not isinstance(report.get("scope"), dict) or not isinstance(report.get("toolchain"), dict)):
            raise DurableError("invalid durable source inventory schema")
        definitions = inputs["profiles"]
        declared = {f"{dialect}-{mode}": (dialect, flags) for dialect in definitions["dialects"]
                    for mode, flags in definitions["modes"].items()}
        identifiers = [p["id"] for p in report["profiles"]]
        # Mode objects are serialized with sorted keys; the ordered profile
        # ARRAY, retained in the full logical seal, is authoritative for order.
        if len(identifiers) != len(declared) or set(identifiers) != set(declared):
            raise DurableError("durable declared profiles differ")
        source = Source(report["source_root"], report["scope"]["include_prefixes"],
                        exclude_prefixes=report["scope"].get("exclude_prefixes", ()))
        if report["profile_definitions"] != inputs["profiles"] or report["toolchain"]["lock_fingerprint"] != digest(inputs["lock"]):
            raise DurableError("durable profile/toolchain inputs differ")

        def checked_commands(profile):
            if profile["status"] not in {"inventoried", "unexamined", "unsupported", "tool-error"}:
                raise DurableError("invalid durable profile status")
            excluded_only = profile["status"] == "unexamined" and bool(profile["translation_units"])
            if profile["status"] == "unexamined" and profile["functions"]:
                raise DurableError("unexamined profile contains functions")
            if excluded_only and (profile.get("reason") != "no in-scope translation units"
                    or report["scope"].get("parse_excluded_translation_units") is not False
                    or len(profile["translation_units"]) != len(inputs["commands"])):
                raise DurableError("invalid excluded-only unexamined profile")
            if not isinstance(profile["translation_units"], (list, _DiskList)):
                raise DurableError("invalid durable translation units")
            dialect, flags = declared[profile["id"]]
            for index, evidence in enumerate(profile["translation_units"]):
                if index >= len(inputs["commands"]):
                    raise DurableError("durable journal has extra command contexts")
                driver = report["toolchain"]["driver_executable"]["path"] if definitions.get("preserve_compilation_flags") else None
                filename, arguments, _ = _arguments(inputs["commands"][index], source.root, dialect, flags,
                    definitions["target"], definitions["cpu"], report["toolchain"]["resource_directory"],
                    configured_driver=driver)
                if evidence["file"] != source.path(filename):
                    raise DurableError("durable original command order differs")
                if evidence["status"] == "parsed" and evidence["arguments"] != arguments:
                    raise DurableError("durable original command arguments differ")
                if evidence["status"] not in {"parsed", "excluded"}:
                    raise DurableError("durable command has invalid status")
                if excluded_only:
                    exclusion = source.exclusion(filename)
                    if (evidence["status"] != "excluded" or not exclusion
                            or evidence.get("reason") != exclusion):
                        raise DurableError("unexamined command does not match its source exclusion")
                yield evidence
            if profile["status"] == "inventoried" and len(profile["translation_units"]) != len(inputs["commands"]):
                raise DurableError("incomplete inventoried profile journal")

        if order_errors is None:
            order_errors = {}
        for position, profile in enumerate(report["profiles"]):
            commands = checked_commands(profile)
            if commands_only or profile["status"] != "inventoried":
                for _ in commands:
                    pass
                continue
            expected = stream_digest({"profile": report["profile_definitions"], "lock": inputs["lock"],
                                      "toolchain": report["toolchain"], "translation_units": _Array(commands)})
            if expected != profile["input_fingerprint"]:
                raise DurableError("durable full-profile input fingerprint differs")
            if position not in order_errors:
                for _ in _observe_functions(profile["functions"], position, order_errors):
                    pass
            if order_errors[position] is not None:
                raise order_errors[position]

    def check_current(self):
        if set(p.name for p in self.directory.iterdir()) != {*self.manifest["files"], "manifest.json"}:
            raise DurableError("unexpected durable journal or artifact path")
        if implementation_identity() != self.manifest["implementation"]:
            raise DurableError("durable inventory installed implementation changed")
        if _file_hash(self.directory / "manifest.json") != self.manifest_hash:
            raise DurableError("durable manifest changed")
        for name, expected in self.manifest["files"].items():
            if _file_hash(self.directory / name) != expected:
                raise DurableError("durable artifact changed: " + name)

    @contextmanager
    def _dispatch_report(self):
        """Reuse the CLI's validated reader after retention and baseline work."""
        database = self.database
        if database is None:
            raise DurableError("durable inventory is closed")
        self.check_current()
        # A matching hash alone misses replacement or changes restored on disk
        # while SQLite still has pages cached on the original descriptor.
        database.check_current()
        # Command paths (including excluded units) depend on the live filesystem.
        self._validate_profiles(commands_only=True)
        database.check_current()
        try:
            with self.consumer_report() as report:
                database.check_current()
                yield report
        finally:
            database.check_current()

    @contextmanager
    def consumer_report(self):
        """Explicit working projection AFTER complete artifact validation.

        Receipts are still read and replayed in full one TU at a time. Only
        unused function-detail arrays leave the in-memory annotation index;
        their complete unprojected values remain in the validated DB/archive.
        """
        self.check_current()
        report = {**self.report, "profiles": []}
        unused = {"dependencies", "declarations", "references", "translation_units", "type_observations", "macro_provenance"}
        for profile in self.report["profiles"]:
            report["profiles"].append({**profile, "functions": [
                {k: v for k, v in entry.items() if k not in unused} for entry in profile["functions"]]})
        try:
            yield report
        finally:
            self.check_current()

    @property
    def artifact_identity(self):
        return self.manifest_hash

    def input_file_records(self):
        return tuple(self.manifest["input_files"].values())

    def close(self):
        if self.database is not None:
            database, self.database = self.database, None
            database.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        try:
            self.check_current()
        finally:
            self.close()


class CombinedDurableInventory:
    """Validated multi-profile view over per-profile durable inventories.

    Each profile's SQLite journal remains on disk; full JSON archives are never
    materialized in memory. Cross-profile invariants match coverage.combine().
    """

    def __init__(self, directories):
        if not isinstance(directories, Mapping) or not directories:
            raise DurableError("requires a non-empty mapping of profile IDs to durable inventory directories")
        self.stores = {}
        seen_paths = set()
        try:
            for profile_id, directory in directories.items():
                if not isinstance(profile_id, str) or not profile_id:
                    raise DurableError("durable configuration profile ID must be a nonempty string")
                if not isinstance(directory, (str, os.PathLike)):
                    raise DurableError("durable configuration directory must be a path")
                absolute = Path(directory).absolute()
                if absolute in seen_paths:
                    raise DurableError("duplicate durable inventory directory across profiles")
                seen_paths.add(absolute)
                self.stores[profile_id] = open_inventory(directory)
            first = next(iter(self.stores.values()))
            shared = ("source_root", "source_revision", "toolchain", "profile_definitions", "scope")
            declared = [p["id"] for p in first.report["profiles"]]
            if len(set(declared)) != len(declared):
                raise DurableError("duplicate declared profile")
            selected = {}
            for profile_id, stored in self.stores.items():
                report = stored.report
                if any(report[key] != first.report[key] for key in shared):
                    raise DurableError("durable configuration inventories differ in source, toolchain, profiles or scope")
                if [p["id"] for p in report["profiles"]] != declared or profile_id not in declared:
                    raise DurableError("durable configuration inventories declare different profiles")
                for profile in report["profiles"]:
                    if profile["id"] != profile_id and (
                        profile["status"] != "unexamined"
                        or profile["translation_units"]
                        or isinstance(profile["translation_units"], _DiskList)
                        or isinstance(profile["functions"], _DiskList)
                        or profile.get("reason") not in {None, "not selected"}
                    ):
                        raise DurableError("each durable configuration input may examine only its named profile")
                    if profile["id"] == profile_id:
                        selected[profile_id] = profile
            self.report = {key: copy.deepcopy(value) for key, value in first.report.items() if key != "profiles"}
            self.report["profiles"] = [
                selected[p["id"]] if p["id"] in selected else copy.deepcopy(p)
                for p in first.report["profiles"]
            ]
            self.report["source_dirty"] = any(stored.report.get("source_dirty") for stored in self.stores.values())
            self.report["configuration_reports"] = [
                {"profile_id": pid, "report_fingerprint": stored.manifest["logical_report_sha256"]}
                for pid, stored in self.stores.items()
            ]
            self.check_current()
        except BaseException:
            self.close()
            raise

    @property
    def artifact_identity(self):
        return {pid: stored.manifest_hash for pid, stored in self.stores.items()}

    def input_file_records(self):
        return tuple(item for stored in self.stores.values() for item in stored.input_file_records())

    def check_current(self):
        for stored in self.stores.values():
            stored.check_current()

    @contextmanager
    def _dispatch_report(self):
        for stored in self.stores.values():
            if stored.database is None:
                raise DurableError("durable inventory is closed")
        self.check_current()
        for stored in self.stores.values():
            stored.database.check_current()
            stored._validate_profiles(commands_only=True)
            stored.database.check_current()
        try:
            with self.consumer_report() as report:
                for stored in self.stores.values():
                    stored.database.check_current()
                yield report
        finally:
            for stored in self.stores.values():
                if stored.database is not None:
                    stored.database.check_current()

    @contextmanager
    def consumer_report(self):
        """Project lightweight functions across all stores; keep TUs on disk."""
        self.check_current()
        report = {**self.report, "profiles": []}
        unused = {"dependencies", "declarations", "references", "translation_units", "type_observations", "macro_provenance"}
        for profile in self.report["profiles"]:
            report["profiles"].append({**profile, "functions": [
                {k: v for k, v in entry.items() if k not in unused} for entry in profile["functions"]]})
        visible = {p["id"]: {f["id"] for f in p["functions"]} for p in report["profiles"]}
        for profile in report["profiles"]:
            for entry in profile["functions"]:
                entry["profile_visibility"] = {
                    p["id"]: ("visible" if entry["id"] in visible[p["id"]] else "absent")
                    if p["status"] == "inventoried" else p["status"]
                    for p in report["profiles"]
                }
        try:
            yield report
        finally:
            self.check_current()

    def close(self):
        failure = None
        for stored in list(self.stores.values()):
            try:
                stored.close()
            except BaseException as error:
                if failure is None:
                    failure = error
        if failure is not None:
            raise failure

    def __enter__(self):
        return self

    def __exit__(self, *_):
        try:
            self.check_current()
        finally:
            self.close()


def open_inventory(directory):
    return DurableInventory(directory)


def open_inventories(directories):
    return CombinedDurableInventory(directories)


def open_durable(source):
    if isinstance(source, Mapping):
        return open_inventories(source)
    return open_inventory(source)
