"""Opt-in lexical reuse of freshly recovered annotation source types.

This adapter leaves producer-bound modules and ordinary APIs unchanged. Reuse
still observes each original TU through the existing guarded native transaction;
it caches neither annotation decisions nor an ambient filesystem assumption.
"""

from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import stat
import threading

from cpp_contracts.contracts import sidecars, source as source_module
from cpp_contracts.coverage import policy
from cpp_contracts.inventory import SourceContext, driver_identity
from cpp_contracts.inventory import native_roles
from cpp_contracts.inventory.durable import _regular, canonical_chunks, implementation_identity, open_durable, stream_digest
from cpp_contracts.inventory.extract import digest as command_digest


class AnnotationSessionError(ValueError):
    pass


_ACTIVE = ContextVar("cpp_contracts_annotation_session", default=None)
_INSTALL = threading.Lock()
_ORIGINALS = None
_BASE_TYPES = sidecars.source_types
_BASE_CLANG = source_module.Clang
_BASE_QUERY = native_roles._capture_query
GUARD_QUERIES = ("set traversal AsIs", "set bind-root false", "match decl(unless(decl()))")
GUARD_TRANSPORT = "annotation-source-currentness-v1"
_TRANSACTION_LIMIT = 64 * 1024 * 1024
_CONTEXT = {"backend_fingerprint", "toolchain", "source_root", "working_directory", "source", "arguments",
            "dependencies", "driver_only_dependencies", "semantic_read_guard", "compilation_diagnostics",
            "preprocessing", "vfs"}


def adapter_identity():
    return {"kind": "annotation-source-session", "schema_version": 1,
            "adapter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "dependencies": implementation_identity(), "guard_queries": list(GUARD_QUERIES),
            "guard_transport": GUARD_TRANSPORT}


def _current_session():
    value = _ACTIVE.get()
    return value if value is not None and value._entered and threading.get_ident() == value._owner else None


def _source_types(report, library=None):
    session = _current_session()
    return session._types(report, library) if session else _BASE_TYPES(report, library)


def _clang(library=None):
    clang = _BASE_CLANG(library)
    session = _current_session()
    if session and session._recovering:
        parse = clang.parse

        @contextmanager
        def observe(path, arguments):
            with parse(path, arguments) as tu:
                if "-ivfsoverlay" in arguments:
                    yield tu
                    return
                context = session._source(session._next_recovery(path, arguments))
                yield tu
                session._remember(getattr(tu, "native_role_receipt", None), context)
        clang.parse = observe
    return clang


def _query(*args, **kwargs):
    result = _BASE_QUERY(*args, **kwargs)
    session = _current_session()
    if session:
        session._retain(result, verify_query=True)
    return result


def _fd_identity(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def _clone_metadata(value):
    """Deep-copy plain JSON metadata trees without copy.deepcopy overhead."""
    return json.loads(json.dumps(value, allow_nan=False))


def _fits_batch(rows):
    """Limit the native JSON encoder to small, plain JSON trees.

    Charge one unit per node and per string character before encoding. Large
    integers, nested arrays, custom values and unusual shapes stay on the
    inventory encoder, including its strict object key checks.
    """
    remaining = 65536
    pending = list(rows)
    while pending:
        item = pending.pop()
        remaining -= 1
        if type(item) is dict:
            if len(item) > 16:
                return False
            for key, child in item.items():
                if type(key) is not str:
                    return False
                remaining -= len(key) + 1
                pending.append(child)
        elif type(item) is str:
            remaining -= len(item)
        elif type(item) is int:
            if item.bit_length() > 64:
                return False
        elif item is not None and type(item) not in (bool, float):
            return False
        if remaining < 0:
            return False
    return True


def _receipt_chunks(value):
    """Preserve canonical byte order while batching materialized receipt arrays and small plain dicts."""
    if type(value) is dict:
        if len(value) <= 16 and _fits_batch((value,)):
            yield json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
        elif all(type(key) is str for key in value):
            yield b"{"
            for index, key in enumerate(sorted(value)):
                if index:
                    yield b","
                yield json.dumps(key).encode()
                yield b":"
                yield from _receipt_chunks(value[key])
            yield b"}"
        else:
            yield from canonical_chunks(value)
    elif type(value) is list:
        yield b"["
        for start in range(0, len(value), 128):
            if start:
                yield b","
            rows = value[start:start + 128]
            if _fits_batch(rows):
                yield json.dumps(rows, sort_keys=True, separators=(",", ":"), allow_nan=False)[1:-1].encode()
            else:
                for index, row in enumerate(rows):
                    if index:
                        yield b","
                    yield from canonical_chunks(row)
        yield b"]"
    else:
        yield from canonical_chunks(value)


def _receipt_digest(value):
    result = hashlib.sha256()
    for chunk in _receipt_chunks(value):
        result.update(chunk)
    return result.hexdigest()


def _check_context_schema(receipt):
    if not isinstance(receipt, dict) or type(receipt.get("schema_version")) is not int or receipt["schema_version"] != 1:
        raise AnnotationSessionError("unknown source guard receipt schema")
    extra = {"facts_fingerprint", "macro_owner_evidence"} if receipt.get("kind") == "native-associated-roles" else set()
    if receipt.get("kind") not in {"native-associated-roles", "native-query-transaction"}:
        raise AnnotationSessionError("missing genuine source guard receipt")
    required = set(native_roles._QUERY_RECEIPT_FIELDS) | (extra - {"macro_owner_evidence"})
    accepted = (required, required | {"macro_owner_evidence"}) if extra else (required,)
    if set(receipt) not in accepted or not _CONTEXT <= set(receipt):
        raise AnnotationSessionError("unknown source guard receipt fields")


def _context_and_digest(receipt):
    """Verify the receipt seal and hash its canonical context projection in one pass."""
    _check_context_schema(receipt)
    seal = hashlib.sha256()
    context = hashlib.sha256()
    seal.update(b"{")
    context.update(b"{")
    seal_sep = False
    context_sep = False
    for key in sorted(receipt):
        in_seal = key != "fingerprint"
        in_context = key in _CONTEXT
        if not in_seal and not in_context:
            continue
        key_bytes = json.dumps(key).encode() + b":"
        if in_seal:
            if seal_sep:
                seal.update(b",")
            seal_sep = True
            seal.update(key_bytes)
        if in_context:
            if context_sep:
                context.update(b",")
            context_sep = True
            context.update(key_bytes)
        for chunk in _receipt_chunks(receipt[key]):
            if in_seal:
                seal.update(chunk)
            if in_context:
                context.update(chunk)
    seal.update(b"}")
    context.update(b"}")
    if receipt["fingerprint"] != seal.hexdigest():
        raise AnnotationSessionError("source guard receipt seal differs")
    return context.hexdigest()


def _context(receipt):
    _context_and_digest(receipt)
    return {key: receipt[key] for key in sorted(_CONTEXT)}


class AnnotationSession:
    """Use one recovery with fresh guarded observations for subsequent calls.

    The new output directory retains complete raw captures and a separate
    transaction receipt. It is required evidence alongside returned ordinary
    reports. Failure leaves it incomplete. There is no persisted cache API.
    """

    def __init__(self, inventory_directory, output_directory, *, library=None):
        self.inventory_directory = inventory_directory
        self.output = Path(output_directory).absolute()
        self.library = library
        self._library = library
        self._stack = ExitStack()
        self._fds = {}
        self._metadata = None
        self._recovering = False
        self._contexts = []
        self._captures = []
        self._operations = []
        self._last_retained = None
        self._entered = False
        self._failure = None

    def __enter__(self):
        global _ORIGINALS
        if not _INSTALL.acquire(blocking=False):
            raise AnnotationSessionError("another annotation session is installed")
        try:
            if _ORIGINALS is not None or (sidecars.source_types, source_module.Clang, native_roles._capture_query) != (_BASE_TYPES, _BASE_CLANG, _BASE_QUERY):
                raise AnnotationSessionError("annotation source entry point differs")
            self.output.mkdir(mode=0o700)
            self._stored = self._stack.enter_context(open_durable(self.inventory_directory))
            self._report = self._stack.enter_context(self._stored.consumer_report())
            if any(p["status"] in {"unsupported", "tool-error"} for p in self._report["profiles"]):
                raise AnnotationSessionError("cannot open annotation session on failed source inventory")
            self._tu_arrays = tuple(p["translation_units"] for p in self._report["profiles"])
            # Keep only positions and seals. Each durable read decodes a fresh
            # full record, including the native receipt and source buffers.
            # Individual records are plain JSON, so use the producer’s canonical
            # encoder here. The complete report still needs streaming digests.
            self._locators = tuple(
                (profile_index, index, command_digest(command))
                for profile_index, profile in enumerate(self._report["profiles"])
                if profile["status"] == "inventoried"
                for index, command in enumerate(self._tu_arrays[profile_index])
                if command["status"] == "parsed"
            )
            if not self._locators:
                raise AnnotationSessionError("no complete original source contexts")
            self._environment = dict(os.environ)
            self._identity = adapter_identity()
            self._hold_file(Path(__file__).resolve(), self._identity["adapter_sha256"])
            for item in self._identity["dependencies"]["modules"]:
                self._hold_file(Path(__file__).parent / item["module"], item["sha256"])
            for item in self._stored.input_file_records():
                self._hold_file(item["path"], item["sha256"])
            self._report_hash = self._report_identity()
            self._owner = threading.get_ident()
            _ORIGINALS = (sidecars.source_types, source_module.Clang, native_roles._capture_query)
            sidecars.source_types, source_module.Clang, native_roles._capture_query = _source_types, _clang, _query
            self._entered = True
            self._receipt("incomplete")
            return self
        except BaseException:
            self._restore()
            raise

    def _report_identity(self):
        value = {**self._report, "profiles": []}
        for index, profile in enumerate(self._report["profiles"]):
            if profile["translation_units"] is not self._tu_arrays[index]:
                raise AnnotationSessionError("original TU journal was replaced")
            value["profiles"].append({k: v for k, v in profile.items() if k != "translation_units"})
        return _receipt_digest({"artifact": self._stored.artifact_identity, "working_report": value,
                                "parsed_commands": self._locators})

    def _check(self):
        if self._failure is not None:
            raise AnnotationSessionError("annotation session previously failed: " + self._failure)
        if (not self._entered or threading.get_ident() != self._owner or dict(os.environ) != self._environment
                or self.library != self._library
                or adapter_identity() != self._identity or self._report_identity() != self._report_hash
                or (sidecars.source_types, source_module.Clang, native_roles._capture_query) != (_source_types, _clang, _query)
                or _ORIGINALS != (_BASE_TYPES, _BASE_CLANG, _BASE_QUERY)):
            raise AnnotationSessionError("annotation session ownership, context or implementation changed")
        self._stored.check_current()
        for path, (fd, before, expected) in self._fds.items():
            if (_fd_identity(os.fstat(fd)) != before
                    or _fd_identity(os.stat(path, follow_symlinks=False)) != before):
                raise AnnotationSessionError("source input changed, including mutate/restore: " + str(path))
            with os.fdopen(os.dup(fd), "rb") as f:
                f.seek(0)
                if hashlib.file_digest(f, "sha256").hexdigest() != expected:
                    raise AnnotationSessionError("source input changed, including mutate/restore: " + str(path))
        if self._metadata is not None and _receipt_digest(self._metadata) != self._metadata_hash:
            raise AnnotationSessionError("sealed source metadata changed")
        if self._metadata is not None and _receipt_digest(self._contexts) != self._contexts_hash:
            raise AnnotationSessionError("sealed source contexts changed")

    def _hold_file(self, path, expected):
        resolved = os.path.realpath(path, strict=True)
        existing = self._fds.get(resolved)
        if existing is not None:
            if existing[2] != expected:
                raise AnnotationSessionError("conflicting original input bytes")
            return
        fd = os.open(resolved, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        value = os.fstat(fd)
        if not stat.S_ISREG(value.st_mode):
            os.close(fd)
            raise AnnotationSessionError("input is not a regular file")
        self._fds[resolved] = (fd, _fd_identity(value), expected)

    def _hold(self, source, receipt):
        root = str(source.root)
        for item in itertools.chain(receipt["dependencies"], receipt["driver_only_dependencies"]):
            # Receipts use source-root-relative paths, not raw driver paths
            # relative to the original build working directory.
            self._hold_file(os.path.join(root, item["path"]), item["sha256"])
        backend = self._report["toolchain"]["native_role_backend"]
        for item in itertools.chain(receipt["toolchain"].values(), (backend["executable"],), backend["libraries"]):
            self._hold_file(item["path"], item["sha256"])

    def _source(self, command):
        directories = [arg[len("-working-directory="):] for arg in command["arguments"] if arg.startswith("-working-directory=")]
        if len(directories) != 1:
            raise AnnotationSessionError("missing exact working directory")
        source = SourceContext(self._report["source_root"], self._report["scope"]["include_prefixes"],
                               exclude_prefixes=self._report["scope"].get("exclude_prefixes", ()))
        source.working_directory = Path(directories[0])
        source.native_role_backend = self._report["toolchain"]["native_role_backend"]
        return source

    def _command(self, position):
        profile_index, index, digest = self._locators[position]
        command = self._tu_arrays[profile_index][index]
        if command.get("status") != "parsed" or command_digest(command) != digest:
            raise AnnotationSessionError("original TU record changed")
        return command

    def _next_recovery(self, path, arguments):
        index = len(self._contexts)
        if index >= len(self._locators):
            raise AnnotationSessionError("extra source recovery context")
        command = self._command(index)
        if Path(path).resolve() != (Path(self._report["source_root"]) / command["file"]).resolve() or list(arguments) != command["arguments"]:
            raise AnnotationSessionError("source recovery order/context changed")
        return command

    def _remember(self, receipt, source):
        # Keep the working index compact; complete unprojected contexts/raw
        # documents remain in the artifact and retained capture files.
        if not isinstance(receipt, dict) or receipt.get("kind") != "native-associated-roles":
            raise AnnotationSessionError("source recovery requires native-associated-roles evidence")
        self._contexts.append(_context_and_digest(receipt))
        self._hold(source, receipt)

    def _capture(self, clang, tu, source):
        result = native_roles.capture_query(clang, tu, source, queries=GUARD_QUERIES,
                                            transport_id=GUARD_TRANSPORT)
        # This query establishes context, NEVER associated roles or emptiness
        # of the original function inventory. Any unexpected match is refused.
        if native_roles._sections(result["raw_output"].decode(), expected_sections=1) != [[]]:
            raise AnnotationSessionError("currentness guard has unexpected native matches")
        expected = {"id": GUARD_TRANSPORT, "queries": list(GUARD_QUERIES),
                    "caller": {"module": __name__, "implementation": {"path": str(Path(__file__).resolve()),
                                                                        "sha256": self._identity["adapter_sha256"]}},
                    "framing": "clang-query-match-sections-v1", "flags": list(native_roles.TRANSPORT_FLAGS)}
        if result["receipt"]["transport"] != expected:
            raise AnnotationSessionError("currentness guard transport/caller differs")
        return result

    def _validate_sources(self):
        self._check()
        clang = _ORIGINALS[1](self.library)
        toolchain = self._report["toolchain"]
        if (driver_identity() != toolchain["driver_executable"] or clang.library_identity() != toolchain["libclang_library"]
                or native_roles.backend_identity() != toolchain["native_role_backend"]):
            raise AnnotationSessionError("source tools changed")
        for index, expected in zip(range(len(self._locators)), self._contexts, strict=True):
            command = self._command(index)
            source = self._source(command)
            with clang.parse(Path(self._report["source_root"]) / command["file"], command["arguments"]) as tu:
                self._last_retained = None
                actual = self._capture(clang, tu, source)
                retained, self._last_retained = self._last_retained, None
                if (retained is not None and retained[0] is actual["receipt"]
                        and retained[1] == actual["receipt"].get("fingerprint")):
                    actual_context_digest = retained[2]
                else:
                    actual_context_digest = _context_and_digest(actual["receipt"])
                if actual_context_digest != expected:
                    raise AnnotationSessionError("current native source context differs from recovered types")
                self._hold(source, actual["receipt"])
            del command, actual
        self._check()

    def _types(self, report, library):
        if self._metadata is None:
            self._check()
            if report is not self._report or library != self.library:
                raise AnnotationSessionError("source types requested for another report/library")
            for index in range(len(self._locators)):
                receipt = self._command(index).get("native_roles")
                if not isinstance(receipt, dict) or receipt.get("kind") != "native-associated-roles":
                    raise AnnotationSessionError("source recovery requires native-associated-roles evidence")
                _context_and_digest(receipt)
                del receipt
            self._recovering = True
            try:
                recovered = _ORIGINALS[0](report, library)
            finally:
                self._recovering = False
            if len(self._contexts) != len(self._locators):
                raise AnnotationSessionError("incomplete original source recovery")
            self._metadata = _clone_metadata(recovered)
            self._metadata_hash = _receipt_digest(self._metadata)
            self._contexts_hash = _receipt_digest(self._contexts)
            self._check()
        else:
            if self._failure is not None:
                raise AnnotationSessionError("annotation session previously failed: " + self._failure)
            if report is not self._report or library != self.library:
                raise AnnotationSessionError("source types requested for another report/library")
            self._validate_sources()
        return _clone_metadata(self._metadata)

    def _retain(self, result, *, verify_query=False):
        if verify_query:
            if (not isinstance(result, dict) or set(result) != {"raw_output", "receipt"}
                    or not isinstance(result["raw_output"], bytes) or not isinstance(result["receipt"], dict)):
                raise native_roles.NativeRoleError("native query historical result has an unknown schema")
            receipt = result["receipt"]
            if (set(receipt) != native_roles._QUERY_RECEIPT_FIELDS
                    or receipt.get("kind") != "native-query-transaction"
                    or type(receipt.get("schema_version")) is not int or receipt["schema_version"] != 1):
                raise native_roles.NativeRoleError("native query historical receipt has an unknown schema")
            if receipt["raw_output_sha256"] != hashlib.sha256(result["raw_output"]).hexdigest():
                raise native_roles.NativeRoleError("native query historical raw bytes or receipt fingerprint differ")
        index = len(self._captures) + 1
        paths = {}
        raw_path = self.output / f"{index:06d}.raw.gz"
        receipt_path = self.output / f"{index:06d}.receipt.json.gz"
        with raw_path.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0, compresslevel=1) as stream:
            stream.write(result["raw_output"])
        paths["raw.gz"] = raw_path.name
        if verify_query:
            receipt = result["receipt"]
            seal = hashlib.sha256()
            context = hashlib.sha256()
            seal.update(b"{")
            context.update(b"{")
            seal_sep = False
            context_sep = False
            total = 0
            buffer = bytearray()
            try:
                with receipt_path.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0, compresslevel=1) as stream:
                    def emit(chunk, in_seal, in_context):
                        nonlocal total
                        total += len(chunk)
                        if total > 128 * 1024 * 1024:
                            if buffer:
                                stream.write(buffer)
                                buffer.clear()
                            raise AnnotationSessionError("session receipt exceeds retained artifact bound")
                        if in_seal:
                            seal.update(chunk)
                        if in_context:
                            context.update(chunk)
                        buffer.extend(chunk)
                        if len(buffer) >= 65536:
                            stream.write(buffer)
                            buffer.clear()

                    emit(b"{", False, False)
                    for key_index, key in enumerate(sorted(receipt)):
                        if key_index:
                            emit(b",", False, False)
                        in_seal = key != "fingerprint"
                        in_context = key in _CONTEXT
                        if in_seal:
                            if seal_sep:
                                seal.update(b",")
                            seal_sep = True
                        if in_context:
                            if context_sep:
                                context.update(b",")
                            context_sep = True
                        emit(json.dumps(key).encode(), in_seal, in_context)
                        emit(b":", in_seal, in_context)
                        for encoded in _receipt_chunks(receipt[key]):
                            emit(encoded, in_seal, in_context)
                    emit(b"}", False, False)
                    if buffer:
                        stream.write(buffer)
                        buffer.clear()
            except (TypeError, ValueError) as error:
                if isinstance(error, AnnotationSessionError):
                    raise
                raw_path.unlink(missing_ok=True)
                receipt_path.unlink(missing_ok=True)
                raise native_roles.NativeRoleError("native query historical receipt is malformed") from error
            seal.update(b"}")
            context.update(b"}")
            if receipt["fingerprint"] != seal.hexdigest():
                raw_path.unlink(missing_ok=True)
                receipt_path.unlink(missing_ok=True)
                raise native_roles.NativeRoleError("native query historical raw bytes or receipt fingerprint differ")
            self._last_retained = (receipt, receipt["fingerprint"], context.hexdigest())
        else:
            with receipt_path.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0, compresslevel=1) as stream:
                total = 0
                buffer = bytearray()
                for encoded in _receipt_chunks(result["receipt"]):
                    total += len(encoded)
                    if total > 128 * 1024 * 1024:
                        if buffer:
                            stream.write(buffer)
                            buffer.clear()
                        raise AnnotationSessionError("session receipt exceeds retained artifact bound")
                    buffer.extend(encoded)
                    if len(buffer) >= 65536:
                        stream.write(buffer)
                        buffer.clear()
                if buffer:
                    stream.write(buffer)
                    buffer.clear()
        paths["receipt.json.gz"] = receipt_path.name
        self._captures.append({"index": index, "files": paths, "fingerprint": result["receipt"]["fingerprint"],
                               "raw_output_sha256": result["receipt"]["raw_output_sha256"]})

    def _receipt(self, status, error=None):
        receipt = {"kind": "annotation-source-session", "schema_version": 1, "status": status,
                   "implementation": self._identity, "artifact": self._stored.artifact_identity,
                   "working_report_fingerprint": self._report_hash, "metadata_fingerprint": getattr(self, "_metadata_hash", None),
                   "source_contexts_fingerprint": getattr(self, "_contexts_hash", None),
                   "metadata_recoveries": int(self._metadata is not None),
                   "captures": self._captures, "operations": self._operations, "error": error}
        receipt["fingerprint"] = _receipt_digest(receipt)
        temporary = self.output / "transaction.json.writing"
        total = 0
        with temporary.open("wb") as stream:
            for chunk in json.JSONEncoder(sort_keys=True, indent=2).iterencode(receipt):
                encoded = chunk.encode()
                total += len(encoded)
                if total > _TRANSACTION_LIMIT:
                    raise AnnotationSessionError("session manifest exceeds its bound")
                stream.write(encoded)
            if total + 1 > _TRANSACTION_LIMIT:
                raise AnnotationSessionError("session manifest exceeds its bound")
            stream.write(b"\n")
        os.replace(temporary, self.output / "transaction.json")

    def _call(self, name, function, *args):
        try:
            self._check()
        except BaseException as error:
            self._failure = str(error)
            raise
        if _ACTIVE.get() is not None:
            raise AnnotationSessionError("annotation operations are not reentrant")
        token = _ACTIVE.set(self)
        try:
            before = self._annotation_state()
            result = function(self._report, *args, library=self.library)
            after = self._annotation_state()
            if (any(after.get(path) != value for path, value in before.items())
                    or (name in {"lint", "check"} and before != after)):
                raise AnnotationSessionError("annotation inputs changed during annotation operation")
            self._validate_sources()
            if self._annotation_state() != after:
                raise AnnotationSessionError("annotation inputs changed during source validation")
            self._operations.append({"operation": name, "result_fingerprint": _receipt_digest(result),
                                     "source_metadata_fingerprint": self._metadata_hash,
                                     "annotations_before": before, "annotations_after": after})
            self._receipt("incomplete")
            return result
        except BaseException as error:
            self._failure = str(error)
            raise
        finally:
            _ACTIVE.reset(token)

    def _annotation_state(self):
        root = Path(self._report["source_root"])
        source = self._source(self._command(0))
        state = {}
        for directory, directories, files in os.walk(root):
            directories[:] = [name for name in directories if name not in self._report["scope"]["excluded_path_components"] and name != ".git"]
            for name in files:
                if not name.endswith((".contracts.hpp", ".antt")):
                    continue
                path = Path(directory) / name
                owner = str(path).removesuffix(".contracts.hpp")
                if source.exclusion(owner):
                    continue
                if not stat.S_ISREG(path.lstat().st_mode) or path.lstat().st_nlink != 1:
                    raise AnnotationSessionError("annotation input is not a regular unaliased path")
                before = path.stat()
                content = path.read_bytes()
                after = path.stat()
                stamp = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
                if stamp(before) != stamp(after):
                    raise AnnotationSessionError("annotation changed while reading")
                state[path.relative_to(root).as_posix()] = {"sha256": hashlib.sha256(content).hexdigest(), "identity": stamp(after)}
        return state

    def scaffold(self):
        return self._call("scaffold", sidecars.scaffold)

    def lint(self):
        return self._call("lint", sidecars.lint)

    def bootstrap(self, synchronization):
        return self._call("bootstrap", policy.bootstrap, synchronization)

    def check(self, baseline):
        return self._call("check", policy.check, baseline)

    def _restore(self):
        global _ORIGINALS
        changed = []
        try:
            if _ORIGINALS is not None:
                surfaces = ((sidecars, "source_types", _source_types), (source_module, "Clang", _clang),
                            (native_roles, "_capture_query", _query))
                for (module, name, installed), original in zip(surfaces, _ORIGINALS, strict=True):
                    if getattr(module, name) is installed:
                        setattr(module, name, original)
                    elif getattr(module, name) is not original:
                        changed.append(module.__name__ + "." + name)
                _ORIGINALS = None
            self._stack.close()
            if changed:
                raise AnnotationSessionError("dispatcher changed externally; left untouched: " + ", ".join(changed))
        finally:
            for fd, _, _ in self._fds.values():
                os.close(fd)
            self._fds.clear()
            self._entered = False
            _INSTALL.release()

    def __exit__(self, kind, error, traceback):
        failure = None
        try:
            self._check()
        except BaseException as exception:
            failure = exception
        try:
            self._restore()
        except BaseException as exception:
            if failure is not None:
                exception.add_note("earlier session validation failure: " + str(failure))
            failure = exception
        self._receipt("complete" if error is None and failure is None else "incomplete",
                      None if error is None and failure is None else str(error) + "; " + str(failure))
        if failure is not None:
            raise failure


def validate_session_receipt(directory):
    """Validate retained complete raw observations and current adapter identity.

    This is artifact validation, not a new source-currentness assertion. Only a
    live session can establish current inputs. Callers must retain both kinds.
    """
    directory = Path(directory).absolute()
    if directory.resolve(strict=True) != directory:
        raise AnnotationSessionError("session artifacts must not use path aliases")
    manifest = directory / "transaction.json"
    stamp = lambda value: (value.st_dev, value.st_ino, value.st_mode, value.st_size,
                           value.st_mtime_ns, value.st_ctime_ns)
    file_stamps = {}
    with _regular(manifest) as stream:
        manifest_stamp = stamp(os.fstat(stream.fileno()))
        content = stream.read(_TRANSACTION_LIMIT + 1)
        if len(content) > _TRANSACTION_LIMIT:
            raise AnnotationSessionError("session manifest exceeds its bound")
        receipt = json.loads(content)
        original_manifest_hash = hashlib.sha256(content).hexdigest()
    fields = {"kind", "schema_version", "status", "implementation", "artifact", "working_report_fingerprint",
              "metadata_fingerprint", "source_contexts_fingerprint", "metadata_recoveries",
              "captures", "operations", "error", "fingerprint"}
    if (set(receipt) != fields or receipt["kind"] != "annotation-source-session"
            or type(receipt["schema_version"]) is not int or receipt["schema_version"] != 1
            or receipt["status"] != "complete" or receipt["error"] is not None
            or receipt["implementation"] != adapter_identity()
            or receipt["fingerprint"] != stream_digest({k: v for k, v in receipt.items() if k != "fingerprint"})):
        raise AnnotationSessionError("session receipt is incomplete, stale or malformed")
    if (type(receipt["metadata_recoveries"]) is not int or receipt["metadata_recoveries"] not in {0, 1}
            or (receipt["operations"] and receipt["metadata_recoveries"] != 1)):
        raise AnnotationSessionError("session has no complete source recovery")
    is_hex64 = lambda v: isinstance(v, str) and len(v) == 64 and all(c in "0123456789abcdef" for c in v)
    artifact = receipt["artifact"]
    if not (is_hex64(artifact) or (isinstance(artifact, dict) and artifact
            and all(isinstance(k, str) and k and is_hex64(v) for k, v in artifact.items()))):
        raise AnnotationSessionError("session receipt artifact identity is malformed")
    names = {"transaction.json"}
    for index, record in enumerate(receipt["captures"], 1):
        expected = {suffix: f"{index:06d}.{suffix}" for suffix in ("raw.gz", "receipt.json.gz")}
        if (set(record) != {"index", "files", "fingerprint", "raw_output_sha256"}
                or type(record["index"]) is not int or record["index"] != index or record["files"] != expected):
            raise AnnotationSessionError("session capture framing differs")
        paths = {key: directory / name for key, name in expected.items()}
        for path in paths.values():
            if not stat.S_ISREG(path.lstat().st_mode) or path.stat().st_nlink != 1:
                raise AnnotationSessionError("session capture is not a regular unaliased file")
        with _regular(paths["raw.gz"]) as stream, gzip.GzipFile(fileobj=stream) as f:
            file_stamps[paths["raw.gz"]] = stamp(os.fstat(stream.fileno()))
            raw = f.read(128 * 1024 * 1024 + 1)
        with _regular(paths["receipt.json.gz"]) as stream, gzip.GzipFile(fileobj=stream) as f:
            file_stamps[paths["receipt.json.gz"]] = stamp(os.fstat(stream.fileno()))
            content = f.read(128 * 1024 * 1024 + 1)
        if max(len(raw), len(content)) > 128 * 1024 * 1024:
            raise AnnotationSessionError("session capture exceeds native artifact bound")
        observed = json.loads(content)
        native_roles._check_query_result({"raw_output": raw, "receipt": observed})
        if observed["fingerprint"] != record["fingerprint"] or observed["raw_output_sha256"] != record["raw_output_sha256"]:
            raise AnnotationSessionError("retained session capture differs from receipt")
        names.update(expected.values())
    if {p.name for p in directory.iterdir()} != names:
        raise AnnotationSessionError("unexpected session artifact path")
    with _regular(manifest) as stream:
        if (stamp(os.fstat(stream.fileno())) != manifest_stamp
                or hashlib.file_digest(stream, "sha256").hexdigest() != original_manifest_hash):
            raise AnnotationSessionError("session manifest changed during validation")
    if any(stamp(path.stat(follow_symlinks=False)) != expected for path, expected in file_stamps.items()):
        raise AnnotationSessionError("session capture changed during validation")
    return receipt
