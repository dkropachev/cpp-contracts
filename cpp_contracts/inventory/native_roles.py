"""Pinned native AST role evidence; callable semantic keys remain in CINDEX.

The query language below asks Clang's AST traversal about declaration children.
The transport parser reads native diagnostic records, never C++ source syntax.
"""

from collections import defaultdict
from contextlib import ExitStack
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import sys

from . import native_replay as replay
from .native_replay import NativeReplayError
from .toolchain import driver_identity, file_identity


class NativeRoleError(NativeReplayError):
    """Native role evidence was unavailable, incomplete, or ambiguous."""


def _matcher(name, *arguments):
    return name + "(" + ",".join(arguments) + ")"


_OWNER_KINDS = (
    ("FunctionDecl", "functionDecl", ('unless(cxxMethodDecl())',)),
    ("CXXMethod", "cxxMethodDecl", ('unless(anyOf(cxxConstructorDecl(),cxxDestructorDecl(),cxxConversionDecl()))',)),
    ("CXXConstructor", "cxxConstructorDecl", ()),
    ("CXXDestructor", "cxxDestructorDecl", ()),
    ("CXXConversion", "cxxConversionDecl", ()),
    ("FunctionTemplate", "functionTemplateDecl", ()),
    ("ClassTemplate", "classTemplateDecl", ()),
    ("ClassTemplatePartialSpecialization", "classTemplatePartialSpecializationDecl", ()),
)
_OWNER_LABELS = {"owner-" + kind.lower(): kind for kind, _, _ in _OWNER_KINDS}


def _owners(*, expression=None, bind=True, lambdas=False, wrapped=False):
    choices = []
    for kind, matcher, predicates in _OWNER_KINDS:
        if wrapped and kind != "FunctionTemplate":
            continue
        if lambdas and kind not in {"CXXMethod", "FunctionTemplate"}:
            continue
        arguments = list(predicates)
        if lambdas:
            arguments.append('has(cxxMethodDecl(hasOverloadedOperatorName("()")))'
                             if kind == "FunctionTemplate" else 'hasOverloadedOperatorName("()")')
            arguments.extend(('hasParent(cxxRecordDecl(isLambda()))',
                              'unless(hasAncestor(functionDecl(isTemplateInstantiation())))',
                              'unless(hasAncestor(cxxRecordDecl(isTemplateInstantiation())))'))
            arguments.append('has(functionDecl(unless(isTemplateInstantiation())))'
                             if kind == "FunctionTemplate" else 'unless(isTemplateInstantiation())')
        if expression is not None:
            child = (_matcher("functionDecl", 'unless(isTemplateInstantiation())',
                              _matcher("forEach", expression)) if wrapped else expression)
            arguments.append(_matcher("forEach", child))
        choice = _matcher(matcher, *arguments)
        if bind:
            choice += '.bind("owner-' + kind.lower() + '")'
        choices.append(choice)
    return _matcher("decl", choices[0] if len(choices) == 1 else _matcher("eachOf", *choices))


def _selection(expression, *, bind=True, lambdas=False):
    # CINDEX exposes both template-head and trailing clauses on its outer
    # FunctionTemplate cursor. The native AST retains the wrapped FunctionDecl.
    return _matcher("decl", _matcher("eachOf", _owners(expression=expression, bind=bind, lambdas=lambdas),
                                    _owners(expression=expression, bind=bind, lambdas=lambdas, wrapped=True)))


_ROOT = 'expr().bind("root")'
_PART = _matcher("expr", _matcher("eachOf", 'expr().bind("part")',
                                 _matcher("forEachDescendant", 'expr().bind("part")'),
                                 _matcher("forEachDescendant", 'typeLoc().bind("part")'))) + '.bind("root")'


def _queries(lambdas):
    return ("set output diag", "match " + _owners(lambdas=lambdas),
            "match " + _selection(_ROOT, lambdas=lambdas),
            "match " + _selection(_PART, lambdas=lambdas), "set output print",
            "match " + _selection(_ROOT, bind=False, lambdas=lambdas))


# IgnoreUnlessSpelledInSource supplies source declarations without template
# instances. Clang intentionally omits lambda call-operator declarations in
# that traversal, so a native lambda-only pass supplies their source patterns.
QUERIES = ("set bind-root false", "set traversal IgnoreUnlessSpelledInSource", *_queries(False),
           "set traversal AsIs", *_queries(True))
TRANSPORT_FLAGS = ("-fno-caret-diagnostics", "-fno-diagnostics-show-line-numbers",
                   "-fmacro-backtrace-limit=0", "-fmessage-length=0", "-fno-color-diagnostics",
                   "-fdiagnostics-absolute-paths", "-Xclang", "-fno-diagnostics-use-presumed-location")
SEMANTIC_READ_GUARD = {"kind": "native-raw-lexer-no-embed-v1",
                       "flags": ["-fsyntax-only", "-Xclang", "-dump-raw-tokens"],
                       "inactive_embed": "unsupported"}
MACRO_OWNER_TRANSPORT = {"id": "macro-intermediate-owners-v2", "maximum_owners": 960,
                         "command_chars": 65536, "transaction_chars": 256 * 1024,
                         "transaction_commands": 128, "output": "diagnostic-only",
                         "packing": "typed-eachof-discriminators-v1"}
_MACRO_SETTINGS = ("set bind-root false", "set traversal IgnoreUnlessSpelledInSource", "set output diag")


def _digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _compilation_diagnostics(text, original, source, frozen_paths, *, driver=False):
    """Validate pinned warning transport against the original CAPI parse.

    Notes are retained verbatim for comparison with the closed driver replay;
    they cannot independently authorize a diagnostic. Errors, unlocated output,
    unsupported formatting and warnings absent from the original parse fail.
    """
    if any(character in text for character in "\0\x1b\r"):
        raise NativeRoleError("native role compilation diagnostics contain unsupported controls")
    lines = text.splitlines()
    summary = None
    if driver and lines and (match := re.fullmatch(r"([1-9][0-9]*) warnings? generated\.", lines[-1])):
        summary = int(match[1])
        lines.pop()
    warnings, normalized = [], []
    for line in lines:
        match = re.fullmatch(r"(/.+):([1-9][0-9]*):([1-9][0-9]*): (warning|note): (.+)", line)
        if match is None or (match[4] == "note" and not warnings):
            raise NativeRoleError("native role compilation diagnostic format or severity is unsupported: " + line[:1000])
        path = frozen_paths.get(match[1])
        if path is None:
            raise NativeRoleError("native role compilation diagnostic refers to an unfrozen file")
        normalized.append(f"{path}:{match[2]}:{match[3]}: {match[4]}: {match[5]}")
        if match[4] == "warning":
            message = re.sub(r" \[-W[^\s\[\]]+\]$", "", match[5])
            warnings.append((path, int(match[2]), int(match[3]), message))
    if any(item["severity"] == 2 and not item["location"]["file"] for item in original):
        raise NativeRoleError("native role original warning has no source anchor")
    expected = [(str(source.absolute(item["location"]["file"])), item["location"]["line"],
                 item["location"]["column"], item["message"]) for item in original if item["severity"] == 2]
    if (any(item["severity"] >= 3 for item in original) or warnings != expected
            or (summary is not None and summary != len(warnings))):
        raise NativeRoleError("native role compilation warnings differ from original CAPI diagnostics")
    return normalized


def backend_identity():
    """Identify the pinned role transport, frontend and resolved runtime files.

    The environment and dynamic loader remain trusted. ldd reports its native
    dependency selection; addresses are discarded and every resolved file is
    hashed again at each capture boundary. No receipts are cached across TUs.
    """
    executable = shutil.which("clang-query")
    if executable is None:
        raise NativeRoleError("native constraint roles require pinned clang-query")
    query = file_identity(executable)
    version, _ = replay._run([query["path"], "--version"], directory="/", timeout=15, limit=16384,
                             phase="native role frontend identity")
    if "LLVM version 22.1.8" not in [line.strip() for line in version.decode().splitlines()]:
        raise NativeRoleError("native constraint role transport requires Clang 22.1.8")
    linked, _ = replay._run(["ldd", query["path"]], directory="/", timeout=15, limit=65536,
                            phase="native role runtime dependency identity")
    libraries = []
    for line in linked.decode().splitlines():
        line = line.strip()
        if re.fullmatch(r"linux-vdso\.so\.[0-9]+ \(0x[0-9a-f]+\)", line):
            continue
        match = re.fullmatch(r"(?:[^\s]+ => )?(/[^\n]+) \(0x[0-9a-f]+\)", line)
        if match is None:
            raise NativeRoleError("native role runtime dependency selection is unresolved")
        libraries.append(file_identity(match[1]))
    if not any(Path(item["path"]).name == "libclang-cpp.so.22.1" for item in libraries):
        raise NativeRoleError("native role transport has no pinned Clang frontend library")
    implementation = [{"module": path.name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
                      for path in sorted(Path(__file__).parent.glob("*.py"))]
    return {"kind": "clang-query-source-roles-v1", "executable": query,
            "version": version.decode().strip(), "libraries": sorted(libraries, key=lambda item: item["path"]),
            "implementation": implementation, "queries": list(QUERIES), "transport_flags": list(TRANSPORT_FLAGS),
            "semantic_read_guard": SEMANTIC_READ_GUARD, "macro_owner_transport": dict(MACRO_OWNER_TRANSPORT)}


def _semantic_read_guard(clang, tu, source, buffers, arguments, driver, timeout, max_bytes):
    """Reject unbound #embed reads, including empty files and skipped directives.

    CINDEX's native raw lexer supplies candidate token pairs. Only candidate
    files need a bounded native raw-token dump to obtain StartOfLine flags.
    Tokens inside strings/comments never become candidates. Macro-body
    stringification is supported when its hash has a unique non-directive
    native record. Inactive #embed remains explicitly unsupported because
    repeated includes can have different skipped ranges at the same offset.
    No source text is parsed and embedded paths are never inferred.
    """
    candidates = {}
    for filename, data in buffers.items():
        found = clang.embed_candidates(tu, filename, data)
        if found:
            for location in found:
                end = location["token_end"]
                if (source.absolute(location["file"]) != source.absolute(end["file"])
                        or data[location["offset"]:end["offset"]] not in {b"#", b"%:"}):
                    raise NativeRoleError("native #embed candidate has unsupported cleaned directive-introducer bytes")
            candidates[filename] = found
    records = []
    if candidates:
        with replay._buffer_overlay(tu, source, buffers, max_bytes) as (_, overlay, _):
            for filename, locations in candidates.items():
                output, raw = replay._run([driver["path"], *arguments, "-ivfsoverlay", str(overlay),
                                          *SEMANTIC_READ_GUARD["flags"], str(filename)],
                                         directory=source.working_directory, timeout=timeout, limit=65536,
                                         stderr_limit=max_bytes, phase="native role semantic-read lexer")
                if output:
                    raise NativeRoleError("native semantic-read lexer emitted unexpected stdout")
                # Hash tokens have fixed spellings: multiline literal/comment
                # payload is not interpreted as C++ or as an ownership record.
                hashes = defaultdict(list)
                for match in re.finditer(r"^hash '(#|%:)'[ \t]*([^\n]*)\tLoc=<(.+):([0-9]+):([0-9]+)>$", raw, re.M):
                    flags, path, line, column = match.group(2, 3, 4, 5)
                    state = ("[StartOfLine]" in flags if re.fullmatch(
                        r"(?:[ \t]*\[(?:StartOfLine|LeadingSpace)\])*[ \t]*", flags) else None)
                    hashes[(str(source.absolute(path)), int(line), int(column))].append(state)
                for location in locations:
                    point = (str(source.absolute(location["file"])), location["line"], location["column"])
                    flags = hashes.get(point, [])
                    if len(flags) != 1 or flags[0] is None:
                        raise NativeRoleError("native semantic-read lexer has unresolved or ambiguous #embed ownership")
                    if flags[0]:
                        raise NativeRoleError(f"unsupported native #embed directive at {source.path(point[0])}:{point[1]}:{point[2]}; "
                                              "embedded bytes are absent from original CAPI buffers (inactive directives also unsupported)")
                    records.append({"source": source.path(point[0]), "line": point[1], "column": point[2],
                                    "start_of_line": False})
    return {"kind": SEMANTIC_READ_GUARD["kind"], "checked_files": len(buffers),
            "non_directive_candidates": sorted(records, key=lambda item: (item["source"], item["line"], item["column"]))}


_QUERY_SETTINGS = frozenset({"set bind-root false", "set traversal AsIs",
                             "set traversal IgnoreUnlessSpelledInSource", "set output diag",
                             "set output print", "set output dump"})


def _query_commands(queries, transport_id):
    """Restrict command transport; Clang alone interprets matcher semantics."""
    if (not isinstance(transport_id, str) or not re.fullmatch(r"[a-z][a-z0-9-]{0,95}-v[1-9][0-9]*", transport_id)
            or not isinstance(queries, tuple) or not 1 <= len(queries) <= 128
            or any(not isinstance(query, str) or len(query) > 65536 for query in queries)
            or sum(map(len, queries)) > 256 * 1024):
        raise NativeRoleError("native query transport metadata is malformed or unbounded")
    matches = 0
    for query in queries:
        if query in _QUERY_SETTINGS:
            continue
        if not query.startswith("match ") or not query.endswith(")"):
            raise NativeRoleError("native query transport command is unsupported")
        quoted, escaped, depth = False, False, 0
        for character in query[6:]:
            if ord(character) < 32 or ord(character) == 127:
                raise NativeRoleError("native query transport contains a control character")
            if quoted:
                if escaped:
                    escaped = False
                elif character == "\\":
                    escaped = True
                elif character == '"':
                    quoted = False
            elif character == '"':
                quoted = True
            elif character == "(":
                depth += 1
            elif character == ")":
                depth -= 1
                if depth < 0:
                    raise NativeRoleError("native query transport has unbalanced matcher delimiters")
            elif character not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_., -":
                raise NativeRoleError("native query transport contains an unsupported command token")
        if quoted or escaped or depth:
            raise NativeRoleError("native query transport has an incomplete matcher")
        matches += 1
    if not matches:
        raise NativeRoleError("native query transport has no matcher result")


_QUERY_RECEIPT_FIELDS = frozenset({"kind", "schema_version", "backend_fingerprint", "toolchain", "transport",
                                    "raw_output_sha256", "source_root", "working_directory", "source", "arguments",
                                    "dependencies", "driver_only_dependencies", "semantic_read_guard",
                                    "compilation_diagnostics", "preprocessing", "vfs", "fingerprint"})


def _check_query_result(expected):
    if expected is None:
        return
    if (not isinstance(expected, dict) or set(expected) != {"raw_output", "receipt"}
            or not isinstance(expected["raw_output"], bytes) or not isinstance(expected["receipt"], dict)):
        raise NativeRoleError("native query historical result has an unknown schema")
    receipt = expected["receipt"]
    if (set(receipt) != _QUERY_RECEIPT_FIELDS or receipt.get("kind") != "native-query-transaction"
            or type(receipt.get("schema_version")) is not int or receipt["schema_version"] != 1):
        raise NativeRoleError("native query historical receipt has an unknown schema")
    try:
        fingerprint = _digest({key: value for key, value in receipt.items() if key != "fingerprint"})
    except (TypeError, ValueError) as error:
        raise NativeRoleError("native query historical receipt is malformed") from error
    if (receipt["fingerprint"] != fingerprint
            or receipt["raw_output_sha256"] != hashlib.sha256(expected["raw_output"]).hexdigest()):
        raise NativeRoleError("native query historical raw bytes or receipt fingerprint differ")


class _QuerySession:
    """Lexically own one immutable replay closure, never a live-file cache.

    The existing epoch tracks wrapper lifetime only. Buffer, preprocessing and
    invocation equality are checked independently on every query, so epoch or
    pointer equality cannot authorize a reparse/context change.
    """

    def __init__(self, clang, tu, source):
        self.clang, self.tu, self.source = clang, tu, source
        self.stack, self.closed = ExitStack(), False
        self.handle = tu.handle.value if tu.handle else None
        self.epoch = clang._unit_epochs.get(self.handle)
        self.invocation = (tu.source_path, tu.source_arguments, str(source.root), str(source.working_directory))
        self.prepared = self.overlay_state = None

    def __enter__(self):
        self.check_owner()
        return self

    def __exit__(self, *exc):
        self.closed = True
        return self.stack.__exit__(*exc)

    def check_owner(self):
        if (self.closed or self.epoch is None or self.tu.clang is not self.clang
                or not self.tu.handle or self.tu.handle.value != self.handle
                or self.clang._unit_epochs.get(self.handle) is not self.epoch
                or self.clang._translation_units.get(self.handle) is not self.tu
                or (self.tu.source_path, self.tu.source_arguments, str(self.source.root),
                    str(self.source.working_directory)) != self.invocation):
            raise NativeRoleError("native query session no longer owns its original TU/context")

    def prepare(self, buffers, preprocessing, diagnostics, backend, driver, library, timeout, max_bytes):
        self.check_owner()
        context = (buffers, preprocessing, diagnostics, backend, driver, library, max_bytes)
        if self.prepared is None:
            semantic = _semantic_read_guard(self.clang, self.tu, self.source, buffers,
                                            list(self.tu.source_arguments), driver, timeout, max_bytes)
            self.prepared = context
            self.semantic = semantic
        elif self.prepared != context:
            raise NativeRoleError("native query session differs from the original role context")
        return self.semantic

    def overlay(self, filename, arguments, dependencies, buffers, preprocessing, max_bytes, availability):
        self.check_owner()
        if self.overlay_state is None:
            self.overlay_state = self.stack.enter_context(replay.frozen_overlay(
                self.clang, self.tu, self.source, filename, arguments, dependencies,
                buffers, preprocessing, max_bytes, availability=availability))
            self.availability = dict(availability)
            root, overlay, mappings = self.overlay_state
            self.owned = {path.name: path.read_bytes() for path in root.iterdir()}
            # Lexical VFS aliases derived from observed GCC /lib/.. spellings
            # need not be ambient physical aliases. Preserve their proven
            # mapping and independently require unchanged actual resolution.
            self.aliases = {virtual: str(self.source.absolute(virtual)) for virtual in mappings}
        elif self.availability != availability:
            raise NativeRoleError("native query session availability differs from the original role context")
        self.check_overlay()
        return self.overlay_state

    def check_overlay(self):
        self.check_owner()
        if self.overlay_state is None:
            return
        root, overlay, mappings = self.overlay_state
        try:
            changed = (not root.is_dir() or root.is_symlink()
                       or set(path.name for path in root.iterdir()) - {"dependencies.d"} != set(self.owned)
                       or (root / "dependencies.d").is_symlink()
                       or any(not (root / name).is_file() or (root / name).is_symlink()
                              or (root / name).read_bytes() != data for name, data in self.owned.items())
                       or {virtual: str(self.source.absolute(virtual)) for virtual in mappings} != self.aliases)
        except (OSError, ValueError) as error:
            raise NativeRoleError("native query session owned overlay/aliases changed") from error
        if changed:
            raise NativeRoleError("native query session owned overlay/aliases changed")



def _query_caller():
    frame = sys._getframe(2)
    try:
        module, filename_ = frame.f_globals.get("__name__"), frame.f_globals.get("__file__")
    finally:
        del frame
    if not isinstance(module, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", module):
        raise NativeRoleError("native query caller has no module implementation identity")
    try:
        caller = {"module": module, "implementation": file_identity(filename_)}
    except (OSError, TypeError, ValueError) as error:
        raise NativeRoleError("native query caller implementation is unavailable") from error
    return caller


def capture_query(clang, tu, source, *, queries, transport_id, timeout=120, max_bytes=128 * 1024 * 1024, expected=None):
    """Run a static native matcher transport against the exact original TU.

    Returns raw_output bytes and a complete receipt. Public calls each own a
    fresh session; only associated-role capture shares a private lexical one.
    """
    caller = _query_caller()
    with _QuerySession(clang, tu, source) as session:
        return _capture_query(clang, tu, source, queries=queries, transport_id=transport_id,
                              timeout=timeout, max_bytes=max_bytes, expected=expected,
                              caller=caller, session=session)


def _read_availability(source, paths, buffers, max_bytes):
    availability = {}
    frozen_bytes = None
    for path in paths:
        if str(source.absolute(path)) not in buffers:
            absolute = source.absolute(path)
            if not absolute.is_file() or absolute.stat().st_size > max_bytes:
                raise NativeRoleError("native availability target is unavailable or exceeds its bound")
            if any(character in path for character in "\n\r\0"):
                raise NativeRoleError("native driver-only dependency path is not representable")
            if frozen_bytes is None:
                frozen_bytes = sum(map(len, buffers.values()))
            # A repeated spelling replaces its bytes. Distinct aliases count separately.
            previous_size = len(availability.get(path, b""))
            with absolute.open("rb") as stream:
                availability[path] = stream.read(max_bytes + 1)
            frozen_bytes += len(availability[path]) - previous_size
            if frozen_bytes > max_bytes:
                raise NativeRoleError("native availability files exceed the frozen-buffer bound")
    return availability


def _capture_query(clang, tu, source, *, queries, transport_id, timeout, max_bytes, caller, session, expected=None):
    _query_commands(queries, transport_id)
    _check_query_result(expected)
    if (isinstance(timeout, bool) or not isinstance(timeout, (int, float))
            or not math.isfinite(timeout) or timeout <= 0
            or isinstance(max_bytes, bool) or not isinstance(max_bytes, int) or max_bytes <= 0):
        raise NativeRoleError("native query capture requires finite positive execution/output bounds")
    session.check_owner()
    if clang is not session.clang or tu is not session.tu or source is not session.source:
        raise NativeRoleError("native query session no longer owns its original TU/context")
    if not tu.handle or tu.handle.value not in clang._unit_epochs:
        raise NativeRoleError("native roles require the original live translation unit")
    filename, arguments = tu.source_path, list(tu.source_arguments)
    replay._arguments(arguments)
    backend = backend_identity()
    expected_backend = getattr(source, "native_role_backend", backend)
    if backend != expected_backend:
        raise NativeRoleError("native role backend differs from inventoried toolchain")
    driver, library = driver_identity(), clang.library_identity()
    parsed_dependencies = sorted(({"path": source.path(path), "sha256": hashlib.sha256(clang.file_contents(tu.handle, path)).hexdigest()}
                       for path in tu.includes()), key=lambda item: item["path"])
    buffers = replay._snapshot(clang, tu, source, parsed_dependencies, max_bytes)
    preprocessing = replay._preprocessing(clang, tu, source)
    original_diagnostics = tu.diagnostics()
    semantic_reads = session.prepare(buffers, preprocessing, original_diagnostics, backend,
                                     driver, library, timeout, max_bytes)
    # Clang's native dependency collector includes successful __has_include
    # targets even when they were not included. Freeze this availability
    # closure as data, then require an exact original-buffer/preprocessing
    # replay. Never discover availability paths by interpreting C++ text.
    # Discovery needs only dependency paths, including system headers. -M
    # suppresses warnings, so the closed replay below still runs a full
    # syntax check and compares both diagnostics and the exact file set.
    with replay._buffer_overlay(tu, source, buffers, max_bytes, fallthrough=True) as (root, overlay, _):
        native_dependencies = root / "dependencies.d"
        replay._run([driver["path"], *arguments, "-ivfsoverlay", str(overlay), "-M", "-MF", str(native_dependencies),
                     "-MT", "cpp-contracts-native-ast", str(filename)],
                    directory=source.working_directory, timeout=timeout, limit=65536,
                    phase="native role dependency discovery")
        if not native_dependencies.is_file() or native_dependencies.stat().st_size > max_bytes:
            raise NativeRoleError("native availability dependency evidence is missing or exceeds its bound")
        paths = replay._dependency_paths(native_dependencies.read_text())
    if not set(buffers) <= {str(source.absolute(path)) for path in paths}:
        raise NativeRoleError("native availability collection omitted original parsed buffers")
    availability = _read_availability(source, paths, buffers, max_bytes)
    frozen_buffers = {**buffers, **{str(source.absolute(path)): data for path, data in availability.items()}}
    root, overlay, mappings = session.overlay(filename, arguments, parsed_dependencies, buffers,
                                               preprocessing, max_bytes, availability)
    frozen = [*arguments, "-ivfsoverlay", str(overlay)]
    # clang-query intentionally removes dependency-generation flags. Use
    # the matching driver's syntax-only pass to establish the read closure.
    dependency_file = root / "dependencies.d"
    _, driver_diagnostic = replay._run([driver["path"], *frozen, *TRANSPORT_FLAGS,
                 "-fsyntax-only", "-MD", "-MF", str(dependency_file), "-MT", "cpp-contracts-native-ast", str(filename)],
                directory=source.working_directory, timeout=timeout, limit=65536,
                phase="native role closed dependency replay")
    if not dependency_file.is_file() or dependency_file.stat().st_size > max_bytes:
        raise NativeRoleError("native role dependency evidence is missing or exceeds its bound")
    dependencies = {str(source.absolute(path)) for path in replay._dependency_paths(dependency_file.read_text())}
    if dependencies != set(frozen_buffers):
        raise NativeRoleError("native role driver closure differs from frozen parsed/availability files")
    command = [backend["executable"]["path"], *[arg for query in queries for arg in ("-c", query)],
               str(filename), "--", *frozen, *TRANSPORT_FLAGS]
    output, diagnostic = replay._run(command, directory=source.working_directory, timeout=timeout, limit=max_bytes,
                                     phase="native associated-role query")
    diagnostic_paths = dict(mappings)
    for entry in json.loads(overlay.read_text())["roots"]:
        path = entry["external-contents"]
        physical = mappings[entry["name"]]
        if path in diagnostic_paths and diagnostic_paths[path] != physical:
            raise NativeRoleError("native role compilation diagnostic backing path is ambiguous")
        diagnostic_paths[path] = physical
    compilation_diagnostics = _compilation_diagnostics(diagnostic, original_diagnostics, source, diagnostic_paths)
    if compilation_diagnostics != _compilation_diagnostics(driver_diagnostic, original_diagnostics, source, diagnostic_paths, driver=True):
        raise NativeRoleError("native role query compilation diagnostics differ from closed driver replay")
    try:
        _sections(output.decode(), expected_sections=sum(query.startswith("match ") for query in queries))
    except UnicodeDecodeError as error:
        raise NativeRoleError("native query transport is not UTF-8") from error
    availability_receipt = sorted(({"path": source.path(path), "sha256": hashlib.sha256(data).hexdigest()}
                                   for path, data in frozen_buffers.items() if path not in buffers),
                                  key=lambda item: item["path"])
    receipt = {"kind": "native-query-transaction", "schema_version": 1,
               "backend_fingerprint": _digest(backend), "toolchain": {"driver": driver, "libclang": library},
               "transport": {"id": transport_id, "queries": list(queries), "caller": caller,
                             "framing": "clang-query-match-sections-v1", "flags": list(TRANSPORT_FLAGS)},
               "raw_output_sha256": hashlib.sha256(output).hexdigest(),
               "source_root": str(source.root), "working_directory": str(source.working_directory),
               "source": source.path(filename), "arguments": arguments, "dependencies": parsed_dependencies,
               "driver_only_dependencies": availability_receipt,
               "semantic_read_guard": semantic_reads,
               "compilation_diagnostics": compilation_diagnostics,
               "preprocessing": preprocessing,
               "vfs": {"fallthrough": False, "files": [
                   {"virtual_path": virtual, "parsed_path": source.path(physical),
                    "sha256": hashlib.sha256(frozen_buffers[physical]).hexdigest()}
                   for virtual, physical in sorted(mappings.items())]}}
    try:
        caller_after = file_identity(caller["implementation"]["path"])
    except (OSError, TypeError, ValueError) as error:
        raise NativeRoleError("native query caller implementation became unavailable during capture") from error
    if caller_after != caller["implementation"]:
        raise NativeRoleError("native query caller implementation changed during capture")
    if (backend_identity() != backend or driver_identity(driver["path"]) != driver
            or clang.library_identity() != library):
        raise NativeRoleError("native role compiler/runtime files changed during capture")
    session.check_overlay()
    if (replay._snapshot(clang, tu, source, parsed_dependencies, max_bytes) != buffers
            or replay._preprocessing(clang, tu, source) != preprocessing
            or tu.diagnostics() != original_diagnostics):
        raise NativeRoleError("native query original TU changed during capture")
    if any(source.absolute(path).read_bytes() != data for path, data in availability.items()):
        raise NativeRoleError("native availability target changed during capture")
    receipt["fingerprint"] = _digest(receipt)
    if expected is not None:
        inputs = lambda value: {key: item for key, item in value.items()
                                if key not in {"fingerprint", "raw_output_sha256"}}
        if _digest(inputs(expected["receipt"])) != _digest(inputs(receipt)):
            raise NativeRoleError("native query replay inputs differ from historical transport/context evidence")
    # Ephemeral original-buffer ownership stays on the live TU. It is not
    # serialized as a second source snapshot or exposed as ambient fallback.
    tu._native_query_snapshot = receipt["fingerprint"], buffers, availability
    return {"raw_output": output, "receipt": receipt}


def capture(clang, tu, source, *, timeout=120, max_bytes=128 * 1024 * 1024):
    """Bind associated roles using the shared native query transaction."""
    with _QuerySession(clang, tu, source) as session:
        def query_capture(*arguments, **options):
            return _capture_query(*arguments, **options, caller=_query_caller(), session=session)
        result = query_capture(clang, tu, source, queries=QUERIES, transport_id="associated-roles-v1",
                               timeout=timeout, max_bytes=max_bytes)
        fingerprint, buffers, availability = tu._native_query_snapshot
        if fingerprint != result["receipt"]["fingerprint"]:
            raise NativeRoleError("native role query snapshot differs from its transaction")
        facts = RoleFacts(parse_transport(result["raw_output"].decode()), source, buffers=buffers)
        macro_evidence = facts.bind_macro_owners(clang, tu, timeout=timeout, max_bytes=max_bytes,
                                               query_capture=query_capture)
    _check_query_result(result)
    context = lambda receipt: {key: value for key, value in receipt.items()
                               if key not in {"fingerprint", "raw_output_sha256", "transport"}}
    transport = lambda receipt: {key: value for key, value in receipt["transport"].items()
                                 if key not in {"id", "queries"}}
    for evidence in macro_evidence:
        _check_query_result({"raw_output": evidence["raw_output"].encode(), "receipt": evidence["receipt"]})
        if (context(evidence["receipt"]) != context(result["receipt"])
                or transport(evidence["receipt"]) != transport(result["receipt"])):
            raise NativeRoleError("native intermediate macro evidence differs from the original role context")
    receipt = {**result["receipt"], "kind": "native-associated-roles", "facts_fingerprint": _digest(facts.normalized())}
    if macro_evidence:
        receipt["macro_owner_evidence"] = macro_evidence
    receipt.pop("fingerprint")
    receipt["fingerprint"] = _digest(receipt)
    tu.native_role_receipt = receipt
    tu.native_role_availability = availability
    return facts


def for_cursor(clang, cursor, source, expressions):
    handle = clang.Cursor_getTranslationUnit(cursor)
    tu = clang._translation_units.get(handle)
    if tu is None:
        raise NativeRoleError("native role cursor has no live original translation unit")
    if not hasattr(tu, "_native_role_facts"):
        tu._native_role_facts = capture(clang, tu, source)
    return tu._native_role_facts.for_cursor(clang, cursor, expressions)

_MATCH = re.compile(r"Match #([0-9]+):")
_SUMMARY = re.compile(r"([0-9]+) match(?:es)?\.")
_NOTE = re.compile(r"(.*):([0-9]+):([0-9]+): note: (.*)")
_BINDING = re.compile(r'"([a-z-]+)" binds here')


def _sections(text, *, expected_sections=8):
    if "\0" in text or "\x1b" in text:
        raise NativeRoleError("native role transport contains unsupported control characters")
    sections, records, current = [], [], None
    for line in text.splitlines():
        match, summary = _MATCH.fullmatch(line), _SUMMARY.fullmatch(line)
        if match:
            if current is not None:
                records.append(current)
            if int(match[1]) != len(records) + 1:
                raise NativeRoleError("native role transport has nonsequential match records")
            current = []
        elif summary:
            if current is not None:
                records.append(current)
            if int(summary[1]) != len(records):
                raise NativeRoleError("native role transport has an incomplete match section")
            sections.append(records)
            records, current = [], None
        elif current is not None:
            current.append(line)
        elif line:
            raise NativeRoleError("native role transport has unexpected output outside a match")
    if current is not None or records or len(sections) != expected_sections:
        raise NativeRoleError(f"native role transport needs {expected_sections} complete query sections")
    return sections


def _macro_query_plan(matchers):
    """Plan every exact selector before executing any supplemental query."""
    for name, maximum in (("maximum_owners", 960), ("command_chars", 65536),
                          ("transaction_chars", 256 * 1024), ("transaction_commands", 128)):
        value = MACRO_OWNER_TRANSPORT[name]
        if type(value) is not int or not 1 <= value <= maximum:
            raise NativeRoleError("native macro packing configuration exceeds its existing bound")
    if matchers != sorted(set(matchers)) or len(matchers) > MACRO_OWNER_TRANSPORT["maximum_owners"]:
        raise NativeRoleError("native intermediate macro selector plan is unsorted, duplicate or exceeds its bound")
    def label(index):
        result, index = "", index + 1
        while index:
            index, digit = divmod(index - 1, 26)
            result = chr(ord("a") + digit) + result
        return "macro-owner-" + result
    entries = []
    suffix = '.bind("macro-owner")'
    for index, matcher in enumerate(matchers):
        if not matcher.endswith(suffix):
            raise NativeRoleError("native macro selector has no expected outer discriminator")
        entries.append({"label": label(index), "matcher": matcher})
    def command(items):
        branches = [item["matcher"][:-len(suffix)] + '.bind("' + item["label"] + '")' for item in items]
        return "match decl(" + (branches[0] if len(branches) == 1 else "eachOf(" + ",".join(branches) + ")") + ")"
    groups, pending = [], []
    for entry in entries:
        if pending and len(command([*pending, entry])) > MACRO_OWNER_TRANSPORT["command_chars"]:
            groups.append({"labels": [item["label"] for item in pending], "query": command(pending)})
            pending = []
        pending.append(entry)
        if len(command(pending)) > MACRO_OWNER_TRANSPORT["command_chars"]:
            raise NativeRoleError("native macro selector cannot fit the existing command bound")
    if pending:
        groups.append({"labels": [item["label"] for item in pending], "query": command(pending)})
    transactions, pending = [], []
    for index, group in enumerate(groups):
        queries = (*_MACRO_SETTINGS, *(groups[item]["query"] for item in [*pending, index]))
        if pending and (len(queries) > MACRO_OWNER_TRANSPORT["transaction_commands"]
                        or sum(map(len, queries)) > MACRO_OWNER_TRANSPORT["transaction_chars"]):
            transactions.append({"groups": pending, "queries": [*_MACRO_SETTINGS, *(groups[item]["query"] for item in pending)]})
            pending = []
        pending.append(index)
        queries = (*_MACRO_SETTINGS, *(groups[item]["query"] for item in pending))
        if (len(queries) > MACRO_OWNER_TRANSPORT["transaction_commands"]
                or sum(map(len, queries)) > MACRO_OWNER_TRANSPORT["transaction_chars"]):
            raise NativeRoleError("native macro command cannot fit the existing transaction bound")
        _query_commands(queries, MACRO_OWNER_TRANSPORT["id"])
    if pending:
        transactions.append({"groups": pending, "queries": [*_MACRO_SETTINGS, *(groups[item]["query"] for item in pending)]})
    plan = {"kind": "native-macro-owner-query-plan", "schema_version": 1,
            "transport": dict(MACRO_OWNER_TRANSPORT), "selectors": entries, "groups": groups,
            "transactions": transactions, "selector_count": len(entries), "command_count": len(groups),
            "transaction_count": len(transactions)}
    plan["fingerprint"] = _digest(plan)
    return plan


def _macro_records(text, groups):
    """Keep every native occurrence under exactly one planned discriminator."""
    sections = _sections(text, expected_sections=len(groups))
    result = {label: [] for group in groups for label in group["labels"]}
    if len(result) != sum(len(group["labels"]) for group in groups):
        raise NativeRoleError("native macro plan repeats a discriminator")
    for group, records in zip(groups, sections):
        for record in records:
            labels = []
            for line in record:
                note = _NOTE.fullmatch(line)
                message = note[4] if note else line[len("note: "):] if line.startswith("note: ") else ""
                binding = _BINDING.fullmatch(message)
                if binding:
                    labels.append(binding[1])
            if len(labels) != 1 or labels[0] not in group["labels"]:
                raise NativeRoleError("native macro record has no unique planned discriminator")
            name = labels[0]
            result[name].append(_diagnostic(record, (name,))[name])
    return result


def _diagnostic(lines, expected):
    bindings, active, continuation = {}, None, False
    for line in lines:
        if continuation:
            # Native diagnostics can retain a physical backslash-newline in
            # a macro's name. The name is metadata; its frame location already
            # came from the first line. Never interpret these bytes as C++.
            if _MATCH.fullmatch(line) or _SUMMARY.fullmatch(line) or "note:" in line:
                raise NativeRoleError("native macro diagnostic has an ambiguous continuation")
            continuation = not line.endswith("'")
            continue
        if not line:
            continue
        note = _NOTE.fullmatch(line)
        if note:
            point = (note[1], int(note[2]), int(note[3]))
            message = note[4]
        elif line.startswith("note: "):
            point, message = (None, 0, 0), line[len("note: "):]
        else:
            raise NativeRoleError("native role diagnostic format is unsupported")
        binding = _BINDING.fullmatch(message)
        if binding:
            active = binding[1]
            if active not in expected or active in bindings:
                raise NativeRoleError("native role diagnostic has an unexpected or duplicate binding")
            bindings[active] = [point]
        elif message == "expanded from here" or message.startswith("expanded from macro '"):
            if active is None:
                raise NativeRoleError("native macro frame has no bound node")
            bindings[active].append(point)
            continuation = message.startswith("expanded from macro '") and not message.endswith("'")
        else:
            raise NativeRoleError("native role diagnostic contains an unknown note")
    if continuation or set(bindings) != set(expected):
        raise NativeRoleError("native role diagnostic is missing a complete binding")
    return {name: tuple(stack) for name, stack in bindings.items()}


def _record(lines, required):
    labels = []
    for line in lines:
        note = _NOTE.fullmatch(line)
        message = note[4] if note else line[len("note: "):] if line.startswith("note: ") else ""
        binding = _BINDING.fullmatch(message)
        if binding and binding[1] in _OWNER_LABELS:
            labels.append(binding[1])
    if len(labels) != 1:
        raise NativeRoleError("native record has no unique supported declaration kind")
    label = labels[0]
    item = _diagnostic(lines, (*required, label))
    return {"group": _OWNER_LABELS[label], "owner": item.pop(label), **item}


def parse_transport(text):
    """Validate all native records, including negative owner-role evidence."""
    sections = _sections(text)
    owners, roots, parts = [], [], []
    for start in (0, 4):
        owner_records, root_records, part_records, print_records = sections[start:start + 4]
        for record in owner_records:
            if not any(record):
                # Native owners without a source range cannot supply positive
                # or negative role evidence for a callable join.
                owners.append({"group": None, "stack": (), "status": "unresolved"})
                continue
            item = _record(record, ())
            owners.append({"group": item["group"], "stack": item["owner"]})
        batch_roots = [_record(record, ("root",)) for record in root_records]
        parts.extend(_record(record, ("root", "part")) for record in part_records)
        if len(print_records) != len(batch_roots):
            raise NativeRoleError("native semantic root prints do not cover every associated root")
        for root, record in zip(batch_roots, print_records):
            while record and not record[0]:
                record = record[1:]
            if not record or record[0] != 'Binding for "root":':
                raise NativeRoleError("native semantic root print has an unsupported binding")
            printed = "\n".join(record[1:]).strip()
            if not printed:
                raise NativeRoleError("native associated root has no semantic print")
            root["printed"] = printed
        roots.extend(batch_roots)
    owner_keys = {(owner["group"], owner["stack"]) for owner in owners if owner["group"] is not None}
    root_keys = {(root["group"], root["owner"], root["root"]) for root in roots}
    covered = set()
    for part in parts:
        key = part["group"], part["owner"], part["root"]
        if key not in root_keys:
            raise NativeRoleError("native role part has no corresponding associated root")
        if part["part"] == part["root"]:
            covered.add(key)
    if root_keys != covered or any((root["group"], root["owner"]) not in owner_keys for root in roots):
        raise NativeRoleError("native role transport has incomplete owner/root/part coverage")
    return {"owners": owners, "roots": roots, "parts": parts}


class RoleFacts:
    """Join native source roles to live CINDEX cursors without assigning IDs."""

    def __init__(self, evidence, source, *, buffers=None):
        self.source = source
        self.buffers = buffers
        self._files = {}
        self.owners = defaultdict(list)
        self.intermediate_owners = defaultdict(list)
        self.macro_bindings = {}
        self.roots = defaultdict(list)
        self.parts = defaultdict(set)
        counts = defaultdict(int)
        for owner in evidence["owners"]:
            if owner["group"] is None:
                continue
            stack = self._stack(owner["stack"])
            key = owner["group"], stack
            counts[key] += 1
            lookup = owner["group"], self._endpoints(stack)
            if stack not in self.owners[lookup]:
                self.owners[lookup].append(stack)
            for point in stack[1:-1]:
                partial = owner["group"], (stack[0], point)
                if stack not in self.intermediate_owners[partial]:
                    self.intermediate_owners[partial].append(stack)
        for root in evidence["roots"]:
            owner, stack = self._stack(root["owner"]), self._stack(root["root"])
            key = root["group"], owner
            self.roots[key].append({"stack": stack, "printed": source.normalize(root["printed"])})
        for part in evidence["parts"]:
            key = part["group"], self._stack(part["owner"]), self._stack(part["root"])
            self.parts[key].add(self._endpoints(self._stack(part["part"])))
        self.owner_counts = counts

    def normalized(self):
        """Stable metadata only: no process addresses or temporary VFS names."""
        result = {"owners": sorted(((kind, stack, count) for (kind, stack), count in self.owner_counts.items()), key=repr),
                "roots": sorted(((kind, stack, roots) for (kind, stack), roots in self.roots.items()), key=repr),
                "parts": sorted(((kind, owner, root, sorted(parts, key=repr))
                                 for (kind, owner, root), parts in self.parts.items()), key=repr)}
        if self.macro_bindings:
            result["macro_bindings"] = sorted(self.macro_bindings.items())
            result["macro_query_plan"] = self.macro_query_plan
        return result

    def _macro_description(self, clang, cursor):
        kind = clang.kind(cursor)
        if kind not in {"FunctionDecl", "FunctionTemplate"}:
            raise NativeRoleError("native intermediate macro owner has an unsupported declaration kind")
        begin = self._location(clang, clang.getRangeStart(clang.getCursorExtent(cursor)))
        contexts, parent = [], clang.getCursorSemanticParent(cursor)
        for _ in range(64):
            parent_kind = clang.kind(parent)
            if parent_kind == "TranslationUnit":
                break
            if parent_kind not in {"Namespace", "LinkageSpec"}:
                raise NativeRoleError("native intermediate macro owner has an unsupported semantic context")
            name = clang.string(clang.getCursorSpelling(parent))
            if parent_kind == "Namespace" and not name:
                raise NativeRoleError("native intermediate macro owner has an unnamed semantic context")
            contexts.append({"kind": parent_kind, "name": name,
                             "usr": clang.string(clang.getCursorUSR(parent)),
                             "location": self._location(clang, clang.getCursorLocation(parent))})
            parent = clang.getCursorSemanticParent(parent)
        else:
            raise NativeRoleError("native intermediate macro owner semantic context exceeds its bound")
        name = clang.string(clang.getCursorSpelling(cursor))
        qualified = "::" + "::".join([*(item["name"] for item in reversed(contexts)
                                       if item["kind"] == "Namespace"), name])
        type_ = clang.getCursorType(cursor)
        description = {"kind": kind, "usr": clang.string(clang.getCursorUSR(cursor)),
                       "name": name, "qualified_name": qualified, "contexts": contexts, "begin": begin,
                       "signature": clang.string(clang.getTypeSpelling(type_)),
                       "canonical_signature": clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_)))}
        if (not description["usr"] or not name or not description["signature"]
                or any(ord(character) < 32 or ord(character) == 127
                       for value in (qualified, description["signature"], description["canonical_signature"])
                       for character in value)):
            raise NativeRoleError("native intermediate macro owner identity/type metadata is unavailable")
        return description

    @staticmethod
    def _macro_matcher(description):
        arguments = ["hasName(" + json.dumps(description["qualified_name"]) + ")"]
        contexts = description["contexts"]
        if contexts and contexts[0]["kind"] == "LinkageSpec":
            arguments.append("hasParent(linkageSpecDecl())")
        elif contexts:
            namespace = "::" + "::".join(item["name"] for item in reversed(contexts) if item["kind"] == "Namespace")
            arguments.append("hasParent(namespaceDecl(hasName(" + json.dumps(namespace) + ")))")
        else:
            arguments.append("hasParent(translationUnitDecl())")
        types = ["asString(" + json.dumps(value) + ")" for value in
                 sorted({description["signature"], description["canonical_signature"]})]
        type_matcher = "hasType(" + (types[0] if len(types) == 1 else "anyOf(" + ",".join(types) + ")") + ")"
        if description["kind"] == "FunctionDecl":
            arguments.extend(("unless(cxxMethodDecl())", type_matcher))
            matcher = "functionDecl"
        else:
            arguments.append("has(functionDecl(" + type_matcher + "))")
            matcher = "functionTemplateDecl"
        return matcher + "(" + ",".join(arguments) + ').bind("macro-owner")'

    def bind_macro_owners(self, clang, tu, *, timeout, max_bytes, query_capture=capture_query):
        """Batch missing macro joins before publishing a deterministic receipt.

        Only exact original namespace/linkage declaration occurrences enter
        this fallback. Native matcher properties supply the name/type/context
        join; intermediate source locations merely enumerate candidates.
        Diagnostic-only output retains full raw receipts without process IDs.
        """
        descriptions, queries = {}, defaultdict(list)
        pending, visited = [clang.getTranslationUnitCursor(tu.handle)], 0
        while pending:
            cursor = pending.pop()
            visited += 1
            if visited > 200000:
                raise NativeRoleError("native intermediate macro declaration scan exceeds its bound")
            kind = clang.kind(cursor)
            if kind in {"TranslationUnit", "Namespace", "LinkageSpec"}:
                pending.extend(clang.children(cursor))
            if kind not in {"FunctionDecl", "FunctionTemplate"}:
                continue
            begin = self._location(clang, clang.getRangeStart(clang.getCursorExtent(cursor)))
            if (kind, begin) in self.owners or not self.intermediate_owners.get((kind, begin)):
                continue
            try:
                description = self._macro_description(clang, cursor)
            except NativeRoleError:
                # A needed unsupported context still fails in for_cursor;
                # discovery never changes scope or classifies that owner.
                continue
            key = _digest(description)
            descriptions[key] = description
            matcher = self._macro_matcher(description)
            if key not in queries[matcher]:
                queries[matcher].append(key)
        evidence, matchers = [], sorted(queries)
        # Retain the complete deterministic census before the first native
        # supplement. Observers may persist this plain-data plan on failure.
        self.macro_query_plan = _macro_query_plan(matchers)
        entries = {item["label"]: item for item in self.macro_query_plan["selectors"]}
        for transaction in self.macro_query_plan["transactions"]:
            groups = [self.macro_query_plan["groups"][index] for index in transaction["groups"]]
            result = query_capture(clang, tu, self.source, queries=tuple(transaction["queries"]),
                                   transport_id=MACRO_OWNER_TRANSPORT["id"], timeout=timeout, max_bytes=max_bytes)
            records = _macro_records(result["raw_output"].decode(), groups)
            evidence.append({"raw_output": result["raw_output"].decode(), "receipt": result["receipt"]})
            for label, raw_stacks in records.items():
                matcher = entries[label]["matcher"]
                stacks = [self._stack(stack) for stack in raw_stacks]
                for key in queries[matcher]:
                    description = descriptions[key]
                    candidates = self.intermediate_owners[description["kind"], tuple(tuple(p) for p in description["begin"])]
                    unique = (len(stacks) == 1 and stacks[0] in candidates
                              and self.owner_counts[description["kind"], stacks[0]] == 1)
                    self.macro_bindings[key] = {"description": description, "status": "unique" if unique else "unresolved",
                                                "matches": len(stacks), "stack": stacks[0] if unique else None}
        return evidence

    def _point(self, filename, line, column):
        if filename not in self._files:
            real = filename and not filename.startswith("<")
            path = self.source.path(filename) if real else filename
            content = self.buffers.get(str(self.source.absolute(filename))) if self.buffers is not None and real else None
            self._files[filename] = path, ([len(item) for item in content.split(b"\n")] if content is not None else [])
        path, lines = self._files[filename]
        if self.buffers is not None and filename and not filename.startswith("<"):
            if not (1 <= line <= len(lines) and 1 <= column <= lines[line - 1] + 1):
                raise NativeRoleError("native role location is outside the frozen parsed buffers")
        return path, line, column

    def _stack(self, stack):
        return tuple(self._point(*point) for point in stack)

    @staticmethod
    def _endpoints(stack):
        return (stack[0], stack[-1]) if stack else ((None, 0, 0), (None, 0, 0))

    def _location(self, clang, location):
        points = [clang.location(location, spelling=spelling) for spelling in (False, True)]
        return tuple(self._point(point["file"], point["line"], point["column"]) for point in points)

    def expression_points(self, clang, cursor):
        points, pending = set(), [cursor]
        while pending:
            node = pending.pop()
            if clang.isExpression(node.kind) or clang.isReference(node.kind):
                points.add(self._location(clang, clang.getCursorLocation(node)))
            pending.extend(clang.children(node))
        return points

    def for_cursor(self, clang, cursor, expressions):
        group = clang.kind(cursor)
        begin = self._location(clang, clang.getRangeStart(clang.getCursorExtent(cursor)))
        candidates = self.owners.get((group, begin), [])
        if not candidates and self.intermediate_owners.get((group, begin)):
            description = self._macro_description(clang, cursor)
            binding = self.macro_bindings.get(_digest(description))
            if not binding or binding["status"] != "unique":
                raise NativeRoleError("native intermediate macro owner has no unique declaration identity/stack evidence")
            candidates = [binding["stack"]]
        if not candidates or any(point[0] is None for point in begin):
            raise NativeRoleError("native associated-constraint owner has no unique source-role evidence")
        point_sets = [self.expression_points(clang, child) for child in expressions]
        outcomes = []
        for owner in candidates:
            key = group, owner
            roots = self.roots.get(key, [])
            if roots and self.owner_counts[key] != 1:
                raise NativeRoleError("native associated-constraint source owner is ambiguous")
            if len({root["stack"] for root in roots}) != len(roots):
                raise NativeRoleError("native associated owner has ambiguous source roots")
            if any(not root["stack"] or root["stack"][0][0] is None for root in roots):
                raise NativeRoleError("native associated root has no source location")
            memberships = []
            for points in point_sets:
                memberships.append({index for index, root in enumerate(roots)
                                    if points.intersection(self.parts[group, owner, root["stack"]])})
            # A macro can reuse an argument at both a declarator expression and
            # a constraint. Such a collapsed native location is not a role join.
            for left in range(len(expressions)):
                for right in range(left + 1, len(expressions)):
                    shared = point_sets[left].intersection(point_sets[right])
                    if shared and memberships[left] and memberships[right]:
                        role_points = set().union(*(self.parts[group, owner, root["stack"]] for root in roots))
                        if shared.intersection(role_points):
                            raise NativeRoleError("native expression locations have ambiguous associated roles")
            outcomes.append({"selected": tuple(bool(item) for item in memberships),
                             "roots": roots, "memberships": memberships})
        if len({item["selected"] for item in outcomes}) != 1:
            raise NativeRoleError("native macro owners disagree about associated-constraint roles")
        return outcomes
