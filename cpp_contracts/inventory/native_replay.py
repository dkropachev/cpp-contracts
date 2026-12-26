"""Dependency-neutral bounded replay helpers for native frontend evidence.

Callers supply their source context and translate NativeReplayError at their
public API boundary. These helpers never assign callable identities.
"""

from contextlib import contextmanager
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import tempfile
import time


class NativeReplayError(ValueError):
    """A bounded native replay could not preserve its declared input context."""


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def _run(arguments, *, directory, timeout, limit, stderr_limit=65536, phase="native AST capture"):
    """Bound both output streams and kill the entire owned process group."""
    process = subprocess.Popen(arguments, cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    streams = {process.stdout: bytearray(), process.stderr: bytearray()}
    deadline = time.monotonic() + timeout
    context = f"limit={timeout:g}s; executable={Path(arguments[0]).name}"
    try:
        with selectors.DefaultSelector() as selector:
            for stream in streams:
                selector.register(stream, selectors.EVENT_READ)
            while selector.get_map():
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise NativeReplayError(f"{phase} exceeded its execution bound ({context})")
                for key, _ in selector.select(min(remaining, 1)):
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        selector.unregister(key.fileobj)
                        continue
                    streams[key.fileobj].extend(chunk)
                    bound = limit if key.fileobj is process.stdout else stderr_limit
                    if len(streams[key.fileobj]) > bound:
                        raise NativeReplayError(f"{phase} exceeded its output bound ({context})")
            try:
                code = process.wait(timeout=max(0.001, deadline - time.monotonic()))
            except subprocess.TimeoutExpired as error:
                raise NativeReplayError(f"{phase} exceeded its execution bound ({context})") from error
        output, diagnostic = bytes(streams[process.stdout]), bytes(streams[process.stderr])
        if code:
            raise NativeReplayError(f"{phase} driver failed ({context}): " + diagnostic.decode("utf-8", errors="replace")[:2000])
        return output, diagnostic.decode("utf-8", errors="replace")
    finally:
        # The group also covers a child surviving after its parent's pipes close.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        process.stdout.close()
        process.stderr.close()

def _snapshot(clang, tu, source, expected, limit):
    buffers, receipt, total = {}, [], 0
    for filename in tu.includes():
        path = source.path(filename)
        data = clang.file_contents(tu.handle, filename)
        total += len(data)
        if total > limit:
            raise NativeReplayError("native AST capture exceeded its parsed-buffer bound")
        absolute = str(source.absolute(filename))
        if any(character in absolute for character in "\n\r\0"):
            raise NativeReplayError("native AST capture cannot represent this file path")
        if absolute in buffers and buffers[absolute] != data:
            raise NativeReplayError("native AST capture has conflicting parsed-file aliases")
        buffers[absolute] = data
        receipt.append({"path": path, "sha256": _hash(data)})
    receipt.sort(key=lambda item: item["path"])
    if receipt != expected:
        raise NativeReplayError("native AST capture parsed buffers differ from the active inventory snapshot")
    return buffers

def _preprocessing(clang, tu, source):
    # A header can contribute thousands of locations. Resolve each spelling
    # once per scan, independently for the original TU, replay and recheck.
    path = cache(source.path)

    # CXFile handles are specific to the current parse. Discard this lookup
    # even when the next scan uses the same translation unit handle.
    @cache
    def file_name(handle):
        spelling = clang.file_name(handle)
        return path(spelling) if spelling else None

    branches = clang.skipped_ranges(tu, file_name=file_name)
    expansions = []
    for cursor in clang.children(clang.getTranslationUnitCursor(tu.handle)):
        if clang.kind(cursor) == "macro expansion":
            name = clang.string(clang.getCursorSpelling(cursor))
            if name in {"__DATE__", "__TIME__", "__TIMESTAMP__"}:
                raise NativeReplayError("native AST capture cannot replay active volatile preprocessing builtin " + name)
            expansions.append({"name": name, "location": clang.location(clang.getCursorLocation(cursor), file_name=file_name)})
    # has_include/has_embed are conditional-directive operators. Changing their
    # result changes skipped ranges; embedded file reads must also be present in
    # the driver's dependency closure. No arbitrary filesystem-probe equivalence
    # follows from this observation.
    return {"skipped_ranges": branches, "macro_expansions": expansions}

def _arguments(arguments):
    prohibited = ("-fmodules", "-fmodule-", "-include-pch", "-ivfsoverlay", "-vfsoverlay", "-fplugin", "--config",
                  "-save-temps", "--save-temps", "-ftime-trace", "-fprofile", "-serialize-diagnostics",
                  "-fopenmp", "-fsycl", "--cuda", "--hip", "-fembed", "-fthinlto", "-fpass-plugin")
    exact = {"-Xclang", "-Xpreprocessor", "-cc1", "-cc1as", "-###", "--help", "--version", "-load", "-plugin",
             "-add-plugin", "-o", "-MF", "-MT", "-MQ", "-MJ", "-M", "-MM", "-MD", "-MMD", "-c", "-S", "-E"}
    if any(argument in exact or argument.startswith(prohibited) or argument.startswith("@") for argument in arguments):
        raise NativeReplayError("native AST capture needs plain, expanded syntax-only compilation arguments")

def _dependency_paths(content):
    prefix = "cpp-contracts-native-ast:"
    if not content.startswith(prefix):
        raise NativeReplayError("native AST capture has no complete driver dependency output")
    # Clang emits GNU Make escaping, not shell syntax. The target is our fixed
    # literal; continuation, escaped whitespace/hash and doubled dollars are data.
    value = content[len(prefix):].replace("\\\n", "")
    paths, current, index = [], [], 0
    while index < len(value):
        character = value[index]
        if character == "\\":
            index += 1
            if index == len(value):
                raise NativeReplayError("native AST capture has malformed dependency escaping")
            current.append(value[index])
        elif character == "$" and index + 1 < len(value) and value[index + 1] == "$":
            current.append("$")
            index += 1
        elif character.isspace():
            if current:
                paths.append("".join(current))
                current = []
        else:
            current.append(character)
        index += 1
    if current:
        paths.append("".join(current))
    return paths


@contextmanager
def _buffer_overlay(tu, source, buffers, limit, *, availability=None, fallthrough=False):
    """Create owned VFS files; only discovery may observe unfrozen existence.

    This low-level helper does not authorize semantic evidence. frozen_overlay
    supplies the required original-CAPI equality check and disables fallback.
    """
    with tempfile.TemporaryDirectory(prefix="cpp-contracts-native-ast-") as temporary:
        root = Path(temporary)
        mappings = {}
        verified_aliases = {}
        for filename_ in tu.includes():
            physical = str(source.absolute(filename_))
            verified_aliases[filename_] = physical
            # GCC's standard include search can retain /lib symlink plus ..
            # components. Freeze every spelling already observed by this TU,
            # as well as its lexical and physical forms; never add a new file.
            for virtual in {filename_, os.path.abspath(source.working_directory / filename_), physical}:
                previous = mappings.setdefault(virtual, physical)
                if previous != physical:
                    raise NativeReplayError("native AST capture has ambiguous virtual-file aliases")
        availability = availability or {}
        frozen = dict(buffers)
        # Native driver and CINDEX can spell the same GCC include directory
        # through different installed symlinks. Extend only directory aliases
        # already observed by the original TU, verifying physical equivalence;
        # no source expression or guessed include-search rule supplies paths.
        observed_directories = {parent for name in tu.includes() for parent in Path(name).parents}
        directory_aliases = [(directory, source.absolute(directory)) for directory in observed_directories]
        for virtual, data in availability.items():
            physical = str(source.absolute(virtual))
            verified_aliases[virtual] = physical
            if physical in frozen and frozen[physical] != data:
                raise NativeReplayError("native availability evidence conflicts with parsed bytes")
            frozen[physical] = data
            for alias in {virtual, os.path.abspath(source.working_directory / virtual), physical}:
                previous = mappings.setdefault(alias, physical)
                if previous != physical:
                    raise NativeReplayError("native availability evidence has conflicting file aliases")
            for alias, target in directory_aliases:
                if Path(physical).is_relative_to(target):
                    spelling = str(alias / Path(physical).relative_to(target))
                    if str(source.absolute(spelling)) != physical:
                        raise NativeReplayError("native driver-only dependency directory alias changed")
                    verified_aliases[spelling] = physical
                    previous = mappings.setdefault(spelling, physical)
                    if previous != physical:
                        raise NativeReplayError("native driver-only dependency aliases are ambiguous")
        if sum(map(len, frozen.values())) > limit:
            raise NativeReplayError("native parsed and availability files exceed the frozen-buffer bound")
        backing_files = {}
        for index, (virtual, data) in enumerate(sorted(frozen.items())):
            backing = root / ("buffer-" + str(index))
            backing.write_bytes(data)
            backing.chmod(0o400)
            backing_files[virtual] = str(backing)
        entries = [{"type": "file", "name": virtual, "external-contents": backing_files[physical]}
                   for virtual, physical in sorted(mappings.items())]
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"version": 0, "case-sensitive": True, "use-external-names": False,
                                       "fallthrough": fallthrough, "roots": entries}))
        yield root, overlay, mappings
        if any(str(source.absolute(virtual)) != physical for virtual, physical in verified_aliases.items()):
            raise NativeReplayError("native replay observed file aliases changed during capture")


@contextmanager
def frozen_overlay(clang, tu, source, filename, arguments, expected, buffers, preprocessing, limit, *, availability=None):
    """Freeze parsed and driver-only files and verify original buffers/branches."""
    if (tuple(arguments) != getattr(tu, "source_arguments", None)
            or source.absolute(filename) != source.absolute(getattr(tu, "source_path", ""))):
        raise NativeReplayError("native replay differs from the original live TU invocation")
    with _buffer_overlay(tu, source, buffers, limit, availability=availability) as (root, overlay, mappings):
        replay_arguments = [*arguments, "-ivfsoverlay", str(overlay)]
        with clang.parse(filename, replay_arguments) as replay:
            diagnostics = [item["message"] for item in replay.diagnostics() if item["severity"] >= 3]
            if diagnostics:
                raise NativeReplayError("native AST frozen replay was rejected by libclang: " + "; ".join(diagnostics)[:2000])
            if (_snapshot(clang, replay, source, expected, limit) != buffers
                    or _preprocessing(clang, replay, source) != preprocessing):
                raise NativeReplayError("native AST frozen replay changed preprocessing branches or parsed buffers")
        yield root, overlay, mappings
