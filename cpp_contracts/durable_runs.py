"""Small references to complete durable stores; historical reads only check bytes."""

from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import stat

from .runs import RunError, fingerprint


FILES = {"manifest.json", "records.sqlite", "inventory.json.gz", "incomplete.json"}
STATES = {"inventoried", "unexamined", "unsupported", "tool-error"}


def _keys(value, expected, label):
    if not isinstance(value, dict) or set(value) != set(expected):
        raise RunError("invalid " + label + " fields")


def _hex(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _identity(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_nlink,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def absolute_directory(path):
    path = Path(path)
    if ".." in path.parts:
        raise RunError("durable directory must not contain traversal")
    return path.absolute()


@contextmanager
def _directory(path):
    path = Path(path)
    if not path.is_absolute() or str(path) != os.path.normpath(str(path)) or ".." in path.parts:
        raise RunError("durable directory must be a normalized absolute path")
    descriptors, links = [], []
    try:
        current = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        descriptors.append(current)
        for part in path.parts[1:]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=current)
            descriptors.append(child)
            links.append((current, part, child))
            current = child
        before = _identity(os.fstat(current))
        if set(os.listdir(current)) != FILES:
            raise RunError("durable store must contain exactly four fixed files")
        yield current
        if set(os.listdir(current)) != FILES or _identity(os.fstat(current)) != before:
            raise RunError("durable store directory changed during inspection")
        for parent, name, child in links:
            named, opened = os.stat(name, dir_fd=parent, follow_symlinks=False), os.fstat(child)
            if not stat.S_ISDIR(named.st_mode) or (named.st_dev, named.st_ino) != (opened.st_dev, opened.st_ino):
                raise RunError("durable directory path was replaced")
    except OSError as error:
        raise RunError("cannot inspect durable store: " + str(error)) from error
    finally:
        for descriptor in reversed(descriptors):
            os.close(descriptor)


def _file(directory_fd, name, *, contents=False, guards=None):
    descriptor = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory_fd)
    close = True
    try:
        before = os.fstat(descriptor)
        if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
            raise RunError("durable files must be regular and unaliased: " + name)
        if guards is not None:
            guards.append((descriptor, name, before))
            close = False
        digest, blocks, size = hashlib.sha256(), [], 0
        while block := os.read(descriptor, 1024 * 1024):
            digest.update(block)
            size += len(block)
            if size > before.st_size:
                raise RunError("durable file grew during inspection: " + name)
            if contents:
                blocks.append(block)
        named = os.stat(name, dir_fd=directory_fd, follow_symlinks=False)
        if (_identity(before) != _identity(os.fstat(descriptor))
                or _identity(before) != _identity(named) or size != before.st_size):
            raise RunError("durable file changed during inspection: " + name)
        return {"sha256": digest.hexdigest(), "size_bytes": size}, b"".join(blocks)
    finally:
        if close:
            os.close(descriptor)


def _summary(manifest):
    _keys(manifest, {"schema_version", "kind", "implementation", "inputs", "input_files", "report",
                     "collections", "logical_report_sha256", "files", "fingerprint"}, "durable manifest")
    if (type(manifest["schema_version"]) is not int or manifest["schema_version"] != 1
            or manifest["kind"] != "durable-source-inventory"
            or not _hex(manifest["fingerprint"]) or not _hex(manifest["logical_report_sha256"])
            or manifest["fingerprint"] != fingerprint({k: v for k, v in manifest.items() if k != "fingerprint"})):
        raise RunError("invalid durable manifest identity")
    _keys(manifest["files"], FILES - {"manifest.json"}, "durable manifest file")
    if any(not _hex(value) for value in manifest["files"].values()):
        raise RunError("invalid durable manifest file hash")
    report, collections = manifest["report"], manifest["collections"]
    if (not isinstance(report, dict) or report.get("kind") != "source-inventory"
            or type(report.get("schema_version")) is not int or report["schema_version"] != 1
            or not isinstance(collections, dict) or any(type(v) is not int or v < 0 for v in collections.values())
            or not isinstance(report.get("source_root"), str) or not Path(report["source_root"]).is_absolute()
            or ".." in Path(report["source_root"]).parts
            or not isinstance(report.get("scope"), dict) or not isinstance(report.get("profile_definitions"), dict)
            or report.get("source_revision") is not None and (
                not isinstance(report["source_revision"], str) or not re.fullmatch(r"[0-9a-f]{40}", report["source_revision"]))
            or report.get("source_dirty") is not None and type(report["source_dirty"]) is not bool):
        raise RunError("invalid durable inventory metadata")
    toolchain = report.get("toolchain")
    if not isinstance(toolchain, dict) or not _hex(toolchain.get("lock_fingerprint")):
        raise RunError("invalid durable toolchain identity")
    profiles, result = report.get("profiles"), []
    if not isinstance(profiles, list) or not profiles:
        raise RunError("durable inventory requires declared profiles")
    for profile in profiles:
        if (not isinstance(profile, dict) or not isinstance(profile.get("id"), str) or not profile["id"]
                or profile.get("status") not in STATES
                or profile.get("reason") is not None and not isinstance(profile["reason"], str)):
            raise RunError("invalid durable profile")
        functions = profile.get("functions")
        if functions is None:
            count = collections.get(profile["id"] + ":functions")
            if type(count) is not int or count < 0:
                raise RunError("durable profile lacks a function collection count")
        elif isinstance(functions, list):
            count = len(functions)
        else:
            raise RunError("invalid durable function metadata")
        if profile["status"] == "unexamined" and count:
            raise RunError("unexamined durable profile contains functions")
        result.append({"id": profile["id"], "status": profile["status"], "reason": profile.get("reason"),
                       "function_count": count})
    if len({p["id"] for p in result}) != len(result):
        raise RunError("duplicate durable profile")
    return {"source_root": report["source_root"], "source_revision": report.get("source_revision"),
            "source_dirty": report.get("source_dirty"), "scope": report["scope"],
            "profile_definitions": report["profile_definitions"],
            "toolchain_lock_fingerprint": toolchain["lock_fingerprint"], "profiles": result}


def inventory_metadata(directory):
    """Read only the small manifest to locate a run; grants no source acceptance."""
    with _directory(absolute_directory(directory)) as opened:
        _, contents = _file(opened, "manifest.json", contents=True)
        manifest = json.loads(contents)
        _summary(manifest)
        return manifest


def _capture(directory):
    files, manifest = {}, None
    with _directory(directory) as opened:
        guards = []
        try:
            for name in sorted(FILES):
                files[name], contents = _file(opened, name, contents=name == "manifest.json", guards=guards)
                if name == "manifest.json":
                    manifest = json.loads(contents)
            summary = _summary(manifest)
            if any(files[name]["sha256"] != expected for name, expected in manifest["files"].items()):
                raise RunError("durable raw store differs from its manifest")
            for descriptor, name, before in guards:
                if (_identity(before) != _identity(os.fstat(descriptor))
                        or _identity(before) != _identity(os.stat(name, dir_fd=opened, follow_symlinks=False))):
                    raise RunError("durable file changed before inspection finished: " + name)
        finally:
            for descriptor, _, _ in guards:
                os.close(descriptor)
    return files, manifest, summary


_OWNED_NAME = re.compile(r"inventory(?:-profile-[0-9]+)?")


def retain_inventory(run, directory, *, owned, artifact_name="durable-inventory.json"):
    """Record an already validated current operation's complete raw store."""
    directory = absolute_directory(directory)
    if owned and (directory.parent != run.directory or _OWNED_NAME.fullmatch(directory.name) is None):
        raise RunError("owned durable inventory must be the run's inventory child")
    files, manifest, summary = _capture(directory)
    if summary["source_root"] != run.manifest["source_root"]:
        raise RunError("durable inventory belongs to a different source root")
    reference = {"schema_version": 1, "kind": "durable-inventory-reference",
                 "location": {"kind": "owned" if owned else "external", "path": directory.name if owned else str(directory)},
                 "manifest_fingerprint": manifest["fingerprint"], "logical_report_sha256": manifest["logical_report_sha256"],
                 "files": files, "summary": summary, "proof_status": "unproved"}
    run.add(artifact_name, reference)
    return reference


def validate_reference(reference, run_directory):
    """Validate historical bytes without importing/replaying the producer."""
    _keys(reference, {"schema_version", "kind", "location", "manifest_fingerprint", "logical_report_sha256",
                      "files", "summary", "proof_status"}, "durable reference")
    if (type(reference["schema_version"]) is not int or reference["schema_version"] != 1
            or reference["kind"] != "durable-inventory-reference" or reference["proof_status"] != "unproved"
            or not _hex(reference["manifest_fingerprint"]) or not _hex(reference["logical_report_sha256"])):
        raise RunError("invalid durable reference identity")
    location = reference["location"]
    _keys(location, {"kind", "path"}, "durable location")
    if not isinstance(location["path"], str):
        raise RunError("durable location must be a path string")
    if location["kind"] == "owned" and _OWNED_NAME.fullmatch(location["path"]) is not None:
        directory = Path(run_directory) / location["path"]
    elif location["kind"] == "external":
        directory = Path(location["path"])
        if not directory.is_absolute() or str(directory) != location["path"]:
            raise RunError("external durable location must be canonical and absolute")
    else:
        raise RunError("invalid durable location")
    _keys(reference["files"], FILES, "durable reference file")
    for value in reference["files"].values():
        _keys(value, {"sha256", "size_bytes"}, "durable file identity")
        if not _hex(value["sha256"]) or type(value["size_bytes"]) is not int or value["size_bytes"] < 0:
            raise RunError("invalid durable file size or hash")
    _keys(reference["summary"], {"source_root", "source_revision", "source_dirty", "scope", "profile_definitions",
                                 "toolchain_lock_fingerprint", "profiles"}, "durable summary")
    profiles = reference["summary"]["profiles"]
    if not isinstance(profiles, list):
        raise RunError("durable summary profiles must be an array")
    for profile in profiles:
        _keys(profile, {"id", "status", "reason", "function_count"}, "durable summary profile")
        if type(profile["function_count"]) is not int or profile["function_count"] < 0:
            raise RunError("invalid durable summary function count")
    files, manifest, summary = _capture(directory)
    if (files != reference["files"] or fingerprint(summary) != fingerprint(reference["summary"])
            or manifest["fingerprint"] != reference["manifest_fingerprint"]
            or manifest["logical_report_sha256"] != reference["logical_report_sha256"]):
        raise RunError("durable reference differs from its retained store")
    return reference
