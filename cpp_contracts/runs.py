"""Fresh run directories and historical evidence, without successful-result reuse."""

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import tempfile


class RunError(ValueError):
    pass


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def read_json(path):
    value = json.loads(Path(path).read_text())
    if not isinstance(value, dict):
        raise RunError("JSON document must be an object: " + str(path))
    return value


def now():
    return datetime.now(timezone.utc).isoformat()


def write_json(path, value):
    path = Path(path)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(value, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def _terminal_seal(manifest):
    return fingerprint({
        "command": manifest.get("command"),
        "source_root": manifest.get("source_root"),
        "started": manifest.get("started"),
        "state": manifest.get("state"),
        "exit_code": manifest.get("exit_code"),
        "finished": manifest.get("finished"),
    })


class Run:
    """A fresh directory is required even when an earlier attempt failed.

    A killed process leaves ``running`` evidence, which the reader never treats
    as a completed result. Completed results are historical records; reading one
    does not revalidate current source or rerun a proof checker.
    """

    def __init__(self, directory, source_root, command):
        root = Path(source_root).resolve(strict=True)
        build = root / "build"
        if build.resolve() != build:
            raise RunError("source build directory must not redirect through a symlink")
        self.directory = Path(directory).resolve()
        if not self.directory.is_relative_to(build) or self.directory == build:
            raise RunError("run directory must be a new directory under the source root's build directory")
        self.directory.parent.mkdir(parents=True, exist_ok=True)
        self.directory.mkdir()
        self.manifest = {"schema_version": 1, "kind": "contract-run", "command": command,
                         "source_root": str(root), "state": "running", "started": now(), "artifacts": {}}
        self.save()

    def save(self):
        write_json(self.directory / "run.json", self.manifest)

    def add(self, name, value):
        if self.manifest.get("state") != "running":
            raise RunError("cannot add artifacts after run termination")
        if Path(name).name != name or not name.endswith(".json") or name == "run.json":
            raise RunError("artifact must be a local JSON filename")
        path = self.directory / name
        if path.exists():
            raise RunError("artifact already exists: " + name)
        write_json(path, value)
        self.manifest["artifacts"][name] = hashlib.sha256(path.read_bytes()).hexdigest()
        self.save()

    def finish(self, code):
        if self.manifest.get("state") != "running":
            raise RunError("cannot complete a run that is no longer running")
        if type(code) is not int or code not in {0, 1, 2}:
            raise RunError("invalid completed run exit code")
        self.manifest.update(state="completed", exit_code=code, finished=now())
        self.manifest["terminal_seal"] = _terminal_seal(self.manifest)
        self.save()

    def fail(self, message, *, interrupted=False):
        self.manifest.pop("terminal_seal", None)
        self.manifest.update(state="interrupted" if interrupted else "tool-error", exit_code=130 if interrupted else 2,
                             diagnostic=message, finished=now())
        self.save()


def load_run(directory):
    directory = Path(directory).resolve(strict=True)
    manifest_path = directory / "run.json"
    if manifest_path.is_symlink():
        raise RunError("run manifest must not be a symlink")
    manifest = read_json(manifest_path)
    if type(manifest.get("schema_version")) is not int or manifest["schema_version"] != 1 or manifest.get("kind") != "contract-run":
        raise RunError("requires a schema-1 contract-run manifest")
    if manifest.get("state") not in {"running", "completed", "interrupted", "tool-error"}:
        raise RunError("unknown run state")
    if not isinstance(manifest.get("artifacts"), dict):
        raise RunError("run artifacts must be a filename-to-SHA256 object")
    if manifest["state"] == "completed":
        if type(manifest.get("exit_code")) is not int or manifest["exit_code"] not in {0, 1, 2}:
            raise RunError("completed run has an invalid exit code")
        if not isinstance(manifest.get("finished"), str) or not manifest["finished"]:
            raise RunError("completed run lacks a completion timestamp")
        if manifest.get("terminal_seal") != _terminal_seal(manifest):
            raise RunError("completed run lacks a valid terminal seal")
    if manifest["state"] == "running":
        if "exit_code" in manifest:
            raise RunError("running run must not contain a completed exit code")
        if "finished" in manifest or "terminal_seal" in manifest:
            raise RunError("running run must not contain terminal completion metadata")
    incomplete_codes = {"interrupted": 130, "tool-error": 2}
    if manifest["state"] in incomplete_codes:
        if (type(manifest.get("exit_code")) is not int
                or manifest["exit_code"] != incomplete_codes[manifest["state"]]):
            raise RunError("incomplete run has an exit code inconsistent with its state")
        if "terminal_seal" in manifest:
            raise RunError("incomplete run must not carry a completed terminal seal")
        if not isinstance(manifest.get("finished"), str) or not manifest["finished"]:
            raise RunError("incomplete run lacks a termination timestamp")
    artifacts = {}
    for name, expected in manifest["artifacts"].items():
        if not isinstance(name, str) or Path(name).name != name or name == "run.json" or not name.endswith(".json"):
            raise RunError("invalid run artifact filename")
        path = directory / name
        if path.is_symlink() or not isinstance(expected, str) or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise RunError("missing or changed run artifact: " + name)
        artifacts[name] = read_json(path)
        if artifacts[name].get("kind") == "durable-inventory-reference":
            from .durable_runs import validate_reference
            validate_reference(artifacts[name], directory)
    if manifest["state"] == "completed" and not artifacts:
        raise RunError("completed run contains no result artifact")
    return manifest, artifacts


def require_completed_run(directory, *, require_success=False):
    """Fail closed if a run is incomplete, interrupted, errored, or failed."""
    manifest, artifacts = load_run(directory)
    if manifest["state"] != "completed":
        raise RunError(f"incomplete run ({manifest['state']}) cannot be presented as a completed report")
    if require_success and manifest["exit_code"] != 0:
        raise RunError(f"failed run (exit {manifest['exit_code']}) cannot be presented as a successful report")
    return manifest, artifacts
