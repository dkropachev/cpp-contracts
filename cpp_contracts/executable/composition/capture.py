"""Fresh input capture for the closed generated-Rattle composition route.

No manifest field, file hash or ELF observation is accepted as a checked
composition theorem. The initial collector deliberately has no proved outcome.
"""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import subprocess

from .elf import ELFError, inspect_elf, rattle_load_layout


SCHEMA_VERSION = 1
ROUTE = "closed-generated-rattle-x86_64-linux"
RATTLE_REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
BOUNDARIES = {"allocation", "cpp-unwinding", "assembly", "system-calls", "foreign-code"}
ROLES = {"rattle-object", "rattle-runtime", "rattle-theorem", "foreign-object", "unclassified"}
MODEL_PREFIXES = ("rattle/compiler/backend/", "rattle/compiler/base/", "rattle/compiler/limits/",
                  "rattle/logic/", "rattle/library/", "x86-model/")
_EXPECTED_ABI = {
    "route": ROUTE, "target": "x86_64-linux", "calling_convention": "rattle-internal",
    "word_bits": 64, "endianness": "little", "processor": "x86-64-v3",
}
_DYNAMIC_EXTERNAL_TAGS = {1, 12, 13, 15, 25, 26, 29, 32, 0x7FFFFFFD, 0x7FFFFFFF}
OBLIGATION_GAPS = [
    "join current source/IR/MIR contract evidence to the exact backend assessment",
    "check IsClosed for all reachable functions, methods, statics and type heads",
    "check complete ordered build/link input closure and symbol/type/layout resolution",
    "check CanLink imports, targets, placement, runtime Start and reachability",
    "instantiate actual IsBuiltFrom/IsCompiledFrom and main/process claim",
    "check runtime allocation/system-call composition for requested boundaries",
    "bind checked ELF-loading and calling-convention/layout/entry/exit relations",
    "revalidate every input and theorem with accepted final dependencies/tools",
]
PROGRESS = "no termination or eventual-completion conclusion"


class CompositionError(ValueError):
    pass


@dataclass(frozen=True)
class LinkInput:
    path: Path
    role: str = "unclassified"


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _json(path):
    value = json.loads(Path(path).read_bytes())
    if not isinstance(value, dict):
        raise CompositionError("expected a JSON object: " + str(path))
    return value


def _file(path):
    path = Path(path).absolute()
    resolved = path.resolve(strict=True)
    if not resolved.is_file():
        raise CompositionError("input is not a regular file: " + str(path))
    data = resolved.read_bytes()
    return {"path": str(path), "resolved_path": str(resolved), "size": len(data), "sha256": _digest(data)}


def _git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], check=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    return result.stdout


def _models(root):
    logical_root = str(Path(root).absolute())
    root = Path(root).resolve(strict=True)
    revision = _git(root, "rev-parse", "HEAD").decode().strip()
    # Generated/ignored files are not certified complete by this source index.
    # Exact objects/theorems/build actions must still supply the build closure.
    names = _git(root, "ls-files", "-z", "--cached", "--others", "--exclude-standard").split(b"\0")
    files = []
    for name in sorted({p.decode() for p in names if p}):
        if name.startswith(MODEL_PREFIXES):
            path = root / name
            if not path.exists() and not path.is_symlink():
                raise CompositionError("model source missing from checkout: " + name)
            resolved = path.resolve(strict=True)
            if not resolved.is_relative_to(root):
                raise CompositionError("model source escapes checkout: " + name)
            item = _file(path)
            item["relative_path"] = name
            files.append(item)
    if not files:
        raise CompositionError("no selected Rattle ABI/link/runtime/model sources found")
    return {"logical_root": logical_root, "root": str(root), "revision": revision,
            "dirty": bool(_git(root, "status", "--porcelain", "--untracked-files=normal")),
            "source_files": files,
            "selected_sources_sha256": _digest(_encoded(files)),
            "build_closure_completeness": "unproved"}


def _configuration(value):
    if not isinstance(value, dict) or any(not isinstance(k, str) for k in value):
        raise CompositionError("ABI configuration must be an explicit JSON object")
    # Round trip makes the snapshot independent of later caller mutations.
    return json.loads(_encoded(value))


def _capture(backend_assessment, rattle_root, ordered_link_inputs, abi_configuration,
             external_models, executable, requested_boundaries):
    _json(backend_assessment)
    configuration = _configuration(abi_configuration)
    if not isinstance(external_models, dict) or any(not isinstance(k, str) or not k for k in external_models):
        raise CompositionError("external models need unique nonempty names")
    boundaries = list(requested_boundaries)
    if len(set(boundaries)) != len(boundaries) or set(boundaries) - BOUNDARIES:
        raise CompositionError("unknown or duplicate boundary request")
    inputs = []
    for index, item in enumerate(ordered_link_inputs):
        if not isinstance(item, LinkInput) or item.role not in ROLES:
            raise CompositionError("link inputs need an explicit known role")
        inputs.append({"index": index, "role_claim": item.role, **_file(item.path)})
    result = {"backend_assessment": _file(backend_assessment), "abi_configuration": configuration,
              "rattle_models": _models(rattle_root), "ordered_link_inputs": inputs,
              "external_models": [{"name": name, **_file(path)} for name, path in sorted(external_models.items())],
              "requested_boundaries": boundaries,
              "executable": None if executable is None else _file(executable)}
    return result


def _implementation():
    base = Path(__file__).parent
    files = {p.name: _digest(p.read_bytes()) for p in sorted(base.iterdir())
             if p.is_file() and p.suffix in {".py", ".json"}}
    model_dir = base / "model"
    if model_dir.is_dir():
        for p in sorted(model_dir.iterdir()):
            if p.is_file() and p.suffix == ".antt":
                files["model/" + p.name] = _digest(p.read_bytes())
    files["../encoding.py"] = _digest((Path(__file__).parents[1] / "encoding.py").read_bytes())
    return files


def _assess_snapshot(snapshot):
    observations = None
    unsupported = []
    if snapshot["rattle_models"]["revision"] != RATTLE_REVISION:
        unsupported.append("Rattle revision has no selected-route applicability assessment")
    if (snapshot["abi_configuration"] != _EXPECTED_ABI
            or type(snapshot["abi_configuration"].get("word_bits")) is not int):
        unsupported.append("ABI configuration has no selected-route composition rule")
    if not snapshot["ordered_link_inputs"]:
        unsupported.append("ordered link inputs are empty; no object/runtime closure supplied")
    if any(item["role_claim"] in {"foreign-object", "unclassified"} for item in snapshot["ordered_link_inputs"]):
        unsupported.append("foreign or unclassified link input is outside the closed route")
    if set(snapshot["requested_boundaries"]) & {"cpp-unwinding", "foreign-code", "assembly"}:
        unsupported.append("requested C++ unwinding, foreign code or assembly has no checked adapter")
    if snapshot["executable"] is not None:
        try:
            data = Path(snapshot["executable"]["resolved_path"]).read_bytes()
            if _digest(data) != snapshot["executable"]["sha256"]:
                raise CompositionError("executable changed during ELF inspection")
            observations = inspect_elf(data)
            try:
                observations["rattle_load_layout"] = rattle_load_layout(data)
            except ELFError as error:
                unsupported.append("unsupported Rattle load layout, " + str(error))
            # Rattle's static PIE contains PT_DYNAMIC for relative relocations
            # and tool metadata, without importing a dynamic dependency or init hook.
            if observations["interpreters"] or any(
                    entry["tag"] in _DYNAMIC_EXTERNAL_TAGS
                    for table in observations["dynamic_tables"] for entry in table["entries"]):
                unsupported.append("dynamic loader or dynamic-link composition is outside the closed route")
            if not observations["entry_in_executable_segment"]:
                unsupported.append("ELF entry is outside executable load segments")
        except (ELFError, UnicodeError) as error:
            observations = {"kind": "elf-envelope-observations", "error": str(error)}
            unsupported.append("executable envelope is unsupported")
    assumptions = _json(Path(__file__).with_name("assumptions.json"))
    outcome = "unsupported" if unsupported else "unproved"
    return outcome, unsupported, observations, assumptions


def capture_composition(*, backend_assessment, rattle_root, ordered_link_inputs,
                        abi_configuration, external_models, directory, executable=None,
                        requested_boundaries=()):
    """Retain exact composition inputs; return only unproved or unsupported.

    `backend_assessment` is an input to inspect, not a proof-status credential.
    Link-input roles and boundary requests are caller claims and never establish
    closedness, completeness, or ABI compatibility.
    """
    directory = Path(directory).absolute()
    if directory.resolve().is_relative_to(Path(rattle_root).resolve()):
        raise CompositionError("output directory must be outside the Rattle source checkout")
    directory.mkdir(parents=True, exist_ok=False)
    arguments = dict(backend_assessment=backend_assessment, rattle_root=rattle_root,
                     ordered_link_inputs=list(ordered_link_inputs), abi_configuration=abi_configuration,
                     external_models=external_models, executable=executable,
                     requested_boundaries=tuple(requested_boundaries))
    snapshot = _capture(**arguments)
    implementation = _implementation()
    outcome, unsupported, observations, assumptions = _assess_snapshot(snapshot)
    report = {"schema_version": SCHEMA_VERSION, "kind": "composition-input-assessment", "route": ROUTE,
              "outcome": outcome, "unsupported": unsupported,
              "inputs": snapshot, "input_fingerprint": _digest(_encoded(snapshot)),
              "implementation": implementation, "elf_observations": observations,
              "assumptions": assumptions, "checked_composition_theorems": [],
              "obligation_gaps": list(OBLIGATION_GAPS),
              "progress": PROGRESS}
    if _capture(**arguments) != snapshot or _implementation() != implementation:
        raise CompositionError("composition inputs changed during capture")
    (directory / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def revalidate(report, *, backend_assessment, rattle_root, ordered_link_inputs,
               abi_configuration, external_models, executable=None, requested_boundaries=()):
    """Check current bytes/configuration against a prior input capture.

    A fresh match leaves composition unproved or unsupported. No cached status
    is promoted, and unsupported boundaries are never downgraded to unproved.
    """
    if not isinstance(report, dict) or report.get("kind") != "composition-input-assessment" or report.get("schema_version") != SCHEMA_VERSION:
        raise CompositionError("unknown composition assessment")
    try:
        current = _capture(backend_assessment, rattle_root, ordered_link_inputs, abi_configuration,
                           external_models, executable, requested_boundaries)
        outcome, unsupported, observations, assumptions = _assess_snapshot(current)
        matches = (report.get("route") == ROUTE
                   and report.get("outcome") == outcome
                   and report.get("unsupported") == unsupported
                   and report.get("inputs") == current
                   and report.get("input_fingerprint") == _digest(_encoded(current))
                   and report.get("implementation") == _implementation()
                   and report.get("elf_observations") == observations
                   and report.get("assumptions") == assumptions
                   and report.get("checked_composition_theorems") == []
                   and report.get("obligation_gaps") == OBLIGATION_GAPS
                   and report.get("progress") == PROGRESS)
    except (CompositionError, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
        return {"current": False, "outcome": "unproved", "unsupported": [],
                "checked_composition_theorems": [],
                "reason": "composition inputs, report boundaries or collector changed"}
    return {"current": matches, "outcome": outcome, "unsupported": unsupported,
            "checked_composition_theorems": [],
            "reason": "input capture matches" if matches else "composition inputs, report boundaries or collector changed"}
