"""Bind the selected call proof to typed, conditional ABI obligations.

The input graph supplies actual ordered MIR/build inputs. Object/ABI compiler
preservation stays an explicit premise until the backend exports its witness.
Neither a receipt's status nor a matching signature proves that premise.
"""

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import re

from .elf import ELFError, rattle_load_layout
from .capture import CompositionError, RATTLE_REVISION, ROUTE, _implementation, _models


@dataclass(frozen=True)
class Scalar:
    bits: int

    def __post_init__(self):
        if type(self.bits) is not int or self.bits not in (8, 32):
            raise CompositionError("selected call model supports only unsigned u8/u32")


@dataclass(frozen=True)
class Signature:
    parameters: tuple[Scalar, ...]
    result: Scalar


@dataclass(frozen=True)
class SelectedAbi:
    route: str = ROUTE
    target: str = "x86_64-linux"
    processor: str = "x86-64-v3"
    convention: str = "Rattle.x64_refinement.specs.Convention/direct-way-0"
    word_bits: int = 64
    endianness: str = "little"
    stack_pointer_mod_16: int = 8

    def __post_init__(self):
        if any(type(getattr(self, field)) is not str
               for field in ("route", "target", "processor", "convention", "endianness")):
            raise CompositionError("selected ABI string fields must be strings")
        if type(self.word_bits) is not int or type(self.stack_pointer_mod_16) is not int:
            raise CompositionError("selected ABI integer fields must be exact integers")


MODEL_THEOREMS = (
    "leaf_signature", "bridge_signature", "main_signature",
    "parameter_register", "return_register", "parameter_slot",
    "no_stack_arguments", "preserved_registers", "u32_size", "main_result_size", "complete_imports",
)
SELECTED_CONDITIONAL_EDGES = [
    "Rattle source/MIR frontend identifies the actual selected u32/u8 declarations and direct call edges",
    "exact selected backend preserves the upstream internal ABI/layout and supplies actual object data",
    "CanLink for those actual exported objects, including unique definitions, Start, exact imports and all targets",
    "IsBuiltFrom for the actual ordered quoted crates/main/limits/runtime configuration and executable bytes",
    "issue15 relation for the identical source/profile/encoded V context",
]
SELECTED_BOUNDARIES = {
    "internal-callees": "checked selected Rattle bodies remain required; no callee axiom",
    "allocation": "conditional on the pinned runtime's memory-refusal/overflow model",
    "system-calls": "conditional on the explicit Linux input/loader/host model",
    "cpp-unwinding": "unsupported", "foreign-code": "unsupported", "user-assembly": "unsupported",
}
_FORBIDDEN_VERDICT_FLAGS = (
    "--image", "--axiom", "--logic-axiom", "--allow-axioms",
    "--unproved", "--unproved-module", "--fallback",
)


def _file(path):
    path = Path(path).absolute()
    resolved = path.resolve(strict=True)
    if not resolved.is_file():
        raise CompositionError("input is not a regular file: " + str(path))
    digest = hashlib.sha256()
    with resolved.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            digest.update(block)
    return {"path": str(path), "resolved_path": str(resolved),
            "sha256": digest.hexdigest(), "size": resolved.stat().st_size}


def _read(path):
    return json.loads(Path(path).read_text())


def selected_signatures(project):
    """Check the selected source headers; source-to-MIR typing is explicit trust.

    This shape check is intentionally restricted to the materialized pilot. It
    does not accept an asserted callee signature or classify foreign bodies.
    """
    project = Path(project)
    selected = {"leaf": ("leaf/src/lib.rt", "verified"),
                "bridge": ("bridge/src/lib.rt", "forward"),
                "main": ("src/main.rt", "main")}
    result = {}
    for role, (name, function) in selected.items():
        text = (project / name).read_text()
        headers = re.findall(r"\b(?:pub\s+)?fn\s+(\w+)\s*\(([^)]*)\)\s*->\s*(\w+)", text)
        expected = (function, "" if role == "main" else "p0: u32", "u8" if role == "main" else "u32")
        if (headers != [expected] or len(re.findall(r"\bfn\b", text)) != 1
                or re.search(r"\b(?:extern|unsafe|asm|no_mangle|export_name|link_section)\b", text)):
            raise CompositionError("selected function header/closure changed: " + name)
        result[role] = Signature(() if role == "main" else (Scalar(32),),
                                 Scalar(8 if role == "main" else 32))
    return result


def _program_context(audit):
    roots = audit["selected_roots"]
    programs = [root for root in roots if root["name"] == "Program.theorem"]
    if len(programs) != 1:
        raise CompositionError("selected call kernel evidence needs exactly one Program root")
    root = programs[0]
    statement = Path(root["statement_file"]).read_text()
    if _file(root["statement_file"])["sha256"] != root["statement_sha256"]:
        raise CompositionError("actual selected Program statement changed")
    crates = re.findall(r'"(Quoted-[^"]+)\.code"', statement)
    matches = re.findall(r'\(\\nat (\d+)\) \("Rattle-calls-contracts\.main-guarantee"', statement)
    if (len(matches) != 1 or not {"Quoted-calls", "Quoted-bridge", "Quoted-leaf"} <= set(crates)
            or '"RattleLanguage.Target.x86_64"' not in statement
            or '"RattleGuarantees.Verified.IsVerified"' not in statement):
        raise CompositionError("unexpected selected call model context")
    return {"main": int(matches[0]), "ordered_quoted_crates": crates,
            "limits": {"max_type_depth": 128}, "proof_statement": _file(root["statement_file"]),
            "scope": "actual printed IsVerified context; not an IsBuiltFrom witness"}


def _snapshot(positive_run, kernel_audit, rattle_root, abi, external_models):
    if type(abi) is not SelectedAbi or abi != SelectedAbi():
        raise CompositionError("ABI profile has no selected scalar model rule")
    positive_run = Path(positive_run).resolve(strict=True)
    receipt = _read(positive_run / "status.json")
    project = Path(receipt["materialization"]).parent
    materialization = _read(project / "materialization.json")
    generated = {name: _file(project / name) for name in materialization["generated_inputs"]}
    if len(generated) != 14 or any(item["sha256"] != materialization["generated_inputs"][name]
                                   for name, item in generated.items()):
        raise CompositionError("actual positive call source/specification inputs changed")
    observed = {name: _file(Path(materialization["source_project"]) / name)
                for name in materialization["observed_inputs"]}
    if any(item["sha256"] != materialization["observed_inputs"][name] for name, item in observed.items()):
        raise CompositionError("source-linked generated input changed")
    signatures = selected_signatures(project)
    if signatures["bridge"] != signatures["leaf"]:
        raise CompositionError("caller and callee scalar signatures differ")
    graph = _read(positive_run / "actions.json")
    labels = {str(target["id"]): target["label"] for target in graph["targets"]}
    selected = [action for action in graph["actions"] if action["mnemonic"] == "RattleVerdict"
                and labels.get(str(action["targetId"])) == "//:calls"]
    if len(selected) != 1 or selected[0] != receipt["selected_verdict_action"]:
        raise CompositionError("actual selected verdict action differs")
    action = selected[0]
    arguments = action["arguments"]
    if any(word == flag or word.startswith(flag + "=")
           for word in arguments for flag in _FORBIDDEN_VERDICT_FLAGS):
        raise CompositionError("selected program permits an unchecked internal boundary")
    execution = Path(receipt["execution_root"])
    # Preserve argument positions, order and repetitions. These are actual
    # serialized MIR/proof inputs, not guessed native-object input roles.
    ordered = [{"argument_index": index, **_file(execution / word)}
               for index, word in enumerate(arguments) if word.endswith((".rtb", ".theorem", ".typing"))]
    bodies = [word for index, word in enumerate(arguments) if index and arguments[index - 1] == "--bodies"]
    if len(bodies) != 10 or not all(any(word.endswith("/" + name + ".rtb") for word in bodies)
                                   for name in ("calls", "bridge", "leaf", "core", "std")):
        raise CompositionError("incomplete selected call/runtime body closure")
    artifacts = {name: _file(item["path"]) for name, item in receipt["artifacts"].items()}
    if any(item["sha256"] != receipt["artifacts"][name]["sha256"] for name, item in artifacts.items()):
        raise CompositionError("actual retained executable/MIR/proof artifact changed")
    if artifacts["calls"]["sha256"] != artifacts["calls.verdict"]["sha256"]:
        raise CompositionError("published bytes differ from actual verdict bytes")
    try:
        layout = rattle_load_layout(Path(artifacts["calls"]["path"]).read_bytes())
    except (ELFError, UnicodeError) as error:
        raise CompositionError("selected call executable has no matching Rattle load layout") from error
    if layout["sha256"] != artifacts["calls"]["sha256"]:
        raise CompositionError("selected executable changed during load inspection")
    if not isinstance(external_models, dict) or any(not isinstance(name, str) or not name for name in external_models):
        raise CompositionError("external models need explicit nonempty names")
    models = _models(rattle_root)
    if models["revision"] != RATTLE_REVISION or models["dirty"]:
        raise CompositionError("selected ABI models require the clean pinned Rattle revision")
    audit = _read(kernel_audit)
    return {"positive_receipt": _file(positive_run / "status.json"), "actual_graph": _file(positive_run / "actions.json"),
            "kernel_audit": _file(kernel_audit), "program": _program_context(audit),
            "abi": asdict(abi),
            "signatures": {name: {"parameters": [asdict(parameter) for parameter in signature.parameters],
                                   "result": asdict(signature.result)}
                           for name, signature in signatures.items()},
            "generated_inputs": generated, "source_generated_inputs": observed,
            "source_binding": materialization["source_binding"], "source_manifest": materialization["source_manifest"],
            "ordered_actual_MIR_link_inputs": ordered, "actual_verdict_action": action,
            "artifacts": artifacts, "rattle_load_layout": layout, "rattle_models": models,
            "external_models": {name: _file(path) for name, path in sorted(external_models.items())},
            "owned_model": _file(Path(__file__).with_name("model") / "Lib.antt"),
            "implementation": _implementation()}


def prepare_selected_composition(*, positive_run, kernel_audit, rattle_root, directory,
                                 abi=SelectedAbi(), external_models=None):
    """Prepare actual typed model obligations and retain their conditional edge.

    No caller-supplied status is promoted into proof. The bounded source/model
    check is a separate real checker invocation, whose result remains required.
    """
    external_models = {} if external_models is None else external_models
    arguments = dict(positive_run=positive_run, kernel_audit=kernel_audit,
                     rattle_root=rattle_root, abi=abi, external_models=external_models)
    before = _snapshot(**arguments)
    directory = Path(directory).absolute()
    protected = [Path(rattle_root).resolve(), Path(positive_run).resolve(),
                 Path(before["generated_inputs"]["src/main.rt"]["resolved_path"]).parent.parent]
    protected.extend(Path(item["resolved_path"]).parent for item in before["source_generated_inputs"].values())
    resolved_dir = directory.resolve()
    if any(resolved_dir.is_relative_to(path) or path.is_relative_to(resolved_dir) for path in protected):
        raise CompositionError("selected composition output overlaps input workspace")
    directory.mkdir(parents=True, exist_ok=False)
    model = Path(before["owned_model"]["path"]).read_bytes()
    (directory / "Lib.antt").write_bytes(model)
    report = {"kind": "selected-conditional-ABI-composition", "schema_version": 1,
              "outcome": "unproved", "applicability": "conditional", "inputs": before,
              "model_obligations": list(MODEL_THEOREMS), "checked_model_theorems": [],
              "conditional_edges": list(SELECTED_CONDITIONAL_EDGES),
              "boundaries": dict(SELECTED_BOUNDARIES),
              "native_observation": "not a semantic premise", "progress": "no time/progress bound",
              "check_plan": {"proof_timeout_seconds": 120, "cpus": 2, "memory_gib": 4,
                             "outer_timeout_seconds": 600, "state": "requires actual upstream model import context; no compiler build"}}
    if _snapshot(**arguments) != before:
        raise CompositionError("selected ABI/link/runtime inputs changed during preparation")
    (directory / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def revalidate_selected(report, *, positive_run, kernel_audit, rattle_root,
                        abi=SelectedAbi(), external_models=None):
    """Invalidate a composed candidate on any current input/model/ABI change."""
    if not isinstance(report, dict) or report.get("kind") != "selected-conditional-ABI-composition" or report.get("schema_version") != 1:
        raise CompositionError("unknown selected composition")
    try:
        metadata_ok = (report.get("outcome") == "unproved"
                       and report.get("applicability") == "conditional"
                       and report.get("boundaries") == SELECTED_BOUNDARIES
                       and report.get("model_obligations") == list(MODEL_THEOREMS)
                       and report.get("native_observation") == "not a semantic premise"
                       and report.get("progress") == "no time/progress bound")
        if "components" not in report:
            metadata_ok = (metadata_ok
                           and report.get("checked_model_theorems") == []
                           and report.get("conditional_edges") == SELECTED_CONDITIONAL_EDGES)
        if not metadata_ok:
            matches = False
        else:
            current = _snapshot(positive_run, kernel_audit, rattle_root, abi,
                                {} if external_models is None else external_models)
            matches = current == report.get("inputs")
    except (CompositionError, OSError, ValueError, KeyError, TypeError):
        matches = False
    return {"current": matches, "outcome": "unproved", "checked_model_theorems": [],
            "reason": "conditional inputs current" if matches else "source/runtime/link/ABI/model inputs changed"}
