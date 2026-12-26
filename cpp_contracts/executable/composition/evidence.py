"""Join existing checked scalar components while retaining backend conditions.

The kernel transcripts supply statements, not a caller's success field. Input
freshness is independent of semantics. The caller still trusts the installed
checkers, retained execution records and artifact publication, as in the source
component API. No executable-proof outcome is constructed here.
"""

import json
from pathlib import Path
import re

from .capture import CompositionError
from .selected import (
    MODEL_THEOREMS, SELECTED_CONDITIONAL_EDGES, _file, _read,
    prepare_selected_composition, revalidate_selected,
)

CALL_ROOTS = tuple("Rattle-" + crate + "-" + suffix for crate, function in
                   (("calls", "main"), ("bridge", "forward"), ("leaf", "verified"))
                   for suffix in ("crate-theorems." + function, "crate-goals." + function,
                                  "contracts." + function + "-contract",
                                  "contracts." + function + "-ensures-as-written")) + (
    "Rattle-leaf-specs.source", "Rattle-leaf-specs.entry_status", "Program.theorem")
MODEL_ROOTS = tuple("Rattle-artifact_compilation_models-specs." + name for name in MODEL_THEOREMS)
SOURCE_ROOTS = ("preservation.ast_to_ir", "preservation.ast_to_operand", "preservation.ir_to_operand")
_GLOBAL_GUARD = ('antt-core: these have no proof, and --allow-axioms (names with no quotes, '
                 'a comma between two) does not name them: "Prim.Axiom.ac", "Prim.Axiom.lem"')
_COMPOSED_SCOPE = "checked scalar AST-model to literal leaf source; selected Rattle call/link roots and scalar ABI model facts"
_COMPOSED_CONDITIONAL_EDGES = SELECTED_CONDITIONAL_EDGES[:-1] + [
    "literal actual17 MIR/ELF Compiles (including read_file equality and is_compiled), then IsBuiltFrom; exact decoded limits/main/crates/hints/configuration must join the selected Program.theorem"
]


def _backend_conditions(inputs):
    return {
        "CanLink": "full upstream predicate for actual exported ordered Objects; no inhabitant supplied",
        "IsLinked": "actual Objects and layout/relocations resolve to the exact emitted ELF; no inhabitant supplied",
        "IsCompiledFrom": "actual configured machine program refines the selected MIR program/main under the pinned runtime; no inhabitant supplied",
        "Compiles": {"mir": inputs["artifacts"]["calls.mir"],
                     "elf": inputs["artifacts"]["calls"],
                     "requires": "literal read_file equality, is_mir/is_usual/config and is_compiled; exact limits/main/crates/hints join Program.theorem"},
        "IsBuiltFrom": "derive only from a checked literal Compiles witness for that exact program and ELF; none supplied",
    }


def _parse_kernel_log(text, roots, *, exit_code, cache_count):
    """Extract scoped terms, refusing limited tasks, axioms and other failures."""
    if type(exit_code) is not int or type(cache_count) is not int or cache_count <= 0:
        raise CompositionError("invalid kernel exit code or cache count")
    lines = text.splitlines()
    phases = [(line.split()[-1], i) for i, line in enumerate(lines) if line.startswith("kernel: ")]
    if [name for name, _ in phases] != ["new", "proved"]:
        raise CompositionError("both actual kernel phases are required")
    for ordinal, (_, start) in enumerate(phases):
        end = phases[ordinal + 1][1] if ordinal + 1 < len(phases) else next(
            (i for i in range(start + 1, len(lines)) if lines[i].startswith("checked: ")), len(lines))
        phase_lines = lines[start:end]
        if (sum(bool(re.search(r"\bmodules? checked;", line)) for line in phase_lines) != cache_count
                or any(line.lstrip().startswith("not checked: ")
                       or "limited" in line.lower()
                       or ", but for the proofs named below" in line
                       for line in phase_lines)):
            raise CompositionError("incomplete or resource-limited kernel phase")
    diagnostics = [line for line in lines if line.startswith("antt-core: ")]
    if not ((exit_code == 0 and not diagnostics and lines[-1] == "passed")
            or (exit_code == 1 and diagnostics == [_GLOBAL_GUARD] and lines[-1] == _GLOBAL_GUARD)):
        raise CompositionError("kernel failure is not the retained final global guard")
    terms = []
    for name in roots:
        positions = [i for i, line in enumerate(lines) if line.startswith('"' + name + '"') and " : " in line]
        # An earlier root may list this declaration as a dependency. Its actual
        # selected statement is the one immediately followed by its census.
        selected = [i for i in positions if i + 1 < len(lines) and lines[i + 1].startswith("-- it rests on ")]
        if len(selected) != 1:
            raise CompositionError("missing or ambiguous selected kernel term: " + name)
        index = selected[0]
        census = re.fullmatch(r"-- it rests on (\d+) other items; items that took an answer from native code: (\d+); axioms: none", lines[index + 1])
        if not census:
            raise CompositionError("selected kernel term has unapproved axioms: " + name)
        terms.append({"name": name, "statement": lines[index], "raw_statement_line": index + 1,
                      "dependencies": int(census[1]), "native_answers": int(census[2]), "axioms": []})
    return {"whole_exit_code": exit_code, "whole_diagnostic": diagnostics,
            "both_phases_complete": True, "cache_count": cache_count, "terms": terms}


def _kernel_invocation(argv, roots, extensions, executable="/usr/local/bin/antt-core"):
    if not isinstance(argv, list) or not all(isinstance(word, str) for word in argv):
        return False
    if (argv[:3] != [executable, "--kernel", "both"] or argv.count("--kernel") != 1
            or any(word.startswith(("--allow-axioms", "--force", "--unproved", "--kernel=",
                                    "--allow-native-ext=", "--show=", "--logic-axiom", "--trust"))
                   for word in argv)
            or argv.count("--allow-native-ext") != 1
            or argv[-1] == "--show"):
        return False
    ext_index = argv.index("--allow-native-ext")
    return (ext_index + 1 < len(argv) and argv[ext_index + 1] == extensions
            and [argv[i + 1] for i, word in enumerate(argv[:-1]) if word == "--show"] == list(roots))


def _inventory_current(path):
    inventory = _read(path)
    for directory, expected in inventory.items():
        folder = Path(directory)
        if not folder.is_dir():
            raise CompositionError("checked kernel dependency directory missing: " + directory)
        actual = {}
        for p in sorted(folder.rglob("*")):
            if p.is_symlink() and not p.exists():
                raise CompositionError("broken symlink in kernel dependency directory: " + str(p))
            if p.is_file():
                info = _file(p)
                actual[str(p.relative_to(folder))] = {"sha256": info["sha256"], "bytes": info["size"]}
        if actual != expected:
            raise CompositionError("checked kernel dependency bytes changed: " + directory)
    return inventory


def _kernel_run(directory, roots, inventory_name):
    directory = Path(directory)
    state = _read(directory / "status.json")
    check = state["kernel_check"]
    argv = check["command"]
    if not _kernel_invocation(argv, roots, "nat,list,char,string"):
        raise CompositionError("unexpected selected kernel invocation")
    log = _file(check["log"])
    if log["sha256"] != check["log_sha256"]:
        raise CompositionError("retained kernel transcript changed")
    before = _read(directory / (inventory_name + "-before.json"))
    after_path = directory / (inventory_name + "-after.json")
    after = _inventory_current(after_path)
    cache_arguments = argv[max(i for i, value in enumerate(argv) if value == "--show") + 2:]
    if (before != after or len(cache_arguments) != len(after) or set(cache_arguments) != set(after)
            or state.get("unchanged", state.get("source_bytes_unchanged")) is not True):
        raise CompositionError("checked kernel input inventory differs from invocation")
    parsed = _parse_kernel_log(Path(log["path"]).read_text(), roots,
                               exit_code=check["exit_code"], cache_count=len(after))
    return {**parsed, "log": log, "execution_record": _file(directory / "status.json"),
            "inventory": _file(after_path), "command": argv}


def _source_component(source_report, selected_inputs, tools):
    # Import the installed public source component. It performs fresh parsing
    # and checks original contexts/tools plus literal/generated/imported inputs.
    from cpp_contracts.preservation.check import AnTTTools
    from cpp_contracts.preservation.operand import require_current_scalar_operand_inputs
    if type(tools) is not AnTTTools:
        raise CompositionError("source composition requires concrete public AnTTTools")
    report = _read(source_report)
    require_current_scalar_operand_inputs(report, *report["source_request"], tools, **report["source_options"])
    config = report["configuration"]
    binding = selected_inputs["source_binding"]
    generated = selected_inputs["generated_inputs"]
    leaf = Path(generated["leaf/specs/Lib.antt"]["path"]).parent
    if (Path(config["operand_directory"]).resolve() != leaf.resolve()
            or config["operand_namespace"] != "Rattle.leaf.specs"
            or report["source_binding"] != binding or config["profile_id"] != binding["profile_id"]
            or config["target_id"] != binding["target_id"]):
        raise CompositionError("source relation is for a different literal operand or context")
    function = next(f for p in report["source_assessment"]["profiles"] if p["id"] == binding["profile_id"]
                    for f in p["functions"] if f["target_id"] == binding["target_id"])
    expected_contexts = [relation["context"] for relation in function["relations"]]
    original = _read(config["original_ir"])
    original_function = next(f for p in original["profiles"] if p["id"] == binding["profile_id"]
                             for f in p["functions"] if f["id"] == binding["target_id"])
    actual_contexts = []
    for relation in report["relations"]:
        metadata = _read(Path(relation["project"]) / "inputs.json")
        if metadata["function_ir"] != original_function or metadata["source_contract"] != binding["contract"]:
            raise CompositionError("checked source term uses another full IR or typed contract")
        actual_contexts.append(metadata["ast_observation"]["context"])
    if not expected_contexts or sorted(actual_contexts) != sorted(expected_contexts):
        raise CompositionError("source operand relation omits observing contexts")
    relations = []
    for relation in report["relations"]:
        imported = Path(relation["imported_package"]) / "src/leaf/specs"
        if any((imported / name).read_bytes() != (leaf / name).read_bytes() for name in ("Lib.antt", "Scalar.antt")):
            raise CompositionError("checked source operand differs from actual selected leaf")
        checks = relation["checks"]
        if checks["elaboration"]["exit_code"] != 0:
            raise CompositionError("source operand elaboration did not pass")
        terms = []
        for name, key in zip(SOURCE_ROOTS, ("both_kernels", "kernel:" + SOURCE_ROOTS[1], "kernel:" + SOURCE_ROOTS[2])):
            check = checks[key]
            argv = check["command"]
            if check["exit_code"] != 0 or not _kernel_invocation(argv, (name,), "nat", str(tools.antt_core)):
                raise CompositionError("source component lacks its exact checked kernel root")
            text = Path(check["log"]).read_text()
            parsed = _parse_kernel_log(text, (name,), exit_code=0, cache_count=1)
            term = parsed["terms"][0]
            if ('(\\nat 4294967296)' not in term["statement"]
                    or (name != SOURCE_ROOTS[0] and '"Rattle.leaf.specs.source" p0' not in term["statement"])):
                raise CompositionError("source operand statement has another domain or operand")
            terms.append({**term, "log": _file(check["log"])})
        cache = Path(relation["project"]) / "proof-cache"
        relations.append({"project": relation["project"], "terms": terms,
                          "kernel_cache_inputs": {str(p.relative_to(cache)): _file(p)
                                                 for p in sorted(cache.rglob("*")) if p.is_file()},
                          "literal_operand": {name: _file(imported / name) for name in ("Lib.antt", "Scalar.antt")}})
    return {"report": _file(source_report), "source_binding": binding, "contexts": relations,
            "trusted_bridges": report["trusted_bridges"], "scope": report["scope"]}


def _components(selected, *, call_kernel_run, model_kernel_run, source_operand_report, source_tools):
    calls = _kernel_run(call_kernel_run, CALL_ROOTS, "cache-inventory")
    model = _kernel_run(model_kernel_run, MODEL_ROOTS, "model-cache")
    state = _read(Path(model_kernel_run) / "status.json")
    if state["before"]["own_model"] != selected["inputs"]["owned_model"]["sha256"]:
        raise CompositionError("ABI proof checked a different model source")
    program_statement = Path(selected["inputs"]["program"]["proof_statement"]["path"]).read_text().splitlines()[0]
    if calls["terms"][-1]["statement"] != program_statement:
        raise CompositionError("call kernel checked another selected Program statement")
    source = _source_component(source_operand_report, selected["inputs"], source_tools)
    return {"source_operand": source, "rattle_calls": calls, "scalar_ABI_model": model}


def compose_selected_evidence(*, call_kernel_run, model_kernel_run, source_operand_report, source_tools, **arguments):
    """Compose scoped existing terms and current inputs; retain all missing edges.

    This invokes public source freshness, never another proof/build/native job.
    The resulting executable outcome is always unproved. Actual Object/CanLink
    and literal-artifact Compiles/IsBuiltFrom witnesses are not manufactured.
    """
    report = prepare_selected_composition(**arguments)
    components = _components(report, call_kernel_run=call_kernel_run, model_kernel_run=model_kernel_run,
                             source_operand_report=source_operand_report, source_tools=source_tools)
    report.update(components=components, checked_model_theorems=list(MODEL_THEOREMS),
                  scoped_composition=_COMPOSED_SCOPE,
                  conditional_edges=list(_COMPOSED_CONDITIONAL_EDGES),
                  backend_conditions=_backend_conditions(report["inputs"]))
    report["outcome"] = "unproved"
    if not revalidate_selected(report, **{key: value for key, value in arguments.items() if key != "directory"})["current"]:
        raise CompositionError("selected composition inputs changed while joining components")
    (Path(arguments["directory"]) / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def revalidate_composed(report, *, call_kernel_run, model_kernel_run, source_operand_report, source_tools, **arguments):
    """Check source/runtime/link/ABI/model/component freshness without promotion."""
    if not isinstance(report, dict) or report.get("kind") != "selected-conditional-ABI-composition" or report.get("schema_version") != 1:
        raise CompositionError("unknown selected composition")
    metadata_ok = ("components" in report
                   and report.get("checked_model_theorems") == list(MODEL_THEOREMS)
                   and report.get("scoped_composition") == _COMPOSED_SCOPE
                   and report.get("conditional_edges") == _COMPOSED_CONDITIONAL_EDGES)
    current = metadata_ok and revalidate_selected(report, **arguments)["current"]
    if current:
        try:
            current = (report.get("backend_conditions") == _backend_conditions(report["inputs"])
                       and _components(report, call_kernel_run=call_kernel_run, model_kernel_run=model_kernel_run,
                                       source_operand_report=source_operand_report, source_tools=source_tools) == report.get("components"))
        except (CompositionError, OSError, ValueError, KeyError, StopIteration, RuntimeError, ImportError, TypeError):
            current = False
    return {"current": current, "outcome": "unproved", "applicability": "conditional",
            "reason": "scoped components and conditional inputs current" if current else "composition inputs changed"}
