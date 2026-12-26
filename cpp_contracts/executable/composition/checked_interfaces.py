"""Consume checked selected interfaces without asserting Object origin or closed linkage.

This read-only consumer joins the original source/Program/Object/ABI components
with eight actual typed header/signature/declaration checks. It runs no proof,
compiler, linker, container or executable. Retained execution publication and
the installed checkers remain trusted, as in the existing component APIs.
"""

import json
from pathlib import Path

from .boundaries import (
    RATTLE_X86_64_LINUX_ABI,
    normalize_boundary_status_map,
)
from .capture import CompositionError, _implementation
from .evidence import _inventory_current
from .interfaces import (
    CORE_SHA256, GAPS, IMAGE, _expect_file, _interface_snapshot, _parse_exact_log,
    _require,
)
from .selected import SelectedAbi, _file, _read

BRIDGE_ROOTS = tuple("Rattle-artifact_interfaces-specs.Interfaces." + role + suffix
                     for role in ("main", "bridge", "leaf")
                     for suffix in ("_header_matches", "_signature")) + (
    "Rattle-artifact_interfaces-specs.Interfaces.main_import",
    "Rattle-artifact_interfaces-specs.Interfaces.bridge_import",
)
CHECKED_GAPS = {name: value for name, value in GAPS.items() if name != "typed-interface-and-ABI"}
SCOPE = ("checked selected typed headers, scalar ABI signatures and internal declarations under stated conditions; "
         "no Object origin, closed native link, runtime or executable theorem")
_PREFIX = ["/usr/local/bin/antt-core", "--kernel", "both", "-j", "2", "--process-memory", "3GiB",
           "--allow-native-ext", "nat,char,string"]


def _expected_statements(inputs):
    """Exact supported typed conclusions, including operands and all binders."""
    target = '(this_target : "RattleSpecs.ThisTarget.ThisTarget") → '
    equal = '"std.Path.◌≡◌" {0} '
    function = '"Rattle-mir-specs.Types.Items.ItemFunction.Function"'
    word = '"Rattle-x64_refinement-specs.Convention.in_word"'
    empty = '"std.List.Defs.[]"'
    statements = {}
    for role, module, rto in (("main", "Main", "Calls"), ("bridge", "Bridge", "Bridge"), ("leaf", "Leaf", "Leaf")):
        selected = f'"Rattle-artifact_calls-specs.{module}.selected" {{𝓁}} this_target'
        header = f'"Rattle-artifact_rto-specs.{rto}.header" {{𝓁}} this_target'
        name = "Rattle-artifact_interfaces-specs.Interfaces." + role
        statements[name + "_header_matches"] = (
            f'"{name}_header_matches" {{𝓁}} : ' + target + equal + function + f" ({header}) "
            + f"(let x : {function} = {selected} in record {{generics = x.generics; parameters = x.parameters; "
            + 'result = x.result; variables = "std.List.Defs.[]"; entry = "Rattle-mir-types.Start"; '
            + 'body = record {count = \\nat 0; bytes = "std.List.Defs.[]"}})')
        parameters = empty if role == "main" else '"std.List.Defs.◌∷◌" ' + word + " " + empty
        operand = f'("Rattle-mir-specs.Items.function_of" ({selected}))'
        statements[name + "_signature"] = (
            f'"{name}_signature" {{𝓁}} : ' + target
            + '(shapes : "Rattle-x64_refinement-specs.Internal.Frame.Shapes") → ' + equal
            + '"Rattle-x64_refinement-specs.Convention.Signature" '
            + f'("Rattle-x64_refinement-specs.Internal.Frame.signature_for" shapes {operand}.parameters {operand}.result) '
            + f"record {{parameters = {parameters}; result = {word}}}")
    _require(len(inputs["internal_edges"]) == 2, "both actual internal declarations are required")
    for edge, name, caller, callee in zip(inputs["internal_edges"], ("main_import", "bridge_import"),
                                         ("Calls", "Bridge"), ("Bridge", "Leaf")):
        root = "Rattle-artifact_interfaces-specs.Interfaces." + name
        statements[root] = (
            f'"{root}" {{𝓁}} : ' + target + equal + '"Rattle-object-specs.Object.Declaration" '
            + f'("Rattle-artifact_rto-specs.{caller}.import_{edge["import_index"]}" {{𝓁}} this_target) '
            + f'("Rattle-artifact_rto-specs.{callee}.definition_{edge["definition_index"]}" {{𝓁}} this_target).declaration')
    return statements


def _check_statements(parsed, inputs):
    expected = _expected_statements(inputs)
    _require([term["name"] for term in parsed["terms"]] == list(BRIDGE_ROOTS), "another selected interface root set")
    _require(all(term["statement"] == expected[term["name"]] and term["axioms"] == []
                 for term in parsed["terms"]), "checked interface type, operand, binder or census differs")


def _equal_inventory(before, after):
    _require(_read(before) == _read(after), "interface dependency changed during check")
    current = _inventory_current(after)
    return current, {"before": _file(before), "after": _file(after),
                     "directories": len(current), "files": sum(map(len, current.values()))}


def _source_views_current(plan, run):
    """Check captured image views and every host-readable view without launching an image."""
    expected = _read(plan["source_identities"]["file"])["files"]
    _require(len(expected) == 9986, "incomplete original producer source context")
    for phase in ("before", "after"):
        views = _read(run / ("source-views-" + phase + ".json"))
        _require(set(views) == set(expected), "producer source view set changed")
        for path, item in expected.items():
            identity = {key: item[key] for key in ("resolved_path", "sha256", "bytes")}
            _require(all(views[path][key + "_matches"] is True and views[path][key] == identity
                         for key in ("logical", "canonical")), "captured producer source was stale: " + path)
    counts = {"logical_host_readable": 0, "canonical_host_readable": 0,
              "logical_image_only": 0, "canonical_image_only": 0}
    image_root = Path("/opt/rattle")
    for logical, item in expected.items():
        for kind, path in (("logical", logical), ("canonical", item["resolved_path"])):
            candidate = Path(path)
            if candidate.is_file():
                actual = _file(path)
                _require(actual["sha256"] == item["sha256"] and actual["size"] == item["bytes"]
                         and actual["resolved_path"] == item["resolved_path"], "producer source bytes/view changed: " + path)
                counts[kind + "_host_readable"] += 1
            else:
                resolved_item = Path(item["resolved_path"])
                _require(not candidate.exists() and not candidate.is_symlink()
                         and ".." not in candidate.parts and ".." not in resolved_item.parts
                         and resolved_item.is_relative_to(image_root)
                         and candidate.is_relative_to(image_root),
                         "producer source disappeared: " + path)
                counts[kind + "_image_only"] += 1
    return {"identity_manifest": _file(plan["source_identities"]["file"]), "captured_image_views": 9986,
            **counts, "scope": "host-readable bytes current; image-only views retain the original immutable7702 capture, not a new image observation"}


def _native_binding(plan, inputs):
    """Bind actual native output/source operands to the separately checked cache."""
    native_plan_path = plan["references"]["core:native_plan"]["file"]
    native_plan = _read(native_plan_path)
    native_run = Path(native_plan["new_output"])
    state, boot = _read(native_run / "status.json"), _read(native_run / "bootstrap.json")
    _require(_file(native_plan_path)["sha256"] == boot["plan_sha256"], "native producer plan changed")
    auth = Path(native_plan_path).parent / "root-authorization.json"
    _require(_file(auth)["sha256"] == boot["authorization_sha256"]
             and _read(auth)["plan_sha256"] == boot["plan_sha256"], "native producer capture differs")
    _require(native_plan["requested_native_roots"] == list(BRIDGE_ROOTS)
             and native_plan["resources"]["image"] == IMAGE
             and native_plan["source_identities"] == plan["source_identities"]
             and state["tools"]["compiler_sha256"] == "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0",
             "native producer is for another interface/source/tool context")
    _require(state["whole_exit"] == state["elaboration"]["exit_code"] == 0 and state["BOTH_not_run"]
             and not state["protection_failure"] and not state["post_checks_errors"], "native producer failed")
    actual = state["elaboration"]
    _require(not actual["timed_out"] and not actual["resident_limited"] and actual["stop_reason"] is None
             and actual["command"] == native_plan["elaboration"]["command"]
             and actual["cwd"] == native_plan["elaboration"]["cwd"], "native source check was incomplete")
    log = _file(actual["log"])
    _require(log["sha256"] == actual["log_sha256"], "native transcript changed")
    command = actual["command"]
    _require(command[1:4] == ["contracts", "--crate-name", "artifact_interfaces"]
             and not any(word.startswith(("--logic-axiom", "--allow-axioms")) for word in command),
             "unexpected native interface producer")
    goal_arguments = [command[i + 1] for i, word in enumerate(command[:-1]) if word == "--antt"]
    goals = dict(word.split("=", 1) for word in goal_arguments)
    _require(len(goal_arguments) == len(goals) == 2 and set(goals) == set(inputs["goal_sources"]),
             "native producer did not use the complete selected goals")
    sources = {name: _file(path) for name, path in goals.items()}
    _require(all(Path(goals[name]).read_text() == text for name, text in inputs["goal_sources"].items()),
             "checked source differs from the current complete selected interface operands")
    artifact = _expect_file(state["generated_native_artifact"])
    cache = native_plan["ownership_guard"]["cache"]
    _require(artifact["path"] == native_plan["ownership_guard"]["output"]
             and cache == artifact["path"] + ".cache", "native artifact/cache association differs")
    _require(_read(plan["interface236_cache"]["file"]) == _read(native_run / "generated-cache-after-native.json"),
             "checked interface cache differs from the actual native output")
    # The imported operands must be the SAME fullFunction and RTO caches used
    # by the already checked original Program/Object components.
    for key, component, manifest in (
        ("native33_cache", "program_component", "native33-cache"),
        ("decoder20_cache", "object_component", "generated-cache-after-kernel"),
    ):
        old = inputs[component]["inventories"][manifest]["after"]["path"]
        expected = _read(old)
        _require(_read(plan[key]["file"]) == expected, "another original Program/Object operand cache")
        contract = next(iter(expected))
        _require(contract.endswith(".cache") and contract[:-6] in
                 [command[i + 1] for i, word in enumerate(command[:-1]) if word == "--contracts"],
                 "native interface did not import the checked original operand")
    return {"plan": _file(native_plan_path), "execution_record": _file(native_run / "status.json"),
            "bootstrap": _file(native_run / "bootstrap.json"), "authorization": _file(auth),
            "log": log, "artifact": artifact, "cache": cache, "goal_sources": sources,
            "observed_generator": native_plan["public17"], "scope": "actual native producer0; proof is the separate BOTH transcript"}


def _bridge_packet(plan_path, run, inputs):
    plan_path, run = Path(plan_path), Path(run)
    plan, state, boot = _read(plan_path), _read(run / "status.json"), _read(run / "bootstrap.json")
    _require(_file(plan_path)["sha256"] == boot["plan_sha256"], "interface kernel plan changed")
    auth = plan_path.parent / "root-authorization.json"
    _require(_file(auth)["sha256"] == boot["authorization_sha256"]
             and _read(auth)["plan_sha256"] == boot["plan_sha256"], "interface kernel capture differs")
    _require(plan["requested_roots"] == list(BRIDGE_ROOTS) == inputs["requested_bridge_roots"]
             and plan["resources"]["image"] == IMAGE and state["tools"]["core_sha256"] == CORE_SHA256,
             "another interface checker, root set or image")
    _require(plan["original_context"]["crates"] == 16
             and plan["original_context"]["main"] == inputs["selected"]["program"]["main"],
             "interface check belongs to another Program context")
    kernel = state["kernel"]
    _require(state["whole_exit"] == kernel["exit_code"] and not state["protection_failure"]
             and not state["post_checks_errors"] and state["native_not_run"] and "elaboration" not in state,
             "interface kernel input protection or separation failed")
    _require(not kernel["timed_out"] and not kernel["resident_limited"] and kernel["stop_reason"] is None,
             "interface kernel stopped before completion")
    directories = list(plan["kernel"]["inputs_existing_exact_producer_order"])
    expected_command = _PREFIX + [word for root in BRIDGE_ROOTS for word in ("--show", root)] + directories
    _require(len(directories) == len(set(directories)) == 59 and kernel["command"] == expected_command
             == plan["kernel"]["command"] and kernel["cwd"] == plan["kernel"]["cwd"],
             "interface invocation differs from the complete reviewed scope")
    log = _file(kernel["log"])
    _require(log["sha256"] == kernel["log_sha256"], "interface kernel transcript changed")
    parsed = _parse_exact_log(Path(log["path"]).read_text(), expected_command, BRIDGE_ROOTS,
                              directories, kernel["exit_code"])
    _check_statements(parsed, inputs)
    references = {name: _expect_file(item) for name, item in plan["references"].items()}
    inventory, manifests = {}, {}
    for name in ("cache", "decoder20-cache", "native33-cache", "interface236-cache"):
        current, record = _equal_inventory(run / (name + "-before.json"), run / (name + "-after.json"))
        for directory, rows in current.items():
            _require(directory not in inventory or inventory[directory] == rows, "conflicting interface dependency views")
            inventory[directory] = rows
        manifests[name] = record
    selected = _read(plan["kernel_cache_inventory"]["file"])
    _require(len(selected) == 59 and sum(map(len, selected.values())) == 22502
             and set(selected) == set(directories)
             and all(inventory.get(directory) == rows for directory, rows in selected.items()),
             "complete selected cache membership changed")
    native = _native_binding(plan, inputs)
    _require(directories[-1] == native["cache"], "actual fresh interface cache is absent or reordered")
    for name in ("source-views", "protected", "warm", "aspects", "metadata", "additional-protected"):
        before, after = run / (name + "-before.json"), run / (name + "-after.json")
        _require(_read(before) == _read(after), "protected interface input changed: " + name)
        manifests[name] = {"before": _file(before), "after": _file(after)}
    source_views = _source_views_current(plan, run)
    created, terminal = _read(run / "container-created.json"), _read(run / "container-terminal.json")
    _require(terminal["exit_code"] == 0, "interface terminal runtime inspection missing")
    terminal_rows = json.loads(terminal["stdout"])
    _require(isinstance(terminal_rows, list) and len(terminal_rows) == 1, "unexpected interface terminal inspection")
    terminal = terminal_rows[0]
    _require(created["Id"] == terminal["Id"] and created["Image"] == terminal["Image"] == IMAGE
             and terminal["State"]["Pid"] == 0 and not terminal["State"].get("Running", False)
             and terminal["State"]["ExitCode"] == state["whole_exit"] and not terminal["State"]["OOMKilled"],
             "interface runtime did not finish this check")
    host = created["HostConfig"]
    _require(host["Memory"] == host["MemorySwap"] == 4294967296 and host["NanoCpus"] == 2000000000
             and not host.get("Ulimits") and host["NetworkMode"] == "none" and host["ReadonlyRootfs"]
             and created["Config"]["User"] == "1003:1003", "interface runtime resource/isolation profile differs")
    return {"plan": _file(plan_path), "execution_record": _file(run / "status.json"),
            "bootstrap": _file(run / "bootstrap.json"), "authorization": _file(auth),
            "kernel_log": log, "references": references, "inventories": manifests,
            "native_producer": native, "source_views": source_views, "runtime_created": _file(run / "container-created.json"),
            "runtime_terminal": _file(run / "container-terminal.json"), "actual_scoped_terms": parsed,
            "all_cache_views_current": True,
            "publication_trust": "retained original execution and checker/tool/cache publication; no new proof invocation"}


def _arguments(arguments):
    arguments = dict(arguments)
    arguments.setdefault("runtime_inputs", ())
    arguments.setdefault("abi", SelectedAbi())
    arguments.setdefault("external_models", {})
    if arguments["external_models"] is None:
        arguments["external_models"] = {}
    arguments["object_files"] = list(arguments["object_files"])
    arguments["runtime_inputs"] = list(arguments["runtime_inputs"])
    return arguments


def _checked_snapshot(bridge_plan, bridge_run, arguments):
    inputs = _interface_snapshot(**arguments)
    inputs["checked_interface_component"] = _bridge_packet(bridge_plan, bridge_run, inputs)
    return inputs


def assess_checked_interface_composition(*, directory, bridge_plan, bridge_run, **arguments):
    """Collect current inputs and actual checked8 terms; always return global unproved.

    Other keyword arguments match ``prepare_interface_composition``. The
    original8fb source component remains historical; it is not reexecuted or
    declared current under a later source-assessor implementation.
    """
    arguments = _arguments(arguments)
    before = _checked_snapshot(bridge_plan, bridge_run, arguments)
    directory = Path(directory).absolute()
    protected = [Path(arguments[key]).resolve() for key in
                 ("rattle_root", "positive_run", "program_run", "object_run", "model_kernel_run")]
    protected.extend([Path(bridge_run).resolve(), Path(bridge_plan).resolve().parent])
    protected.extend(Path(item["path"]).resolve().parent for item in before["ordered_object_files"])
    component = before["checked_interface_component"]
    protected.append(Path(component["native_producer"]["execution_record"]["path"]).resolve().parent)
    for name in ("cache", "decoder20-cache", "native33-cache", "interface236-cache"):
        protected.extend(Path(path).resolve() for path in _read(component["inventories"][name]["after"]["path"]))
    protected.extend(Path(arguments[key]).resolve().parent for key in ("function_records", "source_operand_receipt"))
    protected.extend(Path(item["path"]).resolve().parent
                     for item in before["historical_source_component"]["source_root_files"].values())
    _require(not any(directory.resolve().is_relative_to(path) or path.is_relative_to(directory.resolve()) for path in protected),
             "checked-interface output overlaps an existing input workspace")
    directory.mkdir(parents=True, exist_ok=False)
    report = {"schema_version": 1, "kind": "selected-checked-native-interfaces", "outcome": "unproved",
              "applicability": "conditional", "inputs": before, "checked_bridge_roots": list(BRIDGE_ROOTS),
              "boundary_matrix": before["matrix"], "obligation_gaps": dict(CHECKED_GAPS),
              "proof_jobs_run": False, "scope": SCOPE}
    _require(_checked_snapshot(bridge_plan, bridge_run, arguments) == before,
             "checked-interface inputs changed during collection")
    (directory / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def revalidate_checked_interface_composition(report, *, bridge_plan, bridge_run, **arguments):
    """Revalidate literal inputs, all scoped proof terms and boundaries after JSON reload."""
    _require(isinstance(report, dict) and report.get("kind") == "selected-checked-native-interfaces"
             and report.get("schema_version") == 1, "unknown checked-interface report")
    try:
        arguments = _arguments(arguments)
        inputs = report["inputs"]
        _require(report.get("outcome") == "unproved" and report.get("applicability") == "conditional"
                 and report.get("proof_jobs_run") is False and report.get("scope") == SCOPE
                 and report.get("obligation_gaps") == CHECKED_GAPS
                 and report.get("checked_bridge_roots") == list(BRIDGE_ROOTS)
                 and report.get("boundary_matrix") == inputs["matrix"], "report promotes or drops a boundary")
        _require(inputs["implementation"] == _implementation(), "checked-interface consumer implementation changed")
        _require(type(arguments["abi"]) is SelectedAbi and arguments["abi"] == SelectedAbi(), "unsupported ABI")
        _require([_file(path) for path in arguments["object_files"]] == inputs["ordered_object_files"]
                 and [_file(path) for path in arguments["runtime_inputs"]] == inputs["runtime_inputs"],
                 "Object order or runtime inputs changed")
        _require({name: _file(path) for name, path in sorted(arguments["external_models"].items())}
                 == inputs["selected"]["external_models"], "external model changed")
        current = _checked_snapshot(bridge_plan, bridge_run, arguments)
        matches = inputs == current and report["boundary_matrix"] == current["matrix"]
    except (CompositionError, OSError, ValueError, KeyError, StopIteration, TypeError, IndexError):
        matches = False
    return {"current": matches, "outcome": "unproved", "applicability": "conditional",
            "checked_bridge_roots": list(BRIDGE_ROOTS) if matches else [],
            "reason": "scoped checked8 and retained inputs current; origin/link/runtime remain conditional" if matches else
                      "source/Program/Object/interface/runtime/link/ABI/model/proof/implementation inputs changed"}


def checked_interface_boundary_summary(report):
    """Build a fail-closed boundary & trust summary from a checked-interfaces report."""
    _require(isinstance(report, dict) and report.get("kind") == "selected-checked-native-interfaces"
             and report.get("schema_version") == 1, "unknown checked-interface report")
    _require(report.get("outcome") == "unproved", "checked-interface report cannot claim proved")
    inputs = report["inputs"]
    matrix = report["boundary_matrix"]
    unresolved = []
    unproved_internal = []
    for row in matrix.get("imports", []):
        if row.get("provider") is not None:
            continue
        decl = row["declaration"]
        entry = {
            "consumer": row["object"],
            "symbol": bytes(decl["name"]).decode("utf-8", errors="replace"),
            "raw_symbol": decl["symbol"],
            "treatment": row["treatment"],
        }
        if "missing internal native body" in row["treatment"]:
            unproved_internal.append(entry)
        else:
            unresolved.append(entry)
    return {
        "kind": "checked-interface-boundary-summary",
        "outcome": "unproved",
        "applicability": "conditional",
        "unconditional_proved": False,
        "abi_fingerprint": RATTLE_X86_64_LINUX_ABI.fingerprint(),
        "link_inputs": list(inputs.get("ordered_object_files", [])),
        "runtime_identities": list(inputs.get("runtime_inputs", [])),
        "external_models": dict(inputs.get("selected", {}).get("external_models", {})),
        "checked_bridge_roots": list(report.get("checked_bridge_roots", [])),
        "unresolved_dependencies": unresolved,
        "unproved_internal_functions": unproved_internal,
        "trusted_external_components": [],
        "boundaries": normalize_boundary_status_map(),
    }
