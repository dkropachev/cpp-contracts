"""Replay conditional HoldsFunction families from reviewed provider captures.

The caller supplies an independently reviewed plan digest. As for checked
interfaces, the original execution and evidence publication are trusted.
No code from the packet is loaded or executed.
"""

import json
from pathlib import Path

from .boundaries import (
    RATTLE_X86_64_LINUX_ABI,
    normalize_boundary_status_map,
)
from .capture import CompositionError, _implementation
from .checked_interfaces import _PREFIX, _source_views_current
from .evidence import _inventory_current
from .interfaces import CORE_SHA256, FUNCTIONS, IMAGE, _expect_file, _parse_exact_log, _require
from .selected import _file, _read

_PROVIDERS = "Rattle-artifact_call_providers-specs"
_BINDINGS = _PROVIDERS + ".ProgramBindings"
_HELPER = "Rattle-artifact_added_helper-specs"
_CALLS = ("main", "bridge", "leaf")


def _statement(role):
    """Keep the exact membership and table premises, including their operands."""
    name = FUNCTIONS[role][0]
    root = f"{_BINDINGS}.{role}_on_original_function"
    needs = f'"{_BINDINGS}.direct_needs.@abbrev" {{𝓁}}'
    if role == "arithmetic":
        plan = _HELPER + ".HelperPlan.function_id"
        definitions = _HELPER + ".AllObjects.definitions"
        root = _HELPER + ".HelperBindings.helper_on_original_function"
        needs = f'"{_HELPER}.HelperBindings.helper_needs" {{𝓁}} this_target'
    elif role == "main":
        plan = "Rattle-artifact_main_fragment-specs.MainPlan.main_id"
        definitions = "Rattle-artifact_main_provider-specs.MainProvider.definitions"
    else:
        plan = f"{_PROVIDERS}.{name}Plan.function_id"
        definitions = f"{_PROVIDERS}.{name}Provider.definitions"
    identifier = f'("{plan}" {{𝓁}} this_target)'
    return root, (
        f'"{root}" {{𝓁}} : (this_target : "RattleSpecs.ThisTarget.ThisTarget") → '
        '(program : "RattleDenotation.Program.Program") → (choices : "Rattle-x64_linking-specs.Objects.Choices") → '
        '"std.Path.◌≡◌" {0} ("std.Option.Option" {0} "RattleLanguage.Syntax.Function") '
        f'(program.functions {identifier}) ("std.Option.some" ("Rattle-mir-specs.Items.function_of" '
        f'("Rattle-artifact_calls-specs.{name}.selected" {{𝓁}} this_target))) → '
        '"std.Path.◌≡◌" {0} ("std.Option.Option" {0} "RattleTables.Requests.Needs") '
        f'(choices.tables.needs ("RattleTables.Table.function_item" {identifier})) '
        f'("std.Option.some" ({needs})) → '
        f'"Rattle-x64_linking-specs.Objects.HoldsFunction" program choices ("{definitions}" {{𝓁}} this_target) '
        f'{identifier}')


def _selected(parsed, roles=_CALLS):
    selected = {}
    for role in roles:
        root, expected = _statement(role)
        matches = [term for term in parsed["terms"] if term["name"] == root]
        _require(len(matches) == 1 and matches[0]["statement"] == expected and matches[0]["axioms"] == [],
                 "missing or changed provider family: " + role)
        selected[role] = matches[0]
    return selected


def _run(plan, plan_path, stage):
    run = Path(plan["new_output"])
    boot = _read(run / "bootstrap.json")
    state = _read(run / "status.json")
    auth = plan_path.parent / "root-authorization.json"
    _require(_file(plan_path)["sha256"] == boot["plan_sha256"] == _read(auth)["plan_sha256"]
             and _file(auth)["sha256"] == boot["authorization_sha256"], "provider execution binding changed")
    command = state[stage]
    _require(command["command"] == plan[stage]["command"] and command["cwd"] == plan[stage]["cwd"]
             and state["tools"]["core_sha256"] == CORE_SHA256 and plan["resources"]["image"] == IMAGE
             and type(state["whole_exit"]) is int
             and state["whole_exit"] == state["primary_process_exit"] == command["exit_code"]
             and not state["protection_failure"] and not state["post_checks_errors"]
             and not command["timed_out"] and not command["resident_limited"] and command["stop_reason"] is None,
             "provider invocation, termination or input protection differs")
    created = _read(run / "container-created.json")
    inspection = _read(run / "container-terminal.json")
    _require(inspection["exit_code"] == 0, "provider terminal inspection failed")
    terminal, = json.loads(inspection["stdout"])
    _require(created["Id"] == terminal["Id"] and created["Image"] == terminal["Image"] == IMAGE
             and terminal["State"]["Pid"] == 0 and not terminal["State"].get("Running", False)
             and terminal["State"]["ExitCode"] == state["whole_exit"]
             and not terminal["State"]["OOMKilled"], "provider runtime differs")
    log = run / (stage + ".log")
    _require(command["log"] == str(log) and command["log_sha256"] == _file(log)["sha256"],
             "provider transcript differs")
    files = [_file(path) for path in (plan_path, auth, log, run / "status.json", run / "bootstrap.json",
                                     run / "container-created.json", run / "container-terminal.json")]
    return state, {"files": files, "source_views": _source_views_current(plan, run)}


def _closure(plan, native, helper):
    count = 245 if helper else 244
    directories = plan["kernel"]["inputs_existing_exact_producer_order"]
    original = native["native_producer_dependencies"]
    prior = _read(_expect_file(native["provider233_cache"])["path"])
    generated = _read(_expect_file(plan["helper245_cache" if helper else "called244_cache"])["path"])
    _require(directories == original["existing_complete_input_order"] + list(prior) + list(generated)
             and len(set(directories)) == len(directories) == 62
             and list(generated) == [native["ownership_guard"]["cache"]]
             and sum(map(len, generated.values())) == count, "different provider input order or producer")
    inventory = _inventory_current(_expect_file(plan["kernel_cache_inventory"])["path"])
    _require(inventory == {**_read(_expect_file(original["inventory"])["path"]), **prior, **generated}
             and set(inventory) == set(directories) and sum(map(len, inventory.values())) == 22973 + count,
             "provider inventory differs")
    for key, value in plan.items():
        if key.endswith("_partial_cache"):
            _require(set(inventory).isdisjoint(_read(_expect_file(value)["path"])), "failed provider cache reused")
    return directories


def assess_providers(plan_path, *, reviewed_sha256):
    """Check three conditional provider statements within the full 101-export run."""
    return _assess(plan_path, reviewed_sha256, helper=False)


def assess_helper(plan_path, *, reviewed_sha256):
    """Replay the additional arithmetic object without claiming a linked successor."""
    return _assess(plan_path, reviewed_sha256, helper=True)


def _assess(plan_path, reviewed_sha256, *, helper):
    module, prefix, count = (("artifact_added_helper", _HELPER, 85) if helper
                             else ("artifact_call_providers", _PROVIDERS, 101))
    path = Path(plan_path).absolute()
    _require(_file(path)["sha256"] == reviewed_sha256, "unreviewed provider plan")
    plan = _read(path)
    references = {name: _expect_file(item) for name, item in plan["references"].items()}
    producer = Path(references["actual_helper_source_plan" if helper else "actual_providers_source_plan"]["path"])
    native = _read(producer)
    context = plan["original_context"]
    _require(native["original_context"] == context and context["crates"] == 16
             and sorted((r["role"], r["name"]) for r in context["records"])
             == sorted((name, symbol) for name, _, symbol in FUNCTIONS.values()), "provider Program differs")
    frontend, source = _run(native, producer, "elaboration")
    _require(frontend["whole_exit"] == 0 and frontend["BOTH_not_run"]
             and frontend["tools"]["compiler_sha256"] == native["compiler_sha256"]
             and frontend["generated_native_artifact"]["file"] == native["ownership_guard"]["output"],
             "provider elaboration failed or changed")
    source["artifact"] = _expect_file(frontend["generated_native_artifact"])
    state, kernel = _run(plan, path, "kernel")
    roots = plan["requested_kernel_roots"]
    expected = [row["name"].replace(module + ".", prefix + ".", 1)
                for row in native["requested_native_roots"]]
    directories = _closure(plan, native, helper)
    command = _PREFIX + [word for root in roots for word in ("--show", root)] + directories
    _require(roots == expected == plan["kernel"]["roots"] and len(roots) == len(set(roots)) == count
             and state["native_not_run"] and state["kernel"]["command"] == command,
             "incomplete provider kernel invocation")
    log = Path(state["kernel"]["log"])
    parsed = _parse_exact_log(log.read_text(), command, roots, directories, state["whole_exit"])
    _require(_file(log)["sha256"] == state["kernel"]["log_sha256"] and _file(path)["sha256"] == reviewed_sha256,
             "provider capture changed during replay")
    pending = ["actual Program membership", "matching Choices tables",
               "linked object origin and runtime", "source preservation"]
    pending.insert(2, "original providers on extended definitions" if helper else "arithmetic provider")
    kind = "conditional-additional-helper" if helper else "conditional-function-providers"
    return {"schema_version": 1, "kind": kind, "outcome": "unproved",
            "implementation": _implementation(), "reviewed_plan": reviewed_sha256,
            "selected": _selected(parsed, ("arithmetic",) if helper else _CALLS), "source": source, "kernel": kernel, "references": references,
            "whole_exit": state["whole_exit"], "whole_diagnostic": parsed["whole_diagnostic"],
            "pending": pending}


def revalidate_helper(report, plan_path, *, reviewed_sha256):
    return _revalidate(assess_helper, report, plan_path, reviewed_sha256)


def revalidate_providers(report, plan_path, *, reviewed_sha256):
    return _revalidate(assess_providers, report, plan_path, reviewed_sha256)


def _revalidate(reader, report, plan_path, reviewed_sha256):
    """Only a full replay against the caller's independent pin can restore currentness."""
    try:
        current = report == reader(plan_path, reviewed_sha256=reviewed_sha256)
    except (CompositionError, OSError, ValueError, KeyError, TypeError, IndexError):
        current = False
    return {"current": current, "outcome": "unproved"}


def provider_boundary_summary(report):
    """Expose explicit pending obligations and 4-category boundaries for a provider replay."""
    _require(isinstance(report, dict)
             and report.get("kind") in ("conditional-function-providers", "conditional-additional-helper")
             and report.get("schema_version") == 1, "unknown provider assessment report")
    _require(report.get("outcome") == "unproved", "provider assessment cannot claim proved")
    return {
        "kind": "provider-boundary-summary",
        "source_kind": report["kind"],
        "outcome": "unproved",
        "applicability": "conditional",
        "unconditional_proved": False,
        "abi_fingerprint": RATTLE_X86_64_LINUX_ABI.fingerprint(),
        "reviewed_plan": report["reviewed_plan"],
        "selected_roles": sorted(report.get("selected", {}).keys()),
        "unresolved_dependencies": list(report.get("pending", [])),
        "trusted_external_components": [],
        "boundaries": normalize_boundary_status_map(),
    }
