"""Provenance binding, integrity validation, and invalidation analysis for proof suites."""

import re

from cpp_contracts.inventory.extract import digest


CANONICAL_ID_RE = re.compile(r"clang:[0-9a-f]{64}")
HEX64_RE = re.compile(r"[0-9a-f]{64}")


def is_canonical_id(value):
    return type(value) is str and bool(CANONICAL_ID_RE.fullmatch(value))


def is_hex64(value):
    return type(value) is str and bool(HEX64_RE.fullmatch(value))


def is_nonempty_text(value):
    return type(value) is str and bool(value.strip())


def valid_source_location(value):
    """Validate either a point location ({file, line, ...}) or an IR extent ({begin, end})."""
    if not isinstance(value, dict):
        return False
    if "begin" in value and "end" in value:
        if set(value) != {"begin", "end"}:
            return False
        for side in ("begin", "end"):
            point = value[side]
            if not isinstance(point, dict) or set(point) != {"file", "line", "column", "offset"}:
                return False
            if not is_nonempty_text(point.get("file")):
                return False
            if type(point.get("line")) is not int or point["line"] < 1:
                return False
            if any(type(point.get(field)) is not int or point[field] < 0 for field in ("column", "offset")):
                return False
        return True
    if not is_nonempty_text(value.get("file")):
        return False
    if type(value.get("line")) is not int or value["line"] < 1:
        return False
    for optional in ("column", "offset"):
        if optional in value and (type(value[optional]) is not int or value[optional] < 0):
            return False
    return True


def valid_obligations(obligations):
    """Require at least one source-located obligation on every proved/violated target."""
    if not isinstance(obligations, list) or not obligations:
        return False
    for item in obligations:
        if not isinstance(item, dict):
            return False
        if not is_nonempty_text(item.get("kind")):
            return False
        if not valid_source_location(item.get("source")):
            return False
    return True


def extract_case_provenance(case, binding, definition, verification, ir, contract_entry=None):
    """Extract and validate full source/contract/dependency/model/toolchain provenance.

    Returns ``(provenance_dict, None)`` when all required provenance bindings are
    present and internally consistent, or ``(None, reason)`` otherwise.
    """
    if not isinstance(binding, dict):
        return None, "missing verification binding provenance"
    revision = binding.get("source_revision")
    if not is_nonempty_text(revision):
        return None, "missing canonical source revision"
    dirty = binding.get("source_dirty")
    if type(dirty) is not bool:
        return None, "missing source_dirty status in provenance binding"
    if dirty:
        return None, "dirty working tree cannot satisfy a source-linked proof suite"
    if binding.get("target_id") != case.target_id or binding.get("profile_id") != case.profile_id:
        return None, "provenance binding target or profile differs from declared case"

    for field in (
        "fingerprint",
        "source_fingerprint",
        "dependency_fingerprint",
        "ir_fingerprint",
        "contract_fingerprint",
        "profile_input_fingerprint",
    ):
        if not is_hex64(binding.get(field)):
            return None, f"missing or malformed binding {field}"

    for field in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint"):
        if definition.get(field) != binding[field]:
            return None, f"binding {field} does not match extracted IR"

    if contract_entry is not None:
        if contract_entry.get("status") != "ready":
            return None, "joined contract entry is not ready"
        for field in ("contract_fingerprint", "source_fingerprint", "dependency_fingerprint"):
            if contract_entry.get(field) != binding[field]:
                return None, f"binding {field} does not match input contracts"

    toolchain = binding.get("toolchain") if "toolchain" in binding else ir.get("toolchain")
    tools = binding.get("tools")
    extractor = binding.get("extractor") if "extractor" in binding else ir.get("implementation")
    backend = binding.get("backend") if "backend" in binding else verification.get("backend")
    strategy = binding.get("strategy") if "strategy" in binding else verification.get("strategy")
    type_contracts = binding.get("type_contracts")

    for label, value in (
        ("toolchain", toolchain),
        ("tools", tools),
        ("extractor", extractor),
        ("backend", backend),
    ):
        if not isinstance(value, dict) or not value:
            return None, f"missing {label} provenance"

    assumptions = binding.get("external_assumptions")
    if not isinstance(assumptions, list) or any(not is_nonempty_text(item) for item in assumptions):
        return None, "malformed external_assumptions in binding"

    payload = {
        "target_id": case.target_id,
        "profile_id": case.profile_id,
        "binding_fingerprint": binding["fingerprint"],
        "source_revision": revision,
        "source_dirty": dirty,
        "source_fingerprint": binding["source_fingerprint"],
        "dependency_fingerprint": binding["dependency_fingerprint"],
        "ir_fingerprint": binding["ir_fingerprint"],
        "contract_fingerprint": binding["contract_fingerprint"],
        "profile_input_fingerprint": binding["profile_input_fingerprint"],
        "toolchain_fingerprint": digest(toolchain),
        "tools_fingerprint": digest(tools),
        "extractor_fingerprint": digest(extractor),
        "backend_fingerprint": digest(backend),
        "strategy_fingerprint": digest(strategy) if strategy is not None else None,
        "type_contracts_fingerprint": digest(type_contracts) if type_contracts is not None else None,
        "external_assumptions": sorted(assumptions),
    }
    return {**payload, "case_provenance_fingerprint": digest(payload)}, None


def validate_suite_provenance(report, *, error_cls=ValueError):
    """Validate provenance fingerprints and structural invariants of a suite report."""
    if not isinstance(report, dict) or report.get("kind") != "source-proof-suite" or report.get("schema_version") != 1:
        raise error_cls("expected a schema_version 1 source-proof-suite report")
    if "suite_fingerprint" in report:
        if not isinstance(report.get("suite"), dict) or report["suite_fingerprint"] != digest(report["suite"]):
            raise error_cls("suite_fingerprint does not match retained suite plan")
    progress = report.get("progress")
    if (
        not isinstance(progress, dict)
        or progress.get("status") != "unproved"
        or progress.get("discharged_by_safety_suite") is not False
    ):
        raise error_cls("suite report must keep progress strictly unproved and separate from safety")
    cases = report.get("cases")
    if not isinstance(cases, list) or not cases:
        raise error_cls("suite report requires a nonempty list of cases")
    for entry in cases:
        if not isinstance(entry, dict) or not isinstance(entry.get("case"), dict):
            raise error_cls("malformed suite case entry")
        if entry.get("status") != "passed":
            continue
        prov = entry.get("provenance")
        if not isinstance(prov, dict):
            raise error_cls("passed suite case lacks provenance record")
        expected = digest({k: v for k, v in prov.items() if k != "case_provenance_fingerprint"})
        if prov.get("case_provenance_fingerprint") != expected:
            raise error_cls("passed suite case provenance fingerprint mismatch")
        if prov.get("source_dirty") is not False or not is_nonempty_text(prov.get("source_revision")):
            raise error_cls("passed suite case must bind a clean canonical source revision")
        if not valid_obligations(entry.get("source_obligations")):
            raise error_cls("passed suite case lacks valid source obligation locations")
    return True


_PROVENANCE_REASONS = (
    ("source_revision", "source_revision_changed"),
    ("source_dirty", "source_dirty_changed"),
    ("source_fingerprint", "source_changed"),
    ("contract_fingerprint", "contract_changed"),
    ("type_contracts_fingerprint", "type_contracts_changed"),
    ("dependency_fingerprint", "dependencies_changed"),
    ("ir_fingerprint", "ir_model_changed"),
    ("profile_input_fingerprint", "profile_changed"),
    ("toolchain_fingerprint", "toolchain_changed"),
    ("tools_fingerprint", "tools_changed"),
    ("extractor_fingerprint", "extractor_changed"),
    ("backend_fingerprint", "backend_changed"),
    ("strategy_fingerprint", "strategy_changed"),
    ("external_assumptions", "external_assumptions_changed"),
)


def _normalize_case_definition(case_dict):
    return {
        "name": case_dict.get("name"),
        "target_id": case_dict.get("target_id"),
        "profile_id": case_dict.get("profile_id"),
        "areas": list(case_dict.get("areas", ())),
        "expected_outcome": case_dict.get("expected_outcome"),
        "external_assumptions": sorted(case_dict.get("external_assumptions", ())),
    }


def invalidated_cases(previous_report, current_report, *, error_cls=ValueError):
    """Compare two suite reports and report every invalidated case and exact cause.

    Changing source, contracts, type contracts, dependencies, IR/model,
    strategy, profile, toolchain, proof tools, extractor, backend, or suite
    implementation invalidates every affected case.
    """
    validate_suite_provenance(previous_report, error_cls=error_cls)
    validate_suite_provenance(current_report, error_cls=error_cls)

    suite_invalidations = []
    if previous_report.get("suite_implementation") != current_report.get("suite_implementation"):
        suite_invalidations.append("suite_implementation_changed")
    if previous_report.get("suite_fingerprint") != current_report.get("suite_fingerprint"):
        suite_invalidations.append("suite_plan_changed")
    if (
        previous_report.get("inputs_fingerprint") is not None
        or current_report.get("inputs_fingerprint") is not None
    ) and previous_report.get("inputs_fingerprint") != current_report.get("inputs_fingerprint"):
        suite_invalidations.append("inputs_fingerprint_changed")

    prev_cases = {entry["case"]["name"]: entry for entry in previous_report["cases"]}
    curr_cases = {entry["case"]["name"]: entry for entry in current_report["cases"]}

    valid = []
    invalidated = {}
    all_names = sorted(set(prev_cases) | set(curr_cases))
    for name in all_names:
        reasons = []
        if "suite_implementation_changed" in suite_invalidations:
            reasons.append("suite_implementation_changed")
        prev = prev_cases.get(name)
        curr = curr_cases.get(name)
        if prev is None:
            reasons.append("case_added")
        elif curr is None:
            reasons.append("case_removed")
        else:
            if _normalize_case_definition(prev["case"]) != _normalize_case_definition(curr["case"]):
                reasons.append("case_definition_changed")
            prev_prov = prev.get("provenance")
            curr_prov = curr.get("provenance")
            if prev.get("status") != "passed" or curr.get("status") != "passed":
                reasons.append("case_not_passed")
            if not isinstance(prev_prov, dict) or not isinstance(curr_prov, dict):
                reasons.append("missing_provenance")
            else:
                for field, reason in _PROVENANCE_REASONS:
                    if prev_prov.get(field) != curr_prov.get(field):
                        reasons.append(reason)
                if not any(r in reasons for _, r in _PROVENANCE_REASONS):
                    if prev_prov.get("binding_fingerprint") != curr_prov.get("binding_fingerprint"):
                        reasons.append("binding_changed")
                    elif prev_prov.get("case_provenance_fingerprint") != curr_prov.get("case_provenance_fingerprint"):
                        reasons.append("provenance_changed")
        if reasons:
            invalidated[name] = sorted(set(reasons))
        else:
            valid.append(name)

    return {
        "suite_invalidations": suite_invalidations,
        "valid_cases": valid,
        "invalidated_cases": invalidated,
        "all_valid": not invalidated and not suite_invalidations,
    }


__all__ = [
    "CANONICAL_ID_RE",
    "HEX64_RE",
    "extract_case_provenance",
    "invalidated_cases",
    "is_canonical_id",
    "is_hex64",
    "is_nonempty_text",
    "valid_obligations",
    "valid_source_location",
    "validate_suite_provenance",
]
