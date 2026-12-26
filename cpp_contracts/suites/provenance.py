"""Provenance binding, integrity validation, build-path guards, and 6-axis invalidation."""

from pathlib import Path
import re
import subprocess

from cpp_contracts.inventory.extract import digest


CANONICAL_ID_RE = re.compile(r"clang:[0-9a-f]{64}")
HEX64_RE = re.compile(r"[0-9a-f]{64}")

INVALIDATION_AXES = (
    "source",
    "contract",
    "dependencies",
    "models",
    "profile",
    "toolchain",
)

_PROVENANCE_REASONS = (
    ("source_revision", "source_revision_changed", "source"),
    ("source_dirty", "source_dirty_changed", "source"),
    ("source_fingerprint", "source_changed", "source"),
    ("contract_fingerprint", "contract_changed", "contract"),
    ("type_contracts_fingerprint", "type_contracts_changed", "contract"),
    ("external_assumptions", "external_assumptions_changed", "contract"),
    ("dependency_fingerprint", "dependencies_changed", "dependencies"),
    ("ir_fingerprint", "ir_model_changed", "models"),
    ("models_fingerprint", "models_changed", "models"),
    ("strategy_fingerprint", "strategy_changed", "models"),
    ("extractor_fingerprint", "extractor_changed", "models"),
    ("backend_fingerprint", "backend_changed", "models"),
    ("profile_input_fingerprint", "profile_changed", "profile"),
    ("toolchain_fingerprint", "toolchain_changed", "toolchain"),
    ("tools_fingerprint", "tools_changed", "toolchain"),
)

REASON_TO_AXIS = {reason: axis for _, reason, axis in _PROVENANCE_REASONS}


def is_canonical_id(value):
    return type(value) is str and bool(CANONICAL_ID_RE.fullmatch(value))


def is_hex64(value):
    return type(value) is str and bool(HEX64_RE.fullmatch(value))


def is_nonempty_text(value):
    return type(value) is str and bool(value.strip())


def collect_git_provenance(source_root, *, error_cls=ValueError):
    """Collect real Git source_revision (HEAD SHA) and source_dirty status."""
    root = Path(source_root).resolve(strict=True)
    rev_proc = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        text=True,
        capture_output=True,
    )
    if rev_proc.returncode != 0 or not is_nonempty_text(rev_proc.stdout):
        raise error_cls(
            f"failed to resolve git revision for {root}: {rev_proc.stderr.strip()}"
        )
    status_proc = subprocess.run(
        ["git", "-C", str(root), "status", "--porcelain"],
        text=True,
        capture_output=True,
    )
    if status_proc.returncode != 0:
        raise error_cls(
            f"failed to inspect git working tree cleanliness for {root}: {status_proc.stderr.strip()}"
        )
    return {
        "source_revision": rev_proc.stdout.strip(),
        "source_dirty": bool(status_proc.stdout.strip()),
    }


def assert_build_directory_path(
    source_root,
    artifact_path,
    *,
    require_fresh=False,
    error_cls=ValueError,
):
    """Enforce that a generated artifact path lives strictly under <source_root>/build/."""
    root = Path(source_root).resolve(strict=True)
    build_root = (root / "build").resolve()
    if not build_root.is_relative_to(root):
        raise error_cls("build directory cannot escape source_root via symlink")
    candidate = Path(artifact_path)
    resolved = candidate.resolve()
    if not resolved.is_relative_to(build_root) or resolved == build_root:
        raise error_cls("suite output must be inside the original source build directory")
    if require_fresh and resolved.exists():
        raise error_cls("suite output must be fresh")
    return resolved


def valid_source_location(value, *, require_column=False):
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
    if require_column and "column" not in value:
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
        if "id" in item and not is_nonempty_text(item.get("id")):
            return False
    return True


def extract_case_provenance(case, binding, definition, verification, ir, contract_entry=None):
    """Extract and validate full source/contract/dependency/model/profile/toolchain provenance.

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
    models = binding.get("models")

    for label, value in (
        ("toolchain", toolchain),
        ("tools", tools),
        ("extractor", extractor),
        ("backend", backend),
    ):
        if not isinstance(value, dict) or not value:
            return None, f"missing {label} provenance"

    if models is not None and not isinstance(models, (dict, list)):
        return None, "malformed models provenance in binding"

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
        "models_fingerprint": digest(models) if models is not None else None,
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
        or ("discharged_by_safety" in progress and progress.get("discharged_by_safety") is not False)
        or ("inferred_from_safety" in progress and progress.get("inferred_from_safety") is not False)
    ):
        raise error_cls("suite report must keep progress strictly unproved and separate from safety")
    cases = report.get("cases")
    if not isinstance(cases, list) or not cases:
        raise error_cls("suite report requires a nonempty list of cases")
    for entry in cases:
        if not isinstance(entry, dict) or not isinstance(entry.get("case"), dict):
            raise error_cls("malformed suite case entry")
        if not is_canonical_id(entry["case"].get("target_id")):
            raise error_cls("suite case entry lacks canonical C++ target identity")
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
        if not valid_source_location(entry.get("source_location")):
            raise error_cls("passed suite case lacks a valid source location")
        if not valid_obligations(entry.get("source_obligations")):
            raise error_cls("passed suite case lacks valid source obligation locations")
    return True


def _normalize_case_definition(case_dict):
    return {
        "name": case_dict.get("name"),
        "target_id": case_dict.get("target_id"),
        "profile_id": case_dict.get("profile_id"),
        "areas": list(case_dict.get("areas", ())),
        "expected_outcome": case_dict.get("expected_outcome"),
        "external_assumptions": sorted(case_dict.get("external_assumptions", ())),
        "expected_failed_obligation": case_dict.get("expected_failed_obligation"),
    }


def invalidated_cases(previous_report, current_report, *, error_cls=ValueError):
    """Compare two suite reports and report every invalidated case, cause, and axis.

    Changing source, contracts, dependencies, models (IR/models/strategy/extractor/
    backend), profile, toolchain (toolchain/tools), or suite implementation
    invalidates every affected case, returns exact ``invalidated_axes``, and
    refuses stale reuse.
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
    case_axes = {}
    aggregate_axes = set()
    all_names = sorted(set(prev_cases) | set(curr_cases))
    for name in all_names:
        reasons = []
        axes = set()
        if "suite_implementation_changed" in suite_invalidations:
            reasons.append("suite_implementation_changed")
            axes.add("toolchain")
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
                for field, reason, axis in _PROVENANCE_REASONS:
                    if prev_prov.get(field) != curr_prov.get(field):
                        reasons.append(reason)
                        axes.add(axis)
                if not any(r in reasons for _, r, _ in _PROVENANCE_REASONS):
                    if prev_prov.get("binding_fingerprint") != curr_prov.get("binding_fingerprint"):
                        reasons.append("binding_changed")
                    elif prev_prov.get("case_provenance_fingerprint") != curr_prov.get("case_provenance_fingerprint"):
                        reasons.append("provenance_changed")
        if reasons:
            invalidated[name] = sorted(set(reasons))
            ordered_axes = [axis for axis in INVALIDATION_AXES if axis in axes]
            case_axes[name] = ordered_axes
            aggregate_axes.update(ordered_axes)
        else:
            valid.append(name)

    ordered_aggregate_axes = [axis for axis in INVALIDATION_AXES if axis in aggregate_axes]
    stale_refused = bool(invalidated or suite_invalidations)
    return {
        "suite_invalidations": suite_invalidations,
        "valid_cases": valid,
        "reusable_cases": list(valid),
        "invalidated_cases": invalidated,
        "invalidated_axes": ordered_aggregate_axes,
        "case_invalidated_axes": case_axes,
        "stale_reuse_refused": stale_refused,
        "all_valid": not stale_refused,
    }


def assert_no_stale_reuse(previous_report, current_report, *, case_name=None, error_cls=ValueError):
    """Fail closed when attempting to reuse stale proof evidence across changed axes."""
    diff = invalidated_cases(previous_report, current_report, error_cls=error_cls)
    if case_name is None:
        if not diff["all_valid"]:
            axes = ", ".join(diff["invalidated_axes"]) or "suite"
            cases = ", ".join(sorted(diff["invalidated_cases"])) or "suite-level"
            raise error_cls(
                f"refused stale evidence reuse: invalidated axes=[{axes}] cases=[{cases}]"
            )
        return diff
    if case_name not in diff["reusable_cases"]:
        reasons = diff["invalidated_cases"].get(case_name, diff["suite_invalidations"])
        axes = diff["case_invalidated_axes"].get(case_name, diff["invalidated_axes"])
        raise error_cls(
            f"refused stale evidence reuse for case {case_name!r}: "
            f"axes={axes} reasons={reasons}"
        )
    return diff


__all__ = [
    "CANONICAL_ID_RE",
    "HEX64_RE",
    "INVALIDATION_AXES",
    "REASON_TO_AXIS",
    "assert_build_directory_path",
    "assert_no_stale_reuse",
    "collect_git_provenance",
    "extract_case_provenance",
    "invalidated_cases",
    "is_canonical_id",
    "is_hex64",
    "is_nonempty_text",
    "valid_obligations",
    "valid_source_location",
    "validate_suite_provenance",
]
