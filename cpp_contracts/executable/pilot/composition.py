"""Consume the public #17 composition freshness APIs for the exact source target."""

from cpp_contracts.executable.composition import (
    CompositionError, revalidate_composed, revalidate_interface_composition,
    revalidate_literal_composition,
)
from cpp_contracts.verification import VerificationError

from .check import (
    Target, conditional_boundaries, progress_status, unsupported_boundaries,
)


def _require_target(target):
    if type(target) is not Target:
        raise VerificationError("composition needs an explicit canonical pilot target")
    target.__post_init__()
    return target


def _binding_matches(binding, target):
    return (isinstance(binding, dict)
            and (binding.get("profile_id"), binding.get("target_id")) == (target.profile_id, target.target_id))


def _role_limitation(target):
    if target.role == "stateful-pilot":
        return "scalar composition fixture cannot discharge the stateful gate pilot's source, representation, or contract edge"
    return "scalar integration probe exercises route composition only; it does not satisfy the stateful gate acceptance criterion"


def _composition_result(*, kind, target, current, reason, scope, pending_edges):
    return {
        "kind": kind,
        "outcome": "unproved",
        "current": current,
        "target_id": target.target_id,
        "profile_id": target.profile_id,
        "role": target.role,
        "reason": reason,
        "executable": None,
        "scope": scope,
        "role_limitation": _role_limitation(target),
        "pending_edges": list(pending_edges),
        "unsupported_boundaries": unsupported_boundaries(),
        "conditional_boundaries": conditional_boundaries(),
        "progress": progress_status(),
    }


def check_composition_inputs(report, *, target, **composition_inputs):
    """Revalidate existing scoped components; never create an executable proof.

    The public composition checker invokes the public independent source-operand
    freshness API and checks the retained selected call/model terms and inputs.
    A scalar fixture cannot be renamed to supply a different pilot's source edge.
    """
    target = _require_target(target)
    scope = "currentness of source-operand, selected call and scalar ABI model components only"
    pending_edges = [
        "actual MIR/ELF Compiles and IsBuiltFrom witnesses",
        "actual ordered Objects/CanLink/IsLinked witnesses",
        "source-connected constructed entry and process observation",
    ]
    if not isinstance(report, dict):
        return _composition_result(kind="pilot-composition-input-check", target=target, current=False,
                                   reason="composition report must be a JSON object",
                                   scope=scope, pending_edges=pending_edges)
    components = report.get("components")
    comp_binding = (components.get("source_operand", {}).get("source_binding")
                    if isinstance(components, dict) and isinstance(components.get("source_operand"), dict) else None)
    if not _binding_matches(comp_binding, target):
        return _composition_result(kind="pilot-composition-input-check", target=target, current=False,
                                   reason="composition source relation belongs to another target or profile",
                                   scope=scope, pending_edges=pending_edges)
    if "inputs" in report:
        inputs = report.get("inputs")
        input_binding = inputs.get("source_binding") if isinstance(inputs, dict) else None
        if not _binding_matches(input_binding, target) or input_binding != comp_binding:
            return _composition_result(kind="pilot-composition-input-check", target=target, current=False,
                                       reason="composition inputs source binding disagrees with source operand relation",
                                       scope=scope, pending_edges=pending_edges)
    if report.get("outcome") != "unproved":
        return _composition_result(kind="pilot-composition-input-check", target=target, current=False,
                                   reason="composition report cannot assert a proved or non-unproved outcome",
                                   scope=scope, pending_edges=pending_edges)
    try:
        current = revalidate_composed(report, **composition_inputs)
    except (CompositionError, TypeError, ValueError, KeyError, OSError) as error:
        return _composition_result(kind="pilot-composition-input-check", target=target, current=False,
                                   reason=str(error), scope=scope, pending_edges=pending_edges)
    return _composition_result(kind="pilot-composition-input-check", target=target,
                               current=bool(current.get("current")), reason=current["reason"],
                               scope=scope, pending_edges=pending_edges)


def check_literal_composition_inputs(report, *, target, **literal_inputs):
    """Revalidate #17 literal main/ABI goals bound to the exact canonical pilot target."""
    target = _require_target(target)
    scope = "currentness of source-derived typed literal main goals only; no checked link or binary theorem"
    pending_edges = [
        "checked literal main/ABI goal elaboration and both-kernel discharge",
        "actual ordered Objects/CanLink/IsLinked witnesses",
        "literal MIR/ELF Compiles and IsBuiltFrom witnesses",
    ]
    if not isinstance(report, dict):
        return _composition_result(kind="pilot-literal-composition-input-check", target=target, current=False,
                                   reason="literal composition report must be a JSON object",
                                   scope=scope, pending_edges=pending_edges)
    inputs = report.get("inputs")
    binding = inputs.get("source_binding") if isinstance(inputs, dict) else None
    if not _binding_matches(binding, target):
        return _composition_result(kind="pilot-literal-composition-input-check", target=target, current=False,
                                   reason="literal composition source binding belongs to another target or profile",
                                   scope=scope, pending_edges=pending_edges)
    if (report.get("outcome") != "unproved" or report.get("checked_roots") != []
            or report.get("proof_jobs_run") is not False):
        return _composition_result(kind="pilot-literal-composition-input-check", target=target, current=False,
                                   reason="literal composition report promotes or alters unproved goal status",
                                   scope=scope, pending_edges=pending_edges)
    try:
        current = revalidate_literal_composition(report, **literal_inputs)
    except (CompositionError, TypeError, ValueError, KeyError, OSError) as error:
        return _composition_result(kind="pilot-literal-composition-input-check", target=target, current=False,
                                   reason=str(error), scope=scope, pending_edges=pending_edges)
    return _composition_result(kind="pilot-literal-composition-input-check", target=target,
                               current=bool(current.get("current")), reason=current["reason"],
                               scope=scope, pending_edges=pending_edges)


def check_interface_composition_inputs(report, *, target, **interface_inputs):
    """Revalidate #17 native interface preparation bound to the exact canonical pilot target."""
    target = _require_target(target)
    scope = "currentness of scoped Program/Object/ABI/historical-source interface preparation only; bridge unchecked"
    pending_edges = [
        "checked typed interface/ABI bridge elaboration and both-kernel discharge",
        "Origin/HasCrate/HasCompiled/IsCode/IsPiece witnesses",
        "closed CanLink/IsLinked and literal Compiles/IsBuiltFrom witnesses",
    ]
    if not isinstance(report, dict):
        return _composition_result(kind="pilot-interface-composition-input-check", target=target, current=False,
                                   reason="interface composition report must be a JSON object",
                                   scope=scope, pending_edges=pending_edges)
    inputs = report.get("inputs")
    selected = inputs.get("selected") if isinstance(inputs, dict) else None
    historical = inputs.get("historical_source_component") if isinstance(inputs, dict) else None
    selected_binding = selected.get("source_binding") if isinstance(selected, dict) else None
    historical_binding = historical.get("source_binding") if isinstance(historical, dict) else None
    if not _binding_matches(selected_binding, target):
        return _composition_result(kind="pilot-interface-composition-input-check", target=target, current=False,
                                   reason="interface composition source binding belongs to another target or profile",
                                   scope=scope, pending_edges=pending_edges)
    if not _binding_matches(historical_binding, target) or historical_binding != selected_binding:
        return _composition_result(kind="pilot-interface-composition-input-check", target=target, current=False,
                                   reason="interface composition historical source binding disagrees with selected binding",
                                   scope=scope, pending_edges=pending_edges)
    if (report.get("outcome") != "unproved" or report.get("checked_bridge_roots") != []
            or report.get("proof_jobs_run") is not False):
        return _composition_result(kind="pilot-interface-composition-input-check", target=target, current=False,
                                   reason="interface composition report promotes or alters unproved bridge status",
                                   scope=scope, pending_edges=pending_edges)
    try:
        current = revalidate_interface_composition(report, **interface_inputs)
    except (CompositionError, TypeError, ValueError, KeyError, OSError) as error:
        return _composition_result(kind="pilot-interface-composition-input-check", target=target, current=False,
                                   reason=str(error), scope=scope, pending_edges=pending_edges)
    return _composition_result(kind="pilot-interface-composition-input-check", target=target,
                               current=bool(current.get("current")), reason=current["reason"],
                               scope=scope, pending_edges=pending_edges)
