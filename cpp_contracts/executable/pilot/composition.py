"""Consume the public composition freshness API for the exact source target."""

from cpp_contracts.executable.composition import revalidate_composed
from cpp_contracts.verification import VerificationError

from .check import Target


def check_composition_inputs(report, *, target, **composition_inputs):
    """Revalidate existing scoped components; never create an executable proof.

    The public composition checker invokes the public independent source-operand
    freshness API and checks the retained selected call/model terms and inputs.
    A scalar fixture cannot be renamed to supply a different pilot's source edge.
    """
    if type(target) is not Target:
        raise VerificationError("composition needs an explicit canonical pilot target")
    binding = report.get("components", {}).get("source_operand", {}).get("source_binding", {})
    if (binding.get("profile_id"), binding.get("target_id")) != (target.profile_id, target.target_id):
        return {"kind": "pilot-composition-input-check", "outcome": "unproved", "current": False,
                "target_id": target.target_id, "profile_id": target.profile_id, "executable": None,
                "reason": "composition source relation belongs to another target or profile"}
    current = revalidate_composed(report, **composition_inputs)
    return {"kind": "pilot-composition-input-check", "outcome": "unproved", "current": current["current"],
            "target_id": target.target_id, "profile_id": target.profile_id,
            "reason": current["reason"], "executable": None,
            "scope": "currentness of source-operand, selected call and scalar ABI model components only",
            "pending_edges": ["actual MIR/ELF Compiles and IsBuiltFrom witnesses",
                              "actual ordered Objects/CanLink/IsLinked witnesses",
                              "source-connected constructed entry and process observation"]}
