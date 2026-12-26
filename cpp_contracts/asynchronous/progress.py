"""Explicit separation of async safety obligations from progress obligations.

Safety obligations (memory safety, ownership/cleanup, guard enforcement) never
entail eventual completion, termination, or continuation dispatch. Progress
claims require explicit scheduling/fairness/delivery/cancellation premises and
separate checked progress evidence. Conversely, user-supplied progress premises
never discharge or upgrade a safety obligation.
"""

from dataclasses import dataclass

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

PROGRESS_OBLIGATIONS = frozenset({
    "eventual-completion",
    "cancellation-termination",
    "continuation-dispatch",
})

PREMISE_CATEGORIES = frozenset({
    "fairness",
    "message_delivery",
    "producer_completion",
    "cancellation_policy",
})

VALID_SAFETY_STATUSES = frozenset({
    "proved",
    "conditional",
    "unproved",
    "violated",
    "incomplete",
    "unsupported",
})

VALID_PROGRESS_STATUSES = frozenset({
    "unproved",
    "incomplete",
    "unsupported",
    "proved",
    "conditional",
})


@dataclass(frozen=True)
class SchedulingPremise:
    """One explicit scheduling/progress premise bound to a known category."""

    category: str
    statement: str
    scope: str = "entry"

    def __post_init__(self):
        if type(self.category) is not str or self.category not in PREMISE_CATEGORIES:
            raise IRError(
                "scheduling premise category must be one of: "
                + ", ".join(sorted(PREMISE_CATEGORIES))
            )
        if type(self.statement) is not str or not self.statement.strip():
            raise IRError("scheduling premise statement must be a nonempty string")
        if type(self.scope) is not str or not self.scope.strip():
            raise IRError("scheduling premise scope must be a nonempty string")

    def to_dict(self):
        return {
            "category": self.category,
            "statement": self.statement,
            "scope": self.scope,
        }

    @classmethod
    def from_dict(cls, value):
        if not isinstance(value, dict) or set(value) != {"category", "statement", "scope"}:
            raise IRError("invalid scheduling premise descriptor")
        return cls(
            category=value["category"],
            statement=value["statement"],
            scope=value["scope"],
        )


@dataclass(frozen=True)
class ProgressSpecification:
    """Explicit progress obligation and its declared scheduling premises."""

    obligation: str = "eventual-completion"
    premises: tuple[SchedulingPremise, ...] = ()

    def __post_init__(self):
        if type(self.obligation) is not str or self.obligation not in PROGRESS_OBLIGATIONS:
            raise IRError(
                "progress obligation must be one of: "
                + ", ".join(sorted(PROGRESS_OBLIGATIONS))
            )
        if type(self.premises) is not tuple or any(
            type(item) is not SchedulingPremise for item in self.premises
        ):
            raise IRError("progress specification premises must be a tuple of SchedulingPremise")
        seen = set()
        for item in self.premises:
            key = (item.category, item.statement.strip(), item.scope.strip())
            if key in seen:
                raise IRError("duplicate scheduling premise in progress specification")
            seen.add(key)

    @property
    def covered_categories(self):
        return tuple(sorted({item.category for item in self.premises}))

    @property
    def missing_categories(self):
        return tuple(sorted(PREMISE_CATEGORIES - {item.category for item in self.premises}))

    def to_dict(self):
        payload = {
            "obligation": self.obligation,
            "premises": [item.to_dict() for item in self.premises],
            "covered_categories": list(self.covered_categories),
            "missing_categories": list(self.missing_categories),
        }
        return {**payload, "fingerprint": digest(payload)}


def normalize_assumptions(progress_assumptions):
    """Validate explicit nonempty, non-duplicate scheduling assumption strings."""
    if isinstance(progress_assumptions, (str, bytes)):
        raise IRError("progress assumptions must be explicit nonempty statements")
    if not isinstance(progress_assumptions, (list, tuple)):
        raise IRError("progress assumptions must be a list or tuple of nonempty statements")
    assumptions = list(progress_assumptions)
    seen = set()
    for value in assumptions:
        if type(value) is not str or not value.strip():
            raise IRError("progress assumptions must be explicit nonempty statements")
        normalized = value.strip()
        if normalized in seen:
            raise IRError("duplicate scheduling/progress assumption: " + normalized)
        seen.add(normalized)
    return assumptions


def progress_report(
    safety_status,
    *,
    progress_spec=None,
    scheduling_assumptions=(),
    checked=False,
    proof_evidence=None,
):
    """Build an explicit progress section strictly separated from safety.

    Even when ``safety_status`` is ``proved`` or ``conditional``, eventual
    completion remains ``unproved`` unless backed by dedicated checked progress
    evidence covering all required scheduling premise categories.
    """
    if type(safety_status) is not str or safety_status not in VALID_SAFETY_STATUSES:
        raise IRError("unknown safety status for async progress separation")
    if progress_spec is not None and type(progress_spec) is not ProgressSpecification:
        raise IRError("progress_spec must be a ProgressSpecification")
    spec = ProgressSpecification() if progress_spec is None else progress_spec
    assumptions = normalize_assumptions(scheduling_assumptions)
    for premise in spec.premises:
        if premise.statement not in assumptions:
            assumptions.append(premise.statement)
    if type(checked) is not bool:
        raise IRError("progress checked flag must be a bool")
    if checked:
        if safety_status not in {"proved", "conditional"}:
            raise IRError("progress cannot be checked when safety is not proved or conditional")
        if spec.missing_categories:
            raise IRError(
                "checked progress requires explicit premises for all categories; missing: "
                + ", ".join(spec.missing_categories)
            )
        if (
            not isinstance(proof_evidence, dict)
            or proof_evidence.get("kind") != "checked-progress-proof"
            or proof_evidence.get("kernels") != ["both"]
            or proof_evidence.get("axioms") != "none"
            or not isinstance(proof_evidence.get("fingerprint"), str)
            or len(proof_evidence["fingerprint"]) != 64
        ):
            raise IRError("checked progress requires validated both-kernel axiom-free progress evidence")
        status = "conditional" if (assumptions or spec.premises) else "proved"
    else:
        if proof_evidence is not None:
            raise IRError("unchecked progress cannot carry checked progress proof evidence")
        status = safety_status if safety_status in {"incomplete", "unsupported"} else "unproved"
    result = {
        "status": status,
        "obligation": spec.obligation,
        "scheduling_assumptions": assumptions,
        "premises": [item.to_dict() for item in spec.premises],
        "covered_premise_categories": list(spec.covered_categories),
        "missing_premise_categories": list(spec.missing_categories),
        "checked": checked,
        "discharged_by_safety": False,
        "inferred_from_safety": False,
        "safety_upgraded_by_progress_assumptions": False,
    }
    if proof_evidence is not None:
        result["proof_evidence"] = dict(proof_evidence)
    return result


def validate_safety_progress_separation(report):
    """Reject any async report that conflates safety with progress or upgrades safety.

    Enforces Issue #11 Deliverable 4 and Acceptance Criterion 4:
    - Reports must state scheduling/progress assumptions explicitly.
    - Reports must never infer eventual completion from safety alone.
    - Progress/scheduling assumptions must never leak into safety external
      assumptions or upgrade an incomplete/unsupported/unproved safety status.
    - No internal dependency may be used as an axiom.
    """
    if not isinstance(report, dict):
        raise IRError("async report must be a dict")
    progress = report.get("progress")
    if not isinstance(progress, dict):
        raise IRError("async report is missing an explicit progress section")
    if progress.get("discharged_by_safety") is not False:
        raise IRError("progress report must explicitly record discharged_by_safety=False")
    if progress.get("inferred_from_safety") is not False:
        raise IRError("progress report must explicitly record inferred_from_safety=False")
    if progress.get("safety_upgraded_by_progress_assumptions") is True:
        raise IRError("progress assumptions cannot upgrade safety status")
    checked = progress.get("checked")
    if type(checked) is not bool:
        raise IRError("progress checked indicator must be a bool")
    progress_status = progress.get("status")
    if type(progress_status) is not str or progress_status not in VALID_PROGRESS_STATUSES:
        raise IRError("progress status is missing or invalid")
    if progress_status in {"proved", "conditional"} and not checked:
        raise IRError("eventual completion cannot be proved or conditional without checked progress evidence")
    assumptions = progress.get("scheduling_assumptions")
    if assumptions is None:
        raise IRError("progress report must explicitly list scheduling_assumptions")
    normalized_assumptions = normalize_assumptions(assumptions)
    premises = progress.get("premises", [])
    if not isinstance(premises, list):
        raise IRError("progress premises must be a list")
    parsed_premises = tuple(SchedulingPremise.from_dict(item) for item in premises)
    expected_missing = sorted(PREMISE_CATEGORIES - {item.category for item in parsed_premises})
    if "missing_premise_categories" in progress and progress["missing_premise_categories"] != expected_missing:
        raise IRError("progress missing_premise_categories does not match declared premises")
    if checked:
        if expected_missing:
            raise IRError("checked progress cannot have missing scheduling premise categories")
        evidence = progress.get("proof_evidence")
        if (
            not isinstance(evidence, dict)
            or evidence.get("kind") != "checked-progress-proof"
            or evidence.get("kernels") != ["both"]
            or evidence.get("axioms") != "none"
        ):
            raise IRError("checked progress lacks valid both-kernel axiom-free proof evidence")

    safety = report.get("safety")
    if safety is not None:
        if not isinstance(safety, dict):
            raise IRError("async report safety section must be a dict")
        safety_status = safety.get("status")
        if type(safety_status) is not str or safety_status not in VALID_SAFETY_STATUSES:
            raise IRError("async report safety status is missing or invalid")
        if checked and safety_status not in {"proved", "conditional"}:
            raise IRError("progress cannot be checked when safety is not proved or conditional")
        if safety_status in {"incomplete", "unsupported"} and progress_status in {"proved", "conditional"}:
            raise IRError("incomplete or unsupported safety cannot produce proved progress")
        if safety_status in {"incomplete", "unsupported"} and progress_status != safety_status:
            raise IRError("incomplete or unsupported closure status must propagate to progress status")
        external = safety.get("external_assumptions", [])
        if not isinstance(external, list):
            raise IRError("safety external_assumptions must be a list")
        assumption_set = set(normalized_assumptions) | {item.statement for item in parsed_premises}
        leaked = assumption_set & set(external)
        if leaked:
            raise IRError(
                "scheduling/progress assumptions cannot appear as safety external assumptions: "
                + ", ".join(sorted(leaked))
            )
        dependencies = safety.get("dependencies", [])
        if not isinstance(dependencies, list):
            raise IRError("safety dependencies must be a list")
        if any(isinstance(dep, dict) and dep.get("used_as_axiom") is True for dep in dependencies):
            raise IRError("internal dependency cannot be used as an axiom")
        if safety_status in {"proved", "conditional"} and any(
            isinstance(dep, dict) and dep.get("status") in {"incomplete", "unsupported", "missing", "assumption-required"}
            for dep in dependencies
        ):
            raise IRError("incomplete or unsupported dependency cannot yield proved safety")
    return report


__all__ = [
    "PREMISE_CATEGORIES",
    "PROGRESS_OBLIGATIONS",
    "ProgressSpecification",
    "SchedulingPremise",
    "VALID_PROGRESS_STATUSES",
    "VALID_SAFETY_STATUSES",
    "normalize_assumptions",
    "progress_report",
    "validate_safety_progress_separation",
]
