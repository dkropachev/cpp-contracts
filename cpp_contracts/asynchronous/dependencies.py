"""Dependency and unsupported-scheduling propagation checks for async closures.

Directly enforces Issue #11 Acceptance Criterion 3:
- Unsupported scheduling/runtime behavior (including captured unsupported
  coroutines) propagates to callers.
- Incomplete/missing/unavailable runtime dependencies propagate to callers.
- No internal dependency may ever be discharged as an axiom.
"""

from collections import deque

from cpp_contracts.ir.schema import IRError

INCOMPLETE_DEPENDENCY_STATUSES = frozenset({
    "incomplete",
    "missing",
    "assumption-required",
    "definition-unavailable",
})
UNSUPPORTED_DEPENDENCY_STATUSES = frozenset({
    "unsupported",
    "unsupported-scheduling",
    "unsupported-runtime",
})


def classify_closure_propagation(profile, function_id, *, coroutine_evidence=()):
    """Audit transitive dependency propagation for ``function_id`` in ``profile``.

    Walks ``function["dependencies"]`` transitively across ``profile["functions"]``
    and ``profile.get("supporting_definitions", [])``, checks ``coroutine_evidence``
    for unsupported coroutine entries, rejects any ``used_as_axiom=True`` edge,
    and verifies that the entry's declared ``closure_status`` did not drop an
    incomplete or unsupported transitive dependency.
    """
    if not isinstance(profile, dict) or not isinstance(profile.get("functions"), list):
        raise IRError("dependency propagation check requires an extracted profile")
    by_id = {}
    for collection in (
        profile.get("functions", []),
        profile.get("supporting_definitions", []),
        profile.get("native_lifecycle_definitions", []),
    ):
        for item in collection:
            by_id[item["id"]] = item
    root = by_id.get(function_id)
    if root is None:
        raise IRError("unknown canonical function identity: " + str(function_id))

    unsupported_coroutines = {
        item["function"]
        for item in coroutine_evidence
        if isinstance(item, dict) and item.get("status") == "unsupported"
    }

    incomplete = {}
    unsupported = {}
    unsupported_scheduling = {}
    visited = {function_id}
    queue = deque([(function_id, [function_id])])

    def _record_scheduling(node_id, node, node_path):
        constructs = node.get("unsupported_scheduling", ()) if isinstance(node, dict) else ()
        if not isinstance(constructs, (list, tuple)):
            raise IRError("unsupported_scheduling must be a list or tuple of nonempty strings")
        cleaned = []
        for item in constructs:
            if type(item) is not str or not item.strip():
                raise IRError("unsupported_scheduling entries must be nonempty strings")
            cleaned.append(item.strip())
        if cleaned:
            unsupported_scheduling.setdefault(node_id, {"constructs": cleaned, "path": node_path})
            unsupported.setdefault(node_id, node_path)

    _record_scheduling(function_id, root, [function_id])
    if root.get("extraction_status") in UNSUPPORTED_DEPENDENCY_STATUSES or function_id in unsupported_coroutines:
        unsupported.setdefault(function_id, [function_id])
    elif root.get("extraction_status") == "incomplete":
        incomplete[function_id] = [function_id]

    while queue:
        current_id, path = queue.popleft()
        current = by_id.get(current_id)
        if current is None:
            continue
        dependencies = current.get("dependencies", [])
        if not isinstance(dependencies, list):
            raise IRError("function dependencies must be a list")
        for dep in dependencies:
            if not isinstance(dep, dict) or not isinstance(dep.get("target"), str) or not dep["target"]:
                raise IRError("invalid dependency descriptor in async closure")
            if dep.get("used_as_axiom") is True:
                raise IRError(
                    "internal or external async dependency cannot be used as an axiom: "
                    + dep["target"]
                )
            target_id = dep["target"]
            next_path = [*path, target_id]
            dep_status = dep.get("status")
            target = by_id.get(target_id)

            if target is not None:
                _record_scheduling(target_id, target, next_path)
            dep_constructs = dep.get("unsupported_scheduling", ())
            if dep_constructs:
                if not isinstance(dep_constructs, (list, tuple)) or any(
                    type(item) is not str or not item.strip() for item in dep_constructs
                ):
                    raise IRError("dependency unsupported_scheduling must be nonempty strings")
                unsupported_scheduling.setdefault(
                    target_id,
                    {"constructs": [item.strip() for item in dep_constructs], "path": next_path},
                )

            if (
                dep_status in UNSUPPORTED_DEPENDENCY_STATUSES
                or target_id in unsupported_coroutines
                or target_id in unsupported_scheduling
                or (target is not None and (
                    target.get("extraction_status") in UNSUPPORTED_DEPENDENCY_STATUSES
                    or target.get("closure_status") in UNSUPPORTED_DEPENDENCY_STATUSES
                ))
            ):
                unsupported.setdefault(target_id, next_path)
            elif (
                dep_status in INCOMPLETE_DEPENDENCY_STATUSES
                or target is None
                or target.get("extraction_status") == "incomplete"
                or target.get("closure_status") == "incomplete"
            ):
                incomplete.setdefault(target_id, next_path)

            if target is not None and target_id not in visited:
                visited.add(target_id)
                queue.append((target_id, next_path))

    if unsupported:
        effective = "unsupported"
    elif incomplete:
        effective = "incomplete"
    else:
        effective = root.get("closure_status", "incomplete")

    declared = root.get("closure_status")
    if declared not in {"extracted", "incomplete", "unsupported"}:
        raise IRError("invalid declared closure_status: " + str(declared))
    if declared == "extracted" and effective != "extracted":
        raise IRError(
            f"closure_status='extracted' failed to propagate {effective} dependencies to {function_id}"
        )
    if declared == "incomplete" and effective == "unsupported":
        raise IRError(
            f"closure_status='incomplete' failed to propagate unsupported dependencies to {function_id}"
        )

    return {
        "effective_closure_status": effective,
        "declared_closure_status": declared,
        "incomplete_dependencies": sorted(incomplete),
        "unsupported_dependencies": sorted(unsupported),
        "unsupported_scheduling": {
            key: unsupported_scheduling[key] for key in sorted(unsupported_scheduling)
        },
        "propagation_paths": {
            "incomplete": {key: incomplete[key] for key in sorted(incomplete)},
            "unsupported": {key: unsupported[key] for key in sorted(unsupported)},
        },
        "axioms_present": False,
    }


def propagate_async_statuses(profile, *, coroutine_evidence=()):
    """Audit transitive dependency propagation for every function in ``profile``."""
    if not isinstance(profile, dict) or not isinstance(profile.get("functions"), list):
        raise IRError("propagate_async_statuses requires an extracted profile")
    results = {}
    for function in profile["functions"]:
        fn_id = function["id"]
        results[fn_id] = classify_closure_propagation(
            profile, fn_id, coroutine_evidence=coroutine_evidence
        )
    return results


__all__ = [
    "INCOMPLETE_DEPENDENCY_STATUSES",
    "UNSUPPORTED_DEPENDENCY_STATUSES",
    "classify_closure_propagation",
    "propagate_async_statuses",
]
