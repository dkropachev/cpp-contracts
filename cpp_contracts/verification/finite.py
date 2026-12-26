"""Exhaustive inductive safety checks for explicitly finite transition systems."""

from collections import deque


def check_invariant(initial, successors, violation, *, limit):
    """Explore the reachable closure or return a shortest path to a bad state.

    States must be immutable and hashable. The caller supplies a total
    transition relation and a predicate returning a reason or None. A
    state budget bounds resources, never the number of modeled steps.
    """
    if type(limit) is not int or limit < 1:
        raise ValueError("expected a positive state budget")
    todo = deque([initial])
    parents = {initial: None}
    edges = []
    while todo:
        state = todo.popleft()
        reason = violation(state)
        if reason is not None:
            path = []
            node = state
            while parents[node] is not None:
                source, event = parents[node]
                path.append((source, event, node))
                node = source
            return {"status": "violated", "initial": initial, "reason": reason, "trace": path[::-1]}
        for event, target in successors(state):
            if target not in parents:
                if len(parents) >= limit:
                    return {"status": "unsupported", "reason": "state budget exhausted"}
                parents[target] = (state, event)
                todo.append(target)
            edges.append((state, event, target))
    return {"status": "closed", "initial": initial, "states": list(parents), "transitions": edges}


def _reachable(starts, edges):
    parents = dict.fromkeys(starts)
    todo = deque(parents)
    while todo:
        source = todo.popleft()
        for edge in edges[source]:
            target = edge[2]
            if target not in parents:
                parents[target] = edge
                todo.append(target)
    return parents


def _path(parents, end):
    path = []
    while parents[end] is not None:
        edge = parents[end]
        path.append(edge)
        end = edge[0]
    return path[::-1]


def _fair_components(starts, edges, justice):
    """Yield cyclic components with a recurrent edge for every justice set."""
    reverse = {s: [] for s in edges}
    for source, outgoing in edges.items():
        for _, event, target in outgoing:
            reverse[target].append((target, event, source))
    seen = set()
    for start in starts:
        if start in seen:
            continue
        forward = _reachable([start], edges)
        backward = _reachable([start], reverse)
        component = forward.keys() & backward.keys()
        seen.update(component)
        internal = [edge for s in forward if s in component for edge in edges[s] if edge[2] in component]
        if not internal:
            continue
        witnesses = [next((e for e in internal if test(*e)), None) for test in justice.values()]
        if None not in witnesses:
            yield start, backward, witnesses or [internal[0]]


def check_leads_to(closure, trigger, target, justice):
    """Check G(trigger -> F target) over fair infinite paths of a closed model.

    Each named justice predicate must hold on infinitely many edges. A fair
    violating suffix exists iff a trigger can reach a cyclic component
    outside the target that contains an edge for each predicate. A walk
    through these edges can be repeated forever. Reject dead ends and
    premises that rule out every continuation from any reachable state.
    """
    if closure["status"] != "closed":
        return {"status": "unsupported", "reason": "incomplete state space"}
    edges = {s: [] for s in closure["states"]}
    for edge in closure["transitions"]:
        edges[edge[0]].append(edge)
    initial = _reachable([closure["initial"]], edges)
    if initial.keys() != edges.keys() or not all(edges.values()):
        return {"status": "unsupported", "reason": "expected a reachable total transition system"}
    viable = set()
    for _, backward, _ in _fair_components(initial, edges, justice):
        viable.update(backward)
    if viable != initial.keys():
        return {"status": "unsupported", "reason": "premises exclude all continuations from a state"}
    triggers = [s for s in initial if trigger(s)]
    if not triggers:
        return {"status": "unsupported", "reason": "trigger is unreachable"}
    outside = {s: [e for e in edges[s] if not target(e[2])] for s in edges if not target(s)}
    pending = _reachable((s for s in triggers if s in outside), outside)
    report = {"justice": list(justice), "triggers": len(triggers), "pending": len(pending)}
    for start, _, witnesses in _fair_components(pending, outside, justice):
        cycle = []
        current = start
        for edge in witnesses:
            cycle.extend(_path(_reachable([current], outside), edge[0]))
            cycle.append(edge)
            current = edge[2]
        cycle.extend(_path(_reachable([current], outside), start))
        suffix = _path(pending, start)
        origin = suffix[0][0] if suffix else start
        return dict(report, status="violated", prefix=_path(initial, origin), trigger=origin,
                    suffix=suffix, cycle=cycle)
    return dict(report, status="checked")
