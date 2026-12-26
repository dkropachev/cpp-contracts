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
