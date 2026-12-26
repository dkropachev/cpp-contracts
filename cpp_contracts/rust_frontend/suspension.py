"""Relate promoted MIR yields to the compiler's poll and cleanup dispatch."""


def _dispatch(blocks):
    if not blocks or blocks[0]["kind"] != "switch":
        return {}
    switch = blocks[0]
    return {case["value"]: case["target"] for case in switch["cases"]}


def link_states(frame):
    """Index compiler state, without claiming a proof of the transition bodies."""
    def unsupported(reason):
        return {"status": "unsupported", "reason": reason, "states": []}

    for key in ("blocks", "poll_blocks", "drop_blocks"):
        graph = frame.get(key)
        if not graph:
            return unsupported(f"missing {key} graph")
        for i, block in enumerate(graph):
            if block["block"] != i or any(n < 0 or n >= len(graph) for n in block["successors"]):
                return unsupported(f"invalid {key} graph")
            if block["kind"] == "switch":
                targets = [c["target"] for c in block["cases"]] + [block["otherwise"]]
                if targets != block["successors"]:
                    return unsupported("switch differs from compiler successors")
    poll = _dispatch(frame["poll_blocks"])
    drop = _dispatch(frame["drop_blocks"])
    yields = [b for b in frame["blocks"] if b["kind"] == "suspend"]
    # rustc assigns the first three discriminants to unresumed, returned
    # and poisoned states. Only later variants describe suspension points.
    variants = frame.get("variants", [])
    if len(variants) != len(yields) + 3:
        return unsupported("suspension count differs from the saved layout")
    saved = {field["index"] for field in frame["saved"]}
    states = []
    for idx, (block, variant) in enumerate(zip(yields, variants[3:]), 3):
        if (variant["variant"] != idx or variant["source"] != block["source"]
                or not set(variant["fields"]) <= saved):
            return unsupported("suspension differs from saved fields or source")
        if idx not in poll or idx not in drop:
            return unsupported("no distinct poll or drop dispatch for this suspension")
        if block["cancel"] is None or block["successors"] != [block["resume"], block["cancel"]]:
            return unsupported("incomplete resume or cancellation edge")
        states.append({
            "variant": idx, "suspend": block["block"], "resume": block["resume"],
            "cancel": block["cancel"], "saved": variant["fields"],
            "poll_entry": poll[idx], "drop_entry": drop[idx],
        })
    return {"status": "linked", "states": states, "reason": None}


def check_reservations(frame, reserve_hash, consume_hash, *, initial=0):
    """One normal call per successful boolean reservation, across suspensions.

    This checks control flow, including repeated iterations. The reserve
    implementation, identity of its budget and progress are separate claims.
    """
    from collections import deque
    from ..shared.schema import canonical_digest

    if not reserve_hash or not consume_hash or reserve_hash == consume_hash or initial not in (0, 1):
        raise ValueError("expected distinct callees and zero or one initial permit")
    graph = frame["blocks"]
    grants, uses = set(), set()

    def result(status, reason=None, path=None):
        return dict(status=status, reason=reason, path=path, initial=initial,
                    reserve=reserve_hash, consume=consume_hash, graph=canonical_digest(graph),
                    grants=sorted(grants), uses=sorted(uses))

    if link_states(frame)["status"] != "linked":
        return result("unsupported", "missing suspension correspondence")
    todo = deque([(0, initial)])
    parents = {(0, initial): None}
    while todo:
        node = todo.popleft()
        index, credit = node
        block = graph[index]
        callee = block.get("def_hash")
        if callee == reserve_hash:
            test = block.get("tested_result")
            target = block.get("normal")
            if not test or target not in block["successors"] or graph[target]["kind"] != "switch":
                return result("unsupported", "reservation must branch on the returned boolean")
            switch = graph[target]
            arms = {c["value"]: c["target"] for c in switch["cases"]}
            if any(test[key] != arms.get(bit, switch["otherwise"])
                   for bit, key in enumerate(("false", "true"))):
                return result("unsupported", "inconsistent result switch")
            grants.add(index)
            edges = [(test["true"], 1), (test["false"], 0)]
        else:
            if callee == consume_hash:
                uses.add(index)
                if not credit:
                    path = []
                    while node is not None:
                        path.append(node[0])
                        node = parents[node]
                    return result("unreserved", "call without a reservation", path[::-1])
                credit = 0
            targets = block["successors"]
            if block["kind"] == "suspend":
                targets = [block["resume"]]
            elif "normal" in block:
                targets = [] if block["normal"] is None else [block["normal"]]
            edges = [(target, credit) for target in targets]
        for target in edges:
            if not graph[target[0]]["cleanup"] and target not in parents:
                parents[target] = node
                todo.append(target)
    if not grants or not uses:
        return result("missing", "no reachable reservation or use")
    return result("checked")
