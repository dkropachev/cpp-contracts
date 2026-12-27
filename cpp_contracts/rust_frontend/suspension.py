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


def _pin_path(graph, state, repoll):
    """The Pin entering this poll comes from this suspension's saved field."""
    pc = state["poll_entry"]
    seen = set()
    while graph[pc]["kind"] == "goto" and pc not in seen:
        seen.add(pc)
        pc, = graph[pc]["successors"]
    block = graph[pc]
    pin = block.get("saved_pin")
    if (not pin or block["kind"] != "call" or block["cleanup"]
            or pin["variant"] != state["variant"] or pin["type"] != repoll["future_type"]
            or block["normal"] not in block["successors"]
            or not pin["path"] or pin["path"][-1] != repoll["block"]
            or type(pin["needs_drop"]) is not bool):
        raise ValueError("poll does not pin the selected saved field")
    target = block["normal"]
    for step in pin["path"]:
        if step != target or graph[step]["cleanup"]:
            raise ValueError("invalid saved pin path")
        if step != repoll["block"]:
            if graph[step]["kind"] != "goto":
                raise ValueError("intervening operation before poll")
            target, = graph[step]["successors"]
    return dict(pin, block=pc)


def _drop_path(graph, state, pin):
    """Check all normal field drops through cancellation return."""
    pc = state["drop_entry"]
    seen, fields, drops = set(), set(), []
    while pc not in seen:
        seen.add(pc)
        block = graph[pc]
        if block["cleanup"]:
            break
        if block["kind"] == "goto":
            pc, = block["successors"]
        elif block["kind"] == "drop":
            # Captures and variant fields have independent index spaces.
            key = "capture" if "capture" in block else "field"
            if key not in block:
                raise ValueError("cancellation drops an unrecognized place")
            index = block[key]
            if (block["local"] != 1 or (key, index) in fields
                    or (key == "field" and block["variant"] != state["variant"])
                    or (key == "capture" and ("variant" in block or "field" in block))
                    or block.get("normal") not in block["successors"]):
                raise ValueError("unknown or repeated cancellation field")
            fields.add((key, index))
            drops.append({key: index, "type": block["drop_type"], "block": pc})
            pc = block["normal"]
        elif block["kind"] == "return":
            selected = [d for d in drops if d.get("field") == pin["field"]]
            if pin["needs_drop"]:
                if len(selected) != 1 or selected[0]["type"] != pin["type"]:
                    raise ValueError("cancellation must drop the pinned future exactly once")
            elif selected:
                raise ValueError("unexpected destructor for the pinned future")
            return drops
        else:
            break
    raise ValueError("no direct cancellation return")


def check_await_paths(frame):
    """Link each await to its pending return, repoll, and cancellation drop.

    Only direct, unbranched paths are supported. The compiler can reveal
    an opaque type during lowering, so compare types within each stage.
    """
    return _await_paths(frame, direct_drop=True)


def _await_paths(frame, *, direct_drop):
    """With conditional glue, defer every drop check to the ownership interpreter."""
    from ..shared.schema import canonical_digest

    def first(graph, start, end):
        seen = set()
        index = start
        while index not in seen and index is not None:
            seen.add(index)
            block = graph[index]
            if block["cleanup"]:
                break
            if block["kind"] in end:
                return block
            if block["kind"] == "goto":
                index, = block["successors"]
            elif block["kind"] in ("call", "imaginary", "drop"):
                index = block["normal"]
            else:
                break
        raise ValueError("no direct path to " + "/".join(sorted(end)))

    def pending(graph, poll):
        switch = graph[poll["normal"]]
        if switch["kind"] != "switch" or poll["normal"] not in poll["successors"]:
            raise ValueError("poll has no immediate result switch")
        arms = {case["value"]: case["target"] for case in switch["cases"]}
        cases = poll["poll_cases"]
        wait, done = cases["pending"], cases["ready"]
        if wait["target"] == done["target"] or wait["tag"] == done["tag"]:
            raise ValueError("pending and ready paths coincide")
        for case in (wait, done):
            if arms.get(case["tag"], switch["otherwise"]) != case["target"]:
                raise ValueError("poll variant differs from result switch")
        return wait["target"]

    report = {"status": "unsupported", "states": [], "frame_fingerprint": canonical_digest(frame)}
    try:
        links = link_states(frame)
        if links["status"] != "linked" or not links["states"]:
            raise ValueError("no linked suspensions")
        promoted, lowered = frame["blocks"], frame["poll_blocks"]
        saved = {s["index"]: s["type"] for s in frame["saved"]}
        observations = []
        for state in links["states"]:
            poll = first(promoted, state["resume"], {"poll"})
            suspend = first(promoted, pending(promoted, poll), {"suspend"})
            if suspend["block"] != state["suspend"]:
                raise ValueError("repoll yields a different state")
            original = poll["future_type"]
            if original not in (saved[s] for s in state["saved"]):
                raise ValueError("polled type is absent from saved fields")
            repoll = first(lowered, state["poll_entry"], {"poll"})
            pin = _pin_path(lowered, state, repoll)
            if pin["needs_drop"]:
                cancel = first(promoted, state["cancel"], {"drop"})
                if cancel["drop_type"] != original:
                    raise ValueError("cancellation drops a different type")
            returned = first(lowered, pending(lowered, repoll), {"return"})
            if (returned["result_variant"] != "Pending" or returned["saved_variant"] != state["variant"]
                    or poll["source"] != repoll["source"] or poll["def_hash"] != repoll["def_hash"]):
                raise ValueError("generated poll does not restore its suspension")
            drops = _drop_path(frame["drop_blocks"], state, pin) if direct_drop else []
            drop = next((d["block"] for d in drops if d.get("field") == pin["field"]), None)
            observations.append({
                "variant": state["variant"], "poll": poll["block"], "repoll": repoll["block"],
                "future_type": original, "lowered_type": repoll["future_type"],
                "pending_return": returned["block"], "drop": drop, "field": pin["field"],
                "pin": pin, "cancellation": drops,
            })
    except (IndexError, KeyError, TypeError, ValueError) as error:
        return dict(report, reason=str(error))
    return dict(report, status="checked" if direct_drop else "linked", states=observations)


def trace_poll_paths(frame, *, budget=4096):
    """Trace symbolic origins from entry to return, suspension or first backedge.

    Promoted drops are conditional until drop elaboration. Record their
    locations without assuming they run. Calls and unknown values are opaque.
    This check does not establish invariants across repeated polls.
    """
    from .effects import trace_effects
    from ..shared.schema import canonical_digest

    unsupported = {"status": "unsupported", "paths": [], "frame_fingerprint": canonical_digest(frame)}
    try:
        if link_states(frame)["status"] != "linked":
            return unsupported
        blocks = []
        for source in frame["blocks"]:
            block = source.copy()
            blocks.append(block)
            if block["cleanup"]:
                continue
            facts = source["facts"]
            def origin(expr, role, index):
                return expr if expr is not None else {"opaque": (source["block"], role, index)}

            block["statements"] = [
                dict(stmt, value=origin(stmt["value"], "assignment", i)) if "dest" in stmt else stmt
                for i, stmt in enumerate(facts["assignments"])
            ]
            kind = block["kind"]
            if kind in ("call", "poll"):
                dest, = facts["dest"]
                args = [origin(arg, "argument", i) for i, arg in enumerate(facts["args"])]
                block.update(dest=dest, args=args, crate=facts["crate"])
            elif kind == "switch":
                block.update(discr=facts["discr"], boolean=facts["boolean"], integer=facts.get("integer"))
            elif kind == "imaginary":
                block.update(kind="goto", successors=[block["normal"]])
            elif kind == "drop":
                block.update(kind="promoted-drop")
            elif kind == "suspend":
                block.update(successors=[])
        data = trace_effects({"arguments": 2, "blocks": blocks}, budget=budget, stop_at_backedge=True)
        return dict(data, frame_fingerprint=unsupported["frame_fingerprint"])
    except (KeyError, ValueError, TypeError, IndexError):
        return unsupported
