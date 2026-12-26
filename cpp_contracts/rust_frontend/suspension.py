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
