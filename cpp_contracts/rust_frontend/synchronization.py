"""Finite program-order checks on the normal edges of compiler MIR."""

from collections import deque

from ..shared.schema import canonical_digest


def check_order(blocks, sequence, *, persistent=False):
    """Every reachable final event requires its prefix since the previous one.

    Check a regular safety property on all paths, including backedges. Each
    matching first event starts a fresh prefix. A persistent prefix
    can authorize multiple final events, such as a scan after publication. The last event must occur
    somewhere, but is not required on every path. This check does not infer
    guard identity, successful acquisition, visibility or eventual execution.
    """
    if (not isinstance(sequence, (list, tuple)) or not sequence or len(set(sequence)) != len(sequence)
            or any(not isinstance(label, str) or not label for label in sequence)):
        raise ValueError("expected distinct nonempty event names")

    sequence = tuple(sequence)

    def result(status, reason=None, path=None):
        return {"status": status, "persistent": persistent, "sequence": list(sequence), "reason": reason,
                "path": path, "graph_fingerprint": canonical_digest(blocks)}

    if not blocks or blocks[0]["cleanup"]:
        return result("unsupported", "missing entry graph")
    for i, block in enumerate(blocks):
        edges = block["successors"]
        if (i != block["block"] or any(type(b) is not int or not 0 <= b < len(blocks) for b in edges)
                or (block.get("normal") is not None and block["normal"] not in edges)):
            return result("unsupported", "malformed compiler graph")

    entry = (0, 0)
    parents = {entry: None}
    queue = deque([entry])
    observed = False
    while queue:
        node = queue.popleft()
        index, matched = node
        block = blocks[index]
        event = block.get("event")
        if "callee" in block and "call:" + block["callee"] in sequence:
            event = "call:" + block["callee"]
        if block["kind"] == "return":
            event = "return"
        if event == sequence[-1]:
            if matched != len(sequence) - 1:
                path = []
                while node is not None:
                    path.append(node[0])
                    node = parents[node]
                return result("out-of-order", "missing " + sequence[matched], path[::-1])
            observed = True
            if not persistent:
                matched = 0
        elif event == sequence[0]:
            matched = 1
        elif event == sequence[matched]:
            matched += 1
        edges = block["successors"]
        if "normal" in block:
            edges = [] if block["normal"] is None else [block["normal"]]
        for successor in edges:
            target = (successor, matched)
            if not blocks[successor]["cleanup"] and target not in parents:
                parents[target] = node
                queue.append(target)
    if not observed:
        return result("missing", "no reachable " + sequence[-1])
    return result("checked")
