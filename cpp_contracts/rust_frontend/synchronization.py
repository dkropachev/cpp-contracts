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


def publication_pair(left, right):
    """Check the two-location publication idiom under explicit fence rules.

    Each side supplies (compiler graph, publish event, observe event).
    Analyze one traversal per side, starting with both locations empty.
    A stale read of the opposite location is coherence-ordered before
    that location's publication. With SC fences bracketing these events
    this forces the reader's fence before the publisher's fence.
    """
    from itertools import product

    report = {
        "scope": "two one-way publications and observations on separate locations",
        "source_correspondence": "unproved", "status": "unsupported", "sides": [],
        "premises": [
            "Each publication initializes a different empty location once and is never reset.",
            "Each observation reads the opposite location after its own publication and fence.",
            "A miss precedes the opposite publication in coherence order.",
            "Sequentially consistent fences have a common order respecting these coherence edges.",
            "No additional synchronization is assumed between the participants.",
        ],
    }
    for graph, publish, observe in (left, right):
        fences = [b for b in graph or () if not b["cleanup"] and b.get("event", "").startswith("fence-")]
        if len(fences) != 1 or fences[0]["event"] not in {
                "fence-seqcst", "fence-acqrel", "fence-acquire", "fence-release"}:
            return dict(report, reason="expected a single known fence per participant")
        fence = fences[0]
        order = check_order(graph, (publish, fence["event"], observe))
        report["sides"].append(dict(order, fence=fence["block"], ordering=fence["event"]))
        if order["status"] != "checked":
            return dict(report, reason="could not order publication, fence and observation")
    sc = all(s["ordering"] == "fence-seqcst" for s in report["sides"])
    permitted, rejected = [], []
    for first, left_sees, right_sees in product(("left", "right") if sc else (None,), (False, True), (False, True)):
        outcome = {"first_fence": first, "left_observes": left_sees, "right_observes": right_sees}
        if (first == "left" and not right_sees) or (first == "right" and not left_sees):
            rejected.append(outcome)
        else:
            permitted.append(outcome)
    missed = next((p for p in permitted if not p["left_observes"] and not p["right_observes"]), None)
    return dict(report, status="violated" if missed else "conditional", permitted=permitted,
                rejected=rejected, counterexample=missed)


def is_panic_call(block):
    return (block["kind"] == "call" and block.get("normal") is None and block.get("crate") == "core"
            and (block.get("callee", "").startswith("core::panicking::")
                 or block.get("callee") == "std::rt::panic_fmt"))


def check_mutex_guards(graph, *, panic_prefixes=False):
    """Match normal lock results, guard dereferences and releases by origin.

    This is an ownership check on compiler paths. Exclusion on the same
    mutex and publication on guard handoff are library premises. Opaque
    operations cannot consume a guard. No guard may cross a backedge.
    With panic_prefixes, keep live guards up to a diverging panic call.
    Such a prefix makes no claim about release or unwind.
    """
    from .effects import result, trace_effects

    trace = trace_effects(graph, stop_at_backedge=True)
    paths = []
    report = {"status": "unsupported", "graph": trace["graph_fingerprint"], "paths": paths,
              "scope": "returning paths and loop backedges, excluding panic and unwind",
              "assumptions": ["A successful lock grants exclusive access until its guard is dropped.",
                              "Unlock publishes writes to the next successful lock of the same mutex."]}
    if panic_prefixes:
        report["scope"] = "normal paths, backedges and prefixes before a diverging panic call"
    if trace["status"] != "observed":
        return dict(report, reason="missing effect trace")
    locks = {b["block"] for b in graph["blocks"] if b.get("event") == "mutex-lock" and not b["cleanup"]}
    observed = set()
    for path in trace["paths"]:
        prefix = not path["returned"] and "backedge" not in path
        if prefix and not panic_prefixes:
            continue
        blocks = [graph["blocks"][i] for i in path["blocks"]]
        if prefix and not is_panic_call(blocks[-1]):
            return dict(report, reason="unknown diverging path")
        events = path["events"]
        held, released, guards = {}, set(), []
        calls = iter(b for b in blocks if b["kind"] in ("call", "drop"))

        def fail(reason):
            return dict(report, reason=reason, blocks=path["blocks"])

        for i, event in enumerate(events):
            if event[0] not in ("call", "drop"):
                continue
            block = next(calls, None)
            if not block or block["kind"] != event[0]:
                return fail("ambiguous synchronization site")
            op = block.get("event")
            if op == "mutex-lock":
                if (i + 1 == len(events) or events[i + 1] != (
                        "call", "core", "std::result::Result::<T, E>::unwrap", result(i))):
                    return fail("lock result is not directly unwrapped")
                observed.add(block["block"])
                guard = {"lock": block["block"], "mutex": event[3], "uses": []}
                held[result(i + 1)] = guard
                guards.append(guard)
            elif op == "mutex-drop":
                origin = event[-1]
                if origin not in held:
                    return fail("release of an unknown or already released guard")
                held.pop(origin)["release"] = block["block"]
                released.add(origin)
            elif op in ("wake", "wake-ref") and held:
                return fail("wake while holding a mutex")
            elif event[0] == "call":
                for arg in event[3:]:
                    if arg in held or arg in released:
                        return fail("unmodeled guard transfer")
                    if (isinstance(arg, tuple) and arg[0] in ("ref", "mut")
                            and (arg[1] in held or arg[1] in released)):
                        if arg[1] not in held or event[1] != "core" or event[2] not in (
                                "std::ops::Deref::deref", "std::ops::DerefMut::deref_mut"):
                            return fail("unmodeled guard borrow")
                        held[arg[1]]["uses"].append(block["block"])
        if (held and not prefix) or next(calls, None) is not None:
            return fail("unreleased mutex at normal boundary")
        paths.append({"blocks": path["blocks"], "guards": guards})
    if not locks or observed != locks:
        return dict(report, reason="missing reachable lock")
    return dict(report, status="checked")
