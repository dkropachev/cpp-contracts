"""Conditional liveness of the normal control flow of compiled Rust futures."""

from ..shared.schema import canonical_digest
from ..verification.finite import check_invariant, check_leads_to
from .suspension import check_await_paths, link_states


def _segments(frame, observations, lowered, budget):
    """Compute all finite stretches between poll boundaries in one MIR stage.

    Reject cycles between boundaries. Retain the branch labels and compiler
    call identities. A switch introduced for drop flags can be erased only
    when every arm has the same observable continuation.
    """
    graph = frame["poll_blocks" if lowered else "blocks"]
    polls = {s["repoll" if lowered else "poll"]: s["variant"] for s in observations}
    pending = ({s["pending_return"]: s["variant"] for s in observations} if lowered else
               {s["suspend"]: s["variant"] for s in link_states(frame)["states"]})
    if len(polls) != len(observations) or len(pending) != len(observations):
        raise ValueError("ambiguous poll or suspension")
    pins = {s["variant"]: s["pin"]["block"] for s in observations}
    paths = {}

    def visit(pc, prefix):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise ValueError("normal path budget exhausted")
        if pc in prefix and pc not in polls:
            raise ValueError("cycle between poll boundaries")
        block = graph[pc]
        if block["cleanup"]:
            raise ValueError("cleanup on normal path")
        path = prefix + (pc,)
        kind = block["kind"]
        if pc in polls:
            if lowered and pins[polls[pc]] not in prefix:
                raise ValueError("poll reached without pinning its saved field")
            return [((), ("poll", polls[pc]), path)]
        if pc in pending:
            return [((), ("waiting", pending[pc]), path)]
        if kind == "return":
            if lowered and (block["result_variant"] != "Ready" or block["saved_variant"] != 1):
                raise ValueError("expected a completed Ready return")
            return [((), ("returned", 0), path)]
        if kind == "switch":
            arms = [(c["value"], c["target"]) for c in block["cases"]]
            arms.append(("otherwise", block["otherwise"]))
            branches = [(label, visit(to, path)) for label, to in arms if graph[to]["kind"] != "unreachable"]
            if not branches:
                raise ValueError("no valid discriminant")
            distinct = {frozenset((calls, end) for calls, end, _ in rows) for _, rows in branches}
            if len(distinct) == 1:
                return [row for _, rows in branches for row in rows]
            return [((("branch", label),) + calls, end, blocks)
                    for label, rows in branches for calls, end, blocks in rows]
        event = ()
        if kind == "goto":
            target, = block["successors"]
        elif kind in ("imaginary", "call", "drop"):
            target = block["normal"]
            if target not in block["successors"]:
                raise ValueError("missing normal successor")
            if kind == "call" and block["callee"] != "std::future::get_context":
                event = (("call", block["def_hash"], block["callee"]),)
        else:
            raise ValueError(f"unsupported {kind} between polls")
        return [(event + calls, end, blocks) for calls, end, blocks in visit(target, path)]

    if lowered:
        start, = [c["target"] for c in graph[0]["cases"] if c["value"] == 0]
    else:
        start = 0
    paths["entry"] = visit(start, ())
    for pc, variant in polls.items():
        block = graph[pc]
        for arm in ("pending", "ready"):
            routes = visit(block["poll_cases"][arm]["target"], (pc, block["normal"]))
            for _, end, _ in routes:
                if (end[0] == "waiting") != (arm == "pending") or (
                        arm == "pending" and end[1] != variant):
                    raise ValueError("poll result does not match the suspension")
            paths[f"{variant}.{arm}"] = routes
    return paths


def check_poll_progress(frame, resolutions, *, one_step=False, budget=8192):
    """Check eventual Ready, or the next selection boundary for a looping future.

    Each resolution text describes an external obligation for one suspension.
    Ready is sticky once observed by the runtime. Unresolved waits permit
    arbitrarily many spurious repolls. A delivered wake schedules the same
    live future. Normal segments are compressed only after checking that
    they terminate and agree across the two compiler stages.
    """
    report = {
        "status": "unsupported", "frame": canonical_digest(frame),
        "goal": "return or next poll after Ready" if one_step else "return Ready",
        "scope": "normal execution from first poll of a live, uncancelled future",
        "assumptions": [
            "Calls and destructors return normally and enum discriminants are valid.",
            "Pending registers or replaces the current task waker without losing a racing resolution.",
            "A resolved inner future stays ready until polled and that poll returns Ready.",
        ],
    }
    try:
        awaits = check_await_paths(frame)
        if awaits["status"] != "checked":
            raise ValueError(awaits["reason"])
        variants = {s["variant"] for s in awaits["states"]}
        if (variants != resolutions.keys() or
                any(not isinstance(text, str) or not text.strip() for text in resolutions.values())):
            raise ValueError("each suspension needs a resolution premise")
        before, after = [_segments(frame, awaits["states"], lowered, budget) for lowered in (False, True)]
        for key, routes in after.items():
            if {(e, t) for e, t, _ in routes} != {(e, t) for e, t, _ in before[key]}:
                raise ValueError(f"normal call or branch mismatch at {key}")
        report.update(promoted=before, segments=after, awaits=awaits)
        entry = ("entry", 0)
        terminal = {"returned", "next"}
        stages = {"waiting": "resolved", "resolved": "issued", "issued": "runnable", "runnable": "repoll"}

        def successors(state):
            phase, v = state
            if phase in terminal:
                yield "done", state
            elif phase in stages:
                yield "delay", state
                yield stages[phase], (stages[phase], v)
                if phase == "waiting":
                    yield "spurious", ("poll", v)
            else:
                if phase == "poll":
                    yield f"{v}.pending", ("waiting", v)
                key = "entry" if phase == "entry" else f"{v}.ready"
                for index, (_, target, _) in enumerate(after[key]):
                    if one_step and phase != "entry" and target[0] == "poll":
                        target = ("next", target[1])
                    yield (key, index), target

        closure = check_invariant(entry, successors, lambda _: None, limit=budget)
        if closure["status"] != "closed":
            raise ValueError(closure["reason"])
        justice = {}
        premises = {}
        for v in sorted(variants):
            if ("waiting", v) not in closure["states"]:
                raise ValueError("unreachable wait")
            for name, phases, text in (
                ("resolution", ("waiting", "poll"), resolutions[v]),
                ("wake", ("resolved",), "Resolution invokes the registered waker."),
                ("delivery", ("issued",), "The runtime delivers that wake to the ready queue."),
                ("scheduler", ("runnable",), "The executor eventually polls the runnable task."),
            ):
                key = f"{v}.{name}"
                premises[key] = text
                # Immediate Ready also discharges resolution on a loop
                # that reaches this same poll again without suspending.
                justice[key] = lambda s, e, t, v=v, phases=phases: (
                    s[1] != v or s[0] not in phases or isinstance(e, tuple) and e[0] == f"{v}.ready"
                )

        def verify(rules):
            return check_leads_to(closure, lambda s: s == entry, lambda s: s[0] in terminal, rules)

        full = verify(justice)
        report.update(closure=closure, premises=premises, fair_paths=full)
        if full["status"] != "checked":
            return dict(report, status=full["status"], reason="eventual outcome failed")
        omitted = {key: verify({k: test for k, test in justice.items() if k != key}) for key in justice}
        if any(row["status"] != "violated" or not row["cycle"] for row in omitted.values()):
            raise ValueError("expected a starvation cycle for every missing premise")
        report.update(status="conditional", omitted=omitted)
        report["fingerprint"] = canonical_digest(report)
        return report
    except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        return dict(report, reason=str(exc))
