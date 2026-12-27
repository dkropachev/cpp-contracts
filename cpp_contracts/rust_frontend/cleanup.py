"""Conditional destruction laws over a single rustc coverage profile."""

from collections import Counter

from ..shared.schema import canonical_digest
from .frame import _abstract_name, check_frame


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _at(items, i):
    _require(type(i) is int and 0 <= i < len(items), "invalid cleanup index")
    return items[i]


class _Unsupported(Exception):
    pass


def _routes(graph):
    """Rank all exceptional continuations, including secondary panics.

    A rank is local to one graph. The compiler owns the edges. AnTT checks
    strict descent to a resume or abort on every outgoing branch.
    """
    ranks = {}
    rules = {}
    visiting = set()

    def visit(pc):
        if pc in ("resume", "abort"):
            return 0
        block = _at(graph, pc)
        _require(block["cleanup"] is True, "unwind enters ordinary control flow")
        if pc in ranks:
            return ranks[pc]
        if pc in visiting:
            raise _Unsupported(f"cleanup loop at block {pc}")
        visiting.add(pc)
        kind = block["kind"]
        if kind in ("resume", "abort"):
            edges = []
            _require(not block["successors"], "nonterminal exceptional exit")
        elif kind in ("goto", "switch"):
            edges = block["successors"]
            _require(edges, "missing cleanup continuation")
        else:
            _require(kind in ("call", "drop", "assert"), "unmodelled cleanup " + kind)
            edges = [block["unwind"]]
            if block["normal"] is not None:
                edges.append(block["normal"])
        children = [visit(edge) for edge in edges]
        visiting.remove(pc)
        rank = max(children, default=-1) + 1
        ranks[pc] = rank
        rules[pc] = (kind, rank, tuple(children))
        return rank

    sites = {}
    for pc, block in enumerate(graph):
        if block["kind"] not in ("call", "drop", "assert"):
            continue
        unwind = block["unwind"]
        normal = block["normal"]
        successors = [normal] if normal is not None else []
        if type(unwind) is int:
            successors.append(unwind)
        _require(block["successors"] == successors, "unaccounted panic edge")
        if normal is not None:
            _require(_at(graph, normal)["cleanup"] == block["cleanup"], "wrong normal continuation")
        elif block["kind"] != "call":
            raise ValueError("missing normal continuation")
        if block["kind"] == "call" and normal is not None:
            continue
        sites[str(pc)] = (block["kind"], unwind, visit(unwind))
        if isinstance(unwind, str):
            rules[unwind] = (unwind, 0, ())
    return sites, rules


def _paths(graph, start, *, frame=None, values=None, budget=4096):
    """Enumerate each drop and the alternative where that destructor panics."""
    flags = {k: v["flag"] for k, v in (values or {}).items()}

    def slot(place):
        if type(place) is int:
            return str(place)
        _require(place[0] == 1, "wrong drop receiver")
        if len(place) == 2:
            return "c" + str(place[1])
        _, variant, field = place
        # Rust may use a different variant to project a shared storage slot.
        return "s" + str(_at(_at(frame["layout"]["variants"], variant), field))

    def walk(pc, cleanup, flags, path, dropped):
        nonlocal budget
        budget -= 1
        _require(pc not in path and budget >= 0, "nonfinite destructor graph")
        if pc in ("abort", "resume"):
            _require(cleanup, "exceptional return from ordinary block")
            yield path, dropped, pc
            return
        block = _at(graph, pc)
        _require(block["cleanup"] is cleanup, "wrong destruction edge")
        path = path + [pc]
        kind = block["kind"]
        if frame:
            flags = flags.copy()
            for op in block["ownership"]["statements"]:
                if op[0] == "clear":
                    flags.pop(slot(op[1]), None)
                else:
                    _require(op[0] == "assign" and len(op[2]) == 1 and op[2][0][0] == "bool",
                             "unmodelled drop statement")
                    flags[slot(op[1])] = op[2][0][1]
        if kind in ("return", "unwind", "resume", "abort"):
            _require(cleanup == (kind != "return") and not block["successors"], "wrong destruction exit")
            yield path, dropped, "resume" if kind == "unwind" else kind
        elif kind == "goto":
            target, = block["successors"]
            yield from walk(target, cleanup, flags, path, dropped)
        elif kind == "switch" and frame:
            (op, place), = block["ownership"]["inputs"]
            flag = flags[slot(place)]
            _require(op == "read" and type(flag) is bool, "unknown drop flag")
            target = {c["value"]: c["target"] for c in block["cases"]}.get(int(flag), block["otherwise"])
            yield from walk(target, cleanup, flags, path, dropped)
        else:
            _require(kind == "drop", "unmodelled destructor operation")
            if frame:
                term = block["ownership"]["term"]
                key = slot(term["drop"])
                unwind = term["unwind"]
                if unwind == "terminate":
                    unwind = "abort"
            else:
                key = block["field"]
                unwind = block["unwind"]
            _require(key not in dropped, "double release")
            yield from walk(block["normal"], cleanup, flags, path, dropped + [key])
            yield from walk(unwind, True, flags, path, dropped + [key])

    return list(walk(start, False, flags, [], []))


def _balance(owned, paths, *, ordered):
    _require(any(end == "return" for _, _, end in paths), "missing normal destruction")
    for _, actual, end in paths:
        _require(set(actual) <= set(owned), "destructor of absent field")
        if end != "abort":
            _require(set(owned) == set(actual), "omitted destructor")
        if ordered:
            _require(actual == owned[:len(actual)], "changed field order")


def glue_claim(flow):
    required = flow["required"]
    _require(required and required == sorted(set(required)), "expected plain dropping fields")
    paths = _paths(flow["blocks"], 0)
    _balance(required, paths, ordered=True)
    return dict(owned=required, paths=paths)


def frame_claim(frame, flows):
    """Check the full reachable frame relation, then replay each cancellation."""
    report = check_frame(frame)
    if report["status"] != "checked":
        raise ValueError(f"{report['reason']} at {report['path']}")
    for name, flow in zip(("poll_blocks", "drop_blocks"), flows[:2], strict=True):
        if flow is None:
            _require(name == "drop_blocks" and all(
                b["kind"] in {"switch", "goto", "return", "unreachable"} for b in frame[name]
            ), "missing exit graph for " + name)
            continue
        for block, raw in zip(frame[name], flow, strict=True):
            _require(block["successors"] == raw["successors"] and block["cleanup"] == raw["cleanup"],
                     "different frame successors")
            if block["kind"] in ("call", "drop", "poll"):
                action = block["ownership"]["term"]["unwind"]
                _require(raw["kind"] == ("call" if block["kind"] == "poll" else block["kind"])
                         and raw["unwind"] == {"terminate": "abort", "continue": "resume"}.get(action, action)
                         and raw["normal"] == block["normal"], "different frame panic edge")
    graph = frame["drop_blocks"]
    dispatch = {case["value"]: case["target"] for case in graph[0]["cases"]}
    states = report["states"]
    claims = {}
    for key, state in states.items():
        _abstract_name(frame, state)
        if state["phase"] not in ("start", "waiting"):
            continue
        variant, values = state["variant"], state["values"]
        successors = [states[e["target"]] for e in report["transitions"] if e["source"] == key]
        cancel, = [s for s in successors if s["phase"] == "cancel"]
        _require(cancel["variant"] == variant and cancel["values"] == values, "cancellation changed resources")
        owned = sorted(k for k, v in values.items() if v["owned"])
        paths = _paths(graph, dispatch[variant], frame=frame, values=values)
        _balance(owned, paths, ordered=False)
        if variant:
            poll, = [s for s in successors if s["phase"] == "poll"]
            saved = {k: v for k, v in poll["values"].items() if k.startswith(("s", "c"))}
            _require(poll["variant"] == variant and saved == values, "resume lost a saved loan")
        claims[key] = dict(variant=variant, owned=owned, values=values, paths=paths)
    # A completed or poisoned frame must never repeat a destructor.
    for variant in (1, 2):
        paths = _paths(graph, dispatch.get(variant, graph[0]["otherwise"]), frame=frame)
        _balance([], paths, ordered=False)
        claims[f"final.{variant}"] = dict(variant=variant, owned=[], values={}, paths=paths)
    return dict(states=claims, transitions=report["transitions"], awaits={str(v): a for v, a in report["awaits"].items()})


def _dispatch(frame, routes):
    """Check every drop arm, even when the poll body has no ownership proof."""
    graph = frame["drop_blocks"]
    switch = graph[0]
    ops = switch["ownership"]
    (tag, local, inputs), = ops["statements"]
    _require(switch["kind"] == "switch" and tag == "tag" and inputs == [["read", [1]]]
             and ops["inputs"] == [["move", local]], "unbound drop dispatch")
    variants = frame["layout"]["variants"]
    cases = {arm["value"]: arm["target"] for arm in switch["cases"]}
    _require(set(cases) == set(range(len(variants))) - {1, 2} and len(cases) == len(switch["cases"])
             and [*cases.values(), switch["otherwise"]] == switch["successors"], "missing drop arm")
    final = _at(graph, switch["otherwise"])
    _require(final["kind"] == "return" and not final["cleanup"] and not final["ownership"]["statements"],
             "destructor after completion or poison")
    ranks, steps, active = {}, {}, set()

    def visit(pc, cleanup):
        block = _at(graph, pc)
        _require(block["cleanup"] is cleanup, "wrong drop branch")
        if pc in ranks:
            return ranks[pc]
        _require(pc not in active, "cycle in generated drop")
        active.add(pc)
        successors = block["successors"]
        kind = block["kind"]
        if kind in ("return", "unwind"):
            _require(not successors and cleanup == (kind == "unwind"), "invalid drop terminal")
            kind = "normal" if kind == "return" else "resume"
            children = []
        elif kind == "drop":
            target = block["normal"]
            action = block["ownership"]["term"]["unwind"]
            _require(successors == [target] + ([action] if type(action) is int else []),
                     "wrong drop successor")
            children = [visit(target, cleanup)]
            if type(action) is int:
                children.append(visit(action, True))
            else:
                _require(cleanup and action == "terminate", "unknown secondary panic")
                steps["abort"] = routes.setdefault(("abort", 0, ()), len(routes))
                children.append(0)
        else:
            _require(kind in ("switch", "goto") and successors, "unknown destruction step")
            children = [visit(target, cleanup) for target in successors]
        active.remove(pc)
        rank = max(children, default=-1) + 1
        steps[str(pc)] = routes.setdefault((kind, rank, tuple(children)), len(routes))
        ranks[pc] = rank
        return rank

    visit(0, False)
    arms = []
    for variant, fields in enumerate(variants):
        target = cases.get(variant, switch["otherwise"])
        arms.append(dict(variant=variant, target=target, rank=ranks[target], fields=fields))
    return dict(arms=arms, steps=steps)


def cleanup_plan(profile):
    """Preserve compiler identity even where a stronger rule cannot apply."""
    definitions = profile["definitions"]
    routes, sources, frames, glue = {}, {}, {}, {}
    reasons = Counter()

    def routing(graph):
        try:
            sites, rules = _routes(graph)
        except _Unsupported as exc:
            reasons["routing"] += 1
            return dict(open=str(exc))
        return dict(sites=sites, steps={str(pc): routes.setdefault(rule, len(routes)) for pc, rule in rules.items()})

    for key, row in sorted(definitions.items()):
        bodies = row["boundaries"]["exit_flow"]
        seen = set()
        for graph in bodies:
            for block in graph or ():
                if block["kind"] == "drop":
                    seen.add(("drop", block["type"]))
                elif block["kind"] == "assert":
                    seen.add(("assert", "panic runtime"))
        _require(seen == {(u["kind"], u["detail"]) for u in row["uses"] if u["kind"] in ("drop", "assert")},
                 "missing compiler drop or assert in " + key)
        if any(bodies):
            sources[key] = dict(definition=canonical_digest(row), bodies=[routing(g) if g else None for g in bodies])
        for frame in row.get("frames", ()):
            identity = frame["def_hash"]
            closure = definitions[identity]
            _require(identity not in frames and row["unit"] == closure["unit"]
                     and closure["name"] == profile["invocations"][row["unit"]]["crate_name"] + "::" + frame["def_path"],
                     "mismatched coroutine identity")
            entry = dict(owner=key, frame=canonical_digest(frame), definition=canonical_digest(closure),
                         variants=len((frame.get("layout") or {}).get("variants", [])))
            try:
                entry["dispatch"] = _dispatch(frame, routes)
                entry["claim"] = frame_claim(frame, closure["boundaries"]["exit_flow"])
            except (KeyError, ValueError, IndexError, TypeError) as exc:
                entry["open"] = str(exc)
                reasons["frame"] += 1
            frames[identity] = entry
    for key, row in sorted(definitions.items()):
        if row.get("async") and row["stage"] != "declaration":
            direct = [u["target"] for u in row["uses"] if u["kind"] == "nested-body"]
            _require(len(direct) == 1 and direct[0] in frames and frames[direct[0]]["owner"] == key,
                     "missing async constructor target " + key)
    for key, row in sorted(profile["instances"].items()):
        if row["kind"] != "drop-glue":
            continue
        flow = row["glue_flow"]
        entry = dict(instance=canonical_digest(row), routing=routing(flow["blocks"]))
        if flow["required"]:
            entry["claim"] = glue_claim(flow)
        else:
            entry["open"] = "No direct struct field rule for this drop shim."
            reasons["glue"] += 1
        glue[key] = entry
    return dict(profile=profile["id"], invocations=canonical_digest(profile["invocations"]),
                routes=list(routes), sources=sources, frames=frames, glue=glue, unsupported=reasons)
