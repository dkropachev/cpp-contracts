"""Substitute concrete and abstract child transitions at compiler-selected awaits."""

from copy import deepcopy
from dataclasses import asdict, dataclass
from graphlib import TopologicalSorter

from ..shared.schema import canonical_digest
from ..verification.check import file_hash
from .frame import check_frame
from .interference import async_constructor
from .progress import _segments
from .refinement import rust_source


def _require(value, message):
    if not value:
        raise ValueError(message)


def _premise(text, owner="environment"):
    return {"owner": owner, "statement": text}


def _rename(index, name):
    _require(type(name) is str and name, "invalid child name")
    return f"{index}/{name}"


def _splice(parts, links, entry, side):
    """Join every child terminal to its own continuation, preserving fair suffixes."""
    states, edges, terminal, fairness = [], {}, {}, {}
    for index, part in parts.items():
        system = part[side]
        states.extend(_rename(index, s) for s in system["states"])
        for name, row in system["transitions"].items():
            step = {k: _rename(index, v) for k, v in row.items() if k != "event"}
            edges[_rename(index, name)] = {**step, "event": row["event"]}
        for s, label in system["terminal"].items():
            state = _rename(index, s)
            target = links.get((index, label))
            if target is None:
                terminal[state] = label
            else:
                resume = _rename(target, parts[target][side]["initial"])
                step = {"from": state, "event": "continue." + label, "to": resume}
                if side == "concrete":
                    step["operation"] = "handoff"
                # Stage names are nonempty and contain no slash. Reserve
                # the empty prefix exclusively for continuation edges.
                edges["/" + state] = step
    for index, part in parts.items():
        for key, hits in part[side]["fairness"].items():
            # A child justice condition is vacuous outside that invocation.
            # A permanent stay inside it inherits exactly its own justice.
            excluded = {_rename(index, n) for n in part[side]["transitions"].keys() - set(hits)}
            fairness[_rename(index, key)] = [e for e in edges if e not in excluded]
    return dict(initial=_rename(entry, parts[entry][side]["initial"]), states=states,
                terminal=terminal, transitions=edges, fairness=fairness)


def sequence(parts, entry, links, caller):
    """Build one progress claim. Never assume child verdicts or proof receipts."""
    _require(isinstance(parts, dict) and entry in parts and
             all(type(k) is str and k and "/" not in k for k in parts), "invalid stage")
    sources, premises, operations, tools, alpha = {}, {}, {}, {}, {}
    for key, part in parts.items():
        for field, dest in (("sources", sources), ("premises", premises), ("tools", tools)):
            dest.update({_rename(key, k): v for k, v in part[field].items()})
        for op, row in part["operations"].items():
            operations[_rename(key, op)] = dict(row, binding=_rename(key, row["binding"]))
        alpha.update({_rename(key, s): _rename(key, t) for s, t in part["abstraction"].items()})
    for (key, label), target in links.items():
        _require(target in parts and label in parts[key]["concrete"]["terminal"].values(),
                 "unknown continuation")
    if links:
        sources["caller"] = caller
        operations["handoff"] = dict(owner="driver", binding="caller")
    for source in sources.values():
        _require(all(source[k] == caller[k] for k in
                     ("profile_id", "source_revision", "source_dirty", "frontend_sha256")),
                 "different build or source revision")
        # Linked crates can use distinct proc macros. Each retains its own
        # macro versions and import digests in the source receipt.
        _require(all(source["compiler"][k] == caller["compiler"][k] for k in
                     ("toolchain", "rustc", "driver_sha256", "target_triple")), "different compiler")
        if source["profile"]["crate_name"] == caller["profile"]["crate_name"]:
            _require(source["profile_sha256"] == caller["profile_sha256"], "different crate invocation")
    concrete = _splice(parts, links, entry, "concrete")
    abstract = _splice(parts, links, entry, "abstract")
    claims = {"outer": dict(kind="progress", trigger=[abstract["initial"]],
                            outcome=sorted(abstract["terminal"]), allowed_premises=sorted(premises))}
    return dict(sources=sources, operations=operations, claims=claims, tools=tools,
                concrete=concrete, abstract=abstract, abstraction=alpha, premises=premises)


def _reachable(system, initial):
    _require(initial in system["states"], "unknown entry")
    seen = {initial}
    while True:
        destinations = {e["to"] for e in system["transitions"].values() if e["from"] in seen}
        if destinations <= seen:
            return seen
        seen.update(destinations)


def from_state(part, start):
    """Restrict a derived contract to the suffix reached by the caller's handoff."""
    part = deepcopy(part)
    for side, initial in (("concrete", start), ("abstract", part["abstraction"][start])):
        system = part[side]
        _require(initial in _reachable(system, system["initial"]), "unreachable handoff")
        seen = _reachable(system, initial)
        system["initial"] = initial
        system["states"] = [s for s in system["states"] if s in seen]
        system["terminal"] = {s: label for s, label in system["terminal"].items() if s in seen}
        edges = {k: e for k, e in system["transitions"].items() if e["from"] in seen}
        system["transitions"] = edges
        for name, members in system["fairness"].items():
            system["fairness"][name] = [e for e in members if e in edges]
    used = {e["operation"] for e in part["concrete"]["transitions"].values()}
    part["operations"] = {k: v for k, v in part["operations"].items() if k in used}
    part["abstraction"] = {s: part["abstraction"][s] for s in part["concrete"]["states"]}
    part.pop("claims", None)
    return part


def service(part, name, waiting, statement):
    """Assume eventual exit from a caller-selected set, including spurious repolls."""
    part = deepcopy(part)
    _require(name not in part["premises"] and waiting and set(waiting) <= set(part["abstract"]["states"]),
             "unknown or duplicate service")
    part["premises"][name] = _premise(statement)
    for side in ("concrete", "abstract"):
        system = part[side]
        alpha = part["abstraction"] if side == "concrete" else {}
        system["fairness"][name] = [k for k, edge in system["transitions"].items()
                                    if alpha.get(edge["to"], edge["to"]) not in waiting]
    return part


def _local(source, start, terminal, edges, premises):
    """A finite primitive at the caller. All external delays must be explicit."""
    concrete = {str(i): {"from": src, "event": event, "to": dst, "operation": role}
                for i, (src, event, dst, role) in enumerate(edges)}
    abstract = {k: {f: v[f] for f in ("from", "event", "to")} for k, v in concrete.items()}
    names = sorted({e[k] for e in concrete.values() for k in ("from", "to")})
    system = dict(initial=start, terminal=terminal, states=names, fairness={})
    owners = {k: v["owner"] for k, v in premises.items()}
    operations = {e["operation"]: dict(owner=owners.get(e["operation"], "driver"),
                                       binding=e["operation"]) for e in concrete.values()}
    return dict(sources={"frame": source}, operations=operations, premises=premises, tools={},
                concrete=dict(system, transitions=concrete), abstract=dict(system, transitions=abstract),
                abstraction={s: s for s in names})


@dataclass(frozen=True)
class AwaitContract:
    """The caller's independently selected boundary for one local async producer."""

    producer: str
    frame_role: str
    entry: str
    terminal: dict[str, str]


def _check_child(bundle, unit, frame, lowered, expected, part):
    if lowered.startswith("std::future::Ready<"):
        _require(expected == lowered and part == immediate(rust_source(bundle, unit)),
                 "expected the Ready primitive")
        return
    _require(isinstance(expected, AwaitContract) and lowered == "{async fn body of " + expected.producer + "()}",
             "different awaited future type")
    profile, = [p for p in bundle["profiles"] if p["id"] == unit["profile_id"]]
    producer, = [u for u in profile.get("definitions", profile.get("units"))
                 if u["source_receipt"]["def_path"] == expected.producer]
    receipt = producer["source_receipt"]
    child_frame = rust_source(bundle, producer, async_constructor(receipt))
    _require(part["sources"].get(expected.frame_role) == child_frame, "missing producer frame")
    _require(any(b.get("def_hash") == receipt["def_hash"] and not b["cleanup"] for b in frame["blocks"]),
             "missing producer call in this frame")
    # A partial claim (e.g. permit acquisition) may refer to the correct
    # frame. Only the reviewed final outcomes can resume this caller.
    concrete, abstract = part["concrete"], part["abstract"]
    alpha = part["abstraction"]
    _require(expected.terminal and concrete["initial"] == expected.entry
             and abstract["initial"] == alpha[expected.entry]
             and concrete["terminal"] == expected.terminal
             and abstract["terminal"] == {alpha[s]: label for s, label in expected.terminal.items()},
             "child contract has a different entry or terminal")


def nested(bundle, unit, children, *, synchronous):
    """Expand each poll using its child and each Ready arm using the compiler CFG."""
    frame = async_constructor(unit["source_receipt"])
    source = rust_source(bundle, unit, frame)
    report = check_frame(frame)
    _require(report["status"] == "checked", report.get("reason"))
    awaits = report["awaits"]
    _require(awaits.keys() == children.keys() and awaits, "one child contract per await")
    lowered = _segments(frame, list(awaits.values()), True, 32768)
    parts, links = {}, {}
    for variant, (expected, child) in children.items():
        _check_child(bundle, unit, frame, awaits[variant]["lowered_type"], expected, child)
        role = f"poll{variant}"
        parts[role] = child
        for label in child["concrete"]["terminal"].values():
            if label != "cancelled":
                links[role, label] = f"{variant}.ready"
    for index in ["entry", *(f"{v}.ready" for v in awaits)]:
        # The frame checker already compared call identities, branch choices
        # and destinations in promoted and lowered MIR, including Pending.
        destinations = sorted({end for _, end, _ in lowered[index]})
        routes = []
        for end, v in destinations:
            _require(end in ("returned", "poll"), "expected a finite poll continuation")
            label = "ready" if end == "returned" else f"poll{v}"
            routes.append(("entry", label, label, "frame"))
            if label != "ready":
                links[index, label] = label
        parts[index] = _local(source, "entry", {row[1]: row[1] for row in routes}, routes,
                              {"synchronous": _premise(synchronous, "library")})
    result = sequence(parts, "entry", links, source)
    result["tools"]["boundaries"] = canonical_digest({
        str(v): asdict(rule) if isinstance(rule, AwaitContract) else rule for v, (rule, _) in children.items()})
    result["tools"]["nested"] = file_hash(__file__)
    result["tools"]["frame-paths"] = canonical_digest(report)
    return result


def wait_ranks(dependencies, interference=None):
    """Reject cycles through task, channel or lock providers before assuming any fairness."""
    _require(type(dependencies) is dict and dependencies, "missing dependencies")
    graph = TopologicalSorter()
    if interference is not None:
        _require(interference["status"] == "derived", "unsafe synchronization")
        for edge in interference["graph"]["edges"]:
            graph.add(edge["source"], edge["target"])
    for task, providers in dependencies.items():
        _require(type(providers) in (tuple, list) and set(providers) <= dependencies.keys(),
                 "missing service provider")
        graph.add(task, *providers)
    return {k: i for i, k in enumerate(graph.static_order())}


def immediate(source):
    """Summary for std::future::ready, whose first poll returns the stored value."""
    return _local(source, "poll", {"value": "ready"}, [("poll", "ready", "value", "frame")],
                  {"ready": _premise("A fresh ready future returns its value on the first poll.", "library")})


def channel(source, direction, service_contract):
    """A single live FIFO channel operation under an explicit counterpart contract."""
    _require(direction in ("send", "receive"), "unknown channel direction")
    outcomes = (direction, "closed")
    # An already published outcome, or registration followed by replacement,
    # delivery and repoll. Notification during registration sets a sticky bit.
    edges = [("poll", "register", "returning", "library"),
             ("returning", "pending", "waiting", "library"),
             ("waiting", "spurious-replace", "returning", "library"),
             ("waiting", "delay", "waiting", "library")]
    delivery, scheduler = [], []
    terminal = {}
    for outcome in outcomes:
        issued, runnable = f"issued.{outcome}", f"runnable.{outcome}"
        delivery.append(issued)
        scheduler.append(runnable)
        terminal[outcome] = outcome
        edges.extend((
            ("poll", "immediate." + outcome, outcome, "library"),
            ("returning", "racing-wake." + outcome, issued, "library"),
            ("waiting", "wake." + outcome, issued, "library"),
            (issued, "delay", issued, "library"),
            (issued, "deliver", runnable, "library"),
            (runnable, "delay", runnable, "library"),
            (runnable, "repoll", outcome, "library"),
        ))
    part = _local(source, "poll", terminal, edges, {
        "library": _premise(f"{direction} preserves a pending grant or closure, replaces the current "
                            "waker and invokes it on service even during registration.", "library")})
    part = service(part, "service", {"waiting", "returning"}, service_contract)
    part = service(part, "delivery", delivery, "An issued wake eventually reaches the waiting task.")
    return service(part, "scheduler", scheduler, "A runnable waiter eventually runs.")


def spawn_join(source, child):
    """Spawn a child, then immediately wait for it. No progress assumption on the child."""
    spawn = _local(source, "spawn", {"started": "started"}, [
        ("spawn", "spawn", "queued", "frame"), ("queued", "delay", "queued", "runtime"),
        ("queued", "poll", "started", "runtime")], {
            "runtime": _premise("Spawn once, retain the join result and notify a waiting parent.", "library")})
    spawn = service(spawn, "scheduler", {"queued"}, "The spawned task gets its first poll.")
    # Once the child exits, the join either sees a sticky result or has a
    # notification in flight. There is no separate join-completion premise.
    join = _local(source, "published", {"joined": "joined"}, [
        ("published", "immediate", "joined", "frame"),
        ("published", "wake", "issued", "frame"),
        ("issued", "delay", "issued", "frame"),
        ("issued", "deliver", "runnable", "frame"),
        ("runnable", "delay", "runnable", "frame"),
        ("runnable", "join", "joined", "frame")], {})
    join = service(join, "delivery", {"issued"}, "A join wake eventually reaches the parent.")
    join = service(join, "scheduler", {"runnable"}, "The runnable parent eventually runs.")
    links = {("child", label): "join" for label in child["concrete"]["terminal"].values()}
    links["spawn", "started"] = "child"
    return sequence({"spawn": spawn, "child": child, "join": join}, "spawn", links, source)


def select_drop(source, child, cancellation):
    """Select an owned child or an optional stopper. Only the child must make progress."""
    _require(set(child["concrete"]["terminal"].values()) == {"ready", "cancelled"},
             "selection requires a child contract with cancellation")
    # The cancellation edges of the child identify the legal suspension
    # points. A winning stopper must take that edge before the child drops.
    parts = {"child": child}
    links = {}
    for label, loser in (("ready", "stopper"), ("cancelled", "child")):
        role = "drop-" + loser
        parts[role] = _local(source, "chosen", {label: "selected"}, [
            ("chosen", "cancel-" + loser, "dropping", "frame"),
            ("dropping", role, label, "frame")], {
                "selector": _premise(cancellation, "library")})
        links["child", label] = role
    return sequence(parts, "child", links, source)
