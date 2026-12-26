"""Conservative wait dependencies and shared effects on normal compiler paths.

See docs/rust-interference.md for the alias, service and memory contracts.
Unknown operations never become empty effects.
"""

from collections import defaultdict, deque
from dataclasses import dataclass, field
from graphlib import CycleError, TopologicalSorter

from ..shared.schema import canonical_digest
from .effects import trace_effects
from .memory import ATOMIC, ORDER, guarded_paths
from .suspension import check_await_paths
from .synchronization import is_panic_call, publication_pair


@dataclass(frozen=True)
class Protocol:
    # Task names, lock classes and service names are disjoint.
    tasks: dict[str, str]
    locks: dict[str, dict[tuple, str]]
    # (crate, compiler path) -> all possible dependencies, including reentry.
    calls: dict[tuple[str, str], tuple[str, ...]]
    # A service with no local providers is explicitly external.
    services: dict[str, tuple[str, ...]] = field(default_factory=dict)
    # Lowered future type -> observed service, for each async task.
    awaits: dict[str, dict[str, str]] = field(default_factory=dict)
    # Normal implicit drops must also have a summary, by enclosing task.
    drops: dict[str, tuple[str, ...]] = field(default_factory=dict)
    # Atomic receiver -> modification order, by enclosing task.
    atomics: dict[str, dict[tuple, str]] = field(default_factory=dict)
    # Ordered pair of (task, publish event, observe event) triples.
    publication: tuple[tuple[str, str, str], ...] = ()


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _paths(graph):
    trace = trace_effects(graph, stop_at_backedge=True)
    _require(trace["status"] == "observed", "missing normal effects")
    for path in trace["paths"]:
        if not path["returned"] and "backedge" not in path:
            last = graph["blocks"][path["blocks"][-1]]
            _require(is_panic_call(last), "unknown diverging path")

    if any(b.get("event") == "mutex-lock" and not b["cleanup"] for b in graph["blocks"]):
        return guarded_paths(graph, panic_prefixes=True)
    return trace["paths"]


def _atomic(event, bindings):
    operation = event[2].removeprefix(ATOMIC)
    receiver, order = event[3], event[-1]
    _require(receiver in bindings and isinstance(order, tuple) and len(order) == 3
             and order[:2] == ("construct", ORDER), "unknown atomic location or ordering")
    # Relaxed loads are observations only. The caller cannot use one to
    # justify acquisition. A subsequent winning RMW must supply that edge.
    permitted = {"load": ("Relaxed", "Acquire", "SeqCst"),
                 "fetch_or": ("Acquire", "AcqRel", "SeqCst"),
                 "fetch_and": ("Release", "AcqRel", "SeqCst")}
    _require(operation in permitted, "unknown atomic operation")
    return dict(kind=operation, resource=bindings[receiver], receiver=receiver, order=order[2],
                valid=order[2] in permitted[operation])


def _summarize(role, path, graph, policy, internal):
    blocks = iter(graph["blocks"][b] for b in path["blocks"] if graph["blocks"][b]["kind"] in ("call", "drop"))
    locks = policy.locks.get(role, {})
    acquired, released, borrows = {}, {}, {}
    for guard in path.get("guards", ()):
        origin = guard["mutex"]
        _require(origin in locks, f"unbound mutex {role} {origin}")
        name = locks[origin]
        acquired[guard["acquired"] - 1] = name
        if guard["released"] is not None:
            released[guard["released"]] = name
        for i in guard["uses"]:
            borrows[i] = name

    steps = []
    panic_prefix = not path["returned"] and "backedge" not in path
    # Keep every event leading up to the panic call. A blocking operation
    # in this prefix could prevent the call from ever being reached.
    events = path["events"][:-1] if panic_prefix else path["events"]
    for i, event in enumerate(events):
        if event[0] == "write":
            place = event[1]
            while place[0] in ("at", "index", "offset"):
                place = place[1]
            _require(place[0] == "result" and place[1] in borrows, f"unprotected write in {role}")
            steps.append(dict(kind="access", mode="write", event=i, resource=borrows[place[1]]))
            continue
        if event[0] not in ("call", "drop"):
            continue
        block = next(blocks)
        site = {"event": i, "block": block["block"]}
        op = block.get("event", "")
        if i in acquired:
            steps.append(dict(site, kind="lock", resource=acquired[i], receiver=event[3]))
        elif i in released:
            steps.append(dict(site, kind="unlock", resource=released[i]))
        elif i - 1 in acquired:
            continue  # Result::unwrap, checked by guarded_paths
        elif i in borrows:
            mode = "exclusive" if event[2].endswith("::deref_mut") else "shared"
            steps.append(dict(site, kind="access", mode=mode, resource=borrows[i]))
        elif event[0] == "drop":
            _require(role in policy.drops, f"unknown destructor in {role}")
            steps.append(dict(site, kind="drop", targets=policy.drops[role], receiver=event[1]))
        elif op.startswith("fence-"):
            steps.append(dict(site, kind="fence", order=op, valid=op == "fence-seqcst"))
        elif event[1] == "core" and event[2].startswith(ATOMIC):
            steps.append(dict(site, **_atomic(event, policy.atomics.get(role, {}))))
        else:
            step = dict(site, **_call(event[1:3], block, policy, internal))
            if op in ("once-init", "once-read"):
                step["receiver"] = event[3]
            steps.append(step)
    return dict(actor=role, blocks=path["blocks"], backedge=path.get("backedge"),
                panic_prefix=panic_prefix, steps=steps)


def _call(key, block, policy, internal):
    # Prefer the compiler-selected implementation over the enclosing
    # trait declaration. Distinct Clone implementations can reenter
    # different tasks even when the trait method has the same name.
    implementation = block.get("facts", block).get("collection_impl")
    if implementation:
        key = (implementation["crate"], implementation["name"])
    identity = (implementation or block).get("def_hash")
    if identity in internal:
        targets = (internal[identity],)
        _require(policy.tasks[targets[0]] == key[1], "mismatched internal callee")
    else:
        _require(key in policy.calls, f"unknown synchronization at {key}")
        targets = policy.calls[key]
    return dict(kind=block.get("event", "call"), callee=key, identity=identity, targets=targets)


def async_constructor(receipt):
    # A synchronous body can create and discard an async block.
    # Its effects cannot be replaced with the nested frame's effects.
    ctor, frames = receipt["effects"], receipt["coroutines"]
    _require(receipt["is_async"] and ctor and frames and len(ctor["blocks"]) == 1,
             "expected a direct async constructor")
    entry, = ctor["blocks"]
    _require(entry["kind"] == "return" and len(entry["statements"]) == 1, "unexpected constructor effects")
    statement, = entry["statements"]
    value = statement["value"]
    outer, = [frame for frame in frames if frame["def_hash"] == value["coroutine"]]
    _require(statement["dest"] == [0] and len(outer["layout"]["captures"]) == ctor["arguments"]
             and len(value["captures"]) == ctor["arguments"]
             and all(arg in ({"move": [i]}, {"copy": [i]}) for i, arg in enumerate(value["captures"], 1)),
             "unexpected async captures")
    return outer


def _async(role, receipt, policy, internal):
    async_constructor(receipt)
    frames = receipt["coroutines"]
    # Model each promoted call / suspension as a possible dependency.
    # These frames may not directly acquire or retain a mutex. Helper
    # calls release their guards before returning, including on backedges.
    paths = []
    bindings = policy.awaits.get(role, {})
    seen = set()
    for frame in frames:
        report = check_await_paths(frame)
        _require(report["status"] == "checked", "unknown suspension path")
        _require(not any("MutexGuard" in s["type"] for s in frame["saved"]), "guard crosses suspension")
        polls = {s["poll"]: s for s in report["states"]}
        steps = []
        for b in frame["blocks"]:
            if b["cleanup"]:
                continue
            if b["kind"] == "poll":
                _require(b["block"] in polls, "unlinked poll")
                state = polls[b["block"]]
                future = state["lowered_type"]
                service = bindings.get(future)
                _require(service in policy.services, f"unknown service for {future}")
                seen.add(future)
                steps.append(dict(kind="await", targets=(service,), state=state, block=b["block"]))
            elif b["kind"] == "call":
                _require(not b.get("event") and not b["callee"].startswith(ATOMIC),
                         "direct synchronization in async frame")
                steps.append(dict(_call((b["facts"]["crate"], b["callee"]), b, policy, internal), block=b["block"]))
            elif b["kind"] == "drop":
                _require(role in policy.drops, "unknown async drop")
                steps.append(dict(kind="drop", targets=policy.drops[role], block=b["block"]))
        paths.append(dict(actor=role, frame=frame["def_path"], fingerprint=report["frame_fingerprint"], steps=steps))
    _require(seen == bindings.keys(), "missing suspension")
    return paths


def _graph(paths, policy):
    locks = {lock for names in policy.locks.values() for lock in names.values()}
    nodes = locks | policy.services.keys() | policy.tasks.keys()
    _require(len(nodes) == len(locks) + len(policy.services) + len(policy.tasks)
             and all(isinstance(n, str) and n for n in nodes), "ambiguous resource names")
    edges = defaultdict(list)
    for service, providers in policy.services.items():
        for task in providers:
            _require(task in policy.tasks, "unknown service provider")
            edges[service, task].append({"service": service})
    used = set()
    for index, path in enumerate(paths):
        held = []
        for i, step in enumerate(path["steps"]):
            key, kind = step.get("resource"), step["kind"]
            targets = (key,) if kind == "lock" else step.get("targets", ())
            for target in targets:
                _require(target in nodes, f"unknown wait target {target}")
                for source in (path["actor"], *held):
                    edges[source, target].append(dict(path=index, step=i, held=list(held)))
            if kind == "lock":
                used.add((path["actor"], step["receiver"]))
                held.append(key)
            elif kind == "unlock":
                _require(held and held.pop() == key, "non-nested unlock")
            elif kind == "access":
                _require(key in held, "unprotected access")
        _require(not held or path.get("panic_prefix"), "guard escapes operation")
    expected = {(role, origin) for role, names in policy.locks.items() for origin in names}
    _require(used and used == expected, "missing lock acquisition")
    order = TopologicalSorter()
    for name in sorted(nodes):
        order.add(name)
    for source, target in edges:
        order.add(target, source)
    graph = dict(edges=[dict(source=x, target=y, sites=sites) for (x, y), sites in edges.items()])
    try:
        ranks = {}
        for node in order.static_order():
            ranks[node] = max((ranks[x] + 1 for x, y in edges if y == node), default=0)
        return dict(graph, ranks=ranks)
    except CycleError as error:
        return dict(graph, cycle=error.args[1])


def _publication(paths, units, pair):
    _require(len(pair) == 2 and pair[0][0] != pair[1][0], "expected two publishers")
    check = publication_pair(*[(units[role]["source_receipt"]["effects"]["blocks"], publish, observe)
                               for role, publish, observe in pair])
    _require(check["status"] != "unsupported", "unknown publication path")
    # Bind the common mutex and, for direct OnceLock operations, the
    # opposite locations. A summarized call requires a separate binding.
    direct = {}
    locks = [set(), set()]
    for n, (role, publish, observe) in enumerate(pair):
        for path in paths:
            if path["actor"] != role:
                continue
            held, observed = set(), False
            for step in path["steps"]:
                op = step["kind"]
                if op == "lock":
                    if n == 1:
                        _require(observed, "scan locked before discovery")
                        locks[n].add(step["resource"])
                    held.add(step["resource"])
                if op == "unlock":
                    held.discard(step["resource"])
                labels = {op}
                if "callee" in step:
                    labels.add("call:" + step["callee"][1])
                if publish in labels or observe in labels:
                    read = observe in labels
                    if op in ("once-init", "once-read"):
                        _require(read == (op == "once-read"), "unexpected publication operation")
                        receiver = step["receiver"]
                        location = 1 - n if read else n
                        _require(direct.setdefault(location, receiver) == receiver, "mismatched publication location")
                    if read:
                        observed = True
                        if n == 0:
                            _require(len(held) == 1, "registration read outside guard")
                            locks[n].update(held)
    _require(len(locks[0]) == 1 and locks[0] == locks[1], "different publication guards")
    _require(len(set(direct.values())) == len(direct), "aliased publication locations")
    return check


def analyze_interference(inventory, policy):
    """Derive proof inputs only. The caller supplies independently reviewed contracts."""
    _require(policy.tasks.keys() >= policy.awaits.keys() | policy.locks.keys() | policy.atomics.keys()
             | policy.drops.keys(), "unbound task summary")
    profile, = [p for p in inventory["profiles"] if p["status"] == "extracted"]
    units = {}
    for role, name in policy.tasks.items():
        unit, = [u for u in profile["definitions"] if u["source_receipt"]["def_path"] == name]
        units[role] = unit
    internal = {u["source_receipt"]["def_hash"]: role for role, u in units.items()}
    _require(len(internal) == len(units), "duplicate task")
    paths = []
    for role, unit in units.items():
        receipt = unit["source_receipt"]
        if receipt["coroutines"] or receipt["is_async"]:
            _require(role in policy.awaits, f"no async contract for {role}")
            paths.extend(_async(role, receipt, policy, internal))
        else:
            _require(role not in policy.awaits, "missing async frame")
            graph = receipt["effects"]
            normal = _paths(graph)
            _require(normal, f"missing normal path for {role}")
            paths.extend(_summarize(role, path, graph, policy, internal) for path in normal)
    graph = _graph(paths, policy)
    steps = [s for p in paths for s in p["steps"]]
    _require(any(s["kind"] == "access" for s in steps), "missing protected access")
    errors = [dict(s, actor=p["actor"]) for p in paths for s in p["steps"] if not s.get("valid", True)]
    observed = {(p["actor"], s["receiver"]) for p in paths for s in p["steps"]
                if s["kind"] in ("fetch_or", "fetch_and", "load")}
    expected = {(role, origin) for role, mapping in policy.atomics.items() for origin in mapping}
    _require(observed == expected, "missing atomic site")
    locations = defaultdict(set)
    for s in steps:
        if s["kind"] in ("fetch_or", "fetch_and"):
            locations[s["resource"]].add(s["kind"])
    words = {word for mapping in policy.atomics.values() for word in mapping.values()}
    _require(words == locations.keys() and all(len(ops) == 2 for ops in locations.values()), "missing atomic handoff")
    publication = None
    if policy.publication:
        publication = _publication(paths, units, policy.publication)
    else:
        _require(not any(s["kind"] == "fence" for s in steps), "unbound publication fence")
    return dict(paths=paths, graph=graph, weak_edges=errors, publication=publication,
                source={role: dict(target=u["target_id"], fingerprint=u["unit_fingerprint"],
                                   receipt=canonical_digest(u["source_receipt"])) for role, u in units.items()},
                profile=profile["configuration"], compiler=inventory["frontend"],
                revision=inventory["source_revision"], dirty=inventory["source_dirty"],
                contention="unbounded", scheduler_fairness="unproved",
                status="violated" if errors or "cycle" in graph else "derived")


def lock_interleavings(evidence, indices, *, limit=10000):
    """Explore lock projections of chosen paths, retaining the shortest stalled schedule.

    A witness still needs a client check for joint feasibility of branch
    prefixes. The universal order proof is independent of this bounded search.
    """
    paths = [evidence["paths"][i] for i in indices]
    _require(not any(p.get("panic_prefix") for p in paths), "lock search requires complete paths")
    actions = [[s for s in p["steps"] if s["kind"] in ("lock", "unlock")] for p in paths]
    _require(actions and all(actions), "expected paths with acquisitions")
    entry = (0,) * len(paths)
    queue = deque([(entry, [])])
    seen = {entry}
    contended = False
    while queue:
        pcs, history = queue.popleft()
        owners = {}
        for i, pc in enumerate(pcs):
            # A completed interval in one task cannot release a lock
            # held by another task at this joint program counter.
            active = set()
            for s in actions[i][:pc]:
                if s["kind"] == "lock":
                    active.add(s["resource"])
                else:
                    active.remove(s["resource"])
            _require(active.isdisjoint(owners), "multiple owners of one mutex")
            owners.update(dict.fromkeys(active, i))
        blocked, advanced = [], False
        for i, pc in enumerate(pcs):
            if pc == len(actions[i]):
                continue
            step = actions[i][pc]
            event = dict(step, actor=paths[i]["actor"], task=i)
            if step["kind"] == "lock" and step["resource"] in owners:
                blocked.append(dict(event, owner=owners[step["resource"]]))
                contended = True
                continue
            advanced = True
            next_pcs = (*pcs[:i], pc + 1, *pcs[i + 1:])
            if next_pcs not in seen:
                seen.add(next_pcs)
                _require(len(seen) <= limit, "incomplete lock search")
                queue.append((next_pcs, history + [event]))
        if blocked and not advanced:
            return dict(status="stalled", history=history, blocked=blocked, states=len(seen))
    return dict(status="checked", contended=contended, states=len(seen))
