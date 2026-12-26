"""Derive a one-ID reservation protocol from Rust MIR under explicit memory rules."""

from dataclasses import dataclass, replace
import json
from pathlib import Path

from .effects import at, result, trace_effects
from .memory import ATOMIC, ORDER, guarded_paths, publication_orders, rmw
from .extract import extract_rust_shared_input
from .refinement import make_obligations, rust_source
from ..verification.check import file_hash
from ..verification.finite import check_invariant
from ..verification.transfer import verify_transfer

ROLES = {"claim", "install", "cancel", "complete", "take", "release", "scan"}
GENERATION = ("arg", 2)


def _receiver(field):
    return ("ref", at(("arg", 1), "*", "." + field))


def _atomic(graph, role):
    paths = trace_effects(graph)["paths"]
    path, = paths
    event, returned = path["events"]
    if not path["returned"] or event[2] != ATOMIC + ("fetch_or" if role == "claim" else "fetch_and"):
        raise ValueError("unexpected atomic operation")
    rmw(event, _receiver("used"), 0, 1)
    decision = ("Eq", ("BitAnd", result(0), ("u64", 1)), ("u64", 0))
    if returned == ("return", decision if role == "claim" else "unit"):
        return event, None
    if role == "claim" and returned == ("return", True):
        return event, True
    raise ValueError("unsupported atomic return")


@dataclass(frozen=True)
class Action:
    """A guarded path after substituting lock receivers and symbolic inputs."""

    status: str | None = None
    matching: bool | None = None
    visible: bool | None = None
    write: str | None = None
    generation: bool | None = None
    tracker: bool | None = None
    returned: bool | str = "unit"
    wrong_slot: bool = False


def _publication(role, graph, path):
    """Bind both OnceLock locations, initialization, and the observation result."""
    if role not in ("install", "scan"):
        return set(), None
    events = path["events"]
    init, read = ("published", "closed") if role == "install" else ("closed", "published")
    closure, = graph["closures"]
    body, = trace_effects(closure["effects"])["paths"]
    if (body["events"] != (("return", ("tuple",)),) or events[0] != (
            "call", "std", "std::sync::OnceLock::<T>::get_or_init", _receiver(init),
            ("closure", closure["def_path"]))):
        raise ValueError("unsupported publication initializer")
    index = events.index(("call", "std", "std::sync::OnceLock::<T>::get", _receiver(read)))
    fence, = [i for i, e in enumerate(events) if e[:3] == ("call", "core", "std::sync::atomic::fence")]
    if (not 0 < fence < index or events[fence][3] not in [
            ("construct", ORDER, ordering) for ordering in ("SeqCst", "AcqRel", "Acquire", "Release")]
            or events[index + 1] != ("call", "core", "std::option::Option::<T>::is_some", ("ref", result(index)))
            or events[index + 2][:2] != ("branch", result(index + 1))):
        raise ValueError("unsupported publication observation")
    visible = events[index + 2][2]
    guards = path["guards"]
    if (type(visible) is not bool or len(guards) != int(role == "install" or visible)
            or role == "install" and not guards[0]["acquired"] < fence < index < guards[0]["released"]
            or role == "scan" and visible and guards[0]["acquired"] <= index + 2):
        raise ValueError("observation outside required lock order")
    return {0, fence, index, index + 1, index + 2}, visible


def _decode(role, graph, path):
    """Consume every call, test, write and destructor on this normal path."""
    events, guards = path["events"], path["guards"]
    consumed, visible = _publication(role, graph, path)
    if not path["returned"] or not guards and role != "scan":
        raise ValueError("expected a complete critical section")
    facts = {"visible": visible}
    reads, writes = {}, {}
    for n, guard in enumerate(guards):
        start, stop = guard["acquired"], guard["released"]
        mutex = guard["mutex"]
        if n == 0 and mutex == _receiver("neighbor"):
            facts["wrong_slot"] = True
        elif n == 0 and mutex != _receiver("slot"):
            raise ValueError("unknown slot mutex")
        if n and (n != 1 or mutex != _receiver("tracker") or
                  not guards[0]["acquired"] < start < stop < guards[0]["released"]):
            raise ValueError("tracker access must nest inside slot guard")
        if (events[start - 1] != ("call", "std", "std::sync::Mutex::<T>::lock", mutex)
                or events[stop] != ("drop", result(start))):
            raise ValueError("unsupported lock or release")
        consumed.update((start - 1, start, stop))
        for i in guard["uses"]:
            mutable = events[i][2] == "std::ops::DerefMut::deref_mut"
            for field in ("tracker",) if n else ("generation", "status"):
                place = at(result(i), "*") if n else at(result(i), "*", "." + field)
                (writes if mutable else reads)[place] = (field, stop)
            consumed.add(i)

    def record(field, value):
        if field in facts:
            raise ValueError("repeated predicate or write")
        facts[field] = value

    for i, event in enumerate(events):
        if i in consumed:
            continue
        if event[0] == "return" and (type(event[1]) is bool if role != "install" and role != "scan"
                                     else event[1] == "unit"):
            record("returned", event[1])
        elif event[0] == "write" and event[1] in writes and i < writes[event[1]][1]:
            field, value = writes[event[1]][0], event[2]
            if field == "status" and value[:2] == ("construct", "Status") and len(value) == 3:
                record("write", value[2])
            elif field == "generation" and role == "install" and value in (GENERATION, ("u64", 0)):
                record("generation", value == GENERATION)
            elif field == "tracker" and type(value) is bool:
                record("tracker", value)
            else:
                raise ValueError("unknown guarded write")
        elif event[0] == "branch":
            test, value = event[1:]
            if facts.keys() & {"write", "tracker", "generation"}:
                raise ValueError("branch after slot write")
            if test in reads and reads[test][0] == "status" and i < reads[test][1]:
                record("status", value)
            elif (role == "complete" and test[0] in ("Ne", "Eq") and test[1] in reads and reads[test[1]][0] == "generation"
                  and i < reads[test[1]][1] and test[2] == GENERATION and type(value) is bool):
                record("matching", value == (test[0] == "Eq"))
            else:
                raise ValueError("unsupported guarded test")
        else:
            raise ValueError(f"unsupported synchronization effect {event}")
    return Action(**facts)


@dataclass(frozen=True)
class Slot:
    # Equality abstraction. A fresh claim renames the new generation "current".
    used: int = 0
    owner: str = "idle"
    status: str = "Free"
    current: bool = False
    tracked: bool = False
    accepted: int = 0
    delivered: int = 0
    shutdown: str = "open"

    def violation(self):
        if self.used != int(self.owner != "idle"):
            return "reservation lost"
        if self.status != "Free" and not self.current:
            return "wrong generation"
        if self.tracked != (self.status == "Abandoned"):
            return "lost tracker update"
        if self.owner == "retiring" and self.status != "Free":
            return "early clear"
        if self.accepted > 1 or self.delivered > 1:
            return "duplicate delivery"
        if self.status == "Waiting" and self.shutdown in ("locked", "skipped"):
            return "missed publication"
        if self.status not in {
            "idle": ("Free",), "claimed": ("Free",), "owned": ("Waiting", "Ready"),
            "orphan": ("Abandoned",), "retiring": ("Free",),
        }[self.owner]:
            return "wrong owner"

    def apply(self, role, action, matching):
        if action.wrong_slot:
            return "wrong slot"
        # The tag may still equal a previous generation while Free. An
        # incoming response must be inert in *both* equality branches.
        if role == "complete" and (not matching or self.status == "Free") and (
                action.write or action.tracker is not None or action.returned):
            return "wrong generation"
        target = replace(self, status=action.write or self.status,
                         current=self.current if action.generation is None else action.generation,
                         tracked=self.tracked if action.tracker is None else action.tracker)
        if role == "install":
            target = replace(target, owner="owned")
        elif role == "scan":
            target = replace(target, shutdown="locked" if action.visible else "skipped")
        elif role == "cancel":
            target = replace(target, owner="retiring" if action.returned else "orphan")
        elif role == "complete":
            if action.write == "Ready" or action.returned:
                if self.status not in ("Waiting", "Abandoned"):
                    return "duplicate delivery"
                target = replace(target, accepted=self.accepted + 1)
            if action.returned:
                target = replace(target, owner="retiring")
        elif role == "take" and action.returned:
            if self.status != "Ready":
                return "premature delivery"
            target = replace(target, owner="retiring", delivered=self.delivered + 1)
        return target.violation() or target


def _steps(state, actions, orders):
    if isinstance(state, str):
        return
    s = state
    event, unconditional = actions["claim"]
    old, word = rmw(event, _receiver("used"), s.used, 1)
    if unconditional or (old & 1) == 0:
        yield "claim", ("duplicate claim" if s.owner != "idle" else
                        Slot(used=word, owner="claimed", shutdown=s.shutdown))
    else:
        yield "claim", s

    def run(role, *, visible=None, matching=True):
        action, = [a for a in actions[role] if a.status in (None, s.status)
                   and a.visible == visible and a.matching in (None, matching)]
        return s.apply(role, action, matching)

    # A completion races every critical section, including after a previous
    # delivery. The equality test splits incoming generations exhaustively.
    for matching in (True, False):
        yield "complete", run("complete", matching=matching)
    if s.owner == "claimed":
        for visible in (True, False):
            # A prior scan that locked hands closure to us via mutex release.
            # A skipped scan forces visibility only through the two fences.
            allowed = {
                "open": not visible, "closing": True,
                "locked": any(o["first_lock"] == "scan" and o["left_observes"] == visible for o in orders),
                "skipped": any(not o["right_observes"] and o["left_observes"] == visible for o in orders),
            }
            if allowed[s.shutdown]:
                yield "install", run("install", visible=visible)
    if s.owner == "owned":
        yield "take", run("take")
        yield "cancel", run("cancel")
    if s.owner == "retiring":
        _, word = rmw(actions["release"][0], _receiver("used"), s.used, 1)
        target = Slot(used=word, shutdown=s.shutdown)
        yield "release", target.violation() or target
    if s.shutdown == "open":
        yield "scan", replace(s, shutdown="closing")
    elif s.shutdown == "closing":
        for visible in (True, False):
            # Only a waiter still depends on scan seeing this installation.
            # If it exists it observed the flag absent and acquired first.
            if s.status != "Waiting" or any(
                    not o["left_observes"] and o["right_observes"] == visible for o in orders):
                yield "scan", run("scan", visible=visible)
    elif s.owner in ("orphan", "idle"):
        yield "destroy", "destroyed"


PREMISES = {
    "rmw": "AtomicU64 RMWs read the previous word in modification order. Intervening RMWs preserve release sequences.",
    "mutex": "Successful guards are exclusive. Unlock publishes protected writes to the next lock of that mutex.",
    "once": "Successful OnceLock initialization publishes once. A miss is coherence-before publication.",
    "fences": "SC fences have a common order respecting coherence across bracketed operations.",
    "caller": "Same initially empty object. Only a winning caller installs a fresh nonzero generation. "
              "Serialize use of that handle until cancellation or delivery. No other mutations, panic or poison. "
              "Scan once. Only a true cancellation, take or completion schedules one release.",
    "lifetime": "Destruction consumes the final reference after shutdown with no live handle or active operation.",
}


def _protocol():
    """The target automaton is independent of extracted transitions."""
    idle, claimed = "idle/Free", "claimed/Free"
    waiting, ready = "owned/Waiting", "owned/Ready"
    orphan, retiring = "orphan/Abandoned", "retiring/Free"
    active = [idle, claimed, waiting, ready, orphan, retiring]
    edges = []

    def edge(src, event, dst):
        edges.append({"from": src, "event": event, "to": dst})

    for state in active:
        edge(state, "claim", claimed if state == idle else state)
        edge(state, "complete", state)  # stale or already delivered
        edge(state, "scan", state)  # publication before processing this ID
    for outcome in (waiting, ready):
        edge(claimed, "install", outcome)
    for event in ("complete", "scan"):
        edge(waiting, event, ready)
    edge(waiting, "take", waiting)
    edge(ready, "take", retiring)
    edge(waiting, "cancel", orphan)
    edge(ready, "cancel", retiring)
    edge(orphan, "complete", retiring)
    edge(retiring, "release", idle)
    for state in (idle, orphan):
        edge(state, "destroy", "destroyed")
    # Failed observations end the prefix. The safety proof must rule them
    # out, even when the abstract automaton allows failure.
    for state in active:
        edge(state, "fault", "unsafe")
    return {
        "initial": idle, "states": active + ["destroyed", "unsafe"],
        "terminal": {"destroyed": "destroyed", "unsafe": "unsafe"}, "fairness": {},
        "transitions": {str(i): step for i, step in enumerate(edges)},
    }


def derive_concurrency(bundle, units, tools):
    """Build transfer inputs for the reservation ABI in docs/rust-concurrency.md.

    Unsupported paths raise ValueError. Unsafe operations remain in the graph
    with explicit bad states so they reach the kernel as false obligations.
    """
    if units.keys() != ROLES:
        raise ValueError("expected all reservation operations")
    sources = {name: rust_source(bundle, unit) for name, unit in sorted(units.items())}
    if (len({s["profile_id"] for s in sources.values()}) != 1
            or len({s["def_hash"] for s in sources.values()}) != len(ROLES)):
        raise ValueError("expected distinct functions in one Rust profile")
    actions = {}
    graphs = {name: units[name]["source_receipt"]["effects"] for name in sources}
    for name, graph in graphs.items():
        if not graph or graph["arguments"] != (2 if name in ("install", "complete") else 1):
            raise ValueError("unsupported reservation operation signature or missing MIR")
        if name in ("claim", "release"):
            actions[name] = _atomic(graph, name)
        else:
            actions[name] = [_decode(name, graph, path) for path in guarded_paths(graph)]
    orders = publication_orders(*((graphs[role]["blocks"], "once-init", "once-read")
                                  for role in ("install", "scan")))
    closure = check_invariant(Slot(), lambda s: _steps(s, actions, orders), lambda s: None, limit=256)
    if closure["status"] != "closed":
        raise ValueError(closure["reason"])

    states = {s: str(s) for s in closure["states"]}
    # The abstract protocol forgets the bit, generation and counters only
    # after checking their agreement with ownership on each transition.
    terminal = {s: "destroyed" if s == "destroyed" else "unsafe" for s in states if isinstance(s, str)}
    alpha = {name: terminal[s] if isinstance(s, str) else s.owner + "/" + s.status for s, name in states.items()}
    edges = {}
    for state, op, target in closure["transitions"]:
        src, dst = states[state], states[target]
        event = "fault" if alpha[dst] == "unsafe" else op
        edges[src, op, dst] = {"from": src, "to": dst, "event": event, "operation": op}
    concrete = {
        "states": list(states.values()), "initial": states[Slot()], "terminal": terminal, "fairness": {},
        "transitions": {str(i): edge for i, edge in enumerate(edges.values())},
    }

    operations = {op: {"owner": "driver", "binding": op} for op in sources if any(e[1] == op for e in edges)}
    operations["destroy"] = {"owner": "environment", "binding": "lifetime"}
    premises = {k: {"owner": "environment" if k in ("caller", "lifetime") else "library", "statement": v}
                for k, v in PREMISES.items()}
    model = _protocol()
    safe = [s for s in model["states"] if s != "unsafe"]
    if "unsafe" not in alpha.values() and set(alpha.values()) != set(safe):
        raise ValueError("expected all ownership stages to be reachable")
    claim = {"kind": "safety", "trigger": model["states"], "outcome": safe,
             "allowed_premises": list(premises)}
    inputs = {p: file_hash(Path(__file__).with_name(p))
              for p in ("concurrent.py", "memory.py", "effects.py", "synchronization.py")}
    inputs["rustc-driver"] = sources["claim"]["compiler"]["driver_sha256"]
    return dict(sources=sources, operations=operations, claims={"reservation": claim}, premises=premises,
                concrete=concrete, abstract=model,
                abstraction=alpha, tools={**tools, **inputs})


def verify_concurrency(manifest, toolchain_lock, output, tools, *, package, target_dir=None):
    """Re-extract the fixed reservation API before and after proof checking."""
    def derive():
        bundle = extract_rust_shared_input(manifest, package=package, include_uncontracted=True,
                                           target_dir=target_dir)
        units = {}
        for name in ROLES:
            unit, = [u for u in bundle["profiles"][0]["units"] if u["source_receipt"]["def_path"] == name]
            units[name] = unit
        return derive_concurrency(bundle, units, {})

    plan = make_obligations(**derive())
    report = verify_transfer(plan, toolchain_lock, output, tools, derive=derive)
    if report["passed"]:
        report.update(guarantee_level="conditional-source", source_correspondence="checked",
                      scope="One reservation under the selected caller, memory and lifetime contracts")
        (Path(output) / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
