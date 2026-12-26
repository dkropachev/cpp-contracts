"""Finite ownership semantics for rustc's generated Future and drop shim."""

from collections import deque
from dataclasses import dataclass, replace

from ..shared.schema import canonical_digest
from .progress import _segments
from .suspension import _await_paths, check_await_paths


def _require(test, reason):
    if not test:
        raise ValueError(reason)


def _index(values, index):
    _require(type(index) is int and 0 <= index < len(values), "invalid frame index")
    return values[index]


def _awaits(frame, budget):
    """Recover the same __awaitee through the two distinct rustc layouts."""
    report = check_await_paths(frame)
    if report["status"] != "checked":
        report = _await_paths(frame, direct_drop=False)
        _require(report["status"] == "linked", report.get("reason"))
    rows = report["states"]
    promoted, lowered = (_segments(frame, rows, stage, budget) for stage in (False, True))
    for key in promoted:
        _require({(e, t) for e, t, _ in promoted[key]} == {(e, t) for e, t, _ in lowered[key]},
                 f"promoted and lowered paths differ at {key}")
    layout = frame["layout"]
    _require(len(layout["variants"]) == len(frame["variants"]), "different state counts")
    for variant in layout["variants"]:
        _require(len(set(variant)) == len(variant), "duplicate frame slot")
        for member in variant:
            _index(layout["saved"], member)
    for row in rows:
        pin = row["pin"]
        saved = _index(layout["variants"][row["variant"]], pin["field"])
        field = layout["saved"][saved]
        _require(saved == pin["saved"] and field["await"] and field["type"] == pin["type"]
                 and field["needs_drop"] is pin["needs_drop"], "pin differs from lowered layout")
        original, = [v for v in frame["await_locals"]
                     if all(v[k] == field[k] for k in ("scope", "source"))]
        row["local"] = original["local"]
        block = frame["poll_blocks"][pin["block"]]
        call, = [b for b in frame["blocks"] if b.get("def_hash") == block["def_hash"]
                 and b["source"] == block["source"] and b["facts"]["dest"] == [pin["local"]]]
        facts = call["facts"]
        loan, reborrow = facts["assignments"][-2:]
        _require(loan["value"] == {"mut": [row["local"]]}
                 and reborrow["value"] == {"mut": [*loan["dest"], "*"]}
                 and facts["args"] == [{"move": reborrow["dest"]}]
                 and frame["blocks"][row["poll"]]["facts"]["args"][0] == {"move": [pin["local"]]},
                 "promoted pin points to another local")
        # Link the producer as well as the consumer. Two simultaneously
        # live futures can have identical Rust types and different origins.
        poll = frame["blocks"][row["poll"]]
        producer, = [b for b in frame["blocks"] if b.get("callee") == "std::future::IntoFuture::into_future"
                     and b["source"] == poll["source"]]
        dest, = producer["facts"]["dest"]
        moves = frame["blocks"][producer["normal"]]["facts"]["assignments"]
        _require({"dest": [row["local"]], "value": {"move": [dest]}} in moves,
                 "promoted await does not move the IntoFuture result")
        lowered_call, = [b for b in frame["poll_blocks"] if b.get("def_hash") == producer["def_hash"]
                         and b["source"] == poll["source"] and b["ownership"]["term"]["dest"] == dest]
        row["producer"] = lowered_call["block"]
    return {r["variant"]: r for r in rows}, promoted


@dataclass(frozen=True)
class _Value:
    # Drop debt follows moves out of a frame slot until a call, drop or return.
    owned: bool = False
    flag: bool | None = None
    loans: frozenset = frozenset()
    origin: int | str | None = None


def _frozen(env):
    return tuple(sorted(env.items(), key=lambda pair: str(pair[0])))


def _snapshot(env):
    return {k: v for k, v in env.items() if isinstance(k, str)}


def _describe(env):
    return {str(k): dict(owned=v.owned, flag=v.flag, loans=sorted(v.loans), origin=v.origin)
            for k, v in env.items()}


class _Machine:
    def __init__(self, frame, budget):
        self.frame = frame
        self.budget = budget
        self.path = []
        self.layout = frame["layout"]
        self.slots = {f"{key[0]}{i}": value for key in ("captures", "saved")
                      for i, value in enumerate(self.layout[key])}
        for value in self.slots.values():
            _require(type(value["needs_drop"]) is bool, "unknown destruction rule")
        self.awaits, self.promoted = _awaits(frame, budget)
        self.root, = {a["pin"]["frame"] for a in self.awaits.values()}
        self.pins = {a["pin"]["block"]: v for v, a in self.awaits.items()}
        self.polls = {a["repoll"]: v for v, a in self.awaits.items()}
        self.pending = {a["pending_return"]: v for v, a in self.awaits.items()}
        self.states = {}
        self.edges = {}
        self.queue = deque()
        self.ids = {}

    def slot(self, place):
        if type(place) is int:
            _require(place >= 0, "invalid local")
            return place
        _require(type(place) is list and place[0] == self.base, "unknown frame alias")
        if len(place) == 2:
            _index(self.layout["captures"], place[1])
            return f"c{place[1]}"
        _, variant, field = place
        return f"s{_index(_index(self.layout['variants'], variant), field)}"

    def release(self, env, slot, *, shared=False):
        """End dead non-owning reborrows. A later use requires a new definition."""
        for key, val in list(env.items()):
            if key in env and any(root == slot and (exclusive or not shared)
                                  for root, exclusive in val.loans):
                _require(not val.owned, f"outstanding loan held by {key} on {slot}")
                del env[key]
                self.release(env, key)

    def read(self, env, inputs):
        loans = set()
        owned = False
        flag = origin = None
        for kind, place in inputs:
            if kind == "bool" and type(place) is bool:
                flag = place
                continue
            _require(kind in ("move", "read", "exclusive", "borrow", "project"),
                     f"missing alias rule for {kind}")
            key = self.slot(place)
            _require(key in env, f"use of moved or absent {key}")
            value = env[key]
            if kind == "project":
                _require(type(key) is int and not value.owned, "partial move of a frame resource")
            if kind == "move":
                self.release(env, key)
                del env[key]
                owned |= value.owned
            elif kind in ("borrow", "exclusive") and type(key) is str:
                self.release(env, key, shared=kind == "borrow")
                loans.add((key, kind == "exclusive"))
                continue
            elif kind == "read" and type(key) is str:
                self.release(env, key, shared=True)
            loans.update(value.loans)
            if len(inputs) == 1:
                flag = value.flag
                if kind == "move":
                    origin = value.origin
        return _Value(owned, flag, frozenset(loans), origin)

    def write(self, env, place, value):
        key = self.slot(place)
        _require(key != self.base, "frame pointer overwritten")
        self.release(env, key)
        _require(key not in env or not env[key].owned, f"overwrite of live resource {key}")
        _require(all(root in env and root != key for root, _ in value.loans), "dangling loan")
        if key in self.slots:
            owned = self.slots[key]["needs_drop"]
            _require(owned or not value.owned, "ownership lost in assignment")
            value = replace(value, owned=owned)
        env[key] = value

    def dispatch(self, env, variant):
        block = self.graph[0]
        ops = block["ownership"]
        statements = ops["statements"]
        tag, dest, inputs = statements[-1]
        _require(tag == "tag" and inputs == [["read", [self.base]]]
                 and ops["inputs"] == [["move", dest]], "missing frame discriminant")
        env[1] = _Value()
        if not self.drop:
            env[2] = _Value()
            _require(statements[-2] == ["self", self.base, [["read", 1]]],
                     "self is not the input Pin")
            for kind, target, inputs in statements[:-2]:
                _require(kind in ("assign", "compute") and type(target) is int, "unexpected entry mutation")
                self.write(env, target, self.read(env, inputs))
            env[self.base] = _Value()
        else:
            _require(len(statements) == 1, "unexpected drop dispatch mutation")
        target, = [row["target"] for row in block["cases"] if row["value"] == variant]
        return target

    def statements(self, env, block):
        state = result = None
        for op in block["ownership"]["statements"]:
            _require(op, "unknown statement")
            kind, place, *rest = op
            if kind == "clear":
                _require(type(place) is int and place != self.base, "invalid storage reset")
                _require(not env.pop(place, _Value()).owned, f"discarding live local {place}")
            elif kind == "state":
                state_value, = rest
                _require(state is None and place == [self.base] and not self.drop,
                         "invalid state update")
                state = state_value
            else:
                inputs, = rest
                _require(kind in ("assign", "compute", "tag", "Pending", "Ready"), f"unsupported {kind}")
                if place == 0:
                    _require(result is None and kind in ("Pending", "Ready"), "invalid return")
                    result = kind
                value = self.read(env, inputs)
                if kind != "assign":
                    value = replace(value, flag=None, origin=None)
                self.write(env, place, value)
        return state, result

    def intern(self, phase, variant, env):
        key = phase, variant, _frozen(env)
        if key not in self.ids:
            name = f"{phase}.{variant}.{len(self.ids)}"
            self.ids[key] = name
            self.states[name] = dict(phase=phase, variant=variant, values=_describe(env))
            if phase in ("start", "poll", "waiting", "cancel"):
                self.queue.append((name, phase, variant, env.copy()))
        return self.ids[key]

    def emit(self, phase, variant=0, env=None):
        dest = self.intern(phase, variant, env or {})
        key = (self.source, dest)
        self.edges.setdefault(key, dict(source=self.source, target=dest, path=self.path.copy()))

    def finish(self, env, phase):
        if phase == "ready":
            env.pop(0)
        left = [key for key, value in env.items() if value.owned]
        _require(not left, f"live resources at {phase}: {left}")
        self.emit(phase)

    def walk(self, pc, env, prefix=(), cleanup=False):
        self.budget -= 1
        self.path = [self.source, self.stage, *prefix, pc]
        _require(self.budget >= 0, "frame state budget exhausted")
        block = self.graph[pc]
        _require(block["cleanup"] is cleanup, "cleanup edge mismatch")
        if not self.drop and pc in self.pins and (prefix or self.phase != "poll"):
            variant = self.pins[pc]
            pin = self.awaits[variant]["pin"]
            slot = f"s{pin['saved']}"
            _require(slot in env and env[slot].origin == self.awaits[variant]["producer"],
                     "pin of absent or substituted saved local")
            if self.phase == "waiting":
                _require(variant == self.variant and _snapshot(env) == self.before,
                         "resume changed the saved state")
            self.emit("poll", variant, env)
            return
        _require(pc not in prefix, "cycle outside poll boundaries")
        key = (pc, _frozen(env))
        if key in self.seen:
            return
        self.seen.add(key)
        path = prefix + (pc,)
        state, result = self.statements(env, block)
        kind = block["kind"]
        if kind == "return":
            _require(not cleanup, "normal return from cleanup")
            if self.drop:
                _require(state is result is None, "drop changed the result")
                self.finish(env, "cancelled")
            else:
                _require(result == block["result_variant"] and state == block["saved_variant"],
                         "inconsistent poll result")
                if result == "Pending":
                    _require(self.pending[pc] == state == self.variant and self.phase == "poll",
                             "Pending restored another variant")
                    saved = _snapshot(env)
                    keep = {f"s{i}" for i in self.layout["variants"][state]}
                    for key in list(saved):
                        if key.startswith("s") and key not in keep:
                            saved.pop(key)
                    _require(saved == {k: v for k, v in self.before.items() if k in keep or k.startswith("c")}
                             and all(k in saved or not v.owned for k, v in env.items()),
                             "Pending changed saved ownership, loans or flags")
                    self.emit("waiting", state, saved)
                else:
                    _require(result == "Ready" and state == 1, "wrong completion state")
                    self.finish(env, "ready")
            return
        if kind == "unwind":
            _require(cleanup and state == (None if self.drop else 2), "missing poison or unwind")
            self.finish(env, "panic")
            return
        _require(state is result is None, "early state write")
        ops = block["ownership"]
        args = self.read(env, ops["inputs"])
        if kind == "goto":
            target, = block["successors"]
            self.walk(target, env, path, cleanup)
        elif kind == "switch":
            targets = block["successors"]
            if args.flag is not None:
                arms = {c["value"]: c["target"] for c in block["cases"]}
                targets = [arms.get(int(args.flag), block["otherwise"])]
            possible = [t for t in targets if self.graph[t]["kind"] != "unreachable"]
            _require(possible, "no feasible switch arm")
            for target in dict.fromkeys(possible):
                self.walk(target, env.copy(), path, cleanup)
        else:
            _require(kind in ("drop", "poll", "call"), f"unsupported {kind}")
            term = ops["term"]
            unwind = term["unwind"]
            normal = block["normal"]
            cleanup_edge = type(unwind) is int
            _require(block["successors"] == [normal] + ([unwind] if cleanup_edge else []),
                     "missing normal or unwind successor")
            if kind == "drop":
                self.destroy(env, block, term["drop"])
            elif kind == "poll" or pc in self.pins:
                v = self.polls[pc] if kind == "poll" else self.pins[pc]
                pin = self.awaits[v]["pin"]
                _require(v == self.variant and args.loans == {(f"s{pin['saved']}", True)},
                         "unexpected pin loan")
                if kind == "poll":
                    _require(ops["inputs"][0] == ["move", pin["local"]], "poll moved another pin")
                else:
                    _require(term["dest"] == pin["local"], "pin local changed")
            if cleanup_edge:
                _require(not cleanup, "nested cleanup edge")
                self.walk(unwind, env.copy(), path, True)
            elif unwind == "terminate" and cleanup:
                self.emit("abort")
            else:
                raise ValueError(f"missing unwind rule for {unwind}")
            if kind != "drop":
                # A returning call has consumed its inputs. A poll result
                # cannot retain the temporary Pin or task context loan.
                loans = args.loans if kind == "call" else frozenset()
                origin = pc if any(pc == a["producer"] for a in self.awaits.values()) else None
                self.write(env, term["dest"], _Value(loans=loans, origin=origin))
            self.walk(normal, env, path, cleanup)

    def destroy(self, env, block, place):
        key = self.slot(place)
        _require(key in env, f"drop of moved or absent {key}")
        if key in self.slots:
            expected = [block["local"]]
            if "capture" in block:
                expected.append(block["capture"])
            else:
                expected.extend([block["variant"], block["field"]])
            _require(place == expected and block["drop_type"] == self.slots[key]["type"]
                     and env[key].owned, "destructor differs from live field")
        else:
            _require(key == block["local"], "destructor local mismatch")
        self.release(env, key)
        del env[key]

    def run(self):
        start = {k: _Value(v["needs_drop"], origin=k) for k, v in self.slots.items() if k.startswith("c")}
        self.intern("start", 0, start)
        while self.queue:
            self.source, self.phase, self.variant, env = self.queue.popleft()
            self.before = _snapshot(env)
            self.drop = self.phase == "cancel"
            self.stage = "drop_blocks" if self.drop else "poll_blocks"
            self.graph = self.frame[self.stage]
            self.base = 1 if self.drop else self.root
            self.path = [self.source, self.stage, 0]
            self.seen = set()
            if self.phase == "poll":
                pc = self.awaits[self.variant]["pin"]["block"]
            else:
                if not self.drop:
                    self.emit("cancel", self.variant, env)
                pc = self.dispatch(env, self.variant)
            self.walk(pc, env)
        for v in self.awaits:
            _require(any(s["phase"] == "waiting" and s["variant"] == v for s in self.states.values()),
                     f"unreachable suspension {v}")


def check_frame(frame, *, budget=32768):
    """Compute the reachable ownership relation. This is not a kernel verdict."""
    machine = None
    try:
        machine = _Machine(frame, budget)
        machine.run()
        return dict(status="checked", frame=canonical_digest(frame), awaits=machine.awaits,
                    states=machine.states, transitions=list(machine.edges.values()),
                    promoted=machine.promoted)
    except (AttributeError, KeyError, IndexError, ValueError, TypeError, RecursionError) as error:
        return dict(status="unsupported", reason=str(error),
                    path=machine.path if machine is not None else ["layout"])


_TERMINAL = {"cancelled", "ready", "panic", "abort"}


def _abstract_name(frame, state):
    phase, variant = state["phase"], state["variant"]
    if phase in _TERMINAL:
        _require(not state["values"], "terminal has residual frame values")
        return phase
    keep = {f"s{i}" for i in frame["layout"]["variants"][variant]}
    fields = {k: v for k, v in state["values"].items() if k in keep or k.startswith("c")}
    for key, value in state["values"].items():
        if key not in fields:
            _require(not value["owned"], "projection hides live ownership")
        else:
            _require(all(root in fields for root, _ in value["loans"]), "projection hides a loan root")
    return f"{phase}.{variant}.{canonical_digest(fields)}"


def _protocol(frame, report):
    """Generate legal edges independently from the *promoted* yield relation."""
    names = {key: _abstract_name(frame, state) for key, state in report["states"].items()}
    states = {names[k]: v for k, v in report["states"].items()}
    edges = {}

    def allow(source, target, event):
        if target in states:
            edges[f"a{len(edges)}"] = {"from": source, "to": target, "event": event}

    for name, state in states.items():
        phase, variant = state["phase"], state["variant"]
        if phase in _TERMINAL:
            continue
        # The scheduler need not poll, and an opaque call may never return.
        allow(name, name, "delay")
        if phase in ("start", "waiting"):
            allow(name, name.replace(phase, "cancel"), "cancel")
        if phase == "waiting":
            allow(name, name.replace(phase, "poll"), "resume")
            continue
        for end in ("panic", "abort"):
            allow(name, end, end)
        if phase == "cancel":
            allow(name, "cancelled", "cancelled")
            continue
        if phase == "poll":
            allow(name, name.replace(phase, "waiting"), "pending")
        section = "entry" if phase == "start" else f"{variant}.ready"
        for outcome, v in sorted({end for _, end, _ in report["promoted"][section]}):
            if outcome == "returned":
                allow(name, "ready", "ready")
            elif outcome == "poll":
                for other in states:
                    if other.startswith(f"poll.{v}."):
                        allow(name, other, "poll")
    return names, dict(states=list(states), initial=names["start.0.0"], transitions=edges,
                       terminal={s: s for s in states if s in _TERMINAL}, fairness={})


def derive_frame(bundle, unit, frame, *, tools):
    """Source adapter for make_obligations and verify_transfer's derive callback."""
    from ..verification.check import file_hash
    from .extract import rust_frontend_identity
    from .refinement import rust_source

    source = rust_source(bundle, unit, frame)
    files = rust_frontend_identity()["files"]
    files["driver/binary"] = source["compiler"]["driver_sha256"]
    _require(canonical_digest(files) == source["frontend_sha256"], "stale frame frontend")
    report = check_frame(frame)
    if report["status"] != "checked":
        raise ValueError(f"{report['path']}: {report['reason']}")
    states = report["states"]
    edges = {}
    terminal = {}
    for key, state in states.items():
        if state["phase"] in _TERMINAL:
            terminal[key] = state["phase"]
        else:
            edges[f"delay.{key}"] = {"from": key, "to": key, "event": "delay", "operation": "frame"}
    for i, row in enumerate(report["transitions"]):
        src, dst = row["source"], row["target"]
        event = states[dst]["phase"]
        if event == "poll" and states[src]["phase"] == "waiting":
            event = "resume"
        elif event == "waiting":
            event = "pending"
        edges[f"step{i}"] = {"from": src, "to": dst, "event": event, "operation": "frame"}
    concrete = dict(states=list(states), initial="start.0.0", transitions=edges,
                    terminal=terminal, fairness={})
    names, abstract = _protocol(frame, report)
    # An abstract class satisfies a predicate only when every concrete
    # representative does, even if they differ in transient stack locals.
    suspended, exits = set(), set()
    pinned, empty = set(names.values()), set(names.values())
    for key, state in states.items():
        phase, variant = state["phase"], state["variant"]
        if phase == "waiting":
            suspended.add(names[key])
        if not variant:
            pinned.discard(names[key])
        else:
            await_ = report["awaits"][variant]
            slot = state["values"].get(f"s{await_['pin']['saved']}")
            if (not slot or slot["owned"] is not await_["pin"]["needs_drop"]
                    or slot["origin"] != await_["producer"]):
                pinned.discard(names[key])
        if phase in ("ready", "cancelled", "panic"):
            exits.add(names[key])
        if phase == "abort" or any(v["owned"] or v["loans"] for v in state["values"].values()):
            empty.discard(names[key])
    claims = {
        "saved-awaitee": dict(kind="lemma", trigger=sorted(suspended), outcome=sorted(pinned),
                             allowed_premises=[]),
        "frame-consumed": dict(kind="safety", trigger=sorted(exits), outcome=sorted(empty),
                               allowed_premises=[], lemmas=["saved-awaitee"]),
    }
    return dict(sources={"frame": source}, operations={"frame": {"owner": "driver", "binding": "frame"}},
                claims=claims, concrete=concrete, abstract=abstract, abstraction=names,
                premises={}, tools={**tools, "frame-adapter": file_hash(__file__)})


def verify_frame(bundle, unit, frame, toolchain_lock, output, proof_tools, *, tools):
    """Kernel-check the relation for this compiler receipt, rederiving it twice."""
    from ..verification.transfer import verify_transfer
    from .refinement import make_obligations

    def derive():
        return derive_frame(bundle, unit, frame, tools=tools)

    return verify_transfer(make_obligations(**derive()), toolchain_lock, output, proof_tools,
                           derive=derive)
