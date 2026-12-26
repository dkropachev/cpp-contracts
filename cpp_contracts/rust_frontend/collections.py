"""Replay ownership of opaque payloads through a Rust Vec<Arc<T>>."""

from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import subprocess

from ..shared.schema import canonical_digest
from ..verification.check import VerificationError
from ..verification.temporal import ModelClaim, verify_safety_model
from ..verification.trace import TransferFailure
from .extract import RustToolError, extract_rust_shared_input
from .frame import check_frame, verify_frame
from .refinement import rust_source


@dataclass(frozen=True)
class Buffer:
    """Logical allocation and alias permission for a contiguous initialized prefix."""

    allocation: int
    epoch: int
    initialized: int
    capacity: int
    exclusive: bool

    def __post_init__(self):
        values = (self.allocation, self.epoch, self.initialized, self.capacity)
        if (any(type(v) is not int or v < 0 for v in values)
                or self.initialized > self.capacity or type(self.exclusive) is not bool):
            raise ValueError("invalid allocation, initialized range or permission")


RULES = Path(__file__).resolve().parents[1] / "verification/Collections.antt"
PREMISES = {
    "allocation": "Successful allocation and growth, representable layouts, no pointer observations.",
    "library": "Pinned Rust Vec, IntoIter, Arc, Weak and Option obey their safe API contracts.",
    "ownership": "Exclusive inputs, no competing handles, no count overflow or reentrant interference.",
    "normal": "Normal edges and cancellation after suspension. Poll, payload drop and cleanup do not unwind.",
}

# A declaration like Iterator::next is insufficient. Match the impl
# rustc selected under the actual body's generic parameter environment.
_IMPLS = {
    "std::clone::Clone::clone": "<std::sync::Arc<T, A> as std::clone::Clone>::clone",
    "std::iter::IntoIterator::into_iter": "<std::vec::Vec<T, A> as std::iter::IntoIterator>::into_iter",
    "std::iter::Iterator::next": "<std::vec::IntoIter<T, A> as std::iter::Iterator>::next",
    "std::ops::Index::index": "<std::vec::Vec<T, A> as std::ops::Index<I>>::index",
}


def _require(test, message):
    if not test:
        raise ValueError(message)


@dataclass(frozen=True)
class _Handle:
    serial: int
    payload: int
    weak: bool = False


@dataclass(frozen=True)
class _Loan:
    target: object
    mutable: bool
    epoch: int
    index: int | None = None


@dataclass(frozen=True)
class _Payload:
    number: int


@dataclass(frozen=True)
class _Some:
    owner: _Handle

    def __post_init__(self):
        _require(isinstance(self.owner, _Handle) and not self.owner.weak,
                 "only Some of a strong handle is supported")


def _owns(value):
    if isinstance(value, tuple):
        return any(_owns(v) for v in value)
    return isinstance(value, (_Payload, _Handle, _Some)) or value in ("vec", "iter", "gate")


class _Path:
    """Turn a concrete MIR path into events. The kernels validate each event."""

    def __init__(self, inputs, flags, mode):
        self.mode = mode
        self.events = []
        self.blocks = []
        self.handles = set()
        self.cells = []
        self.serial = 0
        self.epoch = 0
        self.capacity = None
        self.payloads = []
        self.poll_state = None
        self.env = {}
        bits = iter(flags)
        for i, kind in enumerate(inputs, 1):
            if kind == "payload":
                self.payloads.append(i)
                value = _Payload(i)
            elif kind == "bool":
                value = next(bits)
            else:
                _require(kind == "gate", "unsupported argument")
                value = "gate"
            self.env[(1, i - 1) if mode else (i,)] = value
        if mode:
            self.env[2,] = "context"

    def emit(self, name, *args):
        self.events.append([name, *args])

    def write(self, key, value):
        _require(not _owns(self.env.get(key)), "overwrite of a live owner")
        self.env[key] = value

    def value(self, expr):
        if type(expr) is bool or expr == "unit":
            return expr
        if isinstance(expr, dict):
            if "usize" in expr:
                return expr["usize"]
            if "tuple" in expr:
                return tuple(self.value(v) for v in expr["tuple"])
            if expr.get("type") == "std::option::Option":
                if expr["variant"] == "None":
                    return None
                inner, = expr["fields"]
                return _Some(self.value(inner))
            if "tag" in expr:
                variant = self.env[tuple(expr["tag"])]
                tag, = [v["tag"] for v in expr["variants"] if v["name"] == variant]
                return tag
            for op in ("move", "copy", "ref", "mut"):
                if op not in expr:
                    continue
                key = tuple(expr[op])
                if key[1:] == ("*",) and op in ("ref", "mut"):
                    loan = self.env[key[:1]]
                    _require(isinstance(loan, _Loan) and loan.mutable == (op == "mut"), "invalid reborrow")
                    return loan
                if key[1:] == ("Ready", 0) and op == "copy" and self.env[key[:1]] == "Ready":
                    return "unit"
                _require(key in self.env, "use after move")
                if op == "move":
                    return self.env.pop(key)
                value = self.env[key]
                if op == "copy":
                    _require(not _owns(value), "copy of a linear value")
                    return value
                return _Loan(value, op == "mut", self.epoch)
        raise ValueError(f"unsupported collection operand {expr}")

    def mint(self, payload, weak=False):
        self.serial += 1
        handle = _Handle(self.serial, payload, weak)
        self.handles.add(handle)
        return handle

    def live(self, payload):
        return any(h.payload == payload and not h.weak for h in self.handles)

    def drop(self, value, *, draining=False):
        if isinstance(value, tuple):
            for item in value:
                self.drop(item)
        elif isinstance(value, _Some):
            self.drop(value.owner)
        elif isinstance(value, _Handle):
            _require(value in self.handles, "double release")
            self.handles.remove(value)
            if value.weak:
                self.emit("unweak", value.serial, value.payload)
            else:
                self.emit("drain" if draining else "release", value.serial, value.payload,
                          not self.live(value.payload))
        elif value in ("vec", "iter"):
            for item in self.cells:
                self.drop(item, draining=True)
            self.cells.clear()
            self.epoch += 1
            self.emit("close")
        else:
            _require(value == "gate" or not _owns(value), "unmodeled payload destruction")

    def give(self, value):
        if isinstance(value, tuple):
            for field in value:
                self.give(field)
        elif isinstance(value, _Some):
            self.give(value.owner)
        elif value is None:
            self.emit("absent")
        elif isinstance(value, _Handle) and not value.weak:
            self.emit("retain", value.serial, value.payload)
        else:
            _require(value == "unit", "unsupported return or escaping reference")

    def call(self, block, facts):
        name = block["callee"]
        args = [self.value(v) for v in facts["args"]]
        if name in _IMPLS:
            target = facts.get("collection_impl", {})
            _require(target.get("crate") == "alloc" and target.get("name") == _IMPLS[name],
                     f"unresolved or unsupported impl of {name}")
        crate = "alloc" if name.startswith(("std::sync::", "std::vec::")) else "core"
        _require(facts["crate"] == crate, "unexpected callee crate")
        match name, args:
            case "std::vec::Vec::<T>::new", []:
                capacity = 0
            case "std::vec::Vec::<T>::with_capacity", [int(capacity)] if type(capacity) is int:
                pass
            case "std::sync::Arc::<T>::new", [_Payload(p)]:
                self.emit("create", p)
                return self.mint(p)
            case "std::sync::Arc::<T, A>::downgrade", [_Loan(_Handle(h, p, False), False, _, None)]:
                self.emit("weaken", h, p)
                return self.mint(p, True)
            case "std::sync::Weak::<T, A>::upgrade", [_Loan(_Handle(h, p, True), False)]:
                if self.live(p):
                    self.emit("acquire", h, p)
                    return _Some(self.mint(p))
                self.emit("expired", h, p)
                return None
            case "std::clone::Clone::clone", [_Loan(_Handle(h, p, False), False, e, i)]:
                if i is None:
                    self.emit("duplicate", h, p)
                else:
                    self.emit("clone_at", e, i, h, p)
                return self.mint(p)
            case "std::vec::Vec::<T, A>::push", [_Loan("vec", True, e), _Handle(h, p, False) as item]:
                _require(e == self.epoch, "stale mutable loan")
                self.cells.append(item)
                self.capacity = max(self.capacity, len(self.cells))
                self.epoch += 1
                self.emit("push", h, p, self.capacity)
                return "unit"
            case "std::ops::Index::index", [_Loan("vec", False, e), int(i)]:
                view = Buffer(1, e, len(self.cells), self.capacity, False)
                _require(e == self.epoch and type(i) is int and 0 <= i < view.initialized,
                         "stale or out-of-bounds reference")
                item = self.cells[i]
                self.emit("index", e, i, item.serial, item.payload)
                return _Loan(item, False, e, i)
            case "std::iter::IntoIterator::into_iter", ["vec"]:
                self.epoch += 1
                self.emit("into_iter")
                return "iter"
            case "std::iter::Iterator::next", [_Loan("iter", True, e)]:
                _require(e == self.epoch, "stale iterator loan")
                if not self.cells:
                    self.emit("exhausted")
                    return None
                item = self.cells.pop(0)
                self.emit("take", item.serial, item.payload)
                return _Some(item)
            case "std::mem::drop", [value]:
                self.drop(value)
                return "unit"
            case "std::future::IntoFuture::into_future", ["gate"] if self.mode:
                return "gate"
            case "std::pin::Pin::<Ptr>::new_unchecked", [_Loan("gate", True)] if self.mode:
                return "pin"
            case "std::future::get_context", ["context"] if self.mode:
                return _Loan("context", True, self.epoch)
            case "std::future::Future::poll", ["pin", _Loan("context", True)] if self.mode:
                owners = {k: v for k, v in self.env.items() if _owns(v)}
                state = owners, len(self.events), self.epoch
                if self.poll_state is not None:
                    prior, count, epoch = self.poll_state
                    _require(self.mode == "resume" and owners == prior and self.epoch == epoch
                             and self.events[count:] == [["park"]], "repoll changed ownership")
                    return "Ready"
                self.poll_state = state
                return "Ready" if self.mode == "ready" else "Pending"
            case _:
                raise ValueError(f"unsupported call or receiver {name}")
        _require(self.capacity is None, "multiple vectors")
        self.capacity = capacity
        self.emit("allocate", capacity)
        return "vec"

    def trace(self, blocks, expected):
        pc = 0
        seen = set()
        suspended = False
        while True:
            _require((pc, suspended) not in seen, "loop outside a poll boundary")
            seen.add((pc, suspended))
            self.blocks.append(pc)
            b = blocks[pc]
            _require(b["block"] == pc and not b["cleanup"], "invalid normal edge")
            facts = b["facts"] if self.mode else b
            _require(facts, "incomplete MIR observations")
            for s in facts["assignments" if self.mode else "statements"]:
                if "clear" in s:
                    _require(not _owns(self.env.pop((s["clear"],), None)), "storage lost a live owner")
                else:
                    self.write(tuple(s["dest"]), self.value(s["value"]))
            match b["kind"]:
                case "call" | "poll":
                    dest = tuple(facts["dest"]) if self.mode else (b["dest"],)
                    self.write(dest, self.call(b, facts))
                    pc = b["normal"]
                case "switch":
                    discr = self.value(facts["discr"])
                    _require(type(discr) in (int, bool), "unsupported switch operand")
                    pc = next((c["target"] for c in b["cases"] if c["value"] == discr), b["otherwise"])
                case "goto":
                    pc, = b["successors"]
                case "imaginary":
                    pc = b["normal"]
                case "drop":
                    key = (b["local"],) if self.mode else tuple(b["place"])
                    # Promoted MIR still has conditional drop sites for
                    # moved-out locals. check_frame checks the lowered flags.
                    _require(self.mode or key in self.env, "drop after move")
                    self.drop(self.env.pop(key, None))
                    pc = b["normal"]
                case "suspend":
                    _require(self.poll_state is not None and not suspended, "unexpected suspension")
                    suspended = True
                    self.emit("park")
                    if self.mode == "cancel":
                        pc = b["cancel"]
                    else:
                        self.write((b["resume_local"],), "context")
                        pc = b["resume"]
                case "return" | "cancelled":
                    _require((b["kind"] == "cancelled") == (self.mode == "cancel")
                             and suspended == (self.mode in ("cancel", "resume")), "wrong poll path")
                    if b["kind"] == "return":
                        self.give(self.env.pop((0,)))
                    _require(self.capacity is not None and not any(map(_owns, self.env.values())),
                             "missing vector or unreleased ownership")
                    _require(type(expected) is list and all(type(i) is int and i in [0, *self.payloads]
                                                           for i in expected), "invalid result contract")
                    return dict(inputs=self.payloads, expected=expected, events=self.events, blocks=self.blocks)
                case _:
                    raise ValueError(f"unsupported control flow {b['kind']}")
            _require(pc is not None and pc in b["successors"], "missing normal edge")


def derive_collections(bundle, unit, expected):
    """Cover every Boolean assignment or all three outcomes of a single await."""
    receipt = unit["source_receipt"]
    frame = None
    if receipt["coroutines"] or receipt["is_async"]:
        # The extractor also associates nested async blocks with a sync
        # owner. Only the direct async-fn constructor transfers its inputs
        # into the frame we verify. Check the capture order even for
        # arguments of the same type.
        ctor = receipt["effects"]
        _require(receipt["is_async"] and ctor and len(receipt["coroutines"]) == 1
                 and len(ctor["blocks"]) == 1, "expected one direct async function body")
        frame, = receipt["coroutines"]
        entry, = ctor["blocks"]
        count = len(frame["layout"]["captures"])
        value = {"coroutine": frame["def_hash"], "captures": [{"move": [i + 1]} for i in range(count)]}
        _require(ctor["arguments"] == count and ctor["inputs"] == ["payload"] * count
                 and entry["kind"] == "return" and entry["statements"] == [{"dest": [0], "value": value}],
                 "async constructor does not transfer the selected arguments into this frame")
        check = check_frame(frame)
        _require(check["status"] == "checked" and len(check["awaits"]) == 1,
                 "missing poll, resume or cancellation correspondence")
        await_site, = check["awaits"].values()
        captures = frame["layout"]["captures"]
        _require(captures and captures[-1]["type"] == await_site["future_type"]
                 and all(c["needs_drop"] for c in captures), "expected owned inputs and a final future")
        inputs = ["payload"] * (len(captures) - 1) + ["gate"]
        cases = {mode: _Path(inputs, (), mode) for mode in ("ready", "resume", "cancel")}
        graph = frame
    else:
        graph = receipt["effects"]
        _require(graph and graph["arguments"] == len(graph["inputs"]), "incomplete effects graph")
        inputs = graph["inputs"]
        count = inputs.count("bool")
        _require(count <= 8, "too many Boolean inputs")
        cases = {"".join(str(int(b)) for b in flags) or "normal": _Path(inputs, flags, None)
                 for flags in product((False, True), repeat=count)}
    _require(cases.keys() == expected.keys(), "missing or extra path contracts")
    return {
        "source": rust_source(bundle, unit, frame),
        "paths": {label: path.trace(graph["blocks"], expected[label]) for label, path in cases.items()},
    }


def _proposition(path):
    def links(values):
        return "".join(f"(link {i} {i} " for i in values) + "nil" + ")" * len(values)

    def step(event):
        op, *args = event
        if args:
            op = "(" + op + " " + " ".join(str(a).lower() for a in args) + ")"
        return f"(step {op} "

    events = path["events"]
    trace = "\n    ".join(map(step, events)) + "end" + ")" * len(events)
    return f"(checked {links(path['inputs'])} {links(path['expected'])}\n    {trace})"


def verify_collections(manifest_path, expected, toolchain_lock, output, tools, *, package, target_dir):
    """Extract fresh Rust twice around independent kernel replay of each path."""
    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    report = dict(kind="rust-collection-safety", schema_version=1, status="unsupported", passed=False,
                  source_correspondence="unproved", progress="unproved", frames={})
    try:
        _verify(report, manifest_path, expected, toolchain_lock, output, tools, package, target_dir)
    except TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc))
    except (RustToolError, VerificationError, OSError, subprocess.SubprocessError, json.JSONDecodeError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def _verify(report, manifest_path, expected, toolchain_lock, output, tools, package, target_dir):
    _require(isinstance(expected, dict) and expected, "select at least one collection function")

    def extract(*, frames=None):
        bundle = extract_rust_shared_input(manifest_path, package=package, include_uncontracted=True,
                                          target_dir=target_dir)
        profile, = bundle["profiles"]
        units = profile["units"]
        selected = {}
        for name, contract in expected.items():
            unit, = [u for u in units if u["source_receipt"]["def_path"] == name]
            selected[name] = derive_collections(bundle, unit, contract)
            if frames is not None and unit["source_receipt"]["coroutines"]:
                frame, = unit["source_receipt"]["coroutines"]
                driver = bundle["frontend"]["compiler_identity"]["driver_sha256"]
                frames[name] = verify_frame(bundle, unit, frame, toolchain_lock, output / f"frame{len(frames)}",
                                             tools, tools={"driver": driver})
        return selected

    frames = report["frames"]
    traces = extract(frames=frames)
    evidence = output / "paths.json"
    evidence.write_text(json.dumps(traces, indent=2) + "\n")
    model = output / "Replay.antt"
    claims = []
    text = RULES.read_text()
    for name, definition in traces.items():
        for label, path in definition["paths"].items():
            theorem = f"ownership_{len(claims)}"
            text += f"\npub {theorem} : So {_proposition(path)}\n{theorem} = refl\n"
            claims.append(ModelClaim(theorem, f"{name} ({label}) preserves order, bounds, loans and "
                                     f"ownership with return {path['expected']}", PREMISES, {}))
    if frames:
        claims.append(ModelClaim("repeat_pending", "Any number of unchanged pending polls preserves safety",
                                 PREMISES, {}))
    model.write_text(text)
    replay = verify_safety_model(model, claims, toolchain_lock, output / "proof", tools,
                                 context=(RULES, Path(__file__), evidence))
    if canonical_digest(extract()) != canonical_digest(traces):
        raise TransferFailure("correspondence", "source changed during verification")
    if model.read_text() != text or json.loads(evidence.read_text()) != traces:
        raise TransferFailure("freshness", "ownership proof inputs changed")
    statuses = {c["model_status"] for c in replay["claims"]} | {f["status"] for f in frames.values()}
    passed = replay["passed"] and all(result["passed"] for result in frames.values())
    status = "checked" if passed else next(s for s in ("tool-error", "unsupported", "unproved") if s in statuses)
    report.update(status=status, passed=passed, source_correspondence="checked",
                  paths=canonical_digest(traces), safety=replay)
