"""Replay a restricted path through reviewed x86-64 Clang LLVM modules.

The caller supplies complete module digests, the selected definitions and
reviewed record sizes. This is a storage observation, not an LLVM verifier.
Reject any reached operation without a rule, including external calls. Only
the current thread's read-only i32 slot may be observed outside the stack.
"""

from dataclasses import dataclass
from hashlib import sha256
import re

from .member import require


@dataclass(frozen=True)
class Address:
    allocation: int
    offset: int = 0


# The TLS value is arbitrary. Only equality with the same value is supported.
TLS = "thread-id"
SLOT = "thread-slot"
VTABLE = "vtable"
WIDTH = {"ptr": 8, "i64": 8, "i32": 4, "i8": 1}
REG = r"%[0-9]+"
PTR_ARG = r"ptr noundef nonnull align 8 (?:captures\(none\) )?dereferenceable\(([0-9]+)\)(?: initializes\(\(0, 24\)\))? (%[0-9]+)"
SRET = r'ptr dead_on_unwind (?:noalias|nonnull) writable sret\(%"[^"]+"\) align 8 (%[0-9]+)'


def _args(text):
    result = []
    while text:
        if match := re.match(PTR_ARG, text):
            result.append((match[2], int(match[1])))
        elif match := re.match(SRET, text):
            result.append((match[1], 1))
        else:
            require(False, "unsupported pointer parameter")
        text = text[match.end():]
        if text:
            require(text.startswith(", ") and len(text) > 2, "unsupported argument list")
            text = text[2:]
    return result


def _function(text, name):
    found = re.findall(r"^define [^\n@]+ (i32|void) @" + re.escape(name) +
                       r"\(([^\n]*?)\) (?:local_unnamed_addr |unnamed_addr )?#\d+ [^\n]*\{\n(.*?)^\}", text, re.M | re.S)
    require(len(found) == 1, "expected one definition for " + name)
    result, signature, body = found[0]
    params = _args(signature)
    entry = str(len(params))
    blocks = {entry: []}
    label = entry
    for raw in body.splitlines():
        if not raw.strip():
            continue
        if block := re.fullmatch(r"(\d+):\s*(?:;.*)?", raw):
            label = block[1]
            require(label not in blocks, "duplicate block")
            blocks[label] = []
        else:
            # Drop only Clang's trailing metadata references, never operands.
            line = re.sub(r"(?:, ![\w.]+ !\d+)+$", "", raw.strip())
            blocks[label].append(line)
    return result, params, entry, blocks


def _display(value):
    return [value.allocation, value.offset] if isinstance(value, Address) else value


class _Stack:
    def __init__(self, sizes):
        self.sizes = sizes
        self.allocations = []
        self.live = set()
        self.ended = set()
        self.memory = {}
        self.events = []

    def allocate(self, name, symbol, register, frame):
        size = self.sizes.get(name)
        require(type(size) is int and 0 < size < 2**63, "unreviewed stack record")
        index = len(self.allocations) + 1
        self.allocations.append(dict(id=index, record=name, bytes=size, function=symbol,
                                     register=register, frame=frame))
        return Address(index)

    def check(self, p, width, align=1):
        require(isinstance(p, Address) and p.allocation in self.live, "nonlocal or dead storage")
        size = self.allocations[p.allocation - 1]["bytes"]
        require(0 < width and 0 <= p.offset <= size - width and p.offset % align == 0,
                "out of bounds or unaligned access")

    def lifetime(self, op, p, frame):
        require(isinstance(p, Address) and not p.offset and
                self.allocations[p.allocation - 1]["frame"] == frame, "different lifetime owner")
        key = p.allocation
        if op == "start":
            require(key not in self.live | self.ended, "duplicate or reused storage")
            self.live.add(key)
        else:
            self.check(p, 1)
            for cell, (_, value) in self.memory.items():
                require(cell.allocation == key or not isinstance(value, Address) or value.allocation != key,
                        "surviving reference to ended storage")
            self.memory = {k: v for k, v in self.memory.items() if k.allocation != key}
            self.live.remove(key)
            self.ended.add(key)
        self.events.append([op, key])

    def access(self, op, p, kind, align, value=None):
        if p == SLOT:
            require(op == "load" and kind == "i32" and align == 4, "invalid TLS access")
            self.events.append(["tls-read"])
            return TLS
        width = WIDTH[kind]
        self.check(p, width, align)
        if op == "load":
            require(p in self.memory and self.memory[p][0] == kind, "uninitialized or mistyped load")
            value = self.memory[p][1]
        else:
            for cell, (ty, _) in self.memory.items():
                require(p.allocation != cell.allocation or p.offset + width <= cell.offset
                        or cell.offset + WIDTH[ty] <= p.offset or (cell == p and ty == kind),
                        "overlapping or mistyped write")
            if isinstance(value, Address):
                self.check(value, 1)
            self.memory[p] = (kind, value)
        self.events.append([op, _display(p), kind, _display(value)])
        return value


def _operand(regs, ty, token):
    if token in regs:
        actual, value = regs[token]
        require(actual == ty, "unexpected operand type")
        return value
    if ty == "ptr" and token == "null":
        return None
    if ty == "i1" and token in {"true", "false"}:
        return int(token == "true")
    require(ty in {"i64", "i32", "i8"} and re.fullmatch(r"-?\d+", token), "unsupported operand " + token)
    bits = int(ty[1:])
    require(-(2**(bits - 1)) <= int(token) < 2**bits, "out of range constant")
    return int(token) % (2**bits)


def _step(stack, regs, line, prev, symbol, frame, tls, vtable, invoke):
    def operand(ty, token):
        return _operand(regs, ty, token)

    def ptr(token):
        return operand("ptr", token)

    target, sep, expr = line.partition(" = ")
    if not sep:
        expr, target = line, None

    def bind(ty, value):
        require(target and re.fullmatch(REG, target) and target not in regs, "invalid result register")
        regs[target] = ty, value

    if m := re.fullmatch(r'alloca %"([^"]+)", align 8', expr):
        bind("ptr", stack.allocate(m[1], symbol, target, frame))
    elif m := re.fullmatch(r"getelementptr inbounds nuw i8, ptr (%\d+), i64 (\d+)", expr):
        base = ptr(m[1])
        stack.check(base, 1)
        p = Address(base.allocation, base.offset + int(m[2]))
        stack.check(p, 1)
        bind("ptr", p)
    elif m := re.fullmatch(r"load (ptr|i64|i32|i8|<2 x ptr>), ptr (%\d+), align ([148])", expr):
        ty, p, align = m[1], ptr(m[2]), int(m[3])
        if ty == "<2 x ptr>":
            stack.check(p, 16, align)
            bind(ty, tuple(stack.access("load", Address(p.allocation, p.offset + i), "ptr", align)
                           for i in (0, 8)))
        else:
            bind(ty, stack.access("load", p, ty, align))
    elif m := re.fullmatch(r"icmp (eq|ne|ult|ugt) (i32|i64|ptr) ([^,]+), (\S+)", expr):
        a, b = operand(m[2], m[3]), operand(m[2], m[4])
        if m[1] in {"eq", "ne"}:
            require((a == TLS) == (b == TLS) and VTABLE not in (a, b), "unknown equality")
            answer = (a == b) == (m[1] == "eq")
        else:
            require(type(a) is type(b) is int, "unknown ordering")
            answer = a < b if m[1] == "ult" else a > b
        bind("i1", int(answer))
    elif m := re.fullmatch(r"trunc nuw i8 (%\d+) to i1", expr):
        value = operand("i8", m[1])
        require(value in (0, 1), "invalid Boolean truncation")
        bind("i1", value)
    elif m := re.fullmatch(r"add i64 (%\d+), (-?\d+)", expr):
        bind("i64", (operand("i64", m[1]) + operand("i64", m[2])) % (2**64))
    elif m := re.fullmatch(r"and i1 (%\d+), (%\d+)", expr):
        bind("i1", operand("i1", m[1]) & operand("i1", m[2]))
    elif m := re.fullmatch(r"select i1 (%\d+), i1 (%\d+), i1 false", expr):
        bind("i1", operand("i1", m[2]) if operand("i1", m[1]) else 0)
    elif m := re.fullmatch(r"phi (ptr|i64) (\[ [^ ]+, %\d+ \](?:, \[ [^ ]+, %\d+ \])*)", expr):
        values = [v for v, pred in re.findall(r"\[ ([^ ]+), %(\d+) \]", m[2]) if pred == prev]
        require(len(values) == 1, "missing or duplicate incoming value")
        bind(m[1], operand(m[1], values[0]))
    elif expr == "tail call noundef align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @" + tls + ")":
        bind("ptr", SLOT)
    else:
        require(target is None, "unsupported instruction " + line)
        if m := re.fullmatch(r"store (ptr|i64|i32|i8|<2 x ptr>) (.+), ptr (%\d+), align ([148])", expr):
            ty, p, align = m[1], ptr(m[3]), int(m[4])
            if ty == "<2 x ptr>":
                stack.check(p, 16, align)
                for i, value in enumerate(operand(ty, m[2])):
                    stack.access("store", Address(p.allocation, p.offset + i * 8), "ptr", align, value)
            else:
                vt = "getelementptr inbounds nuw inrange(-16, 24) (i8, ptr @" + vtable + ", i64 16)"
                value = VTABLE if ty == "ptr" and m[2] == vt else operand(ty, m[2])
                stack.access("store", p, ty, align, value)
        elif m := re.fullmatch(r"call void @llvm\.lifetime\.(start|end)\.p0\(ptr nonnull (%\d+)\)(?: #\d+)?", expr):
            stack.lifetime(m[1], ptr(m[2]), frame)
        elif m := re.fullmatch(r"(?:tail )?call void @llvm\.memset\.p0\.i64\(ptr noundef nonnull align 8 "
                               r"dereferenceable\((16|32)\) (%\d+), i8 0, i64 (16|24), i1 false\)", expr):
            extent, p, count = int(m[1]), ptr(m[2]), int(m[3])
            require((extent, count) in {(16, 16), (32, 24)}, "unsupported pointer zeroing range")
            stack.check(p, extent, 8)
            for i in range(0, count, 8):
                stack.access("store", Address(p.allocation, p.offset + i), "ptr", 8, None)
        elif re.fullmatch(r"call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)", expr):
            pass
        elif m := re.fullmatch(r"(?:tail )?call void @([\w.]+)\((.*)\) #\d+", expr):
            args = _args(m[2])
            for token, width in args:
                stack.check(ptr(token), width, 8)
            invoke(m[1], [ptr(token) for token, _ in args])
        else:
            require(False, "unsupported effect " + expr)


def replay_local(modules, reviewed, definitions, entry, *, sizes, tls, vtable):
    """Replay one nullary caller and its reached void callees without external effects.

    Requires well-formed Clang input and a reviewed choice of symbols, layout,
    data representation and linkage. The result never grants source acceptance.
    """
    hashes = {name: sha256(text.encode()).hexdigest() for name, text in modules.items()}
    require(hashes == reviewed, "unreviewed LLVM module")
    for text in modules.values():
        require('target triple = "x86_64-unknown-linux-gnu"' in text.splitlines(), "different target")
    declaration = "@" + tls + " = linkonce_odr hidden thread_local local_unnamed_addr global i32 0, comdat, align 4"
    require(declaration in modules[definitions[entry]].splitlines(), "unresolved thread-local slot")
    functions = {name: _function(modules[key], name) for name, key in definitions.items()}
    stack = _Stack(sizes)
    active = set()
    frames = []

    def invoke(symbol, args):
        require(symbol in functions and symbol not in active, "unresolved or recursive call " + symbol)
        result, params, label, blocks = functions[symbol]
        require(len(args) == len(params) and result == ("i32" if not active else "void"), "different signature")
        active.add(symbol)
        frame = len(frames) + 1
        frames.append(dict(id=frame, function=symbol, arguments=list(map(_display, args)), blocks=[]))
        stack.events.append(["call", frame])
        regs = {}
        for (token, width), address in zip(params, args, strict=True):
            stack.check(address, width, 8)
            regs[token] = "ptr", address
        prev = None
        while True:
            path = frames[frame - 1]["blocks"]
            require(blocks.get(label) and label not in path, "missing or repeated basic block")
            path.append(label)
            *lines, last = blocks[label]
            for line in lines:
                _step(stack, regs, line, prev, symbol, frame, tls, vtable, invoke)
            prev = label
            if m := re.fullmatch(r"br i1 (%\d+), label %(\d+), label %(\d+)", last):
                label = m[2] if _operand(regs, "i1", m[1]) else m[3]
            elif m := re.fullmatch(r"br label %(\d+)", last):
                label = m[1]
            else:
                require(not any(stack.allocations[i - 1]["frame"] == frame for i in stack.live),
                        "live local at return")
                if result == "i32":
                    require(last.startswith("ret i32 ") and _operand(regs, result, last[8:]) == TLS,
                            "caller must return the thread-local input")
                else:
                    require(last == "ret void", "unexpected terminator " + last)
                active.remove(symbol)
                stack.events.append(["return", frame])
                return

    invoke(entry, [])
    require(not stack.live and not stack.memory, "unreleased stack storage")
    return dict(modules=hashes, frames=frames, allocations=stack.allocations, events=stack.events,
                result=TLS, status="unproved", source_acceptance=False)
