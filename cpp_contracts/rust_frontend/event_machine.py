"""Projection of x86 control and byte copies onto synchronization operations."""

from dataclasses import dataclass
from ..executable.target_x86_64 import decoder as x
from .event_object import require


def _one(cur):
    start = cur.pos
    prefix = cur.data[start:start+4]
    # Decode only memory forms with an admitted width and no segment override.
    for code, op, width in ((b"\xf0\x48\x0f\xb1", "cas", 64), (b"\x87", "exchange", 32),
                            (b"\x0f\x10", "load", 128), (b"\x0f\x28", "load", 128),
                            (b"\x0f\x11", "store", 128), (b"\x0f\x29", "store", 128)):
        if not prefix.startswith(code):
            continue
        cur.pos += len(code)
        reg, mem = x._decode_modrm(cur, rex_r=0, rex_b=0, rex_x=0, has_rex=width == 64, rm_bits=64, mem_bits=width)
        require(isinstance(mem, x.MemOp) and not mem.rip_relative, "unsupported atomic or vector operand")
        if width == 128:
            operand = x.RegOp(f"xmm{reg}", f"xmm{reg}", 128)
            args = (operand, mem) if op == "load" else (mem, operand)
            op = "mov"
        else:
            args = (mem, x._reg_op(reg, width, width == 64))
        return x.DecodedInstruction(start, cur.pos-start, cur.data[start:cur.pos], op, args, width)
    if prefix == b"\xf0\x83\x4c\x24" and cur.data[start+4:start+6] == b"\xc0\0":
        cur.pos += 6
        return x.DecodedInstruction(start, 6, cur.data[start:cur.pos], "barrier", (), 32)
    if prefix == b"\xf3\x48\x0f\xbc":
        cur.pos += 4
        require(cur.u8() == 0xc1, "unexpected tzcnt operand")
        return x.DecodedInstruction(start, 5, cur.data[start:cur.pos], "tzcnt", (), 64)
    return x._decode_one(cur)


def decode(record):
    fn = record["function"]
    data = bytes.fromhex(record["text"])
    require(len(data) == fn["size"] > 0, "changed text section length")
    cur = x._ByteCursor(data)
    raw = []
    while cur.remaining():
        raw.append(_one(cur))
    relocations = tuple(x.ElfRelocation(**r) for r in fn["relocations"])
    decoded = x._bind_instructions(data, raw, relocations, {"x86-64", "cmov"})
    require(not decoded.unattached_relocations and not decoded.unadvertised_features, "incomplete x86 decoding")
    code = decoded.by_offset
    require(all(t in code for t in record.get("jump", [])), "invalid indirect branch")
    for start, end, pad, action in record.get("unwind", []):
        require(start in code and (end in code or end == len(data)) and pad in code, "invalid landing pad")
    return code


def symbol(ins):
    r = ins.relocation
    require(r is not None and r.addend == -4, "expected PC-relative relocation")
    if ins.mnemonic == "call":
        require(r.r_type == 4, "expected PLT32")
        return (r.symbol_name or r.symbol_section).removeprefix(".text.")
    if ins.mnemonic == "lea":
        require(r.r_type == 2, "expected PC32")
        return r.symbol_section or r.symbol_name
    require(r.r_type == 9 and r.symbol_name, "expected GOTPCREL")
    return r.symbol_name


@dataclass(frozen=True)
class Address:
    region: str
    offset: int = 0

    def __add__(self, n):
        require(type(n) is int, "nonconstant pointer arithmetic")
        return Address(self.region, self.offset + n)


@dataclass(frozen=True)
class Value:
    name: str


def pack(value, size):
    if type(value) is int:
        return tuple((value % (1 << (8*size))).to_bytes(size, "little"))
    if type(value) is tuple:
        require(len(value) == size, "byte width mismatch")
        return value
    return tuple((value, i) for i in range(size))


def unpack(data):
    if all(type(b) is int for b in data):
        return int.from_bytes(data, "little")
    if type(data[0]) is tuple and data == pack(data[0][0], len(data)):
        return data[0][0]
    return data


class Machine:
    """Byte-precise dataflow for finite paths. Uninitialized branch inputs reject."""

    def __init__(self, record, code, *, registers, stack=0):
        self.record = record
        self.code = code
        self.regs = {}
        self.mem = {}
        self.access = None
        self.path = []
        self.calls = []
        self.flags = {}
        self.pc = 0
        self.reg("rsp", Address("stack", -stack))
        for name, value in registers.items():
            self.reg(name, value)

    def reg(self, name, value):
        self.regs[name] = pack(value, 8)

    def get(self, name, size=8):
        return unpack(self.regs[name][:size])

    def put(self, addr, value, size=8):
        require(isinstance(addr, Address), "write outside a selected memory region")
        if self.access is not None:
            self.access(addr, size, True)
        for i, b in enumerate(pack(value, size)):
            self.mem[addr+i] = b

    def bytes(self, addr, size):
        require(isinstance(addr, Address), "unknown memory address")
        if self.access is not None:
            self.access(addr, size, False)
        return tuple(self.mem.get(addr+i) for i in range(size))

    def load(self, addr, size=8):
        return unpack(self.bytes(addr, size))

    def addr(self, operand):
        if operand.rip_relative:
            return Address(symbol(self.ins))
        require(operand.base, "absolute memory address")
        address = self.get(operand.base)
        require(isinstance(address, Address) or type(address) is int, f"unknown base register {operand.base}")
        index = self.get(operand.index) if operand.index else 0
        require(type(index) is int, "non-constant index")
        return address + (operand.disp + index*operand.scale)

    def read(self, operand):
        if isinstance(operand, x.ImmOp):
            return operand.value
        if isinstance(operand, x.RegOp):
            require(not operand.high_byte, "high-byte register")
            return unpack(self.regs.get(operand.canonical, (None,)*16)[:operand.bits//8])
        if operand.rip_relative:
            require(operand.bits == 64, "short GOT read")
            return Value(symbol(self.ins))
        return self.load(self.addr(operand), operand.bits//8)

    def write(self, operand, value):
        size = operand.bits//8
        if isinstance(operand, x.RegOp):
            require(not operand.high_byte, "high-byte register")
            rest = (0,)*4 if size == 4 else self.regs.get(operand.canonical, (None,)*8)[size:]
            self.regs[operand.canonical] = pack(value, size) + rest
        else:
            require(not operand.rip_relative, "global store")
            self.put(self.addr(operand), value, size)

    def compare(self, a, b, width):
        if isinstance(a, Address) and b == 0 and width == 64:
            self.flags = {"e": False, "ne": True}
            return
        require(type(a) is type(b) is int, f"unknown comparison {a}, {b}")
        top = 1 << (width-1)
        a, b = a % (2*top), b % (2*top)
        self.flags = {"e": a == b, "ne": a != b, "ge": (a ^ top) >= (b ^ top), "ae": a >= b}

    def run(self, handler, *, start=0, until=None, atomic=None):
        self.pc = start
        seen = set()
        while self.pc != until:
            require(self.pc not in seen, "unjustified internal cycle")
            seen.add(self.pc)
            self.path.append(self.pc)
            self.ins = i = self.code[self.pc]
            self.pc = i.next_offset
            op, args = i.mnemonic, i.operands
            a = args[0] if args else None
            b = args[1] if len(args) > 1 else None
            if op == "ret":
                require(self.get("rsp") == Address("stack"), "unbalanced stack")
                return "return"
            if op == "jmp" or op == "jcc":
                require(not i.relocation, "unexpected tail call")
                if op == "jmp" or self.flags[i.cond]:
                    self.pc = a.target
            elif op == "jmp_ind":
                target = self.read(a)
                require(isinstance(target, Address) and target.region == "code", "unsupported branch target")
                self.pc = target.offset
            elif op == "movsxd":
                require(isinstance(b, x.MemOp) and b.index and b.scale == 4 and not b.disp
                        and self.get(b.base) == Address(".rodata." + self.record["function"]["name"]),
                        "wrong dispatch table")
                require(a.bits == 64, "truncated jump table offset")
                self.write(a, Value(self.record["jump"][self.get(b.index)]))
            elif op == "push":
                self.reg("rsp", self.get("rsp") + -8)
                self.put(self.get("rsp"), self.read(a))
            elif op == "pop":
                self.write(a, self.load(self.get("rsp")))
                self.reg("rsp", self.get("rsp") + 8)
            elif op == "lea":
                self.write(a, self.addr(b))
            elif op == "mov":
                self.write(a, self.read(b))
            elif op == "tzcnt":
                # Baseline BSF and TZCNT agree on nonzero inputs.
                v = self.get("rcx")
                require(type(v) is int and v != 0, "undefined bit scan")
                self.reg("rax", (v & -v).bit_length()-1)
                self.flags = {}
            elif op == "movsx":
                sign = 1 << (b.bits-1)
                self.write(a, (self.read(b) ^ sign)-sign)
            elif op in ("shl", "shr"):
                v, n = self.read(a), self.read(b)
                require(type(v) is type(n) is int and n < i.op_bits, "unsupported shift")
                self.write(a, v << n if op == "shl" else v >> n)
                self.flags = {}
            elif op == "movzx":
                data = pack(self.read(b), b.bits//8) + (0,)*((a.bits-b.bits)//8)
                self.write(a, data)
            elif op in ("setcc", "cmovcc"):
                if op == "setcc":
                    self.write(a, int(self.flags[i.cond]))
                elif self.flags[i.cond]:
                    self.write(a, self.read(b))
            elif op == "cmp":
                self.compare(self.read(a), self.read(b), i.op_bits)
            elif op in ("add", "sub", "xor", "and", "or", "test"):
                left, right = self.read(a), self.read(b)
                self.flags = {}
                if op == "xor" and a == b:
                    value = 0
                elif op == "add" and isinstance(left, Address):
                    if isinstance(right, Value):
                        require(left.region == ".rodata." + self.record["function"]["name"], "wrong jump base")
                        value = Address("code", right.name)
                    else:
                        value = left + right
                elif op == "sub" and isinstance(left, Address):
                    value = left + (-right)
                elif type(left) is type(right) is int:
                    value = {"add": left+right, "sub": left-right, "xor": left^right, "and": left&right,
                             "or": left|right, "test": left&right}[op]
                elif atomic and op in ("or", "and") and i.op_bits == 64:
                    value = Value((op, left, right))
                else:
                    raise ValueError(f"unknown arithmetic input to {op}: {left}, {right}")
                if type(value) is int:
                    zero = value % (1 << i.op_bits) == 0
                    self.flags = {"e": zero, "ne": not zero}
                    if op == "sub":
                        self.compare(left, right, i.op_bits)
                if op != "test":
                    self.write(a, value)
            elif op in ("cas", "exchange", "barrier") and atomic:
                atomic(self, i)
            elif op in ("call", "call_ind"):
                sp = self.get("rsp")
                require(isinstance(sp, Address) and sp.region == "stack" and (sp.offset-8) % 16 == 0,
                        "misaligned stack at call")
                fn = Value(symbol(i)) if op == "call" else self.read(a)
                require(isinstance(fn, Value) and isinstance(fn.name, str), "unresolved indirect call")
                self.calls.append([i.offset, fn.name])
                saved = self.regs
                # Calls can overwrite the caller's red zone. Keep only
                # live stack storage above the call boundary.
                for k in list(self.mem):
                    if k.region == "stack" and k.offset < sp.offset:
                        del self.mem[k]
                self.regs = {k: v for k, v in saved.items() if k in ("rsp", "rbp", "rbx", "r12", "r13", "r14", "r15")}
                self.flags = {}
                arg = lambda key, n=8: unpack(saved.get(key, (None,)*8)[:n])
                if fn.name == "memcpy":
                    size = arg("rdx")
                    require(type(size) is int and size <= 4096, "unsupported memcpy extent")
                    self.put(arg("rdi"), self.bytes(arg("rsi"), size), size)
                    self.reg("rax", arg("rdi"))
                    continue
                if fn.name == "_Unwind_Resume":
                    require(arg("rdi") == Address("exception"), "changed unwind token")
                    return "unwind"
                result = handler(self, self.record["calls"][fn.name], arg)
                if result == "panic":
                    pad, = [p for lo, hi, p, action in self.record["unwind"] if lo <= i.next_offset-1 < hi and not action]
                    require(pad, "missing cleanup")
                    self.reg("rax", Address("exception"))
                    self.reg("rdx", 0)
                    self.pc = pad
                elif result:
                    return result
            else:
                raise ValueError(f"unsupported instruction on event path: {i}")
        return "boundary"
