"""Check register-to-register intervals inside optimized functions.

The site map relates LLVM SSA live-ins/outs to physical locations. A split
range requires the specified registers and private spills to survive the
gap. Nothing here establishes that the caller supplies those live-ins.
"""

from ..executable.target_x86_64 import ImmOp, MemOp, RegOp, decode_function_bytes
from ..executable.target_x86_64.decoder import REGS_64
from .llvm_body import parameter
from .llvm_inline import WORD, WIDE
from .preservation import literal


def _register(name):
    if name not in REGS_64 or name == "rsp":
        raise ValueError("expected an integer register other than rsp")
    return name


def _slot(op, private):
    if (op.bits != 64 or op.base != "rsp" or op.rip_relative or op.index is not None
            or op.disp < 0 or op.disp % 8 or op.disp not in private):
        raise ValueError("undeclared or misaligned inline spill")
    return op.disp


def _run(region, site, instructions):
    """Straight-line 64-bit semantics, with logical flags only when consumed."""
    x = parameter(1)
    low = _register(site["low"])
    registers = {low: x}
    if region["limits"] == [WIDE // 2]:
        high = _register(site["high"])
        if high == low:
            raise ValueError("overlapping halves of an inline input")
        registers = {low: ("convert", WORD, x), high: ("divide", x, literal(WORD))}
    elif region["limits"] != [WORD] or "high" in site:
        raise ValueError("wrong inline input geometry")
    stack = {}
    zf = carry = None
    written = set()
    private = set(site.get("private", []))

    def read(op):
        if isinstance(op, RegOp) and op.bits == 64:
            return registers[_register(op.canonical)]
        if isinstance(op, ImmOp):
            return literal(op.value % (1 << insn.op_bits))
        if isinstance(op, MemOp):
            return stack[_slot(op, private)]
        raise ValueError("unexpected inline operand")

    for insn in instructions:
        operation = insn.mnemonic
        dst, *sources = insn.operands
        if insn.op_bits != 64 and not (insn.op_bits == 32 and (
                operation == "mov" and isinstance(sources[0], ImmOp) or operation == "xor" and sources == [dst])):
            raise ValueError("unexpected inline instruction width")
        if isinstance(dst, MemOp):
            if operation != "mov":
                raise ValueError("unsupported inline spill operation")
            stack[_slot(dst, private)] = read(*sources)
            continue
        if not isinstance(dst, RegOp):
            raise ValueError("expected inline register destination")
        target = _register(dst.canonical)
        written.add(target)
        if operation in ("mov", "movabs"):
            value = read(*sources)
        elif operation == "xor":
            value = literal(0) if sources == [dst] else ("xor_bits", read(dst), read(*sources))
            zf = ("equal", value, literal(0))
            carry = literal(0)
        elif operation == "or":
            left, right = read(dst), read(*sources)
            # OR is zero exactly when both operands are zero. OR with
            # the all-ones/zero mask from sbb selects all ones or rhs.
            zf = ("both", ("equal", left, literal(0)), ("equal", right, literal(0)))
            carry = literal(0)
            if left[0] == "select" and left[2:] == (literal(WORD-1), literal(0)):
                value = ("select", left[1], literal(WORD-1), right)
            else:
                value = ("union_bits", left, right)
        elif operation == "cmovcc" and insn.cond in ("e", "ne") and zf is not None:
            a, b = read(*sources), read(dst)
            value = ("select", zf, a, b) if insn.cond == "e" else ("select", zf, b, a)
        elif operation == "neg":
            old = read(dst)
            value = ("subtract", WORD, literal(0), old)
            carry = ("less", literal(0), old)
            zf = ("equal", old, literal(0))
        elif operation == "sbb" and sources == [dst] and carry is not None:
            value = ("select", carry, literal(WORD-1), literal(0))
            zf = ("negate", carry)
        else:
            raise ValueError(f"unsupported inline instruction or flag dependency: {operation}")
        registers[target] = value
    output = _register(site["out"])
    if written != set(site["clobbers"]) or output not in written or set(stack) != private:
        raise ValueError("incorrect inline register or stack footprint")
    return ("mirExit", 0, registers[output])


def check_regions(claim, sites, extract):
    records = {e["symbol"]: e for e in claim["trees"]["llvm"]}
    remaining = list(sites)
    for region in claim["llvm_regions"]:
        site, = [s for s in remaining if s["symbol"] in region["symbol"] and s["input"] == region["input"]]
        remaining.remove(site)
        emitted = records[region["symbol"]]
        if emitted["unit"] != region["unit"] or not site["symbol"]:
            raise ValueError("incorrect inline machine owner")
        data, relocs = extract(emitted)
        instructions = []
        previous = -1
        for start, end in site["ranges"]:
            if (not previous <= start < end <= len(data) or start < 0
                    or any(r.offset_in_function < end and r.offset_in_function+r.patch_width > start for r in relocs)):
                raise ValueError("invalid or relocated inline machine range")
            decoded = decode_function_bytes(data[start:end], declared_features=emitted["object"]["features"])
            if decoded.unadvertised_features:
                raise ValueError("unsupported inline CPU feature")
            instructions.extend(decoded.instructions)
            previous = end
        program = _run(region, site, instructions)
        region["machine"] = dict(site=site, program=program, instructions=len(instructions),
                                 features=sorted({i.required_feature for i in instructions}))
    if remaining:
        raise ValueError("unexpected inline machine site")
