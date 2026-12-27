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


def _constant(instructions):
    insn, = instructions
    dst, src = insn.operands
    if (insn.mnemonic not in ("mov", "movabs") or not isinstance(dst, RegOp) or dst.bits not in (32, 64)
            or not isinstance(src, ImmOp)):
        raise ValueError("expected a single hoisted immediate load")
    return _register(dst.canonical), literal(src.value % (1 << dst.bits))


def _copy_register(source, instructions):
    if len(instructions) == 1:
        insn, = instructions
        if (insn.mnemonic == "mov" and len(insn.operands) == 2
                and all(isinstance(op, RegOp) and op.bits == 64 for op in insn.operands)):
            dst, src = insn.operands
            if src.canonical == source and dst.canonical != source:
                return _register(dst.canonical)
    raise ValueError("invalid hoisted constant copy")


def _run(region, site, instructions, constants, copy):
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
    # A hoisted constant can be materialized before the input is
    # available. Each alternate producer must deliver the same value
    # into the same register at the arithmetic interval's entry.
    written = set()
    if copy and not constants:
        raise ValueError("hoisted constant copy without a producer")
    if constants:
        if len(set(constants)) != 1:
            raise ValueError("inconsistent hoisted constant producers")
        reg, value = constants[0]
        if copy:
            # Only the destination must stay live until the arithmetic.
            written.add(reg)
            reg = _copy_register(reg, copy)
        written.add(reg)
        if written.intersection(registers):
            raise ValueError("hoisted constant overlaps a dynamic live-in")
        if not written.issubset(site["clobbers"]):
            raise ValueError("undeclared hoisted constant register")
        registers[reg] = value
    stack = {}
    zf = carry = None
    private = set(site.get("private", []))
    frame = dict(site.get("frame_stores", []))
    if private.intersection(frame):
        raise ValueError("frame store overlaps private spill")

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
            offset = _slot(dst, private | frame.keys())
            value = read(*sources)
            if offset in frame:
                if value != literal(frame.pop(offset)):
                    raise ValueError("unexpected interleaved caller store")
            else:
                stack[offset] = value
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
    if written != set(site["clobbers"]) or output not in written or set(stack) != private or frame:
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
        previous = -1
        features = set()

        def decode(start, end):
            nonlocal previous
            if (not previous <= start < end <= len(data) or start < 0
                    or any(r.offset_in_function < end and r.offset_in_function+r.patch_width > start for r in relocs)):
                raise ValueError("invalid or relocated inline machine range")
            decoded = decode_function_bytes(data[start:end], declared_features=emitted["object"]["features"])
            if decoded.unadvertised_features:
                raise ValueError("unsupported inline CPU feature")
            features.update(i.required_feature for i in decoded.instructions)
            previous = end
            return decoded.instructions

        constants = [_constant(decode(*span)) for span in site.get("constants", [])]
        copy = decode(*site["copy"]) if "copy" in site else ()
        instructions = [insn for span in site["ranges"] for insn in decode(*span)]
        program = _run(region, site, instructions, constants, copy)
        count = len(instructions) + len(copy) + int(bool(constants))
        region["machine"] = dict(site=site, program=program, instructions=count, features=sorted(features))
    if remaining:
        raise ValueError("unexpected inline machine site")
