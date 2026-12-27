"""Faithful x86-64 architectural state & path-complete symbolic CFG executor.

Models Linux x86-64 System V AMD64 ABI execution directly over decoded raw
machine-code instructions (`decoder.py`):
  - 16 GP registers (`rax..r15`) with exact 64/32/16/8-bit read/write rules
    (32-bit writes zero-extend to 64 bits; 8/16-bit writes preserve upper bits).
  - Exact `rflags` provenance (`ZF`, `CF`, `SF`, `OF`) across `cmp`, `sub`,
    `add`, `inc`, `dec`, `test`, `and`, `or`, `xor`.
  - Stack frame, spills, 128-byte System V red zone (clobbered across `call`),
    strict 16-byte stack alignment check at EVERY `call` (`(8 + rsp_delta) % 16 == 0`),
    stack balance at `ret` (`rsp_delta == 0`), and callee-saved register
    preservation (`rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`).
  - Relocation-resolved direct (`PLT32`/`PC32`) and GOT-indirect
    (`GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX`) calls, while failing closed on
    arbitrary indirect calls or indirect jumps.
  - Exact external memory loads and stores with explicit byte width & signedness
    so mutating `movq`->`movl`, `movb`->`movw`, or `movzbl`->`movsbl` is caught.
  - Path-complete symbolic CFG exploration over acyclic CFGs, discharging dead
    Rust `-O0` debug panic guards while failing closed on any reachable panic,
    loop/cycle, `ud2`, or unmodeled instruction.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any

from cpp_contracts.executable.llvm_ir.symbolic import RUST_PANIC_SYMBOL_RE

from .decoder import (
    DecodedFunction,
    DecodedInstruction,
    ImmOp,
    MemOp,
    Operand,
    REGS_64,
    RegOp,
    RelOp,
)

# System V AMD64 ABI constants
ABI_ARG_REGS: tuple[str, ...] = ("rdi", "rsi", "rdx", "rcx", "r8", "r9")
ABI_CALLEE_SAVED: tuple[str, ...] = ("rbx", "rbp", "r12", "r13", "r14", "r15")
ABI_CALLER_SAVED: tuple[str, ...] = ("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11")

# Relocation types allowed for GOT-indirect symbol loads/calls
GOT_RELOC_TYPES = frozenset({
    "R_X86_64_GOTPCREL",
    "R_X86_64_GOTPCRELX",
    "R_X86_64_REX_GOTPCRELX",
})
DIRECT_CALL_RELOC_TYPES = frozenset({
    "R_X86_64_PLT32",
    "R_X86_64_PC32",
})


class X86UnsupportedError(Exception):
    """Encountered an unsupported x86-64 instruction, cycle/loop, or indirect transfer."""


class X86ViolationError(Exception):
    """Encountered an ABI, stack, memory, rflags, panic, or safety violation."""


def _mask(bits: int) -> int:
    return (1 << bits) - 1


def _sext_int(val: int, src_bits: int, dst_bits: int) -> int:
    val &= _mask(src_bits)
    sign = 1 << (src_bits - 1)
    if val & sign:
        val -= 1 << src_bits
    return val & _mask(dst_bits)


# ---------------------------------------------------------------------------
# Symbolic x86-64 Expression AST
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class XExpr:
    pass


@dataclass(frozen=True)
class XConst(XExpr):
    value: int  # unsigned normalized in [0, 2^bits)
    bits: int


@dataclass(frozen=True)
class XParam(XExpr):
    index: int
    name: str
    bits: int
    reg: str  # ABI register name ("rdi", "rsi", ...)


@dataclass(frozen=True)
class XCalleeSaved(XExpr):
    reg: str


@dataclass(frozen=True)
class XUndefReg(XExpr):
    reg: str


@dataclass(frozen=True)
class XStackPtr(XExpr):
    delta: int  # signed offset from entry rsp_0 (entry rsp_0 == 0, rsp_0 ≡ 8 mod 16)


@dataclass(frozen=True)
class XPtr(XExpr):
    region: str  # e.g. "param:0", "field_ptr:param:0@0", "rodata:..."
    offset: XExpr
    nonnull_kind: str = "none"  # "always" | "guarded_slice" | "guarded_buf_data" | "none"
    guard_rhs: XExpr | None = None  # exact upper bound (len or cap) required to justify nonnullness


@dataclass(frozen=True)
class XGotSymbol(XExpr):
    symbol: str


@dataclass(frozen=True)
class XFieldLoad(XExpr):
    region: str
    offset: int
    width_bytes: int
    signed: bool = False


@dataclass(frozen=True)
class XMemLoad(XExpr):
    region: str
    offset: XExpr
    width_bytes: int
    signed: bool = False  # False for movzbl/movzwl/movl/movq; True for movsbl/movswl/movslq


@dataclass(frozen=True)
class XCallResult(XExpr):
    call_index: int
    symbol: str
    args: tuple[XExpr, ...]
    bits: int = 64


@dataclass(frozen=True)
class XBinOp(XExpr):
    op: str  # "add", "sub", "mul", "and", "or", "xor", "shl", "shr", "sar"
    bits: int
    lhs: XExpr
    rhs: XExpr


@dataclass(frozen=True)
class XUnaryOp(XExpr):
    op: str  # "not", "neg"
    bits: int
    val: XExpr


@dataclass(frozen=True)
class XCast(XExpr):
    op: str  # "zext", "sext", "trunc"
    src_bits: int
    dst_bits: int
    val: XExpr


@dataclass(frozen=True)
class XPartialMerge(XExpr):
    """Represents writing `low` (width `low_bits`) into the low bits of `upper` (64-bit)."""
    upper: XExpr
    low: XExpr
    low_bits: int


@dataclass(frozen=True)
class XCond(XExpr):
    """Boolean condition derived from x86-64 RFLAGS."""
    pred: str  # "eq","ne","ult","ule","ugt","uge","slt","sle","sgt","sge","add_of","add_nof","add_cf","add_ncf","sbit","nsbit"
    bits: int
    lhs: XExpr
    rhs: XExpr


@dataclass(frozen=True)
class XSelect(XExpr):
    cond: XExpr
    tval: XExpr
    fval: XExpr
    bits: int


# ---------------------------------------------------------------------------
# RFLAGS state
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class XFlags:
    pass


@dataclass(frozen=True)
class XFlagsUndef(XFlags):
    pass


@dataclass(frozen=True)
class XFlagsCmp(XFlags):
    bits: int
    lhs: XExpr
    rhs: XExpr


@dataclass(frozen=True)
class XFlagsAdd(XFlags):
    bits: int
    lhs: XExpr
    rhs: XExpr


@dataclass(frozen=True)
class XFlagsTest(XFlags):
    bits: int
    result: XExpr


@dataclass(frozen=True)
class XFlagsIncDec(XFlags):
    bits: int
    old_val: XExpr
    delta: int  # +1 or -1
    prev_flags: XFlags


# ---------------------------------------------------------------------------
# Effects & Symbolic Execution Path Output
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class XStoreEffect:
    offset_insn: int
    region: str
    offset: XExpr
    value: XExpr
    width_bytes: int


@dataclass(frozen=True)
class XCallEffect:
    offset_insn: int
    symbol: str
    reloc_type: str
    args: tuple[XExpr, ...]
    rsp_delta_at_call: int
    stack_aligned_16: bool


@dataclass(frozen=True)
class X86Path:
    conditions: tuple[XCond, ...]
    return_value: XExpr | None
    return_bits: int
    stores: tuple[XStoreEffect, ...]
    loads: tuple[XMemLoad | XFieldLoad, ...]
    calls: tuple[XCallEffect, ...]
    rsp_delta_at_ret: int
    callee_saved_preserved: dict[str, bool]
    dead_panic_symbols: tuple[str, ...]
    terminated_by: str  # "ret" | "dead-panic"
    insn_count: int
    executed_offsets: frozenset[int] = frozenset()


@dataclass(frozen=True)
class X86SymbolicSummary:
    return_paths: tuple[X86Path, ...]
    dead_panic_paths: tuple[X86Path, ...]
    max_path_insns: int
    acyclic_cfg_proved: bool
    callee_saved_all_preserved: bool
    stack_balanced_all_paths: bool
    all_calls_stack_aligned_16: bool
    observed_store_widths: tuple[int, ...]
    observed_load_records: tuple[dict[str, Any], ...]
    observed_calls: tuple[dict[str, Any], ...]
    used_arg_regs: tuple[str, ...]
    live_executed_offsets: frozenset[int] = frozenset()


# ---------------------------------------------------------------------------
# Expression Simplification & Path Condition Solver
# ---------------------------------------------------------------------------


def _negate_pred(pred: str) -> str:
    inv = {
        "eq": "ne", "ne": "eq",
        "ult": "uge", "uge": "ult",
        "ule": "ugt", "ugt": "ule",
        "slt": "sge", "sge": "slt",
        "sle": "sgt", "sgt": "sle",
        "add_of": "add_nof", "add_nof": "add_of",
        "add_cf": "add_ncf", "add_ncf": "add_cf",
        "sbit": "nsbit", "nsbit": "sbit",
    }
    return inv[pred]


def _negate_cond(c: XCond) -> XCond:
    return XCond(pred=_negate_pred(c.pred), bits=c.bits, lhs=c.lhs, rhs=c.rhs)


def _trunc(val: XExpr, dst_bits: int) -> XExpr:
    if isinstance(val, XConst):
        return XConst(val.value & _mask(dst_bits), dst_bits)
    if isinstance(val, XParam) and val.bits == dst_bits:
        return val
    if isinstance(val, XPartialMerge) and val.low_bits == dst_bits:
        return val.low
    if isinstance(val, XPartialMerge) and val.low_bits > dst_bits:
        return _trunc(val.low, dst_bits)
    if isinstance(val, XCast) and val.op == "zext" and val.src_bits <= dst_bits:
        if val.src_bits == dst_bits:
            return val.val
        return XCast("zext", val.src_bits, dst_bits, val.val)
    if isinstance(val, XCast) and val.op == "sext" and val.src_bits == dst_bits:
        return val.val
    if isinstance(val, XCast) and val.op == "trunc" and val.dst_bits >= dst_bits:
        return _trunc(val.val, dst_bits)
    if isinstance(val, XBinOp) and val.bits == dst_bits:
        return val
    if isinstance(val, XMemLoad) and val.width_bytes * 8 == dst_bits:
        return val
    if isinstance(val, XFieldLoad) and val.width_bytes * 8 == dst_bits:
        return val
    if isinstance(val, XCond) and dst_bits == 8:
        return val
    return XCast("trunc", 64, dst_bits, val)


def _zext(val: XExpr, src_bits: int, dst_bits: int) -> XExpr:
    if src_bits == dst_bits:
        return val
    if isinstance(val, XConst):
        return XConst(val.value & _mask(src_bits), dst_bits)
    if isinstance(val, XCast) and val.op == "zext" and val.dst_bits == src_bits:
        return XCast("zext", val.src_bits, dst_bits, val.val)
    return XCast("zext", src_bits, dst_bits, val)


def _sext(val: XExpr, src_bits: int, dst_bits: int) -> XExpr:
    if src_bits == dst_bits:
        return val
    if isinstance(val, XConst):
        return XConst(_sext_int(val.value, src_bits, dst_bits), dst_bits)
    return XCast("sext", src_bits, dst_bits, val)


def _add_expr(lhs: XExpr, rhs: XExpr, bits: int) -> XExpr:
    if isinstance(lhs, XStackPtr) and isinstance(rhs, XConst) and bits == 64:
        signed = rhs.value - (1 << 64) if rhs.value >= (1 << 63) else rhs.value
        return XStackPtr(lhs.delta + signed)
    if isinstance(lhs, XPtr) and bits == 64:
        return XPtr(
            region=lhs.region,
            offset=_add_expr(lhs.offset, rhs, 64),
            nonnull_kind=lhs.nonnull_kind,
            guard_rhs=lhs.guard_rhs,
        )
    if isinstance(rhs, XPtr) and bits == 64:
        return XPtr(
            region=rhs.region,
            offset=_add_expr(rhs.offset, lhs, 64),
            nonnull_kind=rhs.nonnull_kind,
            guard_rhs=rhs.guard_rhs,
        )
    if isinstance(lhs, XConst) and isinstance(rhs, XConst):
        return XConst((lhs.value + rhs.value) & _mask(bits), bits)
    if isinstance(rhs, XConst) and rhs.value == 0:
        return lhs
    if isinstance(lhs, XConst) and lhs.value == 0:
        return rhs
    if isinstance(lhs, XBinOp) and lhs.op == "add" and lhs.bits == bits and isinstance(lhs.rhs, XConst) and isinstance(rhs, XConst):
        return _add_expr(lhs.lhs, XConst((lhs.rhs.value + rhs.value) & _mask(bits), bits), bits)
    return XBinOp("add", bits, lhs, rhs)


def _sub_expr(lhs: XExpr, rhs: XExpr, bits: int) -> XExpr:
    if isinstance(lhs, XStackPtr) and isinstance(rhs, XConst) and bits == 64:
        signed = rhs.value - (1 << 64) if rhs.value >= (1 << 63) else rhs.value
        return XStackPtr(lhs.delta - signed)
    if isinstance(lhs, XConst) and isinstance(rhs, XConst):
        return XConst((lhs.value - rhs.value) & _mask(bits), bits)
    if isinstance(rhs, XConst) and rhs.value == 0:
        return lhs
    return XBinOp("sub", bits, lhs, rhs)


def _bit_expr(op: str, lhs: XExpr, rhs: XExpr, bits: int) -> XExpr:
    if op == "xor" and lhs == rhs:
        return XConst(0, bits)
    if isinstance(lhs, XConst) and isinstance(rhs, XConst):
        if op == "and":
            return XConst((lhs.value & rhs.value) & _mask(bits), bits)
        if op == "or":
            return XConst((lhs.value | rhs.value) & _mask(bits), bits)
        if op == "xor":
            return XConst((lhs.value ^ rhs.value) & _mask(bits), bits)
    # Simplify Rust -O0 boolean idioms soundly:
    #   andb $-1, %al  -> %al
    #   andb $1, (XCond) -> XCond
    #   andb $1, (XCond ^ k) -> _negate_cond(XCond) when (k & 1) == 1 (bit-0 extraction ONLY!)
    #   xorb $1, (XCond) -> _negate_cond(XCond) (NEVER simplify `xorb $-1` which produces 0xFF/0xFE!)
    if op == "and" and isinstance(rhs, XConst):
        if rhs.value == _mask(bits):
            return lhs
        if rhs.value == 1:
            if isinstance(lhs, XCond):
                return lhs
            if isinstance(lhs, XBinOp) and lhs.op == "xor" and isinstance(lhs.rhs, XConst) and isinstance(lhs.lhs, XCond):
                return _negate_cond(lhs.lhs) if (lhs.rhs.value & 1) else lhs.lhs
    if op == "xor" and isinstance(rhs, XConst) and isinstance(lhs, XCond):
        if rhs.value == 1:
            return _negate_cond(lhs)
    return XBinOp(op, bits, lhs, rhs)


def _simplify_test_cond(expr: XExpr, mask_val: XExpr, want_nonzero: bool, bits: int) -> XCond:
    """Simplify `test expr, mask` (e.g. `testb $1, %al` after `setcc` + `xorb`)."""
    if isinstance(mask_val, XConst) and mask_val.value == 1:
        inner = expr
        if isinstance(inner, XCast) and inner.op in ("zext", "trunc"):
            inner = inner.val
        if isinstance(inner, XCond):
            return inner if want_nonzero else _negate_cond(inner)
        if isinstance(inner, XBinOp) and inner.op == "xor" and isinstance(inner.rhs, XConst):
            if inner.rhs.value in (1, _mask(inner.bits)) and isinstance(inner.lhs, XCond):
                flipped = _negate_cond(inner.lhs)
                return flipped if want_nonzero else _negate_cond(flipped)
    res = _bit_expr("and", expr, mask_val, bits) if expr != mask_val else expr
    if isinstance(res, XCond):
        return res if want_nonzero else _negate_cond(res)
    return XCond(pred="ne" if want_nonzero else "eq", bits=bits, lhs=res, rhs=XConst(0, bits))


def _eval_flags_to_cond(flags: XFlags, cc: str) -> XCond:
    if isinstance(flags, XFlagsUndef):
        raise X86ViolationError(f"condition {cc!r} reads undefined/clobbered rflags")
    if isinstance(flags, XFlagsCmp):
        cc_map = {
            "e": "eq", "ne": "ne",
            "b": "ult", "ae": "uge", "be": "ule", "a": "ugt",
            "l": "slt", "ge": "sge", "le": "sle", "g": "sgt",
        }
        if cc in cc_map:
            return XCond(pred=cc_map[cc], bits=flags.bits, lhs=flags.lhs, rhs=flags.rhs)
        raise X86UnsupportedError(f"unsupported cmp condition code {cc!r}")
    if isinstance(flags, XFlagsAdd):
        if cc == "o":
            return XCond(pred="add_of", bits=flags.bits, lhs=flags.lhs, rhs=flags.rhs)
        if cc == "no":
            return XCond(pred="add_nof", bits=flags.bits, lhs=flags.lhs, rhs=flags.rhs)
        if cc == "b":
            return XCond(pred="add_cf", bits=flags.bits, lhs=flags.lhs, rhs=flags.rhs)
        if cc == "ae":
            return XCond(pred="add_ncf", bits=flags.bits, lhs=flags.lhs, rhs=flags.rhs)
        if cc in ("e", "ne"):
            res = _add_expr(flags.lhs, flags.rhs, flags.bits)
            return XCond(pred="eq" if cc == "e" else "ne", bits=flags.bits, lhs=res, rhs=XConst(0, flags.bits))
        raise X86UnsupportedError(f"unsupported add condition code {cc!r}")
    if isinstance(flags, XFlagsTest):
        if cc == "e":
            return _simplify_test_cond(flags.result, XConst(_mask(flags.bits), flags.bits), False, flags.bits)
        if cc == "ne":
            return _simplify_test_cond(flags.result, XConst(_mask(flags.bits), flags.bits), True, flags.bits)
        if cc == "s":
            return XCond(pred="sbit", bits=flags.bits, lhs=flags.result, rhs=XConst(0, flags.bits))
        if cc == "ns":
            return XCond(pred="nsbit", bits=flags.bits, lhs=flags.result, rhs=XConst(0, flags.bits))
        raise X86UnsupportedError(f"unsupported test condition code {cc!r}")
    if isinstance(flags, XFlagsIncDec):
        if cc in ("b", "ae"):
            # inc/dec preserves CF!
            return _eval_flags_to_cond(flags.prev_flags, cc)
        res = _add_expr(flags.old_val, XConst(flags.delta & _mask(flags.bits), flags.bits), flags.bits)
        if cc in ("e", "ne"):
            return XCond(pred="eq" if cc == "e" else "ne", bits=flags.bits, lhs=res, rhs=XConst(0, flags.bits))
        raise X86UnsupportedError(f"unsupported inc/dec condition code {cc!r}")
    raise X86UnsupportedError(f"unsupported flags state {flags!r}")


def _cond_is_statically(cond: XCond, path_conds: tuple[XCond, ...]) -> bool | None:
    """Return True if `cond` is provably true under `path_conds` + admitted preconditions,
    False if provably false, or None if both branches are feasible."""
    # 1. Constant comparison
    if isinstance(cond.lhs, XConst) and isinstance(cond.rhs, XConst):
        a, b, w = cond.lhs.value, cond.rhs.value, cond.bits
        sa = a - (1 << w) if a >= (1 << (w - 1)) else a
        sb = b - (1 << w) if b >= (1 << (w - 1)) else b
        table = {
            "eq": a == b, "ne": a != b,
            "ult": a < b, "ule": a <= b, "ugt": a > b, "uge": a >= b,
            "slt": sa < sb, "sle": sa <= sb, "sgt": sa > sb, "sge": sa >= sb,
        }
        if cond.pred in table:
            return table[cond.pred]

    # 2. Direct match or negation against active path conditions
    neg = _negate_cond(cond)
    for pc in path_conds:
        if pc == cond:
            return True
        if pc == neg:
            return False
        # Symmetric equality / swapped inequality
        if pc.bits == cond.bits and pc.lhs == cond.rhs and pc.rhs == cond.lhs:
            swap = {"eq": "eq", "ne": "ne", "ult": "ugt", "ugt": "ult", "ule": "uge", "uge": "ule",
                    "slt": "sgt", "sgt": "slt", "sle": "sge", "sge": "sle"}
            if swap.get(pc.pred) == cond.pred:
                return True
            if swap.get(pc.pred) == neg.pred:
                return False

    # 3. Pointer non-nullness discharge under admitted slice/buffer preconditions!
    #    - `always` nonnull (e.g. ByteBuf* b) -> ptr != 0 is True, ptr == 0 is False
    #    - `guarded_slice` (`ptr + idx` where `idx <u len` is active) -> nonnull!
    #    - `guarded_buf_data` (`b->ptr + b->len` where `b->len <u b->cap` is active) -> nonnull!
    if cond.pred in ("eq", "ne") and isinstance(cond.rhs, XConst) and cond.rhs.value == 0 and isinstance(cond.lhs, XPtr):
        ptr = cond.lhs
        proven_nonnull = False
        if ptr.nonnull_kind == "always":
            proven_nonnull = True
        elif ptr.nonnull_kind in ("guarded_slice", "guarded_buf_data") and ptr.guard_rhs is not None:
            # Proven nonnull ONLY if active path proves `ptr.offset <u ptr.guard_rhs` at 64 bits!
            for pc in path_conds:
                if pc.bits != 64:
                    continue
                if pc.pred == "ult" and pc.lhs == ptr.offset and pc.rhs == ptr.guard_rhs:
                    proven_nonnull = True
                    break
                if pc.pred == "ugt" and pc.rhs == ptr.offset and pc.lhs == ptr.guard_rhs:
                    proven_nonnull = True
                    break
        if proven_nonnull:
            return cond.pred == "ne"

    # 4. Unsigned add non-overflow discharge (Rust -O0 `buf_append` checks `(len + 1) <u len`):
    #    If path already proves `x <u cap` AT THE EXACT SAME BIT WIDTH `cond.bits`, then
    #    `x + 1 <= cap < 2^W`, so `(x + 1) mod 2^W = x + 1 > x`, hence `(x + 1) <u x` is FALSE!
    if cond.pred in ("ult", "uge") and isinstance(cond.lhs, XBinOp) and cond.lhs.op == "add" and cond.lhs.bits == cond.bits:
        if cond.lhs.lhs == cond.rhs and isinstance(cond.lhs.rhs, XConst) and cond.lhs.rhs.value == 1:
            x = cond.rhs
            for pc in path_conds:
                if pc.bits == cond.bits and ((pc.pred == "ult" and pc.lhs == x) or (pc.pred == "ugt" and pc.rhs == x)):
                    return cond.pred == "uge"
        if cond.lhs.rhs == cond.rhs and isinstance(cond.lhs.lhs, XConst) and cond.lhs.lhs.value == 1:
            x = cond.rhs
            for pc in path_conds:
                if pc.bits == cond.bits and ((pc.pred == "ult" and pc.lhs == x) or (pc.pred == "ugt" and pc.rhs == x)):
                    return cond.pred == "uge"
    if cond.pred in ("add_cf", "add_ncf") and isinstance(cond.rhs, XConst) and cond.rhs.value == 1:
        x = cond.lhs
        for pc in path_conds:
            if pc.bits == cond.bits and ((pc.pred == "ult" and pc.lhs == x) or (pc.pred == "ugt" and pc.rhs == x)):
                return cond.pred == "add_ncf"

    return None


# ---------------------------------------------------------------------------
# Parameter & Function Spec for x86-64 Symbolic Execution
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class X86ParamSpec:
    name: str
    bits: int  # 8, 16, 32, 64
    is_pointer: bool = False
    nonnull_kind: str = "none"  # "always" | "guarded_slice" | "guarded_buf_data" | "none"
    guard_param_index: int | None = None  # param index holding slice len for guarded_slice
    struct_pointer_fields: dict[int, tuple[str, int | None]] = field(default_factory=dict)  # offset -> (nonnull_kind, cap_field_offset)


@dataclass(frozen=True)
class X86ExecConfig:
    params: tuple[X86ParamSpec, ...]
    return_bits: int  # 8 (for bool/i8), 32, 64
    allowed_external_callees: tuple[str, ...] = ()
    callee_arg_counts: dict[str, int] = field(default_factory=dict)
    max_paths: int = 64
    max_insns_per_path: int = 512
    # With this option the caller must prove that the guards of the
    # returning paths cover every admitted input (e.g. slice bounds).
    require_return_coverage: bool = False


# ---------------------------------------------------------------------------
# Architectural State & Symbolic Executor
# ---------------------------------------------------------------------------


@dataclass
class _State:
    regs: dict[str, XExpr]
    flags: XFlags
    stack: dict[int, tuple[int, XExpr]]  # offset from rsp_0 -> (width_bytes, expr)
    ext_mem_overrides: dict[tuple[str, int], tuple[int, XExpr]]  # (region, const_offset) -> (width_bytes, expr)
    conditions: list[XCond]
    stores: list[XStoreEffect]
    loads: list[XMemLoad | XFieldLoad]
    calls: list[XCallEffect]
    used_arg_regs: set[str]
    visited: frozenset[int]
    insn_count: int

    def clone(self) -> "_State":
        return _State(
            regs=dict(self.regs),
            flags=self.flags,
            stack=dict(self.stack),
            ext_mem_overrides=dict(self.ext_mem_overrides),
            conditions=list(self.conditions),
            stores=list(self.stores),
            loads=list(self.loads),
            calls=list(self.calls),
            used_arg_regs=set(self.used_arg_regs),
            visited=self.visited,
            insn_count=self.insn_count,
        )


def _initial_state(cfg: X86ExecConfig) -> _State:
    if len(cfg.params) > len(ABI_ARG_REGS):
        raise X86UnsupportedError(f"more than {len(ABI_ARG_REGS)} integer ABI params unsupported")
    regs: dict[str, XExpr] = {}
    for reg in REGS_64:
        if reg == "rsp":
            regs[reg] = XStackPtr(0)
        elif reg in ABI_CALLEE_SAVED:
            regs[reg] = XCalleeSaved(reg)
        else:
            regs[reg] = XUndefReg(reg)
    for idx, p in enumerate(cfg.params):
        reg = ABI_ARG_REGS[idx]
        if p.is_pointer:
            guard_rhs: XExpr | None = None
            if p.guard_param_index is not None and p.guard_param_index < len(cfg.params):
                gp = cfg.params[p.guard_param_index]
                guard_rhs = XParam(index=p.guard_param_index, name=gp.name, bits=gp.bits, reg=ABI_ARG_REGS[p.guard_param_index])
            regs[reg] = XPtr(
                region=f"param:{idx}",
                offset=XConst(0, 64),
                nonnull_kind=p.nonnull_kind,
                guard_rhs=guard_rhs,
            )
        elif p.bits < 64:
            # System V AMD64 ABI leaves upper (64 - p.bits) bits of sub-64-bit arg registers UNDEFINED!
            regs[reg] = XPartialMerge(
                upper=XUndefReg(f"{reg}_upper"),
                low=XParam(index=idx, name=p.name, bits=p.bits, reg=reg),
                low_bits=p.bits,
            )
        else:
            regs[reg] = XParam(index=idx, name=p.name, bits=p.bits, reg=reg)
    return _State(
        regs=regs,
        flags=XFlagsUndef(),
        stack={},
        ext_mem_overrides={},
        conditions=[],
        stores=[],
        loads=[],
        calls=[],
        used_arg_regs=set(),
        visited=frozenset(),
        insn_count=0,
    )


def _read_reg(st: _State, op: RegOp) -> XExpr:
    if op.canonical in ABI_ARG_REGS:
        val_check = st.regs[op.canonical]
        if isinstance(val_check, (XParam, XPtr)) or (
            isinstance(val_check, XPartialMerge) and isinstance(val_check.low, XParam)
        ):
            st.used_arg_regs.add(op.canonical)
    raw = st.regs[op.canonical]
    if op.high_byte:
        if isinstance(raw, XConst):
            return XConst((raw.value >> 8) & 0xFF, 8)
        raise X86UnsupportedError(f"symbolic high-byte register read {op.name!r}")
    if op.bits == 64:
        return raw
    return _trunc(raw, op.bits)


def _prune_stack_below_red_zone(st: _State) -> None:
    """Invalidate stack slots that fall below the 128-byte System V red zone when rsp rises."""
    rsp_d = _stack_rsp_delta(st)
    for k in list(st.stack.keys()):
        if k < rsp_d - 128:
            del st.stack[k]


def _write_reg(st: _State, op: RegOp, val: XExpr) -> None:
    if op.high_byte:
        raise X86UnsupportedError(f"symbolic high-byte register write {op.name!r}")
    if op.bits == 64:
        st.regs[op.canonical] = val
    elif op.bits == 32:
        # Architectural x86-64 rule: 32-bit write ZERO-EXTENDS to 64 bits!
        st.regs[op.canonical] = _zext(_trunc(val, 32), 32, 64)
    elif op.bits in (8, 16):
        # Architectural x86-64 rule: 8/16-bit write PRESERVES upper bits!
        st.regs[op.canonical] = XPartialMerge(upper=st.regs[op.canonical], low=_trunc(val, op.bits), low_bits=op.bits)
    else:
        raise X86UnsupportedError(f"unsupported register width {op.bits}")
    if op.canonical == "rsp":
        _prune_stack_below_red_zone(st)


def _eval_mem_addr(st: _State, mem: MemOp, insn: DecodedInstruction) -> XExpr:
    if mem.rip_relative:
        if insn.relocation is not None:
            if insn.relocation.r_type_name in GOT_RELOC_TYPES:
                return XGotSymbol(insn.relocation.symbol_name)
            return XPtr(
                region=f"rip_reloc:{insn.relocation.symbol_name}",
                offset=XConst(insn.relocation.addend & _mask(64), 64),
                nonnull_kind="always",
            )
        raise X86UnsupportedError(f"unrelocated RIP-relative access at 0x{insn.offset:x}")

    parts: list[XExpr] = []
    if mem.base is not None:
        if mem.base in ABI_ARG_REGS and isinstance(st.regs[mem.base], (XParam, XPtr)):
            st.used_arg_regs.add(mem.base)
        parts.append(st.regs[mem.base])
    if mem.index is not None:
        if mem.index in ABI_ARG_REGS and isinstance(st.regs[mem.index], (XParam, XPtr)):
            st.used_arg_regs.add(mem.index)
        idx_val = st.regs[mem.index]
        if mem.scale != 1:
            idx_val = XBinOp("mul", 64, idx_val, XConst(mem.scale, 64))
        parts.append(idx_val)
    if mem.disp != 0 or not parts:
        parts.append(XConst(mem.disp & _mask(64), 64))

    acc = parts[0]
    for p in parts[1:]:
        acc = _add_expr(acc, p, 64)
    return acc


def _stack_rsp_delta(st: _State) -> int:
    sp = st.regs["rsp"]
    if not isinstance(sp, XStackPtr):
        raise X86ViolationError(f"non-deterministic or corrupted rsp: {sp!r}")
    return sp.delta


def _stack_store(st: _State, off: int, width_bytes: int, val: XExpr) -> None:
    rsp_d = _stack_rsp_delta(st)
    if off + width_bytes > 0:
        raise X86ViolationError(f"stack write at [{off}, {off + width_bytes}) clobbers return address or caller frame")
    if off < rsp_d - 128:
        raise X86ViolationError(f"stack write at {off} exceeds 128-byte red zone below rsp ({rsp_d})")
    # Remove any overlapping stack slots
    to_del = [k for k, (w, _) in st.stack.items() if not (k + w <= off or off + width_bytes <= k)]
    for k in to_del:
        del st.stack[k]
    st.stack[off] = (width_bytes, val)


def _stack_load(st: _State, off: int, width_bytes: int) -> XExpr:
    rsp_d = _stack_rsp_delta(st)
    if off + width_bytes > 0:
        raise X86ViolationError(f"stack load at [{off}, {off + width_bytes}) reads caller return address or frame")
    if off < rsp_d - 128:
        raise X86ViolationError(f"stack load at {off} reads below 128-byte red zone (rsp_delta={rsp_d})")
    if off in st.stack:
        stored_w, stored_v = st.stack[off]
        if stored_w == width_bytes:
            return stored_v
        if stored_w > width_bytes:
            return _trunc(stored_v, width_bytes * 8)
        raise X86ViolationError(
            f"stack load of {width_bytes} bytes at {off} exceeds stored slot width {stored_w}"
        )
    raise X86ViolationError(f"load from uninitialized stack slot at offset {off} (width={width_bytes})")


def _read_mem(
    st: _State,
    mem: MemOp,
    insn: DecodedInstruction,
    cfg: X86ExecConfig,
    *,
    signed: bool = False,
) -> XExpr:
    width_bytes = mem.bits // 8
    addr = _eval_mem_addr(st, mem, insn)
    if isinstance(addr, XGotSymbol):
        if width_bytes != 8:
            raise X86ViolationError(f"GOT load must be 8 bytes, got {width_bytes} at 0x{insn.offset:x}")
        return addr
    if isinstance(addr, XStackPtr):
        return _stack_load(st, addr.delta, width_bytes)
    if isinstance(addr, XPtr):
        # Check store-to-load forwarding with strict overlap & width checks!
        if isinstance(addr.offset, XConst):
            off = addr.offset.value
            overlapping = [
                (k_off, sw, sv)
                for (reg, k_off), (sw, sv) in st.ext_mem_overrides.items()
                if reg == addr.region and not (k_off + sw <= off or off + width_bytes <= k_off)
            ]
            if overlapping:
                if len(overlapping) == 1 and overlapping[0][0] == off:
                    _k_off, sw, sv = overlapping[0]
                    if sw == width_bytes:
                        return sv
                    if sw > width_bytes:
                        return _trunc(sv, width_bytes * 8)
                raise X86ViolationError(
                    f"overlapping or mismatched-width load ({width_bytes}B) after store at "
                    f"{addr.region}@{off} (0x{insn.offset:x})"
                )
            # Check if loading a pointer field from a struct parameter (e.g. b->ptr at param:0@0)
            if addr.region.startswith("param:") and width_bytes == 8:
                pidx = int(addr.region.split(":")[1])
                if pidx < len(cfg.params) and off in cfg.params[pidx].struct_pointer_fields:
                    nn, cap_off = cfg.params[pidx].struct_pointer_fields[off]
                    guard_rhs = XFieldLoad(addr.region, cap_off, 8, signed=False) if cap_off is not None else None
                    fld = XFieldLoad(addr.region, off, width_bytes, signed=signed)
                    st.loads.append(fld)
                    return XPtr(
                        region=f"field_ptr:{addr.region}@{off}",
                        offset=XConst(0, 64),
                        nonnull_kind=nn,
                        guard_rhs=guard_rhs,
                    )
            fld = XFieldLoad(addr.region, off, width_bytes, signed=signed)
            st.loads.append(fld)
            return fld
        ld = XMemLoad(region=addr.region, offset=addr.offset, width_bytes=width_bytes, signed=signed)
        st.loads.append(ld)
        return ld
    raise X86ViolationError(f"memory read from non-pointer address {addr!r} at 0x{insn.offset:x}")


def _write_mem(st: _State, mem: MemOp, insn: DecodedInstruction, val: XExpr) -> None:
    width_bytes = mem.bits // 8
    addr = _eval_mem_addr(st, mem, insn)
    if isinstance(addr, XStackPtr):
        _stack_store(st, addr.delta, width_bytes, val)
        return
    if isinstance(addr, XPtr):
        if addr.region.startswith("rip_reloc:"):
            raise X86ViolationError(
                f"store to RIP-relative relocated/read-only symbol {addr.region!r} at 0x{insn.offset:x}"
            )
        eff = XStoreEffect(
            offset_insn=insn.offset,
            region=addr.region,
            offset=addr.offset,
            value=_trunc(val, mem.bits),
            width_bytes=width_bytes,
        )
        st.stores.append(eff)
        if isinstance(addr.offset, XConst):
            off = addr.offset.value
            # Invalidate ALL overlapping cached stores in this region before recording new store
            for key in [
                k for k, (sw, _) in st.ext_mem_overrides.items()
                if k[0] == addr.region and not (k[1] + sw <= off or off + width_bytes <= k[1])
            ]:
                del st.ext_mem_overrides[key]
            st.ext_mem_overrides[(addr.region, off)] = (width_bytes, eff.value)
        else:
            # Dynamic store invalidates all cached constant-offset overrides in the region
            for key in [k for k in st.ext_mem_overrides if k[0] == addr.region]:
                del st.ext_mem_overrides[key]
        return
    raise X86ViolationError(f"memory store to non-pointer address {addr!r} at 0x{insn.offset:x}")


def _read_operand(st: _State, op: Operand, insn: DecodedInstruction, cfg: X86ExecConfig, *, op_bits: int, signed: bool = False) -> XExpr:
    if isinstance(op, RegOp):
        return _read_reg(st, op)
    if isinstance(op, ImmOp):
        if op.signed:
            return XConst(_sext_int(op.value, op.bits, op_bits), op_bits)
        return XConst(op.value & _mask(op_bits), op_bits)
    if isinstance(op, MemOp):
        return _read_mem(st, op, insn, cfg, signed=signed)
    raise X86UnsupportedError(f"cannot read operand {op!r} at 0x{insn.offset:x}")


def _write_operand(st: _State, op: Operand, insn: DecodedInstruction, val: XExpr) -> None:
    if isinstance(op, RegOp):
        _write_reg(st, op, val)
    elif isinstance(op, MemOp):
        _write_mem(st, op, insn, val)
    else:
        raise X86UnsupportedError(f"cannot write operand {op!r} at 0x{insn.offset:x}")


def _resolve_call_target(st: _State, insn: DecodedInstruction) -> tuple[str, str]:
    """Return `(symbol_name, reloc_type_name)` for a direct or GOT-resolved call."""
    if insn.mnemonic == "call":
        if insn.relocation is None:
            raise X86UnsupportedError(f"unrelocated intra-function call at 0x{insn.offset:x}")
        if insn.relocation.r_type_name not in DIRECT_CALL_RELOC_TYPES:
            raise X86UnsupportedError(f"unexpected direct call relocation {insn.relocation.r_type_name}")
        return insn.relocation.symbol_name, insn.relocation.r_type_name
    if insn.mnemonic == "call_ind":
        target_op = insn.operands[0]
        if isinstance(target_op, MemOp) and target_op.rip_relative and insn.relocation is not None:
            if insn.relocation.r_type_name in GOT_RELOC_TYPES:
                return insn.relocation.symbol_name, insn.relocation.r_type_name
        if isinstance(target_op, RegOp):
            reg_val = st.regs[target_op.canonical]
            if isinstance(reg_val, XGotSymbol):
                return reg_val.symbol, "R_X86_64_GOTPCREL_REG"
        raise X86UnsupportedError(f"unresolvable indirect call at 0x{insn.offset:x}")
    raise X86UnsupportedError(f"not a call instruction: {insn.mnemonic}")


def explore_x86_64_cfg(decoded: DecodedFunction, cfg: X86ExecConfig) -> X86SymbolicSummary:
    """Path-complete symbolic execution over all feasible paths of a decoded x86-64 function."""
    if 0 not in decoded.by_offset:
        raise X86ViolationError("function does not start with a valid instruction at offset 0")

    return_paths: list[X86Path] = []
    dead_panic_paths: list[X86Path] = []
    worklist: list[tuple[int, _State]] = [(0, _initial_state(cfg))]

    while worklist:
        if len(return_paths) + len(dead_panic_paths) > cfg.max_paths:
            raise X86UnsupportedError(f"path explosion exceeded max_paths={cfg.max_paths}")
        pc, st = worklist.pop()

        while True:
            if pc not in decoded.by_offset:
                raise X86ViolationError(f"control fell off function or landed on invalid offset 0x{pc:x}")
            if pc in st.visited:
                raise X86UnsupportedError(f"cyclic x86-64 CFG / loop detected at offset 0x{pc:x}")
            if st.insn_count >= cfg.max_insns_per_path:
                raise X86UnsupportedError(f"symbolic path exceeded max_insns_per_path={cfg.max_insns_per_path}")

            insn = decoded.by_offset[pc]
            st.visited = st.visited | {pc}
            st.insn_count += 1
            m = insn.mnemonic

            if m in ("nop", "endbr64"):
                pc = insn.next_offset
                continue

            if m == "ud2":
                raise X86ViolationError(f"reachable ud2 trap at 0x{pc:x}")

            if m == "jmp_ind":
                raise X86UnsupportedError(f"indirect jump at 0x{pc:x} is unsupported")

            if m == "jmp":
                if insn.relocation is not None:
                    raise X86UnsupportedError(f"relocated tail-call jump to {insn.relocation.symbol_name!r} at 0x{pc:x}")
                rel = insn.operands[0]
                assert isinstance(rel, RelOp)
                pc = rel.target
                continue

            if m == "jcc":
                if insn.relocation is not None:
                    raise X86UnsupportedError(f"relocated conditional branch jcc at 0x{pc:x} is unsupported")
                assert insn.cond is not None
                rel = insn.operands[0]
                assert isinstance(rel, RelOp)
                cond = _eval_flags_to_cond(st.flags, insn.cond)
                static_truth = None if cfg.require_return_coverage else _cond_is_statically(cond, tuple(st.conditions))
                if static_truth is True:
                    # Guard is already proved statically true under active path conditions; no redundant guard needed
                    pc = rel.target
                    continue
                if static_truth is False:
                    # Guard is already proved statically false (dead branch pruned)
                    pc = insn.next_offset
                    continue
                # Fork BOTH taken and fallthrough paths!
                taken_st = st.clone()
                taken_st.conditions.append(cond)
                worklist.append((rel.target, taken_st))

                st.conditions.append(_negate_cond(cond))
                pc = insn.next_offset
                continue

            if m == "ret":
                rsp_d = _stack_rsp_delta(st)
                callee_ok = {r: (st.regs[r] == XCalleeSaved(r)) for r in ABI_CALLEE_SAVED}
                ret_reg = _read_reg(st, RegOp(
                    name=("al" if cfg.return_bits == 8 else ("eax" if cfg.return_bits == 32 else "rax")),
                    canonical="rax",
                    bits=cfg.return_bits,
                )) if cfg.return_bits > 0 else None
                return_paths.append(
                    X86Path(
                        conditions=tuple(st.conditions),
                        return_value=ret_reg,
                        return_bits=cfg.return_bits,
                        stores=tuple(st.stores),
                        loads=tuple(st.loads),
                        calls=tuple(st.calls),
                        rsp_delta_at_ret=rsp_d,
                        callee_saved_preserved=callee_ok,
                        dead_panic_symbols=(),
                        terminated_by="ret",
                        insn_count=st.insn_count,
                        executed_offsets=st.visited,
                    )
                )
                break

            if m in ("call", "call_ind"):
                sym, reloc_kind = _resolve_call_target(st, insn)
                rsp_d = _stack_rsp_delta(st)
                if rsp_d > 0:
                    raise X86ViolationError(
                        f"System V AMD64 ABI violation: positive rsp_delta={rsp_d} at call to {sym!r} "
                        f"clobbers caller return address / stack frame (0x{pc:x})"
                    )
                aligned = (8 + rsp_d) % 16 == 0
                # Check Rust panic helper!
                if RUST_PANIC_SYMBOL_RE.match(sym):
                    if cfg.require_return_coverage:
                        # This path contributes no successful return.
                        # Count it against the path budget, too.
                        dead_panic_paths.append(X86Path(
                            tuple(st.conditions), None, 0, tuple(st.stores), tuple(st.loads),
                            tuple(st.calls), rsp_d, {}, (sym,), "panic", st.insn_count,
                        ))
                        break
                    # If we reached this call on a feasible path, panic is REACHABLE -> VIOLATED!
                    raise X86ViolationError(f"reachable Rust panic call to {sym!r} at 0x{pc:x}")
                if sym not in cfg.allowed_external_callees:
                    raise X86UnsupportedError(
                        f"unmodeled external call to {sym!r} at 0x{pc:x} (not in allowed_external_callees)"
                    )
                if not aligned:
                    raise X86ViolationError(
                        f"System V AMD64 ABI violation: rsp_delta={rsp_d} (8+rsp_delta={8 + rsp_d} != 0 mod 16) "
                        f"at call to {sym!r} (0x{pc:x})"
                    )
                nargs = cfg.callee_arg_counts.get(sym, 1)
                call_args = tuple(st.regs[ABI_ARG_REGS[i]] for i in range(nargs))
                call_idx = len(st.calls)
                st.calls.append(
                    XCallEffect(
                        offset_insn=pc,
                        symbol=sym,
                        reloc_type=reloc_kind,
                        args=call_args,
                        rsp_delta_at_call=rsp_d,
                        stack_aligned_16=aligned,
                    )
                )
                # Clobber red zone below current rsp, all external memory overrides, all caller-saved registers, and rflags!
                for k in list(st.stack.keys()):
                    if k < rsp_d:
                        del st.stack[k]
                st.ext_mem_overrides.clear()
                for r in ABI_CALLER_SAVED:
                    st.regs[r] = XUndefReg(r)
                st.regs["rax"] = XCallResult(call_index=call_idx, symbol=sym, args=call_args, bits=64)
                st.flags = XFlagsUndef()
                pc = insn.next_offset
                continue

            if m == "push":
                val = _read_operand(st, insn.operands[0], insn, cfg, op_bits=64)
                new_rsp = _stack_rsp_delta(st) - 8
                st.regs["rsp"] = XStackPtr(new_rsp)
                _stack_store(st, new_rsp, 8, val)
                pc = insn.next_offset
                continue

            if m == "pop":
                cur_rsp = _stack_rsp_delta(st)
                val = _stack_load(st, cur_rsp, 8)
                st.regs["rsp"] = XStackPtr(cur_rsp + 8)
                _prune_stack_below_red_zone(st)
                _write_operand(st, insn.operands[0], insn, val)
                pc = insn.next_offset
                continue

            if m == "leave":
                st.regs["rsp"] = st.regs["rbp"]
                cur_rsp = _stack_rsp_delta(st)
                st.regs["rbp"] = _stack_load(st, cur_rsp, 8)
                st.regs["rsp"] = XStackPtr(cur_rsp + 8)
                _prune_stack_below_red_zone(st)
                pc = insn.next_offset
                continue

            if m in ("mov", "movabs"):
                val = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                _write_operand(st, insn.operands[0], insn, val)
                pc = insn.next_offset
                continue

            if m == "movzx":
                src = insn.operands[1]
                src_bits = src.bits if isinstance(src, (RegOp, MemOp)) else 8
                val = _read_operand(st, src, insn, cfg, op_bits=src_bits, signed=False)
                _write_operand(st, insn.operands[0], insn, _zext(val, src_bits, insn.op_bits))
                pc = insn.next_offset
                continue

            if m in ("movsx", "movsxd"):
                src = insn.operands[1]
                src_bits = src.bits if isinstance(src, (RegOp, MemOp)) else 32
                val = _read_operand(st, src, insn, cfg, op_bits=src_bits, signed=True)
                _write_operand(st, insn.operands[0], insn, _sext(val, src_bits, insn.op_bits))
                pc = insn.next_offset
                continue

            if m == "cdqe":
                val = _read_reg(st, RegOp("eax", "rax", 32))
                st.regs["rax"] = _sext(val, 32, 64)
                pc = insn.next_offset
                continue

            if m == "lea":
                mem = insn.operands[1]
                assert isinstance(mem, MemOp)
                dst = insn.operands[0]
                assert isinstance(dst, RegOp)
                if dst.bits == 32:
                    # 32-bit LEA (e.g. `leal (%rdi,%rsi), %eax`) depends ONLY on the low 32 bits of base/index
                    # and zero-extends the 32-bit result to 64 bits!
                    if mem.rip_relative:
                        raise X86UnsupportedError(f"32-bit RIP-relative LEA at 0x{pc:x}")
                    parts32: list[XExpr] = []
                    if mem.base is not None:
                        parts32.append(_read_reg(st, RegOp(mem.base, mem.base, 32)))
                    if mem.index is not None:
                        idx32 = _read_reg(st, RegOp(mem.index, mem.index, 32))
                        if mem.scale != 1:
                            idx32 = XBinOp("mul", 32, idx32, XConst(mem.scale, 32))
                        parts32.append(idx32)
                    if mem.disp != 0 or not parts32:
                        parts32.append(XConst(mem.disp & _mask(32), 32))
                    res32 = parts32[0]
                    for part in parts32[1:]:
                        res32 = _add_expr(res32, part, 32)
                    _write_reg(st, dst, res32)
                else:
                    addr = _eval_mem_addr(st, mem, insn)
                    _write_reg(st, dst, addr)
                pc = insn.next_offset
                continue

            if m == "setcc":
                assert insn.cond is not None
                cond = _eval_flags_to_cond(st.flags, insn.cond)
                static_truth = _cond_is_statically(cond, tuple(st.conditions))
                val: XExpr = XConst(1 if static_truth else 0, 8) if static_truth is not None else cond
                _write_operand(st, insn.operands[0], insn, val)
                pc = insn.next_offset
                continue

            if m == "cmovcc":
                assert insn.cond is not None
                cond = _eval_flags_to_cond(st.flags, insn.cond)
                dst_val = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                src_val = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                static_truth = _cond_is_statically(cond, tuple(st.conditions))
                if static_truth is True:
                    chosen: XExpr = src_val
                elif static_truth is False:
                    chosen = dst_val
                else:
                    chosen = XSelect(cond=cond, tval=src_val, fval=dst_val, bits=insn.op_bits)
                _write_operand(st, insn.operands[0], insn, chosen)
                pc = insn.next_offset
                continue

            if m == "cmp":
                lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                st.flags = XFlagsCmp(bits=insn.op_bits, lhs=lhs, rhs=rhs)
                pc = insn.next_offset
                continue

            if m == "test":
                lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                if isinstance(rhs, XConst) and rhs.value == 1:
                    c = _simplify_test_cond(lhs, rhs, True, insn.op_bits)
                    st.flags = XFlagsTest(bits=insn.op_bits, result=c)
                else:
                    st.flags = XFlagsTest(bits=insn.op_bits, result=_bit_expr("and", lhs, rhs, insn.op_bits))
                pc = insn.next_offset
                continue

            if m == "adc":
                lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                carry = _eval_flags_to_cond(st.flags, "b")
                result = _add_expr(_add_expr(lhs, rhs, insn.op_bits), carry, insn.op_bits)
                _write_operand(st, insn.operands[0], insn, result)
                # No subsequent flag-dependent instruction may consume
                # the unmodelled carry or overflow of a three-input sum.
                st.flags = XFlagsUndef()
                pc = insn.next_offset
                continue

            if m == "add":
                lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                res = _add_expr(lhs, rhs, insn.op_bits)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsAdd(bits=insn.op_bits, lhs=lhs, rhs=rhs)
                pc = insn.next_offset
                continue

            if m == "sub":
                lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                res = _sub_expr(lhs, rhs, insn.op_bits)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsCmp(bits=insn.op_bits, lhs=lhs, rhs=rhs)
                pc = insn.next_offset
                continue

            if m in ("and", "or", "xor"):
                # Special idiom: `xorl %eax, %eax` zeros eax without reading undef rax!
                if m == "xor" and isinstance(insn.operands[0], RegOp) and insn.operands[0] == insn.operands[1]:
                    res: XExpr = XConst(0, insn.op_bits)
                else:
                    lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                    rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                    res = _bit_expr(m, lhs, rhs, insn.op_bits)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsTest(bits=insn.op_bits, result=res)
                pc = insn.next_offset
                continue

            if m in ("inc", "dec"):
                delta = 1 if m == "inc" else -1
                old_val = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                res = _add_expr(old_val, XConst(delta & _mask(insn.op_bits), insn.op_bits), insn.op_bits)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsIncDec(bits=insn.op_bits, old_val=old_val, delta=delta, prev_flags=st.flags)
                pc = insn.next_offset
                continue

            if m == "imul":
                if len(insn.operands) == 2:
                    lhs = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                    rhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                else:
                    lhs = _read_operand(st, insn.operands[1], insn, cfg, op_bits=insn.op_bits)
                    rhs = _read_operand(st, insn.operands[2], insn, cfg, op_bits=insn.op_bits)
                res = XBinOp("mul", insn.op_bits, lhs, rhs)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsUndef()
                pc = insn.next_offset
                continue

            if m == "neg":
                val = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                res = _sub_expr(XConst(0, insn.op_bits), val, insn.op_bits)
                _write_operand(st, insn.operands[0], insn, res)
                st.flags = XFlagsCmp(bits=insn.op_bits, lhs=XConst(0, insn.op_bits), rhs=val)
                pc = insn.next_offset
                continue

            if m == "not":
                val = _read_operand(st, insn.operands[0], insn, cfg, op_bits=insn.op_bits)
                res = XUnaryOp("not", insn.op_bits, val)
                _write_operand(st, insn.operands[0], insn, res)
                pc = insn.next_offset
                continue

            raise X86UnsupportedError(f"unsupported instruction {m!r} at 0x{pc:x}")

    if not return_paths:
        raise X86ViolationError("no returning execution paths found in x86-64 function")

    max_insns = max(p.insn_count for p in return_paths)
    callee_all = all(all(p.callee_saved_preserved.values()) for p in return_paths)
    stack_bal = all(p.rsp_delta_at_ret == 0 for p in return_paths)
    calls_aligned = all(all(c.stack_aligned_16 for c in p.calls) for p in return_paths)
    store_widths = tuple(sorted({s.width_bytes for p in return_paths for s in p.stores}))
    load_records = tuple(
        {
            "kind": "field" if isinstance(ld, XFieldLoad) else "mem",
            "region": ld.region,
            "width_bytes": ld.width_bytes,
            "signed": ld.signed,
        }
        for p in return_paths
        for ld in p.loads
    )
    call_records = tuple(
        {
            "offset_insn": c.offset_insn,
            "symbol": c.symbol,
            "reloc_type": c.reloc_type,
            "rsp_delta": c.rsp_delta_at_call,
            "stack_aligned_16": c.stack_aligned_16,
        }
        for p in return_paths
        for c in p.calls
    )
    # Collect actual used ABI arg regs across all return paths by inspecting expressions
    arg_regs_set: set[str] = set()

    def _collect_regs(expr: Any) -> None:
        if isinstance(expr, XParam):
            arg_regs_set.add(expr.reg)
        elif isinstance(expr, XPtr):
            if expr.region.startswith("param:"):
                idx = int(expr.region.split(":")[1])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
            elif expr.region.startswith("field_ptr:param:"):
                idx = int(expr.region.split("param:")[1].split("@")[0])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
            _collect_regs(expr.offset)
        elif isinstance(expr, XFieldLoad):
            if expr.region.startswith("param:"):
                idx = int(expr.region.split(":")[1])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
        elif isinstance(expr, XMemLoad):
            if expr.region.startswith("param:"):
                idx = int(expr.region.split(":")[1])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
            elif expr.region.startswith("field_ptr:param:"):
                idx = int(expr.region.split("param:")[1].split("@")[0])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
            _collect_regs(expr.offset)
        elif isinstance(expr, XBinOp):
            _collect_regs(expr.lhs)
            _collect_regs(expr.rhs)
        elif isinstance(expr, (XUnaryOp, XCast)):
            _collect_regs(expr.val)
        elif isinstance(expr, XCond):
            _collect_regs(expr.lhs)
            _collect_regs(expr.rhs)
        elif isinstance(expr, XSelect):
            _collect_regs(expr.cond)
            _collect_regs(expr.tval)
            _collect_regs(expr.fval)
        elif isinstance(expr, XPartialMerge):
            _collect_regs(expr.low)
        elif isinstance(expr, XCallResult):
            for a in expr.args:
                _collect_regs(a)

    for p in return_paths:
        if p.return_value is not None:
            _collect_regs(p.return_value)
        for c in p.conditions:
            _collect_regs(c)
        for s in p.stores:
            _collect_regs(s.offset)
            _collect_regs(s.value)
            if s.region.startswith("param:"):
                idx = int(s.region.split(":")[1])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
            elif s.region.startswith("field_ptr:param:"):
                idx = int(s.region.split("param:")[1].split("@")[0])
                if idx < len(ABI_ARG_REGS):
                    arg_regs_set.add(ABI_ARG_REGS[idx])
        for call in p.calls:
            for a in call.args:
                _collect_regs(a)

    live_offsets = frozenset().union(*(p.executed_offsets for p in return_paths))
    return X86SymbolicSummary(
        return_paths=tuple(return_paths),
        dead_panic_paths=tuple(dead_panic_paths),
        max_path_insns=max_insns,
        acyclic_cfg_proved=True,
        callee_saved_all_preserved=callee_all,
        stack_balanced_all_paths=stack_bal,
        all_calls_stack_aligned_16=calls_aligned,
        observed_store_widths=store_widths,
        observed_load_records=load_records,
        observed_calls=call_records,
        used_arg_regs=tuple(r for r in ABI_ARG_REGS if r in arg_regs_set),
        live_executed_offsets=live_offsets,
    )
