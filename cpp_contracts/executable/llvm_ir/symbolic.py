"""Path-complete symbolic CFG extractor for acyclic LLVM IR and shared MIR units.

Explores EVERY reachable execution path from function entry to `ret` /
`unreachable` / panic helpers over the supported acyclic LLVM IR subset:
  - Rejects loops / cyclic CFGs fail-closed as `unsupported`
  - Simplifies `-O0` stack allocas (`alloca`/`store`/`load`) and `-O2`/`-O3`
    SSA (`phi`/`select`/byte-GEP) into canonical symbolic expression trees
  - Proves Rust `-O0` debug null-pointer & overflow panic guards unreachable
    under admitted preconditions, and fails closed if any panic is reachable
  - Translates extracted LLVM IR expressions and validated
    `cpp_contracts.shared.schema` v1 bodies into AnTT `SExpr` terms for
    universal dual-kernel proof replay
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any

from .datalayout import (
    DataLayout,
    DataLayoutError,
    compute_gep_offset,
    compute_type_layout,
    parse_llvm_type,
)
from .parser import LlvmBasicBlock, LlvmFunction, LlvmModule
from .source_spec import SourceFunctionSpec

# Strict Rust v0 / legacy mangled core::panicking::* matcher (never matches user functions!)
RUST_PANIC_SYMBOL_RE = re.compile(
    r"^(_RNv(?:Nt)+Cs[A-Za-z0-9]+_4core9panicking|_ZN4core9panicking)"
)


class SymbolicUnsupportedError(Exception):
    """Encountered a loop, unmodeled opcode, or unsupported CFG shape."""


class SymbolicViolationError(Exception):
    """Encountered poison/UB, reachable panic, or malformed memory access."""


def _bit_width(ty_str: str) -> int:
    m = re.fullmatch(r"i(\d+)", ty_str.strip())
    if m:
        return int(m.group(1))
    if ty_str.strip() == "ptr":
        return 64
    return 0


def _mask(bits: int) -> int:
    return (1 << bits) - 1


def _to_signed(val: int, bits: int) -> int:
    val &= _mask(bits)
    sign = 1 << (bits - 1)
    return val - (1 << bits) if (val & sign) else val


# ---------------------------------------------------------------------------
# Symbolic Expression AST
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SymExpr:
    pass


@dataclass(frozen=True)
class SymConst(SymExpr):
    value: int
    bits: int


@dataclass(frozen=True)
class SymParam(SymExpr):
    index: int
    name: str
    bits: int


@dataclass(frozen=True)
class SymPtr(SymExpr):
    region: str  # e.g. "param:0", "alloca:%3", "field_ptr:param:0@0", "null"
    offset: SymExpr
    # "always" (stack alloca / nonnull param) | "guarded_slice" | "guarded_buf_data" | "none"
    nonnull_kind: str = "none"


@dataclass(frozen=True)
class SymFieldLoad(SymExpr):
    region: str
    offset: int
    bits: int


@dataclass(frozen=True)
class SymByteLoad(SymExpr):
    region: str
    index: SymExpr


@dataclass(frozen=True)
class SymBinOp(SymExpr):
    op: str
    bits: int
    lhs: SymExpr
    rhs: SymExpr
    flags: tuple[str, ...] = ()


@dataclass(frozen=True)
class SymICmp(SymExpr):
    pred: str
    bits: int
    lhs: SymExpr
    rhs: SymExpr
    flags: tuple[str, ...] = ()


@dataclass(frozen=True)
class SymCast(SymExpr):
    op: str  # "zext" | "sext" | "trunc"
    src_bits: int
    dst_bits: int
    val: SymExpr
    flags: tuple[str, ...] = ()


@dataclass(frozen=True)
class SymNot(SymExpr):
    val: SymExpr


@dataclass(frozen=True)
class SymSelect(SymExpr):
    cond: SymExpr
    tval: SymExpr
    fval: SymExpr
    bits: int


@dataclass(frozen=True)
class SymPtrToInt(SymExpr):
    ptr: SymExpr
    dst_bits: int


@dataclass(frozen=True)
class SymPtrIsNull(SymExpr):
    ptr: SymExpr


@dataclass(frozen=True)
class SymTuple(SymExpr):
    elements: tuple[SymExpr, ...]


@dataclass(frozen=True)
class SymWrite:
    kind: str  # "field" | "byte"
    region: str
    offset: SymExpr
    bits: int
    value: SymExpr


@dataclass(frozen=True)
class SymMemSlot:
    """Typed memory cell tracking canonical LLVM type, byte range, bit-width, and pointer-ness."""
    expr: SymExpr
    llvm_type: str
    size_bytes: int
    bits: int
    is_ptr: bool


def _overlapping_slots(
    mem: dict[tuple[str, int], SymMemSlot], region: str, off: int, size: int
) -> list[tuple[int, SymMemSlot]]:
    hits: list[tuple[int, SymMemSlot]] = []
    end = off + size
    for (reg, existing_off), slot in mem.items():
        if reg != region:
            continue
        existing_end = existing_off + slot.size_bytes
        if existing_off < end and off < existing_end:
            hits.append((existing_off, slot))
    return hits


def _extract_lifetime_ptr_arg(args: list[str]) -> str:
    """Extract pointer operand from 1-arg `(ptr %p)` or 2-arg `(i64 N, ptr %p)` lifetime intrinsic."""
    if len(args) == 1:
        raw_arg = args[0].strip()
    elif len(args) == 2:
        raw_arg = args[1].strip()
    else:
        raise SymbolicUnsupportedError(f"unsupported lifetime intrinsic argument count: {args!r}")
    parts = raw_arg.split()
    if len(parts) < 2 or parts[0] != "ptr":
        raise SymbolicUnsupportedError(f"lifetime intrinsic requires ptr operand, got {raw_arg!r}")
    return parts[-1]


@dataclass(frozen=True)
class SymEffect:
    """Execution-site side effect or poison obligation recorded with its active path_conds."""
    kind: str  # "gep_inbounds" | "byte_load" | "byte_store" | "poison_arith"
    target: str  # region name or opcode
    expr: SymExpr  # offset or operand tuple/value
    flags: tuple[str, ...]
    path_conds: tuple[SymExpr, ...]
    location: str


@dataclass(frozen=True)
class SymPath:
    outcome: str  # "return" | "panic" | "unreachable"
    path_conds: tuple[SymExpr, ...]
    return_val: SymExpr | None
    writes: tuple[SymWrite, ...]
    effects: tuple[SymEffect, ...] = ()
    panic_callee: str | None = None


def sym_negate(cond: SymExpr) -> SymExpr:
    if isinstance(cond, SymConst):
        return SymConst(0 if (cond.value & 1) else 1, 1)
    if isinstance(cond, SymNot):
        return cond.val
    if isinstance(cond, SymICmp):
        inv = {
            "eq": "ne", "ne": "eq",
            "ult": "uge", "uge": "ult",
            "ule": "ugt", "ugt": "ule",
            "slt": "sge", "sge": "slt",
            "sle": "sgt", "sgt": "sle",
        }
        if cond.pred in inv:
            return SymICmp(inv[cond.pred], cond.bits, cond.lhs, cond.rhs, cond.flags)
    return SymNot(cond)


def _simplify_expr(expr: SymExpr) -> SymExpr:
    if isinstance(expr, SymBinOp):
        l = _simplify_expr(expr.lhs)
        r = _simplify_expr(expr.rhs)
        if expr.op == "and" and expr.bits == 1:
            if isinstance(r, SymConst) and (r.value & 1) == 1:
                return l
            if isinstance(l, SymConst) and (l.value & 1) == 1:
                return r
            if (isinstance(r, SymConst) and (r.value & 1) == 0) or (
                isinstance(l, SymConst) and (l.value & 1) == 0
            ):
                return SymConst(0, 1)
        if expr.op == "xor" and expr.bits == 1:
            if isinstance(r, SymConst) and (r.value & 1) == 1:
                return sym_negate(l)
            if isinstance(l, SymConst) and (l.value & 1) == 1:
                return sym_negate(r)
        if isinstance(l, SymConst) and isinstance(r, SymConst):
            m = _mask(expr.bits)
            lv, rv = l.value & m, r.value & m
            if expr.op == "add":
                return SymConst((lv + rv) & m, expr.bits)
            if expr.op == "sub":
                return SymConst((lv - rv) & m, expr.bits)
            if expr.op == "mul":
                return SymConst((lv * rv) & m, expr.bits)
            if expr.op == "and":
                return SymConst(lv & rv, expr.bits)
            if expr.op == "or":
                return SymConst(lv | rv, expr.bits)
            if expr.op == "xor":
                return SymConst(lv ^ rv, expr.bits)
        return SymBinOp(expr.op, expr.bits, l, r, expr.flags)

    if isinstance(expr, SymCast):
        v = _simplify_expr(expr.val)
        if isinstance(v, SymConst):
            if expr.op == "zext":
                return SymConst(v.value & _mask(expr.src_bits), expr.dst_bits)
            if expr.op == "sext":
                return SymConst(_to_signed(v.value, expr.src_bits) & _mask(expr.dst_bits), expr.dst_bits)
            if expr.op == "trunc":
                return SymConst(v.value & _mask(expr.dst_bits), expr.dst_bits)
        if expr.op == "trunc" and isinstance(v, SymCast) and v.op == "zext" and v.src_bits == expr.dst_bits:
            return v.val
        return SymCast(expr.op, expr.src_bits, expr.dst_bits, v, expr.flags)

    if isinstance(expr, SymSelect):
        c = _simplify_expr(expr.cond)
        t = _simplify_expr(expr.tval)
        f = _simplify_expr(expr.fval)
        if isinstance(c, SymConst):
            return t if (c.value & 1) else f
        if t == f:
            return t
        return SymSelect(c, t, f, expr.bits)

    return expr


def _condition_truth_under(
    cond: SymExpr,
    path_conds: tuple[SymExpr, ...],
    spec: SourceFunctionSpec,
) -> bool | None:
    """Return True/False if `cond` is provably constant under `path_conds` + admitted spec, else None."""
    c = _simplify_expr(cond)
    if isinstance(c, SymConst):
        return bool(c.value & 1)
    if c in path_conds:
        return True
    if sym_negate(c) in path_conds:
        return False

    # 1. Rust -O0 null-pointer check on admitted pointers:
    #    - "always" (alloca / unconditionally nonnull param like &mut ByteBuf) is never null.
    #    - "guarded_slice" (slice data ptr) is non-null ONLY under exact guard `ult(idx, len)`.
    #    - "guarded_buf_data" (ByteBuf.ptr) is non-null ONLY under exact guard `ult(len, cap)`.
    if isinstance(c, SymNot) and isinstance(c.val, SymPtrIsNull):
        inner = _condition_truth_under(c.val, path_conds, spec)
        return (not inner) if inner is not None else None
    if isinstance(c, SymPtrIsNull):
        ptr = c.ptr
        if isinstance(ptr, SymPtr):
            if ptr.nonnull_kind == "always":
                return False
            if ptr.nonnull_kind == "guarded_slice":
                exact_slice_guard = SymICmp("ult", 64, SymParam(2, "idx", 64), SymParam(1, "len", 64))
                if exact_slice_guard in path_conds:
                    return False
            if ptr.nonnull_kind == "guarded_buf_data":
                exact_buf_guard = SymICmp(
                    "ult", 64, SymFieldLoad("param:0", 8, 64), SymFieldLoad("param:0", 16, 64)
                )
                if exact_buf_guard in path_conds:
                    return False

    # 2. Rust -O0 unsigned overflow check for `x + 1`:
    #    `icmp ult (add(x, 1)), x` is FALSE whenever `ult(x, y)` holds in `path_conds`
    #    (since y <= 2^bits - 1 implies x < 2^bits - 1, so x + 1 does not wrap!).
    if isinstance(c, SymICmp) and c.pred == "ult" and isinstance(c.lhs, SymBinOp) and c.lhs.op == "add":
        add_op = c.lhs
        is_x_plus_1 = (
            (add_op.lhs == c.rhs and isinstance(add_op.rhs, SymConst) and add_op.rhs.value == 1)
            or (add_op.rhs == c.rhs and isinstance(add_op.lhs, SymConst) and add_op.lhs.value == 1)
        )
        if is_x_plus_1:
            for pc in path_conds:
                if isinstance(pc, SymICmp) and pc.pred == "ult" and pc.bits == c.bits and pc.lhs == c.rhs:
                    return False

    return None


_TERMINATOR_OPCODES = frozenset({"ret", "br", "switch", "unreachable", "invoke"})


def _check_acyclic_cfg(fn: LlvmFunction) -> None:
    """Fail closed if any block lacks a valid terminator or any cycle is reachable from entry."""
    if not fn.blocks:
        raise SymbolicUnsupportedError("function has no basic blocks")
    for bb in fn.blocks:
        if not bb.instructions or bb.instructions[-1].opcode not in _TERMINATOR_OPCODES:
            raise SymbolicViolationError(
                f"basic block {bb.label!r} lacks a valid terminator instruction"
            )
    block_map = {b.label: b for b in fn.blocks}
    WHITE, GRAY, BLACK = 0, 1, 2
    color: dict[str, int] = {b.label: WHITE for b in fn.blocks}

    def successors(bb: LlvmBasicBlock) -> list[str]:
        term = bb.instructions[-1]
        if term.opcode == "br":
            if term.operands["conditional"]:
                return [term.operands["true_target"], term.operands["false_target"]]
            return [term.operands["target"]]
        if term.opcode == "switch":
            return [term.operands["default"], *[c["target"] for c in term.operands["cases"]]]
        if term.opcode == "invoke":
            outs: list[str] = []
            if "normal_target" in term.operands:
                outs.append(term.operands["normal_target"])
            if "unwind_target" in term.operands:
                outs.append(term.operands["unwind_target"])
            return outs
        return []

    def dfs(lbl: str) -> None:
        if lbl not in block_map:
            raise SymbolicUnsupportedError(f"branch target block {lbl!r} not found")
        color[lbl] = GRAY
        for nxt in successors(block_map[lbl]):
            if nxt not in color:
                raise SymbolicUnsupportedError(f"branch target block {nxt!r} not found")
            if color[nxt] == GRAY:
                raise SymbolicUnsupportedError(f"cyclic control flow (loop) detected at block {nxt!r}")
            if color[nxt] == WHITE:
                dfs(nxt)
        color[lbl] = BLACK

    dfs(fn.blocks[0].label)


def explore_symbolic_cfg(
    module: LlvmModule,
    fn: LlvmFunction,
    spec: SourceFunctionSpec,
    *,
    max_paths: int = 64,
) -> list[SymPath]:
    """Symbolically explore EVERY reachable path in an acyclic LLVM function."""
    _check_acyclic_cfg(fn)
    if module.datalayout is None:
        raise SymbolicUnsupportedError("missing DataLayout for symbolic CFG exploration")
    dl = module.datalayout
    block_map = {b.label: b for b in fn.blocks}

    init_env: dict[str, SymExpr] = {}
    struct_param_regions: set[str] = set()
    struct_alloc_sizes: dict[str, int] = {}
    struct_param_specs: dict[str, Any] = {}
    for idx, (lp, sp) in enumerate(zip(fn.params, spec.parameters)):
        if lp.ty.kind == "ptr":
            region = f"param:{idx}"
            if sp.points_to_struct is not None:
                struct_param_regions.add(region)
                ss = spec.struct_by_name(sp.points_to_struct)
                if ss is not None:
                    struct_param_specs[region] = ss
                if sp.dereferenceable_bytes is not None:
                    struct_alloc_sizes[region] = sp.dereferenceable_bytes
                elif ss is not None:
                    struct_alloc_sizes[region] = ss.size_bytes
            nn_kind = (
                "always"
                if sp.nonnull
                else "guarded_slice"
                if sp.provenance == "slice_data"
                else "none"
            )
            init_env[lp.name] = SymPtr(
                region=region,
                offset=SymConst(0, 64),
                nonnull_kind=nn_kind,
            )
        else:
            bits = lp.ty.bits or 64
            init_env[lp.name] = SymParam(index=idx, name=sp.name, bits=bits)

    paths: list[SymPath] = []
    alloca_sizes: dict[str, int] = {}

    def resolve(tok: str, ty_str: str, env: dict[str, SymExpr]) -> SymExpr:
        t = tok.strip()
        if t in env:
            return env[t]
        if t == "true":
            return SymConst(1, 1)
        if t == "false":
            return SymConst(0, 1)
        if t == "null":
            return SymPtr("null", SymConst(0, 64), nonnull_kind="none")
        if t in {"undef", "poison"}:
            raise SymbolicViolationError(f"encountered {t} operand during symbolic execution")
        if re.fullmatch(r"-?\d+", t):
            bits = _bit_width(ty_str) or 64
            return SymConst(int(t) & _mask(bits), bits)
        raise SymbolicUnsupportedError(f"unresolved symbolic operand {tok!r}")

    def step_block(
        bb_label: str,
        prev_label: str | None,
        env: dict[str, SymExpr],
        stack_mem: dict[tuple[str, int], SymMemSlot],
        field_mem: dict[tuple[str, int], SymMemSlot],
        ended_allocas: frozenset[str],
        writes: tuple[SymWrite, ...],
        effects: tuple[SymEffect, ...],
        path_conds: tuple[SymExpr, ...],
    ) -> None:
        if len(paths) >= max_paths:
            raise SymbolicUnsupportedError(f"symbolic path count exceeded limit ({max_paths})")
        bb = block_map[bb_label]
        env = dict(env)
        stack_mem = dict(stack_mem)
        field_mem = dict(field_mem)

        # Evaluate all leading phi nodes simultaneously using incoming env
        phi_updates: dict[str, SymExpr] = {}
        inst_start = 0
        while inst_start < len(bb.instructions) and bb.instructions[inst_start].opcode == "phi":
            inst = bb.instructions[inst_start]
            if prev_label is None:
                raise SymbolicUnsupportedError("phi in entry block")
            matched = False
            for inc in inst.operands["incoming"]:
                if inc["block"] == prev_label:
                    phi_updates[inst.dest] = resolve(inc["value"], inst.operands["type"], env)
                    matched = True
                    break
            if not matched:
                raise SymbolicUnsupportedError(f"phi missing predecessor {prev_label!r}")
            inst_start += 1
        env.update(phi_updates)

        for inst in bb.instructions[inst_start:]:
            op = inst.opcode
            loc = f"{fn.name}:{bb_label}:{inst.dest or op}"

            if op == "alloca":
                try:
                    alloc_ty = parse_llvm_type(inst.operands["type"])
                    alloc_layout = compute_type_layout(alloc_ty, dl, module.named_types)
                except DataLayoutError as exc:
                    raise SymbolicUnsupportedError(f"unsupported alloca type: {exc}") from exc
                count_spec = inst.operands.get("count")
                elem_count = 1
                if count_spec is not None:
                    parts = count_spec.strip().split()
                    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1]):
                        elem_count = int(parts[1])
                    else:
                        raise SymbolicUnsupportedError(f"dynamic alloca count ({count_spec!r}) unsupported")
                reg = f"alloca:{inst.dest}"
                alloca_sizes[reg] = alloc_layout.size_bytes * elem_count
                env[inst.dest] = SymPtr(
                    region=reg,
                    offset=SymConst(0, 64),
                    nonnull_kind="always",
                )

            elif op == "getelementptr":
                base = resolve(inst.operands["ptr"], "ptr", env)
                if not isinstance(base, SymPtr):
                    raise SymbolicViolationError(f"GEP on non-pointer at {inst.raw}")
                try:
                    base_ty = parse_llvm_type(inst.operands["base_type"])
                    idx_pairs = [(parse_llvm_type(x["type"]), x["value"]) for x in inst.operands["indices"]]
                    gep_res = compute_gep_offset(base_ty, idx_pairs, dl, module.named_types)
                except DataLayoutError as exc:
                    raise SymbolicUnsupportedError(f"GEP layout error: {exc}") from exc

                new_off = base.offset
                if gep_res.const_offset_bytes != 0:
                    if isinstance(new_off, SymConst):
                        new_off = SymConst((new_off.value + gep_res.const_offset_bytes) & _mask(64), 64)
                    else:
                        new_off = _simplify_expr(
                            SymBinOp("add", 64, new_off, SymConst(gep_res.const_offset_bytes & _mask(64), 64))
                        )
                for sym_tok, idx_bits, stride in gep_res.dynamic_terms:
                    idx_expr = resolve(sym_tok, f"i{idx_bits}", env)
                    if idx_bits < 64:
                        cast_kind = "zext" if "nuw" in inst.flags else "sext"
                        idx_expr = _simplify_expr(SymCast(cast_kind, idx_bits, 64, idx_expr))
                    term = idx_expr if stride == 1 else _simplify_expr(
                        SymBinOp("mul", 64, idx_expr, SymConst(stride, 64))
                    )
                    if isinstance(new_off, SymConst) and new_off.value == 0:
                        new_off = term
                    else:
                        new_off = _simplify_expr(SymBinOp("add", 64, new_off, term))

                # Record SymEffect for ANY non-stack, non-struct-param GEP that is dynamic, non-zero, or flagged!
                is_buf_ptr = (not base.region.startswith("alloca:")) and (base.region not in struct_param_regions)
                if is_buf_ptr and (
                    (not gep_res.is_constant)
                    or (gep_res.const_offset_bytes != 0)
                    or any(f in {"inbounds", "nuw", "nusw"} for f in inst.flags)
                ):
                    effects = effects + (
                        SymEffect("gep_inbounds", base.region, new_off, inst.flags, path_conds, loc),
                    )

                # Propagate nonnull_kind ONLY when offset is provably within a live non-null allocation!
                exact_slice_guard = SymICmp("ult", 64, SymParam(2, "idx", 64), SymParam(1, "len", 64))
                exact_buf_guard = SymICmp(
                    "ult", 64, SymFieldLoad("param:0", 8, 64), SymFieldLoad("param:0", 16, 64)
                )
                new_nn = "none"
                if gep_res.is_constant and gep_res.const_offset_bytes == 0:
                    new_nn = base.nonnull_kind
                elif base.region in struct_param_regions and isinstance(new_off, SymConst):
                    alloc_sz = struct_alloc_sizes.get(base.region, 0)
                    if 0 <= new_off.value < alloc_sz:
                        new_nn = base.nonnull_kind
                elif base.region.startswith("alloca:") and isinstance(new_off, SymConst):
                    alloc_sz = alloca_sizes.get(base.region, 0)
                    if 0 <= new_off.value < alloc_sz:
                        new_nn = "always"
                elif (
                    "inbounds" in inst.flags
                    and base.nonnull_kind == "guarded_slice"
                    and exact_slice_guard in path_conds
                    and sym_expr_structurally_equiv(new_off, SymParam(2, "idx", 64))
                ):
                    new_nn = "guarded_slice"
                elif (
                    "inbounds" in inst.flags
                    and base.nonnull_kind == "guarded_buf_data"
                    and exact_buf_guard in path_conds
                    and sym_expr_structurally_equiv(new_off, SymFieldLoad("param:0", 8, 64))
                ):
                    new_nn = "guarded_buf_data"

                env[inst.dest] = SymPtr(
                    region=base.region,
                    offset=new_off,
                    nonnull_kind=new_nn,
                )

            elif op == "store":
                ptr = resolve(inst.operands["ptr"], "ptr", env)
                if not isinstance(ptr, SymPtr):
                    raise SymbolicViolationError(f"store to non-pointer at {inst.raw}")
                val = resolve(inst.operands["value"], inst.operands["value_type"], env)
                val_ty_str = inst.operands["value_type"].strip()
                val_bits = _bit_width(val_ty_str)
                try:
                    val_ty = parse_llvm_type(val_ty_str)
                    val_size = compute_type_layout(val_ty, dl, module.named_types).size_bytes
                except DataLayoutError as exc:
                    raise SymbolicUnsupportedError(f"unsupported store type: {exc}") from exc
                val_is_ptr = val_ty.kind == "ptr"
                if val_is_ptr != isinstance(val, SymPtr):
                    raise SymbolicUnsupportedError(f"pointer/non-pointer type punning on store at {loc}")
                if ptr.region.startswith("alloca:"):
                    if ptr.region in ended_allocas:
                        raise SymbolicViolationError(f"store to dead alloca after llvm.lifetime.end: {ptr.region}")
                    if not isinstance(ptr.offset, SymConst):
                        raise SymbolicUnsupportedError("dynamic offset store into local alloca")
                    off = ptr.offset.value
                    alloc_sz = alloca_sizes.get(ptr.region, 0)
                    if off < 0 or off + val_size > alloc_sz:
                        raise SymbolicViolationError(
                            f"out-of-bounds store of {val_size}B at {ptr.region}+{off} (size {alloc_sz})"
                        )
                    val_llvm_type = val_ty.format()
                    overlaps = _overlapping_slots(stack_mem, ptr.region, off, val_size)
                    for e_off, e_slot in overlaps:
                        if (
                            e_off != off
                            or e_slot.llvm_type != val_llvm_type
                            or e_slot.size_bytes != val_size
                            or e_slot.bits != val_bits
                            or e_slot.is_ptr != val_is_ptr
                        ):
                            raise SymbolicUnsupportedError(
                                f"overlapping or differently-typed stack store at {ptr.region}+{off} "
                                f"({val_llvm_type}/{val_size}B) conflicts with slot at +{e_off} "
                                f"({e_slot.llvm_type}/{e_slot.size_bytes}B)"
                            )
                    stack_mem[(ptr.region, off)] = SymMemSlot(val, val_llvm_type, val_size, val_bits, val_is_ptr)
                elif ptr.region in struct_param_regions and isinstance(ptr.offset, SymConst):
                    off = ptr.offset.value
                    alloc_sz = struct_alloc_sizes.get(ptr.region, 0)
                    if off < 0 or off + val_size > alloc_sz:
                        raise SymbolicViolationError(
                            f"out-of-bounds struct store of {val_size}B at {ptr.region}+{off} (size {alloc_sz})"
                        )
                    val_llvm_type = val_ty.format()
                    ss = struct_param_specs.get(ptr.region)
                    if ss is not None:
                        fspec = ss.field_by_offset(off)
                        if fspec is None or val_llvm_type != fspec.llvm_type:
                            raise SymbolicViolationError(
                                f"struct store type {val_llvm_type!r} at {ss.name}+{off} does not match "
                                f"declared field {fspec.llvm_type if fspec else None!r}"
                            )
                    overlaps = _overlapping_slots(field_mem, ptr.region, off, val_size)
                    for e_off, e_slot in overlaps:
                        if (
                            e_off != off
                            or e_slot.llvm_type != val_llvm_type
                            or e_slot.size_bytes != val_size
                            or e_slot.bits != val_bits
                            or e_slot.is_ptr != val_is_ptr
                        ):
                            raise SymbolicUnsupportedError(
                                f"overlapping or differently-typed struct store at {ptr.region}+{off}"
                            )
                    field_mem[(ptr.region, off)] = SymMemSlot(val, val_llvm_type, val_size, val_bits, val_is_ptr)
                    writes = writes + (SymWrite("field", ptr.region, ptr.offset, val_bits, val),)
                else:
                    if val_bits != 8 or val_is_ptr:
                        raise SymbolicUnsupportedError(f"non-byte buffer store of type {val_ty_str!r}")
                    writes = writes + (SymWrite("byte", ptr.region, ptr.offset, val_bits, val),)
                    effects = effects + (
                        SymEffect("byte_store", ptr.region, ptr.offset, inst.flags, path_conds, loc),
                    )

            elif op == "load":
                ptr = resolve(inst.operands["ptr"], "ptr", env)
                if not isinstance(ptr, SymPtr):
                    raise SymbolicViolationError(f"load from non-pointer at {inst.raw}")
                load_ty_str = inst.operands["type"].strip()
                load_bits = _bit_width(load_ty_str)
                try:
                    load_ty = parse_llvm_type(load_ty_str)
                    load_size = compute_type_layout(load_ty, dl, module.named_types).size_bytes
                except DataLayoutError as exc:
                    raise SymbolicUnsupportedError(f"unsupported load type: {exc}") from exc
                load_is_ptr = load_ty.kind == "ptr"
                if ptr.region.startswith("alloca:"):
                    if ptr.region in ended_allocas:
                        raise SymbolicViolationError(f"load from dead alloca after llvm.lifetime.end: {ptr.region}")
                    if not isinstance(ptr.offset, SymConst):
                        raise SymbolicUnsupportedError("dynamic offset load from local alloca")
                    off = ptr.offset.value
                    alloc_sz = alloca_sizes.get(ptr.region, 0)
                    if off < 0 or off + load_size > alloc_sz:
                        raise SymbolicViolationError(
                            f"out-of-bounds stack load of {load_size}B at {ptr.region}+{off} (size {alloc_sz})"
                        )
                    load_llvm_type = load_ty.format()
                    key = (ptr.region, off)
                    overlaps = _overlapping_slots(stack_mem, ptr.region, off, load_size)
                    if key in stack_mem:
                        slot = stack_mem[key]
                        if (
                            slot.llvm_type != load_llvm_type
                            or slot.size_bytes != load_size
                            or slot.bits != load_bits
                            or slot.is_ptr != load_is_ptr
                        ):
                            raise SymbolicUnsupportedError(
                                f"stack load type mismatch at {ptr.region}+{off}: "
                                f"loaded ({load_llvm_type}/{load_size}B) != "
                                f"stored ({slot.llvm_type}/{slot.size_bytes}B)"
                            )
                        env[inst.dest] = slot.expr
                    elif overlaps:
                        raise SymbolicViolationError(
                            f"partially initialized or misaligned overlapping stack load at {ptr.region}+{off}"
                        )
                    else:
                        raise SymbolicViolationError(f"load from uninitialized stack slot {key}")
                elif ptr.region in struct_param_regions and isinstance(ptr.offset, SymConst):
                    off = ptr.offset.value
                    alloc_sz = struct_alloc_sizes.get(ptr.region, 0)
                    if off < 0 or off + load_size > alloc_sz:
                        raise SymbolicViolationError(
                            f"out-of-bounds struct load of {load_size}B at {ptr.region}+{off} (size {alloc_sz})"
                        )
                    load_llvm_type = load_ty.format()
                    ss = struct_param_specs.get(ptr.region)
                    if ss is not None:
                        fspec = ss.field_by_offset(off)
                        if fspec is None or load_llvm_type != fspec.llvm_type:
                            raise SymbolicViolationError(
                                f"struct load type {load_llvm_type!r} at {ss.name}+{off} does not match "
                                f"declared field {fspec.llvm_type if fspec else None!r}"
                            )
                    key = (ptr.region, off)
                    overlaps = _overlapping_slots(field_mem, ptr.region, off, load_size)
                    if key in field_mem:
                        slot = field_mem[key]
                        if (
                            slot.llvm_type != load_llvm_type
                            or slot.size_bytes != load_size
                            or slot.bits != load_bits
                            or slot.is_ptr != load_is_ptr
                        ):
                            raise SymbolicUnsupportedError(
                                f"struct load type mismatch at {ptr.region}+{off}: "
                                f"loaded {load_llvm_type!r} != stored {slot.llvm_type!r}"
                            )
                        env[inst.dest] = slot.expr
                    elif overlaps:
                        raise SymbolicUnsupportedError(
                            f"overlapping struct load at {ptr.region}+{off}"
                        )
                    elif load_is_ptr:
                        # Only reachable when fspec verified this field IS a ptr-typed field (e.g. ByteBuf.ptr@0)!
                        env[inst.dest] = SymPtr(
                            region=f"field_ptr:{ptr.region}@{off}",
                            offset=SymConst(0, 64),
                            nonnull_kind="guarded_buf_data",
                        )
                    else:
                        env[inst.dest] = SymFieldLoad(ptr.region, off, load_bits)
                else:
                    if load_bits != 8 or load_is_ptr:
                        raise SymbolicUnsupportedError(f"non-byte buffer load of type {load_ty_str!r}")
                    effects = effects + (
                        SymEffect("byte_load", ptr.region, ptr.offset, inst.flags, path_conds, loc),
                    )
                    env[inst.dest] = SymByteLoad(ptr.region, ptr.offset)

            elif op in {"add", "sub", "mul", "and", "or", "xor"}:
                bits = _bit_width(inst.operands["type"])
                lhs = resolve(inst.operands["lhs"], inst.operands["type"], env)
                rhs = resolve(inst.operands["rhs"], inst.operands["type"], env)
                poison_flags = tuple(f for f in inst.flags if f in {"nuw", "nsw", "exact", "disjoint"})
                if poison_flags:
                    effects = effects + (
                        SymEffect("poison_arith", op, SymTuple((lhs, rhs)), poison_flags, path_conds, loc),
                    )
                env[inst.dest] = _simplify_expr(SymBinOp(op, bits, lhs, rhs, inst.flags))

            elif op == "icmp":
                bits = _bit_width(inst.operands["type"])
                lhs = resolve(inst.operands["lhs"], inst.operands["type"], env)
                rhs = resolve(inst.operands["rhs"], inst.operands["type"], env)
                # ONLY lower full-pointer-width `icmp eq/ne i<ptr_width> (ptrtoint p), 0` to SymPtrIsNull!
                pred = inst.operands["predicate"]
                if (
                    pred in {"eq", "ne"}
                    and bits == dl.pointer_width_bits
                    and isinstance(lhs, SymPtrToInt)
                    and lhs.dst_bits == dl.pointer_width_bits
                    and isinstance(rhs, SymConst)
                    and rhs.value == 0
                ):
                    env[inst.dest] = SymPtrIsNull(lhs.ptr) if pred == "eq" else sym_negate(SymPtrIsNull(lhs.ptr))
                elif (
                    pred in {"eq", "ne"}
                    and bits == dl.pointer_width_bits
                    and isinstance(rhs, SymPtrToInt)
                    and rhs.dst_bits == dl.pointer_width_bits
                    and isinstance(lhs, SymConst)
                    and lhs.value == 0
                ):
                    env[inst.dest] = SymPtrIsNull(rhs.ptr) if pred == "eq" else sym_negate(SymPtrIsNull(rhs.ptr))
                else:
                    env[inst.dest] = _simplify_expr(SymICmp(pred, bits, lhs, rhs, inst.flags))

            elif op in {"zext", "sext", "trunc"}:
                src_b = _bit_width(inst.operands["src_type"])
                dst_b = _bit_width(inst.operands["dst_type"])
                val = resolve(inst.operands["value"], inst.operands["src_type"], env)
                poison_flags = tuple(f for f in inst.flags if f in {"nuw", "nsw", "nneg"})
                if poison_flags:
                    effects = effects + (
                        SymEffect("poison_arith", op, val, poison_flags, path_conds, loc),
                    )
                env[inst.dest] = _simplify_expr(SymCast(op, src_b, dst_b, val, inst.flags))

            elif op == "bitcast":
                try:
                    src_ty = parse_llvm_type(inst.operands["src_type"])
                    dst_ty = parse_llvm_type(inst.operands["dst_type"])
                except DataLayoutError as exc:
                    raise SymbolicUnsupportedError(f"unsupported bitcast type: {exc}") from exc
                valid_bitcast = (
                    src_ty.kind in {"int", "ptr"}
                    and src_ty.kind == dst_ty.kind
                    and (
                        (src_ty.kind == "int" and src_ty.bits == dst_ty.bits)
                        or (src_ty.kind == "ptr" and src_ty.address_space == dst_ty.address_space)
                    )
                )
                if not valid_bitcast:
                    raise SymbolicViolationError(
                        f"invalid or unsupported bitcast from {src_ty.format()!r} to {dst_ty.format()!r} at {loc}"
                    )
                val = resolve(inst.operands["value"], inst.operands["src_type"], env)
                env[inst.dest] = val

            elif op == "ptrtoint":
                ptr = resolve(inst.operands["value"], "ptr", env)
                if not isinstance(ptr, SymPtr):
                    raise SymbolicUnsupportedError("ptrtoint on non-pointer")
                dst_b = _bit_width(inst.operands["dst_type"])
                env[inst.dest] = SymPtrToInt(ptr, dst_b)

            elif op == "select":
                cond = resolve(inst.operands["condition"], "i1", env)
                tval = resolve(inst.operands["true_value"], inst.operands["type"], env)
                fval = resolve(inst.operands["false_value"], inst.operands["type"], env)
                bits = _bit_width(inst.operands["type"])
                truth = _condition_truth_under(cond, path_conds, spec)
                if truth is True:
                    env[inst.dest] = tval
                elif truth is False:
                    env[inst.dest] = fval
                else:
                    env[inst.dest] = _simplify_expr(SymSelect(cond, tval, fval, bits))

            elif op == "extractvalue":
                agg = resolve(inst.operands["value"], inst.operands["agg_type"], env)
                if not isinstance(agg, SymTuple):
                    raise SymbolicUnsupportedError("extractvalue on non-tuple symbolic aggregate")
                cur: Any = agg
                for idx_i in inst.operands["indices"]:
                    cur = cur.elements[idx_i]
                env[inst.dest] = cur

            elif op == "insertvalue":
                agg = resolve(inst.operands["value"], inst.operands["agg_type"], env)
                elt = resolve(inst.operands["elt"], inst.operands["elt_type"], env)
                indices = inst.operands["indices"]
                if not isinstance(agg, SymTuple) or len(indices) != 1:
                    raise SymbolicUnsupportedError("insertvalue on unsupported symbolic aggregate")
                els = list(agg.elements)
                els[indices[0]] = elt
                env[inst.dest] = SymTuple(tuple(els))

            elif op in {"call", "invoke"}:
                callee = inst.operands.get("callee", "")
                if op == "invoke" and inst.operands.get("is_intrinsic"):
                    raise SymbolicUnsupportedError(f"invoke targeting LLVM intrinsic @{callee} is unsupported")
                if callee.startswith(("llvm.lifetime.start.", "llvm.lifetime.end.")):
                    ptr_tok = _extract_lifetime_ptr_arg(inst.operands.get("args", []))
                    ptr = resolve(ptr_tok, "ptr", env)
                    if (
                        not isinstance(ptr, SymPtr)
                        or not ptr.region.startswith("alloca:")
                        or not isinstance(ptr.offset, SymConst)
                        or ptr.offset.value != 0
                    ):
                        raise SymbolicUnsupportedError(
                            f"{callee} requires zero-offset local alloca pointer at {loc}"
                        )
                    # Invalidate all stack_mem slots for this alloca region!
                    for k in [k for k in stack_mem if k[0] == ptr.region]:
                        del stack_mem[k]
                    if callee.startswith("llvm.lifetime.end."):
                        ended_allocas = ended_allocas | {ptr.region}
                    else:
                        ended_allocas = ended_allocas - {ptr.region}
                    continue
                if callee.startswith("llvm.expect."):
                    args = inst.operands.get("args", [])
                    if args:
                        t0, v0 = args[0].split(None, 1)
                        env[inst.dest] = resolve(v0, t0, env)
                    continue
                # Only unsigned overflow intrinsics are modeled (exact unsigned formulas);
                # signed sadd/ssub fail closed as unsupported rather than pruning overflow!
                m_ov = re.fullmatch(r"llvm\.(uadd|usub)\.with\.overflow\.i(\d+)", callee)
                if m_ov:
                    ov_kind = m_ov.group(1)
                    bits = int(m_ov.group(2))
                    args = inst.operands.get("args", [])
                    if len(args) != 2:
                        raise SymbolicUnsupportedError(f"malformed overflow intrinsic @{callee}")
                    t0, v0 = args[0].split(None, 1)
                    t1, v1 = args[1].split(None, 1)
                    lhs = resolve(v0, t0, env)
                    rhs = resolve(v1, t1, env)
                    base_op = "add" if ov_kind == "uadd" else "sub"
                    res_val = _simplify_expr(SymBinOp(base_op, bits, lhs, rhs))
                    ov_flag = (
                        SymICmp("ult", bits, res_val, lhs)
                        if ov_kind == "uadd"
                        else SymICmp("ult", bits, lhs, rhs)
                    )
                    env[inst.dest] = SymTuple((res_val, ov_flag))
                    continue
                if spec.language == "rust" and RUST_PANIC_SYMBOL_RE.match(callee):
                    paths.append(SymPath("panic", path_conds, None, writes, effects, panic_callee=callee))
                    return
                raise SymbolicUnsupportedError(f"cannot symbolically execute call @{callee}")

            elif op == "br":
                if inst.operands["conditional"]:
                    cond = resolve(inst.operands["condition"], "i1", env)
                    truth = _condition_truth_under(cond, path_conds, spec)
                    if truth is True:
                        step_block(inst.operands["true_target"], bb_label, env, stack_mem, field_mem, ended_allocas, writes, effects, path_conds)
                    elif truth is False:
                        step_block(inst.operands["false_target"], bb_label, env, stack_mem, field_mem, ended_allocas, writes, effects, path_conds)
                    else:
                        step_block(
                            inst.operands["true_target"],
                            bb_label,
                            env,
                            stack_mem,
                            field_mem,
                            ended_allocas,
                            writes,
                            effects,
                            path_conds + (cond,),
                        )
                        step_block(
                            inst.operands["false_target"],
                            bb_label,
                            env,
                            stack_mem,
                            field_mem,
                            ended_allocas,
                            writes,
                            effects,
                            path_conds + (sym_negate(cond),),
                        )
                else:
                    step_block(inst.operands["target"], bb_label, env, stack_mem, field_mem, ended_allocas, writes, effects, path_conds)
                return

            elif op == "switch":
                val = resolve(inst.operands["value"], inst.operands["type"], env)
                bits = _bit_width(inst.operands["type"])
                neg_cases: list[SymExpr] = []
                for case in inst.operands["cases"]:
                    cval = SymConst(int(case["value"]) & _mask(bits), bits)
                    eq_c = SymICmp("eq", bits, val, cval)
                    step_block(
                        case["target"],
                        bb_label,
                        env,
                        stack_mem,
                        field_mem,
                        ended_allocas,
                        writes,
                        effects,
                        path_conds + (eq_c,),
                    )
                    neg_cases.append(SymICmp("ne", bits, val, cval))
                step_block(
                    inst.operands["default"],
                    bb_label,
                    env,
                    stack_mem,
                    field_mem,
                    ended_allocas,
                    writes,
                    effects,
                    path_conds + tuple(neg_cases),
                )
                return

            elif op == "ret":
                rval = (
                    None
                    if inst.operands["value"] is None
                    else resolve(inst.operands["value"], inst.operands["type"], env)
                )
                paths.append(SymPath("return", path_conds, rval, writes, effects))
                return

            elif op == "unreachable":
                paths.append(SymPath("unreachable", path_conds, None, writes, effects))
                return

            else:
                raise SymbolicUnsupportedError(f"symbolic CFG does not support opcode {op!r}")

        raise SymbolicViolationError(f"basic block {bb_label!r} fell through without a terminator")

    step_block(fn.blocks[0].label, None, init_env, {}, {}, frozenset(), (), (), ())
    return paths


# ---------------------------------------------------------------------------
# AnTT SExpr Serialization & Shared MIR Lowering
# ---------------------------------------------------------------------------

def cmp_pred_to_antt(pred: str) -> str:
    """Strictly injective mapping to AnTT CmpPred (never collapses signed/unknown preds!)."""
    mapping = {
        "ult": "p_ult",
        "ule": "p_ule",
        "ugt": "p_ugt",
        "uge": "p_uge",
        "eq": "p_eq",
        "ne": "p_ne",
    }
    if pred not in mapping:
        raise SymbolicUnsupportedError(
            f"comparison predicate {pred!r} is not modeled in AnTT CmpPred (signed/unknown predicates fail closed)"
        )
    return mapping[pred]


def sym_expr_to_antt(expr: SymExpr) -> str:
    """Serialize a symbolic scalar expression into an AnTT `SExpr` term."""
    e = _simplify_expr(expr)
    if isinstance(e, SymConst):
        return f"(s_const {e.value})"
    if isinstance(e, SymParam):
        return f"(s_param {e.index})"
    if isinstance(e, SymBinOp):
        l = sym_expr_to_antt(e.lhs)
        r = sym_expr_to_antt(e.rhs)
        if e.op == "add":
            return f"(s_add {e.bits} {l} {r})"
        if e.op == "sub":
            return f"(s_sub {e.bits} {l} {r})"
        if e.op == "mul":
            return f"(s_mul {e.bits} {l} {r})"
        if e.op == "and":
            return f"(s_and {l} {r})"
        if e.op == "or":
            return f"(s_or {l} {r})"
        if e.op == "xor":
            return f"(s_xor {l} {r})"
        raise SymbolicUnsupportedError(f"cannot encode binary op {e.op!r} into AnTT SExpr")
    if isinstance(e, SymCast):
        v = sym_expr_to_antt(e.val)
        if e.op == "zext":
            return f"(s_zext {e.dst_bits} {v})"
        if e.op == "trunc":
            return f"(s_trunc {e.dst_bits} {v})"
        raise SymbolicUnsupportedError(f"cannot encode cast {e.op!r} into AnTT SExpr")
    if isinstance(e, SymICmp):
        l = sym_expr_to_antt(e.lhs)
        r = sym_expr_to_antt(e.rhs)
        return f"(s_cmp {cmp_pred_to_antt(e.pred)} {l} {r})"
    if isinstance(e, SymNot):
        return f"(s_not {sym_expr_to_antt(e.val)})"
    if isinstance(e, SymSelect):
        return f"(s_select {sym_expr_to_antt(e.cond)} {sym_expr_to_antt(e.tval)} {sym_expr_to_antt(e.fval)})"
    raise SymbolicUnsupportedError(f"cannot encode symbolic expression {type(e).__name__} into AnTT SExpr")


def combine_scalar_paths_to_sym(paths: list[SymPath], result_bits: int) -> SymExpr:
    """Fold symbolic return paths into a single nested SymSelect tree."""
    ret_paths = [p for p in paths if p.outcome == "return"]
    if not ret_paths:
        raise SymbolicViolationError("function has no reachable return paths")
    if len(ret_paths) == 1 and ret_paths[0].return_val is not None:
        return ret_paths[0].return_val
    # Fold multiple return paths using their path conditions
    expr = ret_paths[-1].return_val
    if expr is None:
        raise SymbolicUnsupportedError("void return not supported in scalar SExpr folding")
    for p in reversed(ret_paths[:-1]):
        if p.return_val is None or not p.path_conds:
            raise SymbolicUnsupportedError("ambiguous multi-path return without path condition")
        cond = p.path_conds[0]
        for extra in p.path_conds[1:]:
            cond = SymBinOp("and", 1, cond, extra)
        expr = SymSelect(cond, p.return_val, expr, result_bits)
    return _simplify_expr(expr)


def lower_shared_unit_body_to_sym(unit: dict[str, Any]) -> SymExpr:
    """Lower a validated `cpp_contracts.shared.schema` v1 body into a canonical SymExpr."""
    param_index = {p["id"]: i for i, p in enumerate(unit["parameters"])}
    param_info = {p["id"]: p for p in unit["parameters"]}

    def lower_expr(node: dict[str, Any]) -> SymExpr:
        op = node["op"]
        ty = node["type"]
        bits = 1 if ty["kind"] == "bool" else ty.get("bits", 64)
        if op == "literal":
            val = int(node["value"]) if isinstance(node["value"], bool) else node["value"]
            return SymConst(val & _mask(bits), bits)
        if op == "parameter":
            pid = node["parameter"]
            return SymParam(param_index[pid], param_info[pid]["name"] or pid, bits)
        if op == "convert":
            inner = lower_expr(node["value"])
            src_ty = node["value"]["type"]
            src_bits = 1 if src_ty["kind"] == "bool" else src_ty.get("bits", 64)
            rule = node["rule"]
            if rule == "congruent-modulo-destination-width":
                if bits > src_bits:
                    cast_op = "sext" if src_ty.get("signed") else "zext"
                    return SymCast(cast_op, src_bits, bits, inner)
                if bits < src_bits:
                    return SymCast("trunc", src_bits, bits, inner)
                return inner
            if rule == "nonzero":
                return SymICmp("ne", src_bits, inner, SymConst(0, src_bits))
            raise SymbolicUnsupportedError(f"unsupported shared MIR convert rule {rule!r}")
        if op == "binary":
            lhs = lower_expr(node["left"])
            rhs = lower_expr(node["right"])
            operator = node["operator"]
            arith_map = {"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "or", "^": "xor"}
            if operator in arith_map:
                return SymBinOp(arith_map[operator], bits, lhs, rhs)
            cmp_map = {"==": "eq", "!=": "ne", "<": "ult", "<=": "ule", ">": "ugt", ">=": "uge"}
            if operator in cmp_map:
                l_ty = node["left"]["type"]
                l_bits = 1 if l_ty["kind"] == "bool" else l_ty.get("bits", 64)
                if l_ty.get("signed"):
                    signed_map = {"<": "slt", "<=": "sle", ">": "sgt", ">=": "sge"}
                    pred = signed_map.get(operator, cmp_map[operator])
                else:
                    pred = cmp_map[operator]
                return SymICmp(pred, l_bits, lhs, rhs)
            raise SymbolicUnsupportedError(f"unsupported shared MIR binary operator {operator!r}")
        if op == "unary":
            if node["operator"] == "!":
                return SymNot(lower_expr(node["operand"]))
            raise SymbolicUnsupportedError(f"unsupported shared MIR unary operator {node['operator']!r}")
        if op == "conditional":
            return SymSelect(lower_expr(node["condition"]), lower_expr(node["then"]), lower_expr(node["else"]), bits)
        raise SymbolicUnsupportedError(f"unsupported shared MIR expression op {op!r}")

    def lower_stmt(node: dict[str, Any]) -> SymExpr:
        op = node["op"]
        if op == "scope":
            if len(node["statements"]) != 1:
                raise SymbolicUnsupportedError("multi-statement shared MIR scope not yet supported")
            return lower_stmt(node["statements"][0])
        if op == "return":
            return lower_expr(node["value"])
        if op == "if":
            cond = lower_expr(node["condition"])
            tval = lower_stmt(node["then"])
            fval = lower_stmt(node["else"])
            ty = node["type"]
            bits = 1 if ty["kind"] == "bool" else ty.get("bits", 64)
            return SymSelect(cond, tval, fval, bits)
        raise SymbolicUnsupportedError(f"unsupported shared MIR statement op {op!r}")

    body = unit.get("body")
    if body is None:
        raise SymbolicUnsupportedError("shared MIR unit has no body")
    return _simplify_expr(lower_stmt(body))


def sym_expr_structurally_equiv(a: SymExpr, b: SymExpr) -> bool:
    """Check structural equivalence modulo commutativity of add/mul/and/or/xor/eq/ne."""
    sa, sb = _simplify_expr(a), _simplify_expr(b)
    if sa == sb:
        return True
    if isinstance(sa, SymBinOp) and isinstance(sb, SymBinOp):
        if sa.op != sb.op or sa.bits != sb.bits:
            return False
        if sym_expr_structurally_equiv(sa.lhs, sb.lhs) and sym_expr_structurally_equiv(sa.rhs, sb.rhs):
            return True
        if sa.op in {"add", "mul", "and", "or", "xor"}:
            return sym_expr_structurally_equiv(sa.lhs, sb.rhs) and sym_expr_structurally_equiv(sa.rhs, sb.lhs)
        return False
    if isinstance(sa, SymCast) and isinstance(sb, SymCast):
        return (
            sa.op == sb.op
            and sa.src_bits == sb.src_bits
            and sa.dst_bits == sb.dst_bits
            and sym_expr_structurally_equiv(sa.val, sb.val)
        )
    if isinstance(sa, SymICmp) and isinstance(sb, SymICmp):
        if sa.bits != sb.bits:
            return False
        if sa.pred == sb.pred and sym_expr_structurally_equiv(sa.lhs, sb.lhs) and sym_expr_structurally_equiv(sa.rhs, sb.rhs):
            return True
        flip = {"eq": "eq", "ne": "ne", "ult": "ugt", "ugt": "ult", "ule": "uge", "uge": "ule"}
        if flip.get(sa.pred) == sb.pred:
            return sym_expr_structurally_equiv(sa.lhs, sb.rhs) and sym_expr_structurally_equiv(sa.rhs, sb.lhs)
        return False
    if isinstance(sa, SymNot) and isinstance(sb, SymNot):
        return sym_expr_structurally_equiv(sa.val, sb.val)
    if isinstance(sa, SymSelect) and isinstance(sb, SymSelect):
        return (
            sa.bits == sb.bits
            and sym_expr_structurally_equiv(sa.cond, sb.cond)
            and sym_expr_structurally_equiv(sa.tval, sb.tval)
            and sym_expr_structurally_equiv(sa.fval, sb.fval)
        )
    return False
