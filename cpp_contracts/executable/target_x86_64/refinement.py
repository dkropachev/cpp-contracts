"""Path-complete symbolic LLVM-IR-to-x86-64 machine-code refinement checker.

Connects verified LLVM IR (`cpp_contracts.executable.llvm_ir`, #201) to decoded
Linux x86-64 ELF64 object code (`elf_obj.py`, `decoder.py`, `semantics.py`) for
both Rust (`rustc`) and C++/Seastar (`clang++`):
  - Extracts path-complete symbolic ASTs (`MNode` / AnTT `MExpr`) directly from
    BOTH the parsed LLVM IR function (`llvm_fn`) AND the decoded x86-64 CFG
    (`summary.return_paths`) — NEVER using finite concrete point-testing,
    boolean oracle flags, or hardcoded semantic constants.
  - Verifies exact path-complete symbolic equivalence (return values, load
    guards & signedness, store guards/offsets/values/byte-widths, call sequence
    and symbolic call arguments), rejecting ANY backdoor branch, `cmov`
    backdoor, LLVM IR semantic drift, or ABI/register-swap violation.
  - Enforces strict stage separation:
      `source_correspondence` -> `llvm_ir_correspondence` ->
      `x86_64_refinement` -> `dual_kernel_replay` -> `overall_outcome`
  - Explicitly models progress/termination separately from safety
    (`progress.discharged_by_safety = False`).
  - Validates ELF `.note.GNU-stack`, `.note.gnu.property` / `gnu_isa_needed`,
    declared CPU target features, and all ELF relocations for downstream #209/#18.
  - Enforces strict cryptographic binding and fail-closed allowlist validation
    in `validate_x86_64_evidence(...)`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import re
from typing import Any

from cpp_contracts.executable.llvm_ir.correspondence import OUTCOMES, ObligationRecord
from cpp_contracts.executable.llvm_ir.datalayout import DataLayout, compute_type_layout, parse_llvm_type
from cpp_contracts.executable.llvm_ir.parser import LlvmBasicBlock, LlvmFunction, LlvmModule
from cpp_contracts.executable.llvm_ir.source_spec import (
    X86_64_LINUX_TRIPLE,
    buf_append_spec,
    scalar_convert_add_spec,
    slice_lookup_spec,
)
from cpp_contracts.executable.llvm_ir.symbolic import (
    RUST_PANIC_SYMBOL_RE,
    SymBinOp,
    SymByteLoad,
    SymCast,
    SymConst,
    SymEffect,
    SymExpr,
    SymFieldLoad,
    SymICmp,
    SymNot,
    SymParam,
    SymPath,
    SymPtr,
    SymSelect,
    SymbolicUnsupportedError,
    SymbolicViolationError,
    explore_symbolic_cfg,
)

from .decoder import DecodeError, DecodedFunction, decode_function_bytes
from .elf_obj import EM_X86_64, ET_REL, ElfFunctionSymbol, ElfObjectArtifact, ElfRelocation
from .extract import TargetBuildProfile, X86_64_BASELINE_FEATURES, make_target_profile
from .semantics import (
    ABI_ARG_REGS,
    ABI_CALLEE_SAVED,
    X86ExecConfig,
    X86ParamSpec,
    X86Path,
    X86SymbolicSummary,
    X86UnsupportedError,
    X86ViolationError,
    XBinOp,
    XCallResult,
    XCast,
    XCond,
    XConst,
    XExpr,
    XFieldLoad,
    XMemLoad,
    XParam,
    XPartialMerge,
    XPtr,
    XSelect,
    XUnaryOp,
    XUndefReg,
    explore_x86_64_cfg,
)

SUPPORTED_TARGET_SCENARIOS = frozenset({
    "scalar_convert_add",
    "signed_add_checked",
    "slice_lookup",
    "buf_append",
    "spill_and_call",
})

# Bit positions for ISA features checked in TargetX86_64.antt
FEATURE_BIT_POSITIONS: dict[str, int] = {
    "x86-64": 0,
    "cmov": 1,
    "cx8": 2,
    "fxsr": 3,
    "mmx": 4,
    "sse": 5,
    "sse2": 6,
    "x87": 7,
    "ibt": 8,
    "shstk": 9,
    "bmi1": 10,
    "bmi2": 11,
    "avx": 12,
    "avx2": 13,
    "avx512f": 14,
}

# Explicit trust boundary items (#219)
X86_64_TRUST_BOUNDARY: tuple[str, ...] = (
    "Fidelity of raw-byte ELF64 parser (elf_obj.py) and x86-64 byte decoder (decoder.py) to Intel SDM Vol. 2 / System V AMD64 ABI",
    "Fidelity of x86-64 architectural state model (semantics.py) for GP registers, RFLAGS, stack alignment, red zone, and flat byte-addressed memory",
    "Upstream source/MIR correspondence (#15/#197) and LLVM IR correspondence (#201) tracked independently and never promoted by target verification",
    "AnTT elaborator, dual kernels (`antt-core --kernel both`), and native `nat` extension inside pinned toolchain container `7702c5d1fda9`",
    "Downstream linking, ELF relocation resolution (PLT/GOT/PC32), dynamic loader placement, and external callee contracts remain outside this edge (#209/#18)",
)

CPU_AND_ABI_PREMISES: tuple[str, ...] = (
    "Target architecture is Linux x86-64 little-endian (System V AMD64 ABI, 64-bit canonical user pointers)",
    "Host CPU implements every feature in `target_features` and enforces non-executable stack (NX / W^X)",
    "Caller enters with `%rsp == 8 (mod 16)`, valid readable/writable stack space, and valid return address at `(%rsp)`",
    "External callees (when present) obey System V AMD64 ABI (preserving `rbx, rbp, r12-r15` and `%rsp`), terminate, and satisfy their source contracts",
    "Progress/termination is NOT discharged by safety (`discharged_by_safety = False`); it requires CFG acyclicity plus host CPU forward-progress and external callee termination",
)


def features_to_bitmask(features: tuple[str, ...] | frozenset[str] | list[str]) -> int:
    mask = 0
    for f in features:
        if f in FEATURE_BIT_POSITIONS:
            mask |= 1 << FEATURE_BIT_POSITIONS[f]
        else:
            mask |= 1 << 30
    return mask


# ---------------------------------------------------------------------------
# Shared Canonical Symbolic AST (`MNode`) — 1-to-1 with TargetX86_64.antt `MExpr`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MNode:
    op: str
    args: tuple[Any, ...]

    def to_antt(self) -> str:
        op = self.op
        a = self.args
        if op == "const":
            return f"(m_const {a[0]})"
        if op == "param":
            return f"(m_param {a[0]})"
        if op == "field":
            return f"(m_field {a[0]} {a[1]})"
        if op == "mem":
            return f"(m_mem {a[0]} {a[1].to_antt()})"
        if op == "call":
            return f"(m_call {a[0]} {a[1].to_antt()})"
        if op in ("add", "sub", "mul"):
            return f"(m_{op} {a[0]} {a[1].to_antt()} {a[2].to_antt()})"
        if op in ("and", "or", "xor"):
            return f"(m_{op} {a[0].to_antt()} {a[1].to_antt()})"
        if op in ("zext", "sext"):
            return f"(m_{op} {a[0]} {a[1]} {a[2].to_antt()})"
        if op == "trunc":
            return f"(m_trunc {a[0]} {a[1].to_antt()})"
        if op == "cmp":
            return f"(m_cmp mp_{a[0]} {a[1]} {a[2].to_antt()} {a[3].to_antt()})"
        if op == "add_of":
            return f"(m_add_of {a[0]} {a[1].to_antt()} {a[2].to_antt()})"
        if op == "not":
            return f"(m_not {a[0].to_antt()})"
        if op == "andb":
            return f"(m_andb {a[0].to_antt()} {a[1].to_antt()})"
        if op == "orb":
            return f"(m_orb {a[0].to_antt()} {a[1].to_antt()})"
        if op == "ite":
            return f"(m_ite {a[0].to_antt()} {a[1].to_antt()} {a[2].to_antt()})"
        if op == "undef":
            return f"(m_undef {a[0]})"
        raise ValueError(f"cannot serialize MNode op {op!r}")

    def has_undef(self) -> bool:
        if self.op == "undef":
            return True
        return any(isinstance(x, MNode) and x.has_undef() for x in self.args)

    def has_ite(self) -> bool:
        if self.op == "ite":
            return True
        return any(isinstance(x, MNode) and x.has_ite() for x in self.args)


def _m_const(v: int) -> MNode:
    return MNode("const", (v,))


def _m_param(i: int) -> MNode:
    return MNode("param", (i,))


def _m_andb(xs: list[MNode]) -> MNode:
    if not xs:
        return _m_const(1)
    acc = xs[0]
    for x in xs[1:]:
        acc = MNode("andb", (acc, x))
    return acc


def _m_orb(xs: list[MNode]) -> MNode:
    if not xs:
        return _m_const(0)
    acc = xs[0]
    for x in xs[1:]:
        acc = MNode("orb", (acc, x))
    return acc


def _build_decision_tree(items: list[tuple[list[MNode], MNode]]) -> MNode:
    """Encode ALL paths `(path_conds, value)` faithfully into a single `MNode` `m_ite` tree."""
    if not items:
        return MNode("undef", (99,))
    if len(items) == 1 and not items[0][0]:
        return items[0][1]
    # Build right-nested `m_ite cond val rest`, using the last path as fallback ONLY if
    # its condition is the complement of the disjunction of preceding conditions; otherwise
    # preserve explicit `m_ite last_cond last_val (m_undef 0)` so incomplete partitions fail closed!
    if len(items) == 1:
        conds, val = items[0]
        return MNode("ite", (_m_andb(conds), val, MNode("undef", (0,))))
    # Last item: if we have >=2 items, check whether the last branch's guard is explicitly kept
    # Keeping `m_ite (andb conds_0) v_0 (m_ite (andb conds_1) v_1 ... (m_ite (andb conds_{k-1}) v_{k-1} (m_undef 0)))`
    # wait: for exact 2-way partition [C -> v1, not C -> v2], `m_ite C v1 v2` is strictly equivalent
    # AND simpler for AnTT `grind_qf`, while still failing if a 3rd path or mismatched guard exists!
    if len(items) == 2 and len(items[0][0]) == 1 and len(items[1][0]) == 1:
        c0, c1 = items[0][0][0], items[1][0][0]
        if _are_complementary_mconds(c0, c1):
            return MNode("ite", (c0, items[0][1], items[1][1]))
    # General k-path tree: preserve EVERY path condition explicitly with `m_undef 0` sentinel if partition has a hole!
    # Also simplify exhaustive 3-way range split `[A -> v0, (~A & B) -> v1, (~A & ~B) -> v2]` -> `ite A v0 (ite B v1 v2)`!
    if len(items) == 3:
        c0s, v0 = items[0]
        c1s, v1 = items[1]
        c2s, v2 = items[2]
        if len(c0s) == 1 and len(c1s) == 2 and len(c2s) == 2:
            a = c0s[0]
            if _are_complementary_mconds(a, c1s[0]) and _are_complementary_mconds(a, c2s[0]):
                if _are_complementary_mconds(c1s[1], c2s[1]):
                    return MNode("ite", (a, v0, MNode("ite", (c1s[1], v1, v2))))
        # Reversed ordering: [(~A & ~B) -> v0, (~A & B) -> v1, A -> v2]
        if len(c2s) == 1 and len(c1s) == 2 and len(c0s) == 2:
            a = c2s[0]
            if _are_complementary_mconds(a, c1s[0]) and _are_complementary_mconds(a, c0s[0]):
                if _are_complementary_mconds(c1s[1], c0s[1]):
                    return MNode("ite", (a, v2, MNode("ite", (c1s[1], v1, v0))))
        if len(c1s) == 1 and len(c0s) == 2 and len(c2s) == 2:
            a = c1s[0]
            if _are_complementary_mconds(a, c0s[0]) and _are_complementary_mconds(a, c2s[0]):
                if _are_complementary_mconds(c0s[1], c2s[1]):
                    return MNode("ite", (a, v1, MNode("ite", (c0s[1], v0, v2))))

    acc: MNode = MNode("undef", (0,))
    for conds, val in reversed(items):
        acc = MNode("ite", (_m_andb(conds), val, acc))
    return acc


_NEG_PRED = {
    "ult": "uge", "uge": "ult",
    "ule": "ugt", "ugt": "ule",
    "slt": "sge", "sge": "slt",
    "sle": "sgt", "sgt": "sle",
    "eq": "ne", "ne": "eq",
}
_SWAP_PRED = {
    "ult": "ugt", "ugt": "ult",
    "ule": "uge", "uge": "ule",
    "slt": "sgt", "sgt": "slt",
    "sle": "sge", "sge": "sle",
    "eq": "eq", "ne": "ne",
}


def _are_complementary_mconds(a: MNode, b: MNode) -> bool:
    if a.op == "not" and a.args[0] == b:
        return True
    if b.op == "not" and b.args[0] == a:
        return True
    if a.op == "cmp" and b.op == "cmp" and a.args[1] == b.args[1]:
        p1, _, l1, r1 = a.args
        p2, _, l2, r2 = b.args
        if l1 == l2 and r1 == r2 and _NEG_PRED.get(p1) == p2:
            return True
        if l1 == r2 and r1 == l2 and _NEG_PRED.get(_SWAP_PRED.get(p1, "")) == p2:
            return True
    return False


# ---------------------------------------------------------------------------
# Algebraic Canonicalizer over `MNode` (Path-Complete Symbolic Equivalence!)
# ---------------------------------------------------------------------------


def _mnode_key(n: MNode) -> str:
    return n.to_antt()


def _is_sext32_to_64(n: MNode) -> MNode | None:
    if n.op == "sext" and n.args[0] == 32 and n.args[1] == 64:
        return n.args[2]
    return None


def _is_wide_i32_sum(n: MNode) -> tuple[MNode, MNode] | None:
    """Match `add64(sext32->64(a), sext32->64(b))` in canonical order."""
    if n.op == "add" and n.args[0] == 64:
        a = _is_sext32_to_64(n.args[1])
        b = _is_sext32_to_64(n.args[2])
        if a is not None and b is not None:
            pair = sorted([a, b], key=_mnode_key)
            return pair[0], pair[1]
    return None


def _canon_mnode(n: MNode) -> MNode:
    """Normalize `MNode` to an algebraic canonical form for path-complete Python verification."""
    op = n.op
    a = n.args

    if op in ("const", "param", "field", "undef"):
        return n
    if op == "mem":
        return MNode("mem", (a[0], _canon_mnode(a[1])))
    if op == "call":
        return MNode("call", (a[0], _canon_mnode(a[1])))
    if op == "not":
        inner = _canon_mnode(a[0])
        if inner.op == "not":
            return inner.args[0]
        if inner.op == "cmp":
            p, w, l, r = inner.args
            return _canon_mnode(MNode("cmp", (_NEG_PRED[p], w, l, r)))
        return MNode("not", (inner,))
    if op in ("andb", "orb"):
        l = _canon_mnode(a[0])
        r = _canon_mnode(a[1])
        if op == "orb":
            # Recognize `(wide <s -2^31) || (wide >s 2^31 - 1)` -> canonical `add_of(32, p0, p1)`!
            pair = _match_wide_range_or(l, r)
            if pair is not None:
                return MNode("add_of", (32, pair[0], pair[1]))
        items = sorted([l, r], key=_mnode_key)
        return MNode(op, (items[0], items[1]))
    if op == "add":
        w = a[0]
        # Flatten associative-commutative `add` at width `w`!
        terms: list[MNode] = []

        def _collect_add(x: MNode) -> None:
            cx = _canon_mnode(x)
            if cx.op == "add" and cx.args[0] == w:
                _collect_add(cx.args[1])
                _collect_add(cx.args[2])
            else:
                terms.append(cx)

        _collect_add(a[1])
        _collect_add(a[2])
        # Fold constants modulo 2^w
        const_sum = 0
        non_const: list[MNode] = []
        for t in terms:
            if t.op == "const":
                const_sum = (const_sum + t.args[0]) % (1 << w)
            else:
                non_const.append(t)
        if const_sum != 0 or not non_const:
            non_const.append(_m_const(const_sum))
        non_const.sort(key=_mnode_key)
        acc = non_const[0]
        for t in non_const[1:]:
            acc = MNode("add", (w, acc, t))
        return acc
    if op in ("sub", "mul"):
        w, l, r = a[0], _canon_mnode(a[1]), _canon_mnode(a[2])
        if op == "mul":
            l, r = sorted([l, r], key=_mnode_key)
        return MNode(op, (w, l, r))
    if op in ("and", "or", "xor"):
        l, r = sorted([_canon_mnode(a[0]), _canon_mnode(a[1])], key=_mnode_key)
        if l.op == "const" and r.op == "const":
            if op == "and":
                return _m_const(l.args[0] & r.args[0])
            if op == "or":
                return _m_const(l.args[0] | r.args[0])
            return _m_const(l.args[0] ^ r.args[0])
        if op == "and" and r.op == "const" and r.args[0] == 1 and l.op in ("cmp", "add_of", "not", "andb", "orb"):
            return l
        return MNode(op, (l, r))
    if op == "zext":
        src, dst, v = a[0], a[1], _canon_mnode(a[2])
        if src == dst:
            return v
        # Nested zext: zext(b->c, zext(a->b, x)) -> zext(a->c, x)
        if v.op == "zext" and v.args[1] == src:
            return _canon_mnode(MNode("zext", (v.args[0], dst, v.args[2])))
        # Byte load is already in [0, 255]: zext(8->32, m_mem) stays explicit `zext(8, 32, m_mem)`
        if v.op == "const":
            return _m_const(v.args[0] % (1 << src))
        return MNode("zext", (src, dst, v))
    if op == "sext":
        src, dst, v = a[0], a[1], _canon_mnode(a[2])
        if src == dst:
            return v
        return MNode("sext", (src, dst, v))
    if op == "trunc":
        dst, v = a[0], _canon_mnode(a[1])
        if v.op == "const":
            return _m_const(v.args[0] % (1 << dst))
        if v.op == "zext" and v.args[0] == dst:
            return v.args[2]
        if v.op == "add" and v.args[0] == dst:
            return v
        # trunc(32, sext32->64(a) + sext32->64(b)) == add(32, a, b)!
        if dst == 32:
            pair = _is_wide_i32_sum(v)
            if pair is not None:
                return _canon_mnode(MNode("add", (32, pair[0], pair[1])))
        return MNode("trunc", (dst, v))
    if op == "add_of":
        w, l, r = a[0], _canon_mnode(a[1]), _canon_mnode(a[2])
        l, r = sorted([l, r], key=_mnode_key)
        return MNode("add_of", (w, l, r))
    if op == "cmp":
        p, w, l, r = a[0], a[1], _canon_mnode(a[2]), _canon_mnode(a[3])
        # Canonicalize `ugt`/`uge`/`sgt`/`sge` -> `ult`/`ule`/`slt`/`sle` by swapping operands!
        if p in ("ugt", "uge", "sgt", "sge"):
            p, l, r = _SWAP_PRED[p], r, l
        if p in ("eq", "ne") and _mnode_key(l) > _mnode_key(r):
            l, r = r, l
        # Recognize x86 -O2 `sext32->64(trunc32(wide)) != wide` -> `add_of(32, p0, p1)`!
        if w == 64 and p in ("ne", "eq"):
            for x, y in ((l, r), (r, l)):
                pair = _is_wide_i32_sum(y)
                if pair is not None and x.op == "sext" and x.args[0] == 32 and x.args[1] == 64:
                    inner = x.args[2]
                    if inner == _canon_mnode(MNode("add", (32, pair[0], pair[1]))):
                        ov = MNode("add_of", (32, pair[0], pair[1]))
                        return ov if p == "ne" else MNode("not", (ov,))
        # Recognize LLVM -O2 `((wide + (2^64 - 2^31)) mod 2^64) <u (2^64 - 2^32)` -> `add_of(32, p0, p1)`!
        if w == 64 and p == "ult" and r == _m_const((1 << 64) - (1 << 32)):
            if l.op == "add" and l.args[0] == 64:
                # Extract constant offset (2^64 - 2^31) and remaining wide sum
                c_off = (1 << 64) - (1 << 31)
                terms: list[MNode] = []

                def _flat(x: MNode) -> None:
                    if x.op == "add" and x.args[0] == 64:
                        _flat(x.args[1])
                        _flat(x.args[2])
                    else:
                        terms.append(x)

                _flat(l)
                if len(terms) == 3 and _m_const(c_off) in terms:
                    rem = [t for t in terms if t != _m_const(c_off)]
                    if len(rem) == 2:
                        s0 = _is_sext32_to_64(rem[0])
                        s1 = _is_sext32_to_64(rem[1])
                        if s0 is not None and s1 is not None:
                            p_ord = sorted([s0, s1], key=_mnode_key)
                            return MNode("add_of", (32, p_ord[0], p_ord[1]))
        return MNode("cmp", (p, w, l, r))
    if op == "ite":
        c = _canon_mnode(a[0])
        t = _canon_mnode(a[1])
        f = _canon_mnode(a[2])
        if t == f:
            return t
        if t == _m_const(1) and f == _m_const(0) and c.op in ("cmp", "add_of", "not", "andb", "orb"):
            return c
        if t == _m_const(0) and f == _m_const(1) and c.op in ("cmp", "add_of", "not", "andb", "orb"):
            return _canon_mnode(MNode("not", (c,)))
        # Normalize `ite (not cond) t f` -> `ite cond f t`
        if c.op == "not":
            return _canon_mnode(MNode("ite", (c.args[0], f, t)))
        # Normalize `ite (uge/ule/sge/sle/ne) t f` -> positive strict `ult/slt/eq` form!
        if c.op == "cmp" and c.args[0] in ("uge", "ule", "sge", "sle", "ne"):
            neg_c = _canon_mnode(MNode("cmp", (_NEG_PRED[c.args[0]], c.args[1], c.args[2], c.args[3])))
            return _canon_mnode(MNode("ite", (neg_c, f, t)))
        # Merge `ite c1 v (ite c2 v f)` -> `ite (orb c1 c2) v f`!
        if f.op == "ite" and f.args[1] == t:
            merged_c = _canon_mnode(MNode("orb", (c, f.args[0])))
            return _canon_mnode(MNode("ite", (merged_c, t, f.args[2])))
        if f.op == "ite" and f.args[2] == t:
            merged_c = _canon_mnode(MNode("orb", (c, _canon_mnode(MNode("not", (f.args[0],))))))
            return _canon_mnode(MNode("ite", (merged_c, t, f.args[1])))
        return MNode("ite", (c, t, f))
    return n


def _match_wide_range_or(l: MNode, r: MNode) -> tuple[MNode, MNode] | None:
    """Match `(wide <s -2^31) || (2^31-1 <s wide)` where `wide = sext32(a) + sext32(b)`."""
    min_i32_u64 = (1 << 64) - (1 << 31)
    max_i32_u64 = (1 << 31) - 1
    for c1, c2 in ((l, r), (r, l)):
        if (
            c1.op == "cmp" and c1.args[0] == "slt" and c1.args[1] == 64
            and c1.args[3] == _m_const(min_i32_u64)
            and c2.op == "cmp" and c2.args[0] == "slt" and c2.args[1] == 64
            and c2.args[2] == _m_const(max_i32_u64)
            and c1.args[2] == c2.args[3]
        ):
            pair = _is_wide_i32_sum(c1.args[2])
            if pair is not None:
                return pair
    return None


# ---------------------------------------------------------------------------
# Convert #201 `SymExpr` / Generic LLVM IR & `XExpr` -> `MNode`
# ---------------------------------------------------------------------------


def _sym_expr_to_mnode(e: SymExpr, *, expect_bits: int | None = None) -> MNode:
    if isinstance(e, SymConst):
        return _m_const(e.value & ((1 << e.bits) - 1))
    if isinstance(e, SymParam):
        return _m_param(e.index)
    if isinstance(e, SymFieldLoad):
        pidx = int(e.region.split(":")[1]) if e.region.startswith("param:") else 0
        return MNode("field", (pidx, e.offset))
    if isinstance(e, SymByteLoad):
        reg_id = 0  # param:0 or field_ptr:param:0@0
        return MNode("mem", (reg_id, _sym_expr_to_mnode(e.index)))
    if isinstance(e, SymBinOp):
        l = _sym_expr_to_mnode(e.lhs)
        r = _sym_expr_to_mnode(e.rhs)
        if e.op in ("add", "sub", "mul"):
            return MNode(e.op, (e.bits, l, r))
        if e.op in ("and", "or", "xor"):
            return MNode(e.op, (l, r))
        raise SymbolicUnsupportedError(f"unsupported SymBinOp {e.op!r}")
    if isinstance(e, SymCast):
        v = _sym_expr_to_mnode(e.val)
        if e.op == "zext":
            return MNode("zext", (e.src_bits, e.dst_bits, v))
        if e.op == "sext":
            return MNode("sext", (e.src_bits, e.dst_bits, v))
        if e.op == "trunc":
            return MNode("trunc", (e.dst_bits, v))
        raise SymbolicUnsupportedError(f"unsupported SymCast {e.op!r}")
    if isinstance(e, SymICmp):
        return MNode("cmp", (e.pred, e.bits, _sym_expr_to_mnode(e.lhs), _sym_expr_to_mnode(e.rhs)))
    if isinstance(e, SymNot):
        return MNode("not", (_sym_expr_to_mnode(e.val),))
    if isinstance(e, SymSelect):
        return MNode("ite", (_sym_expr_to_mnode(e.cond), _sym_expr_to_mnode(e.tval), _sym_expr_to_mnode(e.fval)))
    raise SymbolicUnsupportedError(f"cannot lower SymExpr {e!r} to MNode")


def _has_undef_xexpr(e: XExpr) -> bool:
    if isinstance(e, XUndefReg):
        return True
    if isinstance(e, XPartialMerge):
        return _has_undef_xexpr(e.upper) or _has_undef_xexpr(e.low)
    if isinstance(e, XBinOp):
        return _has_undef_xexpr(e.lhs) or _has_undef_xexpr(e.rhs)
    if isinstance(e, (XUnaryOp, XCast)):
        return _has_undef_xexpr(e.val)
    if isinstance(e, XCond):
        return _has_undef_xexpr(e.lhs) or _has_undef_xexpr(e.rhs)
    if isinstance(e, XSelect):
        return _has_undef_xexpr(e.cond) or _has_undef_xexpr(e.tval) or _has_undef_xexpr(e.fval)
    if isinstance(e, XCallResult):
        return any(_has_undef_xexpr(a) for a in e.args)
    if isinstance(e, (XPtr, XMemLoad)):
        return _has_undef_xexpr(e.offset)
    return False


def _xexpr_to_mnode(e: XExpr) -> MNode:
    if isinstance(e, XConst):
        return _m_const(e.value & ((1 << e.bits) - 1))
    if isinstance(e, XParam):
        return _m_param(e.index)
    if isinstance(e, XUndefReg):
        return MNode("undef", (abs(hash(e.reg)) % 1000 + 1,))
    if isinstance(e, XPartialMerge):
        # Recursively propagate ANY undefined upper/low bits (including nested XPartialMerge)!
        if _has_undef_xexpr(e.upper) or _has_undef_xexpr(e.low):
            return MNode("undef", (abs(hash(repr(e))) % 1000 + 1001,))
        # Faithfully preserve upper bits: (upper & ~mask_low) | (low & mask_low)!
        mask_low = (1 << e.low_bits) - 1
        mask_high = ((1 << 64) - 1) ^ mask_low
        u_node = _xexpr_to_mnode(e.upper)
        l_node = _xexpr_to_mnode(e.low)
        return MNode(
            "or",
            (
                MNode("and", (u_node, _m_const(mask_high))),
                MNode("and", (l_node, _m_const(mask_low))),
            ),
        )
    if isinstance(e, XFieldLoad):
        pidx = int(e.region.split(":")[1]) if e.region.startswith("param:") else 99
        return MNode("field", (pidx, e.offset))
    if isinstance(e, XMemLoad):
        reg_id = 0 if e.region in ("param:0", "field_ptr:param:0@0") else 99
        return MNode("mem", (reg_id, _xexpr_to_mnode(e.offset)))
    if isinstance(e, XCallResult):
        arg0 = _xexpr_to_mnode(e.args[0]) if e.args else _m_const(0)
        return MNode("call", (e.call_index, arg0))
    if isinstance(e, XBinOp):
        l = _xexpr_to_mnode(e.lhs)
        r = _xexpr_to_mnode(e.rhs)
        if e.op in ("add", "sub", "mul"):
            return MNode(e.op, (e.bits, l, r))
        if e.op in ("and", "or", "xor"):
            return MNode(e.op, (l, r))
        raise X86UnsupportedError(f"cannot lower XBinOp {e.op!r} to MNode")
    if isinstance(e, XUnaryOp):
        v = _xexpr_to_mnode(e.val)
        if e.op == "neg":
            return MNode("sub", (e.bits, _m_const(0), v))
        raise X86UnsupportedError(f"cannot lower XUnaryOp {e.op!r} to MNode")
    if isinstance(e, XCast):
        v = _xexpr_to_mnode(e.val)
        if e.op == "zext":
            return MNode("zext", (e.src_bits, e.dst_bits, v))
        if e.op == "sext":
            return MNode("sext", (e.src_bits, e.dst_bits, v))
        if e.op == "trunc":
            return MNode("trunc", (e.dst_bits, v))
        raise X86UnsupportedError(f"cannot lower XCast {e.op!r} to MNode")
    if isinstance(e, XCond):
        l = _xexpr_to_mnode(e.lhs)
        r = _xexpr_to_mnode(e.rhs)
        if e.pred == "add_of":
            return MNode("add_of", (e.bits, l, r))
        if e.pred == "add_nof":
            return MNode("not", (MNode("add_of", (e.bits, l, r)),))
        if e.pred in ("ult", "ule", "ugt", "uge", "eq", "ne", "slt", "sle", "sgt", "sge"):
            return MNode("cmp", (e.pred, e.bits, l, r))
        raise X86UnsupportedError(f"cannot lower XCond predicate {e.pred!r} to MNode")
    if isinstance(e, XSelect):
        return MNode("ite", (_xexpr_to_mnode(e.cond), _xexpr_to_mnode(e.tval), _xexpr_to_mnode(e.fval)))
    raise X86UnsupportedError(f"cannot lower XExpr {e!r} to MNode")


# ---------------------------------------------------------------------------
# Path-Complete Symbolic LLVM IR Extractor (ALL 5 Scenarios!)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ExtractedIrModel:
    ret_mnode: MNode
    loaded_mnode: MNode | None = None
    wrote_mnode: MNode | None = None
    out_store_val_mnode: MNode | None = None
    out_store_width: int = 0
    out_store_dst_param: int = -1
    data_off_mnode: MNode | None = None
    data_val_mnode: MNode | None = None
    data_store_width: int = 0
    len_off: int = -1
    len_val_mnode: MNode | None = None
    len_store_width: int = 0
    call0_arg_mnode: MNode | None = None
    call1_arg_mnode: MNode | None = None
    call_symbols: tuple[str, ...] = ()


def _parse_llvm_int_bits(ty_str: str) -> int:
    m = re.fullmatch(r"i(\d+)", ty_str.strip())
    return int(m.group(1)) if m else 64


def _parse_llvm_call_arg_val(arg_str: str) -> tuple[int, str]:
    tokens = arg_str.strip().split()
    bits = _parse_llvm_int_bits(tokens[0]) if tokens else 64
    return bits, tokens[-1]


def _explore_llvm_ir_generic(llvm_fn: LlvmFunction, spec: "TargetFunctionSpec") -> ExtractedIrModel:
    """Path-complete symbolic LLVM IR extractor for `signed_add_checked` and `spill_and_call`."""
    if not llvm_fn.blocks:
        raise SymbolicUnsupportedError(f"LLVM function {llvm_fn.name!r} has no basic blocks")
    blocks_by_label: dict[str, LlvmBasicBlock] = {bb.label: bb for bb in llvm_fn.blocks}
    entry_label = llvm_fn.blocks[0].label

    # Map parameter names to ABI param indices
    init_vals: dict[str, Any] = {}
    for idx, p in enumerate(llvm_fn.params):
        if p.ty.kind == "ptr":
            init_vals[p.name] = ("ptr", idx)
        else:
            init_vals[p.name] = _m_param(idx)

    def _eval_val(tok: str, bits: int, env: dict[str, Any]) -> Any:
        tok = tok.strip()
        if tok in env:
            return env[tok]
        if tok == "true":
            return _m_const(1)
        if tok == "false":
            return _m_const(0)
        if tok in ("undef", "poison"):
            return MNode("undef", (77,))
        try:
            iv = int(tok, 0)
            return _m_const(iv & ((1 << bits) - 1))
        except ValueError as exc:
            raise SymbolicUnsupportedError(f"unrecognized LLVM operand {tok!r}") from exc

    # Each completed path: (conds, ret_mnode, stores[(dst_param, width_bytes, val_mnode)], calls[(sym, arg0)])
    paths: list[tuple[list[MNode], MNode, list[tuple[int, int, MNode]], list[tuple[str, MNode]]]] = []
    # Worklist items: (label, prev_label, env, allocas, conds, stores, calls, visited)
    worklist: list[tuple[str, str | None, dict[str, Any], dict[str, Any], list[MNode], list[tuple[int, int, MNode]], list[tuple[str, MNode]], frozenset[str]]] = [
        (entry_label, None, dict(init_vals), {}, [], [], [], frozenset())
    ]

    while worklist:
        label, prev_lbl, env, allocas, conds, stores, calls, visited = worklist.pop()
        if label in visited:
            raise SymbolicUnsupportedError(f"cyclic LLVM IR CFG detected at block {label!r}")
        if label not in blocks_by_label:
            raise SymbolicViolationError(f"branch to missing LLVM block {label!r}")
        visited = visited | {label}
        bb = blocks_by_label[label]

        for ins in bb.instructions:
            op = ins.opcode
            ops = ins.operands

            if op == "phi":
                bits = _parse_llvm_int_bits(ops["type"])
                chosen = None
                for inc in ops["incoming"]:
                    if inc["block"] == prev_lbl:
                        chosen = _eval_val(inc["value"], bits, env)
                        break
                if chosen is None:
                    raise SymbolicViolationError(f"phi missing predecessor {prev_lbl!r} in block {label!r}")
                assert ins.dest is not None
                env[ins.dest] = chosen

            elif op == "alloca":
                assert ins.dest is not None
                env[ins.dest] = ("alloca", ins.dest)

            elif op == "store":
                vbits = _parse_llvm_int_bits(ops["value_type"])
                val = _eval_val(ops["value"], vbits, env)
                ptr = _eval_val(ops["ptr"], 64, env)
                if isinstance(ptr, tuple) and ptr[0] == "alloca":
                    allocas[ptr[1]] = val
                elif isinstance(ptr, tuple) and ptr[0] == "ptr":
                    if not isinstance(val, MNode):
                        raise SymbolicUnsupportedError(f"non-scalar store to param ptr: {val!r}")
                    stores.append((ptr[1], max(1, vbits // 8), val))
                else:
                    raise SymbolicUnsupportedError(f"unsupported LLVM store target {ptr!r}")

            elif op == "load":
                assert ins.dest is not None
                ptr = _eval_val(ops["ptr"], 64, env)
                if isinstance(ptr, tuple) and ptr[0] == "alloca":
                    if ptr[1] not in allocas:
                        raise SymbolicViolationError(f"load from uninitialized alloca {ptr[1]!r}")
                    env[ins.dest] = allocas[ptr[1]]
                else:
                    raise SymbolicUnsupportedError(f"unsupported LLVM load source {ptr!r}")

            elif op in ("sext", "zext", "trunc"):
                assert ins.dest is not None
                sbits = _parse_llvm_int_bits(ops["src_type"])
                dbits = _parse_llvm_int_bits(ops["dst_type"])
                v = _eval_val(ops["value"], sbits, env)
                if op == "trunc":
                    env[ins.dest] = MNode("trunc", (dbits, v))
                else:
                    env[ins.dest] = MNode(op, (sbits, dbits, v))

            elif op in ("add", "sub", "mul", "and", "or", "xor"):
                assert ins.dest is not None
                bits = _parse_llvm_int_bits(ops["type"])
                l = _eval_val(ops["lhs"], bits, env)
                r = _eval_val(ops["rhs"], bits, env)
                if op in ("add", "sub", "mul"):
                    env[ins.dest] = MNode(op, (bits, l, r))
                else:
                    env[ins.dest] = MNode(op, (l, r))

            elif op == "icmp":
                assert ins.dest is not None
                bits = _parse_llvm_int_bits(ops["type"])
                l = _eval_val(ops["lhs"], bits, env)
                r = _eval_val(ops["rhs"], bits, env)
                env[ins.dest] = MNode("cmp", (ops["predicate"], bits, l, r))

            elif op == "select":
                assert ins.dest is not None
                bits = _parse_llvm_int_bits(ops["true_type"])
                c = _eval_val(ops["condition"], 1, env)
                tv = _eval_val(ops["true_value"], bits, env)
                fv = _eval_val(ops["false_value"], bits, env)
                env[ins.dest] = MNode("ite", (c, tv, fv))

            elif op == "call":
                callee = ops.get("callee", "")
                if callee.startswith("llvm.lifetime."):
                    continue
                if callee == "llvm.sadd.with.overflow.i32":
                    assert ins.dest is not None
                    b0, t0 = _parse_llvm_call_arg_val(ops["args"][0])
                    b1, t1 = _parse_llvm_call_arg_val(ops["args"][1])
                    v0 = _eval_val(t0, b0, env)
                    v1 = _eval_val(t1, b1, env)
                    env[ins.dest] = ("tuple", (MNode("add", (32, v0, v1)), MNode("add_of", (32, v0, v1))))
                elif callee in spec.exec_config.allowed_external_callees:
                    assert ins.dest is not None
                    b0, t0 = _parse_llvm_call_arg_val(ops["args"][0])
                    arg0 = _eval_val(t0, b0, env)
                    cid = len(calls)
                    calls.append((callee, arg0))
                    env[ins.dest] = MNode("call", (cid, arg0))
                else:
                    raise SymbolicUnsupportedError(f"unsupported LLVM call to {callee!r}")

            elif op == "extractvalue":
                assert ins.dest is not None
                agg = _eval_val(ops["value"], 64, env)
                idx = ops["indices"][0]
                if isinstance(agg, tuple) and agg[0] == "tuple":
                    env[ins.dest] = agg[1][idx]
                else:
                    raise SymbolicUnsupportedError(f"extractvalue on non-tuple {agg!r}")

            elif op == "br":
                if ops["conditional"]:
                    c = _eval_val(ops["condition"], 1, env)
                    t_tgt = ops["true_target"]
                    f_tgt = ops["false_target"]
                    worklist.append((
                        f_tgt, label, dict(env), dict(allocas),
                        [*conds, MNode("not", (c,))], list(stores), list(calls), visited,
                    ))
                    worklist.append((
                        t_tgt, label, dict(env), dict(allocas),
                        [*conds, c], list(stores), list(calls), visited,
                    ))
                else:
                    worklist.append((
                        ops["target"], label, dict(env), dict(allocas),
                        list(conds), list(stores), list(calls), visited,
                    ))
                break

            elif op == "ret":
                rbits = _parse_llvm_int_bits(ops["type"])
                rv = _eval_val(ops["value"], rbits, env)
                if not isinstance(rv, MNode):
                    raise SymbolicUnsupportedError(f"non-scalar return {rv!r}")
                paths.append((conds, rv, stores, calls))
                break

            elif op == "unreachable":
                raise SymbolicViolationError(f"reachable unreachable in LLVM block {label!r}")

            else:
                raise SymbolicUnsupportedError(f"unsupported LLVM opcode {op!r} in {llvm_fn.name!r}")

    if not paths:
        raise SymbolicViolationError(f"LLVM function {llvm_fn.name!r} has no returning paths")

    ret_tree = _build_decision_tree([(c, rv) for c, rv, _, _ in paths])

    if spec.scenario == "signed_add_checked":
        for _, _, st, _ in paths:
            if len(st) > 1:
                raise SymbolicViolationError(
                    f"LLVM IR signed_add_checked path performs {len(st)} external stores (expected at most 1)"
                )
        wrote_tree = _build_decision_tree([(c, _m_const(1 if st else 0)) for c, _, st, _ in paths])
        store_val_tree = _build_decision_tree([(c, st[0][2] if st else _m_const(0)) for c, _, st, _ in paths])
        all_stores = [s for _, _, st, _ in paths for s in st]
        ws = {s[1] for s in all_stores}
        dsts = {s[0] for s in all_stores}
        if len(ws) > 1:
            raise SymbolicViolationError(f"LLVM IR signed_add_checked has mixed store widths across paths: {sorted(ws)}")
        out_w = next(iter(ws)) if len(ws) == 1 else 0
        out_dst = next(iter(dsts)) if len(dsts) == 1 else -1
        return ExtractedIrModel(
            ret_mnode=ret_tree,
            wrote_mnode=wrote_tree,
            out_store_val_mnode=store_val_tree,
            out_store_width=out_w,
            out_store_dst_param=out_dst,
        )

    if spec.scenario == "spill_and_call":
        if len(paths) != 1:
            raise SymbolicUnsupportedError(f"LLVM spill_and_call expected 1 path, got {len(paths)}")
        _, _, _, calls = paths[0]
        c_syms = tuple(sym for sym, _ in calls)
        c0 = calls[0][1] if len(calls) >= 1 else MNode("undef", (1,))
        c1 = calls[1][1] if len(calls) >= 2 else MNode("undef", (2,))
        return ExtractedIrModel(
            ret_mnode=ret_tree,
            call0_arg_mnode=c0,
            call1_arg_mnode=c1,
            call_symbols=c_syms,
        )

    return ExtractedIrModel(ret_mnode=ret_tree)


def _extract_llvm_ir_model(
    llvm_module: LlvmModule,
    llvm_fn: LlvmFunction,
    spec: "TargetFunctionSpec",
) -> ExtractedIrModel:
    """Extract path-complete symbolic LLVM IR semantics for ANY of the 5 scenarios."""
    if spec.scenario in ("signed_add_checked", "spill_and_call"):
        return _explore_llvm_ir_generic(llvm_fn, spec)

    # Reuse #201's `explore_symbolic_cfg` directly for scalar_convert_add, slice_lookup, buf_append!
    if spec.scenario == "scalar_convert_add":
        ir_spec = scalar_convert_add_spec(spec.language, spec.profile.profile_id)
    elif spec.scenario == "slice_lookup":
        ir_spec = slice_lookup_spec(spec.language, spec.profile.profile_id)
    elif spec.scenario == "buf_append":
        ir_spec = buf_append_spec(spec.language, spec.profile.profile_id)
    else:
        raise SymbolicUnsupportedError(f"unsupported scenario {spec.scenario!r}")

    paths: list[SymPath] = explore_symbolic_cfg(llvm_module, llvm_fn, ir_spec)
    ret_paths = [p for p in paths if p.outcome == "return"]
    if not ret_paths:
        raise SymbolicViolationError(f"LLVM function {llvm_fn.name!r} has no returning paths")

    ret_items: list[tuple[list[MNode], MNode]] = []
    for p in ret_paths:
        cs = [_sym_expr_to_mnode(c) for c in p.path_conds]
        assert p.return_val is not None
        ret_items.append((cs, _sym_expr_to_mnode(p.return_val)))
    ret_tree = _build_decision_tree(ret_items)

    if spec.scenario == "scalar_convert_add":
        return ExtractedIrModel(ret_mnode=ret_tree)

    if spec.scenario == "slice_lookup":
        def _has_byte_load(expr: Any) -> bool:
            if isinstance(expr, SymByteLoad):
                return True
            if isinstance(expr, SymCast):
                return _has_byte_load(expr.val)
            if isinstance(expr, SymBinOp):
                return _has_byte_load(expr.lhs) or _has_byte_load(expr.rhs)
            if isinstance(expr, SymSelect):
                return _has_byte_load(expr.tval) or _has_byte_load(expr.fval)
            return False

        loaded_items = [
            ([_sym_expr_to_mnode(c) for c in p.path_conds], _m_const(1 if _has_byte_load(p.return_val) else 0))
            for p in ret_paths
        ]
        return ExtractedIrModel(ret_mnode=ret_tree, loaded_mnode=_build_decision_tree(loaded_items))

    if spec.scenario == "buf_append":
        wrote_items: list[tuple[list[MNode], MNode]] = []
        data_off_items: list[tuple[list[MNode], MNode]] = []
        data_val_items: list[tuple[list[MNode], MNode]] = []
        len_val_items: list[tuple[list[MNode], MNode]] = []
        data_ws: set[int] = set()
        len_ws: set[int] = set()
        len_offs: set[int] = set()

        for p in ret_paths:
            cs = [_sym_expr_to_mnode(c) for c in p.path_conds]
            d_effs = [w for w in p.writes if w.kind == "byte"]
            l_effs = [w for w in p.writes if w.kind == "field"]
            other_effs = [w for w in p.writes if w.kind not in ("byte", "field")]
            if other_effs or len(d_effs) > 1 or len(l_effs) > 1:
                raise SymbolicViolationError(
                    f"LLVM IR buf_append path has unexpected/multiple writes "
                    f"(byte={len(d_effs)}, field={len(l_effs)}, other={len(other_effs)})"
                )
            d_eff = d_effs[0] if d_effs else None
            l_eff = l_effs[0] if l_effs else None
            wrote_items.append((cs, _m_const(1 if (d_eff or l_eff) else 0)))
            if d_eff is not None:
                data_ws.add(max(1, d_eff.bits // 8))
                data_off_items.append((cs, _sym_expr_to_mnode(d_eff.offset)))
                data_val_items.append((cs, _sym_expr_to_mnode(d_eff.value)))
            else:
                data_off_items.append((cs, _m_const(0)))
                data_val_items.append((cs, _m_const(0)))
            if l_eff is not None:
                len_ws.add(max(1, l_eff.bits // 8))
                if isinstance(l_eff.offset, SymConst):
                    len_offs.add(l_eff.offset.value)
                len_val_items.append((cs, _sym_expr_to_mnode(l_eff.value)))
            else:
                len_val_items.append((cs, _m_const(0)))

        if len(data_ws) > 1 or len(len_ws) > 1:
            raise SymbolicViolationError(
                f"LLVM IR buf_append has mixed store widths across paths (data={sorted(data_ws)}, len={sorted(len_ws)})"
            )
        return ExtractedIrModel(
            ret_mnode=ret_tree,
            wrote_mnode=_build_decision_tree(wrote_items),
            data_off_mnode=_build_decision_tree(data_off_items),
            data_val_mnode=_build_decision_tree(data_val_items),
            data_store_width=next(iter(data_ws)) if len(data_ws) == 1 else 0,
            len_off=next(iter(len_offs)) if len(len_offs) == 1 else -1,
            len_val_mnode=_build_decision_tree(len_val_items),
            len_store_width=next(iter(len_ws)) if len(len_ws) == 1 else 0,
        )

    raise SymbolicUnsupportedError(f"unsupported scenario {spec.scenario!r}")


# ---------------------------------------------------------------------------
# Path-Complete x86-64 Symbolic Model Extractor (`X86SymbolicSummary` -> `MNode`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ExtractedX86Model:
    ret_mnode: MNode
    loaded_mnode: MNode | None = None
    wrote_mnode: MNode | None = None
    out_store_val_mnode: MNode | None = None
    out_store_width: int = 0
    out_store_dst_param: int = -1
    data_off_mnode: MNode | None = None
    data_val_mnode: MNode | None = None
    data_store_width: int = 0
    len_off: int = -1
    len_val_mnode: MNode | None = None
    len_store_width: int = 0
    call0_arg_mnode: MNode | None = None
    call1_arg_mnode: MNode | None = None
    call_symbols: tuple[str, ...] = ()


def _extract_x86_model(summary: X86SymbolicSummary, spec: "TargetFunctionSpec") -> ExtractedX86Model:
    ret_items: list[tuple[list[MNode], MNode]] = []
    for p in summary.return_paths:
        cs = [_xexpr_to_mnode(c) for c in p.conditions]
        assert p.return_value is not None
        ret_items.append((cs, _xexpr_to_mnode(p.return_value)))
    ret_tree = _build_decision_tree(ret_items)

    if spec.scenario == "scalar_convert_add":
        return ExtractedX86Model(ret_mnode=ret_tree)

    if spec.scenario == "signed_add_checked":
        wrote_items: list[tuple[list[MNode], MNode]] = []
        val_items: list[tuple[list[MNode], MNode]] = []
        ws: set[int] = set()
        dsts: set[int] = set()
        for p in summary.return_paths:
            cs = [_xexpr_to_mnode(c) for c in p.conditions]
            wrote_items.append((cs, _m_const(1 if p.stores else 0)))
            if len(p.stores) == 1:
                st0 = p.stores[0]
                ws.add(st0.width_bytes)
                if st0.region.startswith("param:") and isinstance(st0.offset, XConst) and st0.offset.value == 0:
                    dsts.add(int(st0.region.split(":")[1]))
                else:
                    dsts.add(99)
                val_items.append((cs, _xexpr_to_mnode(st0.value)))
            elif len(p.stores) > 1:
                for st in p.stores:
                    ws.add(st.width_bytes)
                dsts.add(99)
                val_items.append((cs, MNode("undef", (50,))))
            else:
                val_items.append((cs, _m_const(0)))
        return ExtractedX86Model(
            ret_mnode=ret_tree,
            wrote_mnode=_build_decision_tree(wrote_items),
            out_store_val_mnode=_build_decision_tree(val_items),
            out_store_width=next(iter(ws)) if len(ws) == 1 else 0,
            out_store_dst_param=next(iter(dsts)) if len(dsts) == 1 else -1,
        )

    if spec.scenario == "slice_lookup":
        loaded_items = [
            (
                [_xexpr_to_mnode(c) for c in p.conditions],
                _m_const(1 if any(isinstance(ld, XMemLoad) for ld in p.loads) else 0),
            )
            for p in summary.return_paths
        ]
        return ExtractedX86Model(ret_mnode=ret_tree, loaded_mnode=_build_decision_tree(loaded_items))

    if spec.scenario == "buf_append":
        wrote_items = []
        data_off_items = []
        data_val_items = []
        len_val_items = []
        data_ws: set[int] = set()
        len_ws: set[int] = set()
        len_offs: set[int] = set()
        for p in summary.return_paths:
            cs = [_xexpr_to_mnode(c) for c in p.conditions]
            d_st = [s for s in p.stores if s.region == "field_ptr:param:0@0"]
            l_st = [s for s in p.stores if s.region == "param:0"]
            extra_st = [s for s in p.stores if s.region not in ("field_ptr:param:0@0", "param:0")]
            if extra_st:
                wrote_items.append((cs, MNode("undef", (54,))))
                data_off_items.append((cs, MNode("undef", (54,))))
                data_val_items.append((cs, MNode("undef", (54,))))
                len_val_items.append((cs, MNode("undef", (54,))))
                continue
            wrote_items.append((cs, _m_const(1 if p.stores else 0)))
            if len(d_st) == 1:
                data_ws.add(d_st[0].width_bytes)
                data_off_items.append((cs, _xexpr_to_mnode(d_st[0].offset)))
                data_val_items.append((cs, _xexpr_to_mnode(d_st[0].value)))
            else:
                for st in d_st:
                    data_ws.add(st.width_bytes)
                data_off_items.append((cs, _m_const(0) if not d_st else MNode("undef", (51,))))
                data_val_items.append((cs, _m_const(0) if not d_st else MNode("undef", (52,))))
            if len(l_st) == 1:
                len_ws.add(l_st[0].width_bytes)
                if isinstance(l_st[0].offset, XConst):
                    len_offs.add(l_st[0].offset.value)
                len_val_items.append((cs, _xexpr_to_mnode(l_st[0].value)))
            else:
                for st in l_st:
                    len_ws.add(st.width_bytes)
                len_val_items.append((cs, _m_const(0) if not l_st else MNode("undef", (53,))))
        return ExtractedX86Model(
            ret_mnode=ret_tree,
            wrote_mnode=_build_decision_tree(wrote_items),
            data_off_mnode=_build_decision_tree(data_off_items),
            data_val_mnode=_build_decision_tree(data_val_items),
            data_store_width=next(iter(data_ws)) if len(data_ws) == 1 else 0,
            len_off=next(iter(len_offs)) if len(len_offs) == 1 else -1,
            len_val_mnode=_build_decision_tree(len_val_items),
            len_store_width=next(iter(len_ws)) if len(len_ws) == 1 else 0,
        )

    if spec.scenario == "spill_and_call":
        c0_items: list[tuple[list[MNode], MNode]] = []
        c1_items: list[tuple[list[MNode], MNode]] = []
        syms_all: list[str] = []
        for p in summary.return_paths:
            cs = [_xexpr_to_mnode(c) for c in p.conditions]
            syms_all.extend(c.symbol for c in p.calls)
            c0 = _xexpr_to_mnode(p.calls[0].args[0]) if len(p.calls) >= 1 and p.calls[0].args else MNode("undef", (60,))
            c1 = _xexpr_to_mnode(p.calls[1].args[0]) if len(p.calls) >= 2 and p.calls[1].args else MNode("undef", (61,))
            c0_items.append((cs, c0))
            c1_items.append((cs, c1))
        return ExtractedX86Model(
            ret_mnode=ret_tree,
            call0_arg_mnode=_build_decision_tree(c0_items),
            call1_arg_mnode=_build_decision_tree(c1_items),
            call_symbols=tuple(syms_all),
        )

    return ExtractedX86Model(ret_mnode=ret_tree)


# ---------------------------------------------------------------------------
# Specification & Facts Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TargetFunctionSpec:
    symbol_name: str
    scenario: str  # one of SUPPORTED_TARGET_SCENARIOS
    language: str  # "cpp" | "rust"
    profile: TargetBuildProfile
    exec_config: X86ExecConfig
    expected_llvm_return_type: str
    expected_llvm_param_types: tuple[str, ...]
    expected_store_widths: tuple[int, ...] = ()
    declared_features: tuple[str, ...] = tuple(sorted(X86_64_BASELINE_FEATURES))
    source_correspondence_status: str = "unproved"
    llvm_ir_correspondence_status: str = "unproved"

    def to_dict(self) -> dict[str, Any]:
        return {
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "language": self.language,
            "profile": self.profile.to_dict(),
            "expected_llvm_return_type": self.expected_llvm_return_type,
            "expected_llvm_param_types": list(self.expected_llvm_param_types),
            "expected_store_widths": list(self.expected_store_widths),
            "declared_features": list(self.declared_features),
            "allowed_external_callees": list(self.exec_config.allowed_external_callees),
            "source_correspondence_status": self.source_correspondence_status,
            "llvm_ir_correspondence_status": self.llvm_ir_correspondence_status,
        }

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


def target_spec_for(
    scenario: str,
    language: str,
    profile_id: str,
    *,
    symbol_name: str | None = None,
    declared_features: tuple[str, ...] | None = None,
    source_correspondence_status: str = "unproved",
    llvm_ir_correspondence_status: str = "unproved",
) -> TargetFunctionSpec:
    """Build canonical TargetFunctionSpec for one of the 5 M2 x86-64 validation scenarios."""
    profile = make_target_profile(language, profile_id)
    feats = tuple(sorted(declared_features)) if declared_features is not None else profile.declared_features
    sym = symbol_name or scenario

    if scenario == "scalar_convert_add":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(X86ParamSpec("a", 32), X86ParamSpec("b", 32)),
                return_bits=64,
            ),
            expected_llvm_return_type="i64",
            expected_llvm_param_types=("i32", "i32"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "signed_add_checked":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec("a", 32),
                    X86ParamSpec("b", 32),
                    X86ParamSpec("out", 64, is_pointer=True, nonnull_kind="always"),
                ),
                return_bits=32,
            ),
            expected_llvm_return_type="i32",
            expected_llvm_param_types=("i32", "i32", "ptr"),
            expected_store_widths=(4,),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "slice_lookup":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec("ptr", 64, is_pointer=True, nonnull_kind="guarded_slice", guard_param_index=1),
                    X86ParamSpec("len", 64),
                    X86ParamSpec("idx", 64),
                ),
                return_bits=32,
            ),
            expected_llvm_return_type="i32",
            expected_llvm_param_types=("ptr", "i64", "i64"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "buf_append":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec(
                        "b",
                        64,
                        is_pointer=True,
                        nonnull_kind="always",
                        struct_pointer_fields={0: ("guarded_buf_data", 16)},
                    ),
                    X86ParamSpec("val", 8),
                ),
                return_bits=8,
            ),
            expected_llvm_return_type="i1",
            expected_llvm_param_types=("ptr", "i8"),
            expected_store_widths=(1, 8),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "spill_and_call":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(X86ParamSpec("a", 64), X86ParamSpec("b", 64), X86ParamSpec("c", 64)),
                return_bits=64,
                allowed_external_callees=("external_sink",),
                callee_arg_counts={"external_sink": 1},
            ),
            expected_llvm_return_type="i64",
            expected_llvm_param_types=("i64", "i64", "i64"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    raise ValueError(f"unsupported target scenario {scenario!r}")


@dataclass(frozen=True)
class ExtractedX86Facts:
    symbol_name: str
    scenario: str
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    target_cpu: str
    target_features: tuple[str, ...]
    used_features: tuple[str, ...]
    declared_features_mask: int
    used_features_mask: int
    instruction_count: int
    max_path_insns: int
    acyclic_cfg_proved: bool
    callee_saved_mask: int  # 63 = all 6 callee-saved regs preserved
    rsp_delta_at_ret: int
    call_stack_aligned_all: bool
    call_rsp_sub_values: tuple[int, ...]
    # Actual extracted symbolic ASTs (AnTT `MExpr` strings) from BOTH LLVM IR AND decoded x86-64!
    llvm_ret_antt: str
    x86_ret_antt: str
    llvm_loaded_antt: str | None = None
    x86_loaded_antt: str | None = None
    llvm_wrote_antt: str | None = None
    x86_wrote_antt: str | None = None
    llvm_out_store_val_antt: str | None = None
    x86_out_store_val_antt: str | None = None
    llvm_out_store_width: int = 0
    x86_out_store_width: int = 0
    llvm_out_store_dst_param: int = -1
    x86_out_store_dst_param: int = -1
    llvm_data_off_antt: str | None = None
    x86_data_off_antt: str | None = None
    llvm_data_val_antt: str | None = None
    x86_data_val_antt: str | None = None
    llvm_data_store_width: int = 0
    x86_data_store_width: int = 0
    llvm_len_off: int = -1
    x86_len_off: int = -1
    llvm_len_val_antt: str | None = None
    x86_len_val_antt: str | None = None
    llvm_len_store_width: int = 0
    x86_len_store_width: int = 0
    llvm_call0_arg_antt: str | None = None
    x86_call0_arg_antt: str | None = None
    llvm_call1_arg_antt: str | None = None
    x86_call1_arg_antt: str | None = None
    # Diagnostic summary fields
    extracted_cmp_pred: str | None = None
    extracted_ext_kind: str = "zero"
    extracted_out_store_width: int = 0
    extracted_byte_store_width: int = 0
    extracted_len_store_width: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "object_sha256": self.object_sha256,
            "symbol_bytes_sha256": self.symbol_bytes_sha256,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "target_cpu": self.target_cpu,
            "target_features": list(self.target_features),
            "used_features": list(self.used_features),
            "declared_features_mask": self.declared_features_mask,
            "used_features_mask": self.used_features_mask,
            "instruction_count": self.instruction_count,
            "max_path_insns": self.max_path_insns,
            "acyclic_cfg_proved": self.acyclic_cfg_proved,
            "callee_saved_mask": self.callee_saved_mask,
            "rsp_delta_at_ret": self.rsp_delta_at_ret,
            "call_stack_aligned_all": self.call_stack_aligned_all,
            "call_rsp_sub_values": list(self.call_rsp_sub_values),
            "llvm_ret_antt": self.llvm_ret_antt,
            "x86_ret_antt": self.x86_ret_antt,
            "llvm_loaded_antt": self.llvm_loaded_antt,
            "x86_loaded_antt": self.x86_loaded_antt,
            "llvm_wrote_antt": self.llvm_wrote_antt,
            "x86_wrote_antt": self.x86_wrote_antt,
            "llvm_out_store_val_antt": self.llvm_out_store_val_antt,
            "x86_out_store_val_antt": self.x86_out_store_val_antt,
            "llvm_out_store_width": self.llvm_out_store_width,
            "x86_out_store_width": self.x86_out_store_width,
            "llvm_out_store_dst_param": self.llvm_out_store_dst_param,
            "x86_out_store_dst_param": self.x86_out_store_dst_param,
            "llvm_data_off_antt": self.llvm_data_off_antt,
            "x86_data_off_antt": self.x86_data_off_antt,
            "llvm_data_val_antt": self.llvm_data_val_antt,
            "x86_data_val_antt": self.x86_data_val_antt,
            "llvm_data_store_width": self.llvm_data_store_width,
            "x86_data_store_width": self.x86_data_store_width,
            "llvm_len_off": self.llvm_len_off,
            "x86_len_off": self.x86_len_off,
            "llvm_len_val_antt": self.llvm_len_val_antt,
            "x86_len_val_antt": self.x86_len_val_antt,
            "llvm_len_store_width": self.llvm_len_store_width,
            "x86_len_store_width": self.x86_len_store_width,
            "llvm_call0_arg_antt": self.llvm_call0_arg_antt,
            "x86_call0_arg_antt": self.x86_call0_arg_antt,
            "llvm_call1_arg_antt": self.llvm_call1_arg_antt,
            "x86_call1_arg_antt": self.x86_call1_arg_antt,
            "extracted_cmp_pred": self.extracted_cmp_pred,
            "extracted_ext_kind": self.extracted_ext_kind,
            "extracted_out_store_width": self.extracted_out_store_width,
            "extracted_byte_store_width": self.extracted_byte_store_width,
            "extracted_len_store_width": self.extracted_len_store_width,
        }


@dataclass(frozen=True)
class RelocationObligation:
    offset_in_function: int
    r_type_name: str
    symbol_name: str
    addend: int
    is_undefined: bool
    classification: str
    linkage_required: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "offset_in_function": self.offset_in_function,
            "r_type_name": self.r_type_name,
            "symbol_name": self.symbol_name,
            "addend": self.addend,
            "is_undefined": self.is_undefined,
            "classification": self.classification,
            "linkage_required": self.linkage_required,
        }


@dataclass(frozen=True)
class X86RefinementResult:
    symbol_name: str
    scenario: str
    language: str
    profile_id: str
    target_triple: str
    target_cpu: str
    target_features: tuple[str, ...]
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    spec_fingerprint: str
    source_correspondence: str
    llvm_ir_correspondence: str
    x86_64_refinement: str
    dual_kernel_replay: str
    overall_outcome: str
    progress: dict[str, Any]
    obligations: tuple[ObligationRecord, ...]
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    unresolved_relocations: tuple[RelocationObligation, ...]
    extracted_facts: ExtractedX86Facts | None
    cpu_and_abi_premises: tuple[str, ...]
    trust_boundary: tuple[str, ...]
    refinement_fingerprint: str
    evidence_fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "evidence_kind": "checked-x86-64-target-refinement",
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "language": self.language,
            "profile_id": self.profile_id,
            "target_triple": self.target_triple,
            "target_cpu": self.target_cpu,
            "target_features": list(self.target_features),
            "object_sha256": self.object_sha256,
            "symbol_bytes_sha256": self.symbol_bytes_sha256,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "spec_fingerprint": self.spec_fingerprint,
            "source_correspondence": self.source_correspondence,
            "llvm_ir_correspondence": self.llvm_ir_correspondence,
            "x86_64_refinement": self.x86_64_refinement,
            "dual_kernel_replay": self.dual_kernel_replay,
            "overall_outcome": self.overall_outcome,
            "progress": dict(self.progress),
            "obligations": [o.to_dict() for o in self.obligations],
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "unresolved_relocations": [r.to_dict() for r in self.unresolved_relocations],
            "extracted_facts": self.extracted_facts.to_dict() if self.extracted_facts else None,
            "cpu_and_abi_premises": list(self.cpu_and_abi_premises),
            "trust_boundary": list(self.trust_boundary),
            "refinement_fingerprint": self.refinement_fingerprint,
            "evidence_fingerprint": self.evidence_fingerprint,
        }


def compute_refinement_fingerprint(payload: dict[str, Any]) -> str:
    core = {
        k: payload[k]
        for k in (
            "symbol_name",
            "scenario",
            "language",
            "profile_id",
            "target_triple",
            "target_cpu",
            "target_features",
            "object_sha256",
            "symbol_bytes_sha256",
            "llvm_ir_sha256",
            "spec_fingerprint",
            "x86_64_refinement",
            "violations",
            "unsupported_constructs",
            "unresolved_relocations",
            "extracted_facts",
        )
        if k in payload
    }
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compute_x86_evidence_fingerprint(payload: dict[str, Any]) -> str:
    core = {k: v for k, v in payload.items() if k not in {"evidence_fingerprint", "kernel_receipt"}}
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compute_x86_kernel_receipt_fingerprint(receipt_dict: dict[str, Any]) -> str:
    core = {k: v for k, v in receipt_dict.items() if k != "receipt_fingerprint"}
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _compose_overall_outcome(
    *,
    source_correspondence: str,
    llvm_ir_correspondence: str,
    x86_64_refinement: str,
    dual_kernel_replay: str,
    has_live_external_linkage: bool,
) -> str:
    stages = (source_correspondence, llvm_ir_correspondence, x86_64_refinement, dual_kernel_replay)
    if "tool-error" in stages:
        return "tool-error"
    if "violated" in stages:
        return "violated"
    if "unsupported" in stages:
        return "unsupported"
    if x86_64_refinement != "proved" or dual_kernel_replay != "proved":
        return "unproved"
    if source_correspondence != "proved" or llvm_ir_correspondence != "proved" or has_live_external_linkage:
        return "conditional"
    return "proved"


def _finalize_result(
    *,
    spec: TargetFunctionSpec,
    llvm_module: LlvmModule,
    elf_object: ElfObjectArtifact,
    fn_sym: ElfFunctionSymbol | None,
    target_cpu: str,
    target_features: tuple[str, ...],
    obligations: list[ObligationRecord],
    violations: list[str],
    unsupported: list[str],
    reloc_obligations: list[RelocationObligation],
    extracted_facts: ExtractedX86Facts | None,
    acyclic_cfg: bool,
    max_path_insns: int,
    dual_kernel_replay: str = "unproved",
) -> X86RefinementResult:
    if violations:
        x86_status = "violated"
    elif unsupported:
        x86_status = "unsupported"
    else:
        x86_status = "proved"

    has_live_ext = any(r.linkage_required and r.classification == "external-call" for r in reloc_obligations)
    overall = _compose_overall_outcome(
        source_correspondence=spec.source_correspondence_status,
        llvm_ir_correspondence=spec.llvm_ir_correspondence_status,
        x86_64_refinement=x86_status,
        dual_kernel_replay=dual_kernel_replay,
        has_live_external_linkage=has_live_ext,
    )
    progress = {
        "discharged_by_safety": False,
        "acyclic_cfg_proved": acyclic_cfg,
        "max_path_insns": max_path_insns,
        "requires_callee_termination": has_live_ext,
        "premises": list(CPU_AND_ABI_PREMISES),
    }
    sym_sha = fn_sym.bytes_sha256 if fn_sym is not None else ""
    base = {
        "evidence_kind": "checked-x86-64-target-refinement",
        "symbol_name": spec.symbol_name,
        "scenario": spec.scenario,
        "language": spec.language,
        "profile_id": spec.profile.profile_id,
        "target_triple": llvm_module.target_triple,
        "target_cpu": target_cpu,
        "target_features": list(target_features),
        "object_sha256": elf_object.object_sha256,
        "symbol_bytes_sha256": sym_sha,
        "llvm_ir_sha256": llvm_module.raw_sha256,
        "spec_fingerprint": spec.fingerprint(),
        "source_correspondence": spec.source_correspondence_status,
        "llvm_ir_correspondence": spec.llvm_ir_correspondence_status,
        "x86_64_refinement": x86_status,
        "dual_kernel_replay": dual_kernel_replay,
        "overall_outcome": overall,
        "progress": progress,
        "obligations": [o.to_dict() for o in obligations],
        "violations": violations,
        "unsupported_constructs": unsupported,
        "unresolved_relocations": [r.to_dict() for r in reloc_obligations],
        "extracted_facts": extracted_facts.to_dict() if extracted_facts else None,
        "cpu_and_abi_premises": list(CPU_AND_ABI_PREMISES),
        "trust_boundary": list(X86_64_TRUST_BOUNDARY),
    }
    ref_fp = compute_refinement_fingerprint(base)
    base["refinement_fingerprint"] = ref_fp
    ev_fp = compute_x86_evidence_fingerprint(base)
    return X86RefinementResult(
        symbol_name=spec.symbol_name,
        scenario=spec.scenario,
        language=spec.language,
        profile_id=spec.profile.profile_id,
        target_triple=llvm_module.target_triple,
        target_cpu=target_cpu,
        target_features=target_features,
        object_sha256=elf_object.object_sha256,
        symbol_bytes_sha256=sym_sha,
        llvm_ir_sha256=llvm_module.raw_sha256,
        spec_fingerprint=spec.fingerprint(),
        source_correspondence=spec.source_correspondence_status,
        llvm_ir_correspondence=spec.llvm_ir_correspondence_status,
        x86_64_refinement=x86_status,
        dual_kernel_replay=dual_kernel_replay,
        overall_outcome=overall,
        progress=progress,
        obligations=tuple(obligations),
        violations=tuple(violations),
        unsupported_constructs=tuple(unsupported),
        unresolved_relocations=tuple(reloc_obligations),
        extracted_facts=extracted_facts,
        cpu_and_abi_premises=CPU_AND_ABI_PREMISES,
        trust_boundary=X86_64_TRUST_BOUNDARY,
        refinement_fingerprint=ref_fp,
        evidence_fingerprint=ev_fp,
    )


# ---------------------------------------------------------------------------
# Path-Complete Symbolic IR-to-x86-64 Equivalence Verification (ZERO Point-Testing!)
# ---------------------------------------------------------------------------


def _callee_saved_mask(summary: X86SymbolicSummary) -> int:
    mask = 0
    for bit, reg in enumerate(ABI_CALLEE_SAVED):
        if all(p.callee_saved_preserved.get(reg, False) for p in summary.return_paths):
            mask |= 1 << bit
    return mask


def _extract_branch_pred_strict(
    paths: tuple[X86Path, ...],
    lhs_match: Any,
    rhs_match: Any,
) -> str | None:
    """Strictly extract the comparison predicate on `(lhs_match, rhs_match)` — NEVER falls back silently."""
    swap = {"ult": "ugt", "ule": "uge", "ugt": "ult", "uge": "ule", "eq": "eq", "ne": "ne",
            "slt": "sgt", "sle": "sge", "sgt": "slt", "sge": "sle"}
    for p in paths:
        for c in p.conditions:
            if c.lhs == lhs_match and c.rhs == rhs_match:
                return c.pred
            if c.lhs == rhs_match and c.rhs == lhs_match and c.pred in swap:
                return swap[c.pred]
    return None


def _check_mnode_equiv(label: str, x86_n: MNode, ir_n: MNode, violations: list[str]) -> bool:
    """Check path-complete symbolic algebraic equivalence between decoded x86-64 and LLVM IR MNodes."""
    if x86_n.has_undef():
        violations.append(f"{label}: decoded x86-64 symbolic expression depends on undefined/uninitialized value: {x86_n.to_antt()}")
        return False
    if ir_n.has_undef():
        violations.append(f"{label}: LLVM IR symbolic expression depends on undef/poison value: {ir_n.to_antt()}")
        return False
    cx = _canon_mnode(x86_n)
    ci = _canon_mnode(ir_n)
    if cx != ci:
        violations.append(
            f"{label}: symbolic IR-to-x86-64 mismatch:\n"
            f"  x86-64 canonical: {cx.to_antt()}\n"
            f"  LLVM IR canonical: {ci.to_antt()}"
        )
        return False
    return True


def _verify_symbolic_refinement(
    spec: TargetFunctionSpec,
    ir_model: ExtractedIrModel,
    x86_model: ExtractedX86Model,
    decoded: DecodedFunction,
    summary: X86SymbolicSummary,
    obligations: list[ObligationRecord],
    violations: list[str],
    *,
    object_sha256: str,
    symbol_bytes_sha256: str,
    llvm_ir_sha256: str,
    target_cpu: str,
    target_features: tuple[str, ...],
) -> ExtractedX86Facts:
    csm = _callee_saved_mask(summary)
    rsp_d = 0 if summary.stack_balanced_all_paths else next(
        (p.rsp_delta_at_ret for p in summary.return_paths if p.rsp_delta_at_ret != 0), -1
    )
    call_subs = tuple(abs(c["rsp_delta"]) for c in summary.observed_calls)

    if not summary.callee_saved_all_preserved:
        violations.append(
            f"System V AMD64 ABI violation: callee-saved registers clobbered (preserved mask={csm}, expected=63)"
        )
    else:
        obligations.append(ObligationRecord("abi-callee-saved", "discharged", spec.symbol_name, "all 6 callee-saved regs (rbx,rbp,r12-r15) preserved"))

    if not summary.stack_balanced_all_paths:
        violations.append(f"System V AMD64 ABI violation: unbalanced rsp at ret (rsp_delta={rsp_d})")
    else:
        obligations.append(ObligationRecord("abi-stack-balance", "discharged", spec.symbol_name, "rsp_delta == 0 on all return paths"))

    if not summary.all_calls_stack_aligned_16:
        violations.append("System V AMD64 ABI violation: unaligned stack at call instruction")
    else:
        obligations.append(ObligationRecord("abi-call-alignment", "discharged", spec.symbol_name, "16-byte stack alignment satisfied at all calls"))

    # 1. Universal symbolic return-value equivalence (ALL scenarios!)
    ret_ok = _check_mnode_equiv("return_value", x86_model.ret_mnode, ir_model.ret_mnode, violations)

    extracted_pred: str | None = None
    ext_kind = "zero"

    # 2. Scenario-specific effect, load/store width, extension, and call checks
    if spec.scenario == "scalar_convert_add":
        if any(p.stores for p in summary.return_paths):
            violations.append("scalar_convert_add must have zero external memory stores")
        if any(p.calls for p in summary.return_paths):
            violations.append("scalar_convert_add must have zero external calls")
        for p in summary.return_paths:
            if isinstance(p.return_value, XCast) and p.return_value.op == "sext":
                ext_kind = "sign"
        if ret_ok:
            obligations.append(ObligationRecord("scalar-symbolic-refinement", "discharged", spec.symbol_name, "symbolic x86-64 return AST matches LLVM IR return AST"))

    elif spec.scenario == "signed_add_checked":
        ext_kind = "sign"
        if any(p.calls for p in summary.return_paths):
            violations.append("signed_add_checked must have zero external calls")
        assert ir_model.wrote_mnode is not None and x86_model.wrote_mnode is not None
        assert ir_model.out_store_val_mnode is not None and x86_model.out_store_val_mnode is not None
        w_ok = _check_mnode_equiv("store_guard", x86_model.wrote_mnode, ir_model.wrote_mnode, violations)
        sv_ok = _check_mnode_equiv("store_value", x86_model.out_store_val_mnode, ir_model.out_store_val_mnode, violations)
        if x86_model.out_store_width != ir_model.out_store_width or x86_model.out_store_width != 4:
            violations.append(
                f"signed_add_checked store width mismatch: x86={x86_model.out_store_width}B vs LLVM={ir_model.out_store_width}B (expected 4B)"
            )
        if x86_model.out_store_dst_param != ir_model.out_store_dst_param or x86_model.out_store_dst_param != 2:
            violations.append(
                f"signed_add_checked store destination param mismatch: x86=param:{x86_model.out_store_dst_param} vs LLVM=param:{ir_model.out_store_dst_param}"
            )
        if ret_ok and w_ok and sv_ok and x86_model.out_store_width == 4 and x86_model.out_store_dst_param == 2:
            obligations.append(ObligationRecord("signed-boundary-symbolic-refinement", "discharged", spec.symbol_name, "symbolic signed-overflow guard, return value, and 4-byte *out store match LLVM IR"))

    elif spec.scenario == "slice_lookup":
        if any(p.stores for p in summary.return_paths):
            violations.append("slice_lookup must have zero external memory stores")
        if any(p.calls for p in summary.return_paths):
            violations.append("slice_lookup must have zero reachable external calls")
        byte_loads = [ld for p in summary.return_paths for ld in p.loads if isinstance(ld, XMemLoad)]
        if not byte_loads:
            violations.append("slice_lookup performs no slice byte load on any path")
        for ld in byte_loads:
            if ld.width_bytes != 1:
                violations.append(f"slice_lookup byte load width must be 1 byte, got {ld.width_bytes}")
            if ld.signed:
                ext_kind = "sign"
                violations.append("slice_lookup uses sign-extending load (movsbl) instead of movzbl")
        idx_param = XParam(2, "idx", 64, "rdx")
        len_param = XParam(1, "len", 64, "rsi")
        ib_paths = tuple(p for p in summary.return_paths if any(isinstance(ld, XMemLoad) for ld in p.loads))
        extracted_pred = _extract_branch_pred_strict(ib_paths, idx_param, len_param)
        if extracted_pred is None:
            violations.append("slice_lookup in-bounds path lacks exact (idx, len) bounds branch guard")
        assert ir_model.loaded_mnode is not None and x86_model.loaded_mnode is not None
        ld_ok = _check_mnode_equiv("load_guard", x86_model.loaded_mnode, ir_model.loaded_mnode, violations)
        if ret_ok and ld_ok and extracted_pred is not None and ext_kind == "zero":
            obligations.append(ObligationRecord("slice-lookup-symbolic-refinement", "discharged", spec.symbol_name, "symbolic bounds guard, load guard, movzbl extension, and OOB return match LLVM IR"))

    elif spec.scenario == "buf_append":
        if any(p.calls for p in summary.return_paths):
            violations.append("buf_append must have zero reachable external calls")
        append_paths = tuple(p for p in summary.return_paths if p.stores)
        len_ld = XFieldLoad("param:0", 8, 8, signed=False)
        cap_ld = XFieldLoad("param:0", 16, 8, signed=False)
        extracted_pred = _extract_branch_pred_strict(append_paths, len_ld, cap_ld)
        if extracted_pred is None:
            violations.append("buf_append append path lacks exact (b->len, b->cap) bounds branch guard")
        assert ir_model.wrote_mnode is not None and x86_model.wrote_mnode is not None
        assert ir_model.data_off_mnode is not None and x86_model.data_off_mnode is not None
        assert ir_model.data_val_mnode is not None and x86_model.data_val_mnode is not None
        assert ir_model.len_val_mnode is not None and x86_model.len_val_mnode is not None
        w_ok = _check_mnode_equiv("wrote_guard", x86_model.wrote_mnode, ir_model.wrote_mnode, violations)
        do_ok = _check_mnode_equiv("data_store_offset", x86_model.data_off_mnode, ir_model.data_off_mnode, violations)
        dv_ok = _check_mnode_equiv("data_store_value", x86_model.data_val_mnode, ir_model.data_val_mnode, violations)
        lv_ok = _check_mnode_equiv("len_store_value", x86_model.len_val_mnode, ir_model.len_val_mnode, violations)
        if x86_model.data_store_width != ir_model.data_store_width or x86_model.data_store_width != 1:
            violations.append(
                f"buf_append data store width mismatch: x86={x86_model.data_store_width}B vs LLVM={ir_model.data_store_width}B"
            )
        if x86_model.len_store_width != ir_model.len_store_width or x86_model.len_store_width != 8:
            violations.append(
                f"buf_append len store width mismatch: x86={x86_model.len_store_width}B vs LLVM={ir_model.len_store_width}B"
            )
        if x86_model.len_off != ir_model.len_off or x86_model.len_off != 8:
            violations.append(
                f"buf_append len field offset mismatch: x86={x86_model.len_off} vs LLVM={ir_model.len_off}"
            )
        if ret_ok and w_ok and do_ok and dv_ok and lv_ok and extracted_pred is not None:
            obligations.append(ObligationRecord("buf-append-symbolic-refinement", "discharged", spec.symbol_name, "symbolic bounds guard, 1B data store, 8B len store, and return match LLVM IR"))

    elif spec.scenario == "spill_and_call":
        if any(p.stores for p in summary.return_paths):
            violations.append("spill_and_call must have zero external memory stores")
        if x86_model.call_symbols != ir_model.call_symbols:
            violations.append(f"spill_and_call call sequence mismatch: x86={x86_model.call_symbols} vs LLVM={ir_model.call_symbols}")
        assert ir_model.call0_arg_mnode is not None and x86_model.call0_arg_mnode is not None
        assert ir_model.call1_arg_mnode is not None and x86_model.call1_arg_mnode is not None
        c0_ok = _check_mnode_equiv("call0_arg", x86_model.call0_arg_mnode, ir_model.call0_arg_mnode, violations)
        c1_ok = _check_mnode_equiv("call1_arg", x86_model.call1_arg_mnode, ir_model.call1_arg_mnode, violations)
        if ret_ok and c0_ok and c1_ok and x86_model.call_symbols == ir_model.call_symbols:
            obligations.append(ObligationRecord("spill-call-symbolic-refinement", "discharged", spec.symbol_name, "symbolic external_sink call args, callee-saved spills, and return AST match LLVM IR"))

    return ExtractedX86Facts(
        symbol_name=spec.symbol_name,
        scenario=spec.scenario,
        object_sha256=object_sha256,
        symbol_bytes_sha256=symbol_bytes_sha256,
        llvm_ir_sha256=llvm_ir_sha256,
        target_cpu=target_cpu,
        target_features=target_features,
        used_features=decoded.required_features,
        declared_features_mask=features_to_bitmask(target_features),
        used_features_mask=features_to_bitmask(decoded.required_features),
        instruction_count=len(decoded.instructions),
        max_path_insns=summary.max_path_insns,
        acyclic_cfg_proved=summary.acyclic_cfg_proved,
        callee_saved_mask=csm,
        rsp_delta_at_ret=rsp_d,
        call_stack_aligned_all=summary.all_calls_stack_aligned_16,
        call_rsp_sub_values=call_subs,
        llvm_ret_antt=ir_model.ret_mnode.to_antt(),
        x86_ret_antt=x86_model.ret_mnode.to_antt(),
        llvm_loaded_antt=ir_model.loaded_mnode.to_antt() if ir_model.loaded_mnode else None,
        x86_loaded_antt=x86_model.loaded_mnode.to_antt() if x86_model.loaded_mnode else None,
        llvm_wrote_antt=ir_model.wrote_mnode.to_antt() if ir_model.wrote_mnode else None,
        x86_wrote_antt=x86_model.wrote_mnode.to_antt() if x86_model.wrote_mnode else None,
        llvm_out_store_val_antt=ir_model.out_store_val_mnode.to_antt() if ir_model.out_store_val_mnode else None,
        x86_out_store_val_antt=x86_model.out_store_val_mnode.to_antt() if x86_model.out_store_val_mnode else None,
        llvm_out_store_width=ir_model.out_store_width,
        x86_out_store_width=x86_model.out_store_width,
        llvm_out_store_dst_param=ir_model.out_store_dst_param,
        x86_out_store_dst_param=x86_model.out_store_dst_param,
        llvm_data_off_antt=ir_model.data_off_mnode.to_antt() if ir_model.data_off_mnode else None,
        x86_data_off_antt=x86_model.data_off_mnode.to_antt() if x86_model.data_off_mnode else None,
        llvm_data_val_antt=ir_model.data_val_mnode.to_antt() if ir_model.data_val_mnode else None,
        x86_data_val_antt=x86_model.data_val_mnode.to_antt() if x86_model.data_val_mnode else None,
        llvm_data_store_width=ir_model.data_store_width,
        x86_data_store_width=x86_model.data_store_width,
        llvm_len_off=ir_model.len_off,
        x86_len_off=x86_model.len_off,
        llvm_len_val_antt=ir_model.len_val_mnode.to_antt() if ir_model.len_val_mnode else None,
        x86_len_val_antt=x86_model.len_val_mnode.to_antt() if x86_model.len_val_mnode else None,
        llvm_len_store_width=ir_model.len_store_width,
        x86_len_store_width=x86_model.len_store_width,
        llvm_call0_arg_antt=ir_model.call0_arg_mnode.to_antt() if ir_model.call0_arg_mnode else None,
        x86_call0_arg_antt=x86_model.call0_arg_mnode.to_antt() if x86_model.call0_arg_mnode else None,
        llvm_call1_arg_antt=ir_model.call1_arg_mnode.to_antt() if ir_model.call1_arg_mnode else None,
        x86_call1_arg_antt=x86_model.call1_arg_mnode.to_antt() if x86_model.call1_arg_mnode else None,
        extracted_cmp_pred=extracted_pred,
        extracted_ext_kind=ext_kind,
        extracted_out_store_width=x86_model.out_store_width,
        extracted_byte_store_width=x86_model.data_store_width,
        extracted_len_store_width=x86_model.len_store_width,
    )


# ---------------------------------------------------------------------------
# Main Checked IR-to-x86-64 Refinement Entrypoint
# ---------------------------------------------------------------------------


def _classify_relocations(
    relocations: tuple[ElfRelocation, ...],
    decoded: DecodedFunction,
    summary: X86SymbolicSummary,
    spec: TargetFunctionSpec,
    violations: list[str],
) -> list[RelocationObligation]:
    live_call_offsets = {c["offset_insn"] for c in summary.observed_calls}
    out: list[RelocationObligation] = []
    for rel in relocations:
        owner = next(
            (i for i in decoded.instructions if i.offset <= rel.offset_in_function < i.next_offset),
            None,
        )
        if owner is None:
            violations.append(f"unattached ELF relocation {rel.r_type_name}->{rel.symbol_name!r} at 0x{rel.offset_in_function:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, rel.symbol_name, rel.addend, rel.is_undefined, "unexpected", True))
            continue

        sym = rel.symbol_name
        if sym in spec.exec_config.allowed_external_callees:
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "external-call", True))
        elif RUST_PANIC_SYMBOL_RE.match(sym):
            if owner.offset in live_call_offsets:
                violations.append(f"live panic relocation {sym!r} at 0x{owner.offset:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "dead-panic-call", True))
        elif sym.startswith(".data.rel.ro") or sym.startswith(".rodata") or sym.startswith(".Lanon"):
            if owner.offset in summary.live_executed_offsets:
                violations.append(
                    f"live execution of .rodata/.Lanon relocation {rel.r_type_name}->{sym!r} at 0x{owner.offset:x}"
                )
                out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "unexpected", True))
            else:
                out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "dead-panic-rodata", False))
        else:
            violations.append(f"unrecorded/unexpected ELF relocation {rel.r_type_name}->{sym!r} at 0x{rel.offset_in_function:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "unexpected", True))
    return out


def check_x86_64_refinement(
    llvm_module: LlvmModule,
    elf_object: ElfObjectArtifact,
    spec: TargetFunctionSpec,
    *,
    target_cpu: str = "x86-64",
    target_features: tuple[str, ...] | None = None,
    extraction_receipt: dict[str, Any] | None = None,
) -> X86RefinementResult:
    """Verify path-complete symbolic LLVM-IR-to-x86-64 refinement against parsed `.ll` + `.o`."""
    obligations: list[ObligationRecord] = []
    violations: list[str] = []
    unsupported: list[str] = []
    reloc_obs: list[RelocationObligation] = []

    effective_features = tuple(sorted(target_features if target_features is not None else spec.declared_features))

    if spec.scenario not in SUPPORTED_TARGET_SCENARIOS:
        unsupported.append(f"unsupported scenario {spec.scenario!r}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=None,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 1. Target & ELF64 architectural identity checks (fail closed on missing or exec .note.GNU-stack & unadvertised .note.gnu.property!)
    if llvm_module.target_triple != X86_64_LINUX_TRIPLE:
        violations.append(f"LLVM target triple {llvm_module.target_triple!r} != {X86_64_LINUX_TRIPLE!r}")
    if elf_object.elf_type != ET_REL or elf_object.machine != EM_X86_64:
        violations.append(f"ELF object type/machine mismatch: type={elf_object.elf_type}, machine={elf_object.machine}")
    if not elf_object.has_gnu_stack_note:
        violations.append("ELF object missing .note.GNU-stack section (Linux ld defaults to executable stack)")
    if elf_object.executable_stack:
        violations.append("ELF object requests executable stack (.note.GNU-stack)")
    # Check ELF .note.gnu.property features & ISA needed against declared features (NEVER self-authorizing!)
    unadv_prop_feats = sorted(set(elf_object.gnu_property_features) - set(effective_features))
    if unadv_prop_feats:
        violations.append(
            f"ELF .note.gnu.property advertises unapproved CPU features {unadv_prop_feats} outside declared {list(effective_features)}"
        )
    unadv_isa = [isa for isa in elf_object.gnu_isa_needed if isa != "x86-64-baseline" and isa not in set(effective_features)]
    if unadv_isa:
        violations.append(
            f"ELF .note.gnu.property requires unapproved ISA level(s) {unadv_isa} outside declared {list(effective_features)}"
        )
    if not violations:
        obligations.append(ObligationRecord("target-elf-identity", "discharged", spec.symbol_name, "ELF64 ET_REL EM_X86_64 non-exec-stack and GNU property notes match declared target"))

    # 2. Optional extraction receipt cryptographic consistency check
    if extraction_receipt is not None:
        if extraction_receipt.get("object_sha256") != elf_object.object_sha256:
            violations.append("extraction receipt object_sha256 does not match parsed ELF object")
        if extraction_receipt.get("llvm_ir_sha256") != llvm_module.raw_sha256:
            violations.append("extraction receipt llvm_ir_sha256 does not match parsed LLVM module")
        if extraction_receipt.get("profile_id") != spec.profile.profile_id:
            violations.append(
                f"extraction receipt profile_id {extraction_receipt.get('profile_id')!r} != {spec.profile.profile_id!r}"
            )

    # 3. Cross-check presence, ABI signature, AND symbolic body of `llvm_fn`!
    llvm_fn = llvm_module.functions.get(spec.symbol_name)
    fn_sym = elf_object.functions.get(spec.symbol_name)
    if llvm_fn is None:
        violations.append(f"function {spec.symbol_name!r} missing from parsed LLVM IR module")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    expected_ret_ty = parse_llvm_type(spec.expected_llvm_return_type)
    if llvm_fn.return_type != expected_ret_ty:
        violations.append(f"LLVM IR return type {llvm_fn.return_type!r} != expected {expected_ret_ty!r}")
    if llvm_fn.calling_conv not in ("ccc", ""):
        violations.append(f"unexpected LLVM IR calling convention {llvm_fn.calling_conv!r} (expected ccc)")
    expected_param_tys = tuple(parse_llvm_type(t) for t in spec.expected_llvm_param_types)
    actual_param_tys = tuple(p.ty for p in llvm_fn.params)
    if actual_param_tys != expected_param_tys:
        violations.append(f"LLVM IR param types {actual_param_tys!r} != expected {expected_param_tys!r}")
    else:
        obligations.append(ObligationRecord("llvm-abi-signature", "discharged", spec.symbol_name, f"LLVM IR signature matches System V AMD64 ABI ({len(llvm_fn.params)} args -> {spec.expected_llvm_return_type})"))

    if fn_sym is None:
        violations.append(f"function symbol {spec.symbol_name!r} missing from ELF64 object")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=None,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 3b. Extract ACTUAL path-complete symbolic semantics from `llvm_fn`!
    try:
        ir_model = _extract_llvm_ir_model(llvm_module, llvm_fn, spec)
    except SymbolicViolationError as exc:
        violations.append(f"LLVM IR symbolic violation: {exc}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )
    except SymbolicUnsupportedError as exc:
        unsupported.append(f"LLVM IR symbolic extraction unsupported: {exc}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 4. Decode actual raw x86-64 machine-code bytes & check ISA feature containment
    try:
        decoded = decode_function_bytes(
            fn_sym.raw_bytes,
            relocations=fn_sym.relocations,
            declared_features=effective_features,
        )
    except DecodeError as exc:
        if exc.required_feature is not None and exc.required_feature not in set(effective_features):
            violations.append(
                f"unadvertised CPU feature {exc.required_feature!r} required by machine code: {exc}"
            )
        else:
            unsupported.append(f"x86-64 decode failed: {exc}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    if decoded.unadvertised_features:
        violations.append(
            f"machine code uses unadvertised target features {list(decoded.unadvertised_features)} "
            f"outside declared {list(effective_features)}"
        )
    else:
        obligations.append(ObligationRecord("target-features-gating", "discharged", spec.symbol_name, f"used features {list(decoded.required_features)} subset of declared features"))

    if decoded.unattached_relocations:
        for r in decoded.unattached_relocations:
            violations.append(f"unattached ELF relocation {r.r_type_name}->{r.symbol_name!r} at 0x{r.offset_in_function:x}")

    # 5. Path-complete symbolic execution over decoded x86-64 CFG
    try:
        summary = explore_x86_64_cfg(decoded, spec.exec_config)
        x86_model = _extract_x86_model(summary, spec)
    except X86ViolationError as exc:
        violations.append(str(exc))
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )
    except X86UnsupportedError as exc:
        unsupported.append(str(exc))
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 6. Classify & record every ELF relocation in the function
    reloc_obs = _classify_relocations(fn_sym.relocations, decoded, summary, spec, violations)
    obligations.append(
        ObligationRecord(
            "elf-relocation-accounting",
            "violated" if any(r.classification == "unexpected" for r in reloc_obs) else "discharged",
            spec.symbol_name,
            f"accounted for {len(reloc_obs)} ELF relocation(s)",
        )
    )

    # 7. Path-complete symbolic IR-to-x86-64 refinement & AST fact extraction for AnTT!
    facts = _verify_symbolic_refinement(
        spec,
        ir_model,
        x86_model,
        decoded,
        summary,
        obligations,
        violations,
        object_sha256=elf_object.object_sha256,
        symbol_bytes_sha256=fn_sym.bytes_sha256,
        llvm_ir_sha256=llvm_module.raw_sha256,
        target_cpu=target_cpu,
        target_features=effective_features,
    )

    return _finalize_result(
        spec=spec,
        llvm_module=llvm_module,
        elf_object=elf_object,
        fn_sym=fn_sym,
        target_cpu=target_cpu,
        target_features=effective_features,
        obligations=obligations,
        violations=violations,
        unsupported=unsupported,
        reloc_obligations=reloc_obs,
        extracted_facts=facts,
        acyclic_cfg=summary.acyclic_cfg_proved,
        max_path_insns=summary.max_path_insns,
    )


# ---------------------------------------------------------------------------
# Fail-Closed Evidence Validator (Allowlist + Cryptographic Binding)
# ---------------------------------------------------------------------------

_ALLOWED_X86_EVIDENCE_KINDS = frozenset({"checked-x86-64-target-refinement"})


def validate_x86_64_evidence(
    evidence: dict[str, Any],
    *,
    expected_symbol: str | None = None,
    expected_object_sha256: str | None = None,
    expected_symbol_bytes_sha256: str | None = None,
    expected_llvm_ir_sha256: str | None = None,
    expected_target_features: tuple[str, ...] | list[str] | None = None,
) -> tuple[bool, list[str]]:
    """Fail-closed validator for checked x86-64 target preservation evidence."""
    errors: list[str] = []
    if not isinstance(evidence, dict):
        return False, ["evidence must be a JSON object"]

    kind = evidence.get("evidence_kind")
    if kind not in _ALLOWED_X86_EVIDENCE_KINDS:
        errors.append(f"evidence_kind {kind!r} is not accepted as checked x86-64 preservation evidence")
        return False, errors

    for field in ("source_correspondence", "llvm_ir_correspondence", "x86_64_refinement", "dual_kernel_replay", "overall_outcome"):
        if evidence.get(field) not in OUTCOMES:
            errors.append(f"invalid outcome for {field}: {evidence.get(field)!r}")

    if evidence.get("x86_64_refinement") != "proved":
        errors.append(f"x86_64_refinement is {evidence.get('x86_64_refinement')!r}, not 'proved'")
    if evidence.get("violations"):
        errors.append("evidence has non-empty violations")
    if evidence.get("unsupported_constructs"):
        errors.append("evidence has non-empty unsupported_constructs")
    if evidence.get("dual_kernel_replay") != "proved":
        errors.append(f"dual_kernel_replay is {evidence.get('dual_kernel_replay')!r}, not 'proved'")
    if evidence.get("overall_outcome") not in {"proved", "conditional"}:
        errors.append(f"overall_outcome is {evidence.get('overall_outcome')!r}")

    progress = evidence.get("progress")
    if not isinstance(progress, dict) or progress.get("discharged_by_safety") is not False:
        errors.append("progress.discharged_by_safety must be explicitly False")
    if not (isinstance(progress, dict) and progress.get("acyclic_cfg_proved") is True):
        errors.append("progress.acyclic_cfg_proved must be True")

    if evidence.get("refinement_fingerprint") != compute_refinement_fingerprint(evidence):
        errors.append("refinement_fingerprint mismatch (tampered evidence)")
    if evidence.get("evidence_fingerprint") != compute_x86_evidence_fingerprint(evidence):
        errors.append("evidence_fingerprint mismatch (tampered evidence)")

    if expected_symbol is not None and evidence.get("symbol_name") != expected_symbol:
        errors.append(f"symbol_name {evidence.get('symbol_name')!r} != expected {expected_symbol!r}")
    if expected_object_sha256 is not None and evidence.get("object_sha256") != expected_object_sha256:
        errors.append("object_sha256 mismatch")
    if expected_symbol_bytes_sha256 is not None and evidence.get("symbol_bytes_sha256") != expected_symbol_bytes_sha256:
        errors.append("symbol_bytes_sha256 mismatch")
    if expected_llvm_ir_sha256 is not None and evidence.get("llvm_ir_sha256") != expected_llvm_ir_sha256:
        errors.append("llvm_ir_sha256 mismatch")
    if expected_target_features is not None and sorted(evidence.get("target_features", [])) != sorted(expected_target_features):
        errors.append("target_features mismatch")

    kr = evidence.get("kernel_receipt")
    if not isinstance(kr, dict):
        errors.append("missing dual-kernel AnTT receipt (`kernel_receipt`)")
        return False, errors

    if kr.get("status") != "proved":
        errors.append(f"kernel_receipt.status is {kr.get('status')!r}, not 'proved'")
    if kr.get("kernel_mode") != "both":
        errors.append(f"kernel_receipt.kernel_mode is {kr.get('kernel_mode')!r}, not 'both'")
    if kr.get("axioms_none") is not True:
        errors.append("kernel_receipt.axioms_none must be True")
    if kr.get("holes_zero") is not True:
        errors.append("kernel_receipt.holes_zero must be True")
    if not kr.get("theorems_verified"):
        errors.append("kernel_receipt.theorems_verified must be non-empty")
    if kr.get("receipt_fingerprint") != compute_x86_kernel_receipt_fingerprint(kr):
        errors.append("kernel_receipt.receipt_fingerprint tampered")

    for key in ("symbol_name", "object_sha256", "symbol_bytes_sha256", "llvm_ir_sha256", "refinement_fingerprint"):
        if kr.get(key) != evidence.get(key):
            errors.append(f"kernel_receipt.{key} does not match evidence.{key} (cross-artifact/cross-function replay rejected)")
    if sorted(kr.get("target_features", [])) != sorted(evidence.get("target_features", [])):
        errors.append("kernel_receipt.target_features does not match evidence.target_features")

    has_live_ext = any(
        isinstance(r, dict) and r.get("linkage_required") and r.get("classification") == "external-call"
        for r in evidence.get("unresolved_relocations", [])
    )
    expected_overall = _compose_overall_outcome(
        source_correspondence=evidence["source_correspondence"],
        llvm_ir_correspondence=evidence["llvm_ir_correspondence"],
        x86_64_refinement=evidence["x86_64_refinement"],
        dual_kernel_replay=evidence["dual_kernel_replay"],
        has_live_external_linkage=has_live_ext,
    )
    if evidence.get("overall_outcome") != expected_overall:
        errors.append(f"overall_outcome {evidence.get('overall_outcome')!r} != composed {expected_overall!r}")

    return len(errors) == 0, errors
