"""Memory ordering & x86-64 TSO synchronization lowering verification (#205).

Extracts real LLVM IR atomic operations (`load atomic`, `store atomic`,
`atomicrmw`, `cmpxchg`, `fence`, barrier calls) AND real x86-64 machine-code
memory/sync events (`mov` load/store with parsed byte offsets, `xchg`, `lock`
RMW, `mfence`, `lock orl $0, offset(%rsp)`, `sfence`, `lfence`, relocated
`systemwide_memory_barrier`), checks cross-level TSO lowering preservation,
happens-before publication order, competing publication/teardown synchronization
(including `cmpxchg` failure ordering), and two-location SC Dekker store-buffer
exclusion.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import re
from typing import Any

VALID_ORDERINGS = (
    "nonatomic",
    "relaxed",
    "acquire",
    "release",
    "acq_rel",
    "seq_cst",
)

ALLOWED_CROSS_THREAD_SYNCSCOPES = frozenset({None, "system"})

LLVM_ORDER_MAP = {
    "unordered": "relaxed",
    "monotonic": "relaxed",
    "relaxed": "relaxed",
    "acquire": "acquire",
    "release": "release",
    "acq_rel": "acq_rel",
    "seq_cst": "seq_cst",
}

ANTT_ORDER_CTOR = {
    "nonatomic": "mo_nonatomic",
    "relaxed": "mo_relaxed",
    "acquire": "mo_acquire",
    "release": "mo_release",
    "acq_rel": "mo_acq_rel",
    "seq_cst": "mo_seq_cst",
}

VALID_X86_EVENTS = (
    "x86_none",
    "x86_mov_load",
    "x86_mov_store",
    "x86_xchg",
    "x86_lock_rmw",
    "x86_mfence",
    "x86_lock_or_fence",
    "x86_sfence",
    "x86_lfence",
    "x86_compiler_barrier",
    "x86_sys_barrier",
)

FULL_BARRIER_EVENTS = frozenset({
    "x86_mfence",
    "x86_lock_or_fence",
    "x86_sys_barrier",
    "x86_xchg",
    "x86_lock_rmw",
})

STANDALONE_FULL_FENCE_EVENTS = frozenset({
    "x86_mfence",
    "x86_lock_or_fence",
    "x86_sys_barrier",
})

LOCKED_RMW_EVENTS = frozenset({"x86_xchg", "x86_lock_rmw"})

DEFAULT_BARRIER_SYMBOLS = (
    "seastar_systemwide_memory_barrier",
    "systemwide_memory_barrier",
)


def order_ge(actual: str, required: str) -> bool:
    """Exact partial order on memory orderings (acquire & release are incomparable)."""
    if actual not in VALID_ORDERINGS or required not in VALID_ORDERINGS:
        return False
    if required == "nonatomic":
        return True
    if actual == "nonatomic":
        return False
    if required == "relaxed":
        return True
    if actual == "relaxed":
        return False
    if actual == "seq_cst":
        return True
    if required == "seq_cst":
        return False
    if actual == "acq_rel":
        return required in {"acquire", "release", "acq_rel"}
    return actual == required


def tso_load_ok(ordering: str, x86_event: str) -> bool:
    """x86-64 TSO load lowering soundness (matches ConcurrencyLowering.antt)."""
    if ordering in {"release", "acq_rel"} or ordering not in VALID_ORDERINGS:
        return False
    return x86_event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}


def tso_store_ok(ordering: str, x86_event: str) -> bool:
    """x86-64 TSO standalone store lowering soundness."""
    if ordering in {"acquire", "acq_rel"} or ordering not in VALID_ORDERINGS:
        return False
    if ordering == "seq_cst":
        return x86_event in LOCKED_RMW_EVENTS
    return x86_event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"}


def tso_store_with_fence_ok(ordering: str, store_event: str, fence_event: str) -> bool:
    """x86-64 TSO store lowering with optional trailing full barrier."""
    if ordering == "seq_cst":
        return tso_store_ok("seq_cst", store_event) or (
            store_event == "x86_mov_store" and fence_event in FULL_BARRIER_EVENTS
        )
    return tso_store_ok(ordering, store_event)


def tso_rmw_ok(ordering: str, x86_event: str) -> bool:
    """x86-64 atomic RMW / cmpxchg must use a locked instruction."""
    if ordering == "nonatomic" or ordering not in VALID_ORDERINGS:
        return False
    return x86_event in LOCKED_RMW_EVENTS


def tso_fence_ok(ordering: str, x86_event: str) -> bool:
    """x86-64 fence lowering soundness."""
    if ordering == "nonatomic" or ordering not in VALID_ORDERINGS:
        return False
    if ordering == "relaxed":
        return True
    if ordering == "acquire":
        return x86_event in ({"x86_compiler_barrier", "x86_lfence"} | FULL_BARRIER_EVENTS)
    if ordering == "release":
        return x86_event in ({"x86_compiler_barrier", "x86_sfence"} | FULL_BARRIER_EVENTS)
    if ordering == "acq_rel":
        return x86_event in ({"x86_compiler_barrier"} | FULL_BARRIER_EVENTS)
    return x86_event in FULL_BARRIER_EVENTS


@dataclass(frozen=True)
class LlvmMemEvent:
    index: int
    kind: str  # "plain_store" | "plain_load" | "atomic_store" | "atomic_load" | "atomic_rmw" | "cmpxchg" | "fence" | "sys_barrier"
    ordering: str
    failure_ordering: str | None = None
    syncscope: str | None = None
    symbol: str | None = None
    raw: str = ""


@dataclass(frozen=True)
class X86MemEvent:
    index: int
    address: str
    event: str  # one of VALID_X86_EVENTS
    mnemonic: str
    operands: str
    mem_offset: int | None = None
    symbol: str | None = None
    raw: str = ""


def _extract_llvm_function_body(llvm_ir_text: str, function_name: str) -> list[str] | None:
    """Return raw body lines for `define ... @<function_name>(...) { ... }`."""
    escaped = re.escape(function_name)
    header_re = re.compile(rf'^\s*define\b.*@(?:"{escaped}"|{escaped})\s*\(')
    lines = llvm_ir_text.splitlines()
    in_fn = False
    body: list[str] = []
    for line in lines:
        if not in_fn:
            if header_re.match(line):
                in_fn = True
                if "{" in line:
                    after = line.split("{", 1)[1].strip()
                    if after and not after.startswith("}"):
                        body.append(after)
            continue
        if line.startswith("}"):
            return body
        body.append(line)
    return None


_TRAILING_META_OR_ALIGN_RE = re.compile(
    r"(?:\s*,\s*(?:align\s+\d+|![A-Za-z0-9_.$ -]+))+\s*$"
)


def _strip_trailing_align_and_metadata(line: str) -> str:
    """Strip trailing `, align N` and `, !meta !id` clauses from an LLVM IR instruction."""
    cur = line.strip()
    while True:
        nxt = re.sub(r"\s*,\s*(?:align\s+\d+|![A-Za-z0-9_.-]+\s+![A-Za-z0-9_.-]+)\s*$", "", cur)
        if nxt == cur:
            return cur
        cur = nxt


def _check_syncscope(scope: str | None, kind: str, function_name: str, violations: list[str]) -> None:
    """Fail closed on ANY non-system syncscope (singlethread, workgroup, agent, etc.)."""
    if scope not in ALLOWED_CROSS_THREAD_SYNCSCOPES:
        violations.append(
            f"non-system syncscope({scope!r}) on {kind} in @{function_name} "
            "cannot establish cross-thread hardware synchronization"
        )


def extract_llvm_memory_events(
    llvm_ir_text: str,
    function_name: str,
    *,
    barrier_symbols: tuple[str, ...] = DEFAULT_BARRIER_SYMBOLS,
) -> tuple[list[LlvmMemEvent], list[str], list[str]]:
    """Extract LLVM IR memory & synchronization events in program order with anchored parsing.

    Returns `(events, violations, unsupported)`.
    """
    body = _extract_llvm_function_body(llvm_ir_text, function_name)
    if body is None:
        return [], [], [f"LLVM IR function @{function_name} not found"]

    events: list[LlvmMemEvent] = []
    violations: list[str] = []
    unsupported: list[str] = []

    stack_allocas: set[str] = set()
    alloca_re = re.compile(r"^\s*(%[^\s=]+)\s*=\s*alloca\b")
    syncscope_re = re.compile(r'syncscope\("([^"]+)"\)')

    # Strictly anchored at instruction end (after stripping `, align N` and `, !meta !id`)
    # so SSA variable names such as `%release`, `%acquire`, `%seq_cst` can NEVER match!
    _ORD = r"(unordered|monotonic|acquire|release|acq_rel|seq_cst)"
    _SCOPE = r'(?:syncscope\("([^"]+)"\)\s+)?'
    _NO_SCOPE = r"(?:(?!syncscope\().)+?"
    store_atomic_re = re.compile(
        rf"^store\s+atomic\s+(?:volatile\s+)?{_NO_SCOPE},\s*ptr\s+\S+\s+{_SCOPE}{_ORD}$"
    )
    load_atomic_re = re.compile(
        rf"^(?:%[^\s=]+\s*=\s*)?load\s+atomic\s+(?:volatile\s+)?{_NO_SCOPE},\s*ptr\s+\S+\s+{_SCOPE}{_ORD}$"
    )
    rmw_re = re.compile(
        rf"^(?:%[^\s=]+\s*=\s*)?atomicrmw\s+(?:volatile\s+)?\S+\s+ptr\s+\S+,\s*{_NO_SCOPE}\s+{_SCOPE}{_ORD}$"
    )
    cmpxchg_re = re.compile(
        rf"^(?:%[^\s=]+\s*=\s*)?cmpxchg\s+(?:weak\s+)?(?:volatile\s+)?ptr\s+\S+,\s*{_NO_SCOPE},\s*{_NO_SCOPE}\s+{_SCOPE}{_ORD}\s+{_ORD}$"
    )
    fence_re = re.compile(rf"^fence\s+{_SCOPE}{_ORD}$")
    plain_store_re = re.compile(r"^\s*store\s+(?:volatile\s+)?[^,]+,\s*ptr\s+(%[^\s,]+)")
    plain_load_re = re.compile(r"^\s*(?:%[^\s=]+\s*=\s*)?load\s+(?:volatile\s+)?[^,]+,\s*ptr\s+(%[^\s,]+)")
    call_re = re.compile(r'\b(?:call|invoke)\b[^@]*@(?:"([^"]+)"|([^\s(]+))\s*\(')

    for raw_line in body:
        line = raw_line.split(";", 1)[0].strip()
        if not line:
            continue
        if " asm " in f" {line} " or "asm sideeffect" in line:
            unsupported.append(f"unmodeled inline asm in @{function_name}: {line}")
            continue

        m_alloca = alloca_re.match(line)
        if m_alloca:
            stack_allocas.add(m_alloca.group(1))
            continue

        core = _strip_trailing_align_and_metadata(line)

        if re.match(r"^store\s+atomic\b", core):
            m_sa = store_atomic_re.match(core)
            if not m_sa:
                unsupported.append(f"unrecognized store atomic syntax in @{function_name}: {line}")
                continue
            scope, raw_ord = m_sa.group(1), m_sa.group(2)
            _check_syncscope(scope, "store atomic", function_name, violations)
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="atomic_store",
                    ordering=LLVM_ORDER_MAP[raw_ord],
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        if re.match(r"^(?:%[^\s=]+\s*=\s*)?load\s+atomic\b", core):
            m_la = load_atomic_re.match(core)
            if not m_la:
                unsupported.append(f"unrecognized load atomic syntax in @{function_name}: {line}")
                continue
            scope, raw_ord = m_la.group(1), m_la.group(2)
            _check_syncscope(scope, "load atomic", function_name, violations)
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="atomic_load",
                    ordering=LLVM_ORDER_MAP[raw_ord],
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        if re.match(r"^(?:%[^\s=]+\s*=\s*)?atomicrmw\b", core):
            m_rmw = rmw_re.match(core)
            if not m_rmw:
                unsupported.append(f"unrecognized atomicrmw syntax in @{function_name}: {line}")
                continue
            scope, raw_ord = m_rmw.group(1), m_rmw.group(2)
            _check_syncscope(scope, "atomicrmw", function_name, violations)
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="atomic_rmw",
                    ordering=LLVM_ORDER_MAP[raw_ord],
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        if re.match(r"^(?:%[^\s=]+\s*=\s*)?cmpxchg\b", core):
            m_cx = cmpxchg_re.match(core)
            if not m_cx:
                unsupported.append(f"unrecognized cmpxchg syntax in @{function_name}: {line}")
                continue
            scope, succ_ord, fail_ord = m_cx.group(1), m_cx.group(2), m_cx.group(3)
            _check_syncscope(scope, "cmpxchg", function_name, violations)
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="cmpxchg",
                    ordering=LLVM_ORDER_MAP[succ_ord],
                    failure_ordering=LLVM_ORDER_MAP[fail_ord],
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        if re.match(r"^fence\b", core):
            m_fence = fence_re.match(core)
            if not m_fence:
                unsupported.append(f"unrecognized fence syntax in @{function_name}: {line}")
                continue
            scope, raw_ord = m_fence.group(1), m_fence.group(2)
            _check_syncscope(scope, "fence", function_name, violations)
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="fence",
                    ordering=LLVM_ORDER_MAP[raw_ord],
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        # Check barrier calls (e.g., Seastar systemwide_memory_barrier)
        m_call = call_re.search(line)
        if m_call:
            callee = m_call.group(1) or m_call.group(2) or ""
            if any(sym in callee for sym in barrier_symbols):
                events.append(
                    LlvmMemEvent(
                        index=len(events),
                        kind="sys_barrier",
                        ordering="seq_cst",
                        symbol=callee,
                        raw=line,
                    )
                )
                continue

        m_ps = plain_store_re.match(line)
        if m_ps:
            dst_ptr = m_ps.group(1)
            if dst_ptr not in stack_allocas:
                events.append(
                    LlvmMemEvent(
                        index=len(events),
                        kind="plain_store",
                        ordering="nonatomic",
                        raw=line,
                    )
                )
            continue

        m_pl = plain_load_re.match(line)
        if m_pl:
            src_ptr = m_pl.group(1)
            if src_ptr not in stack_allocas:
                events.append(
                    LlvmMemEvent(
                        index=len(events),
                        kind="plain_load",
                        ordering="nonatomic",
                        raw=line,
                    )
                )
            continue

        if syncscope_re.search(line):
            unsupported.append(f"unmodeled syncscope instruction in @{function_name}: {line}")

    return events, violations, unsupported


def _split_att_operands(operands: str) -> list[str]:
    """Split AT&T x86-64 operands on top-level commas (respecting parentheses)."""
    parts: list[str] = []
    depth = 0
    buf: list[str] = []
    for ch in operands:
        if ch == "(":
            depth += 1
            buf.append(ch)
        elif ch == ")":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _is_stack_operand(operand: str) -> bool:
    return "(%rsp)" in operand or "(%rbp)" in operand or "(%rsp," in operand or "(%rbp," in operand


def _parse_att_mem_offset(operand: str) -> int | None:
    """Parse byte displacement from AT&T memory operand (e.g. `0x8(%rdi)` -> 8, `(%rdi)` -> 0)."""
    m = re.match(r"^\s*(-?(?:0x[0-9a-fA-F]+|\d+))?\s*\(", operand)
    if not m:
        return None
    disp = m.group(1)
    if not disp:
        return 0
    try:
        return int(disp, 0)
    except ValueError:
        return None


def extract_x86_memory_events(
    disassembly_text: str,
    function_name: str,
    *,
    barrier_symbols: tuple[str, ...] = DEFAULT_BARRIER_SYMBOLS,
) -> tuple[list[X86MemEvent], list[str]]:
    """Extract x86-64 TSO memory and synchronization events from objdump/llvm-objdump output."""
    sym_header_re = re.compile(rf"^[0-9a-fA-F]+\s+<{re.escape(function_name)}>:\s*$")
    any_sym_re = re.compile(r"^[0-9a-fA-F]+\s+<[^>]+>:\s*$")
    insn_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+([a-zA-Z][a-zA-Z0-9_]*)(?:\s+(.*))?$")
    reloc_re = re.compile(r"^\s*[0-9a-fA-F]+:\s+R_X86_64_\S+\s+([^\s+-]+)")

    lines = disassembly_text.splitlines()
    in_fn = False
    raw_insns: list[tuple[str, str, str, str | None, str]] = []

    pending_lock_addr: str | None = None
    for line in lines:
        if not in_fn:
            if sym_header_re.match(line):
                in_fn = True
            continue
        if line.startswith("Disassembly of section") or any_sym_re.match(line):
            break

        m_rel = reloc_re.match(line)
        if m_rel and raw_insns:
            addr, mnem, ops, _, orig = raw_insns[-1]
            raw_insns[-1] = (addr, mnem, ops, m_rel.group(1), orig)
            continue

        m_in = insn_re.match(line)
        if not m_in:
            continue
        addr = m_in.group(1)
        mnem = m_in.group(2).lower()
        ops = (m_in.group(3) or "").split("#", 1)[0].strip()

        if mnem == "lock" and not ops:
            pending_lock_addr = addr
            continue
        if mnem == "lock" and ops:
            sub = ops.split(None, 1)
            mnem = "lock " + sub[0].lower()
            ops = sub[1].strip() if len(sub) > 1 else ""
        elif pending_lock_addr is not None:
            addr = pending_lock_addr
            mnem = "lock " + mnem
            pending_lock_addr = None

        raw_insns.append((addr, mnem, ops, None, line.strip()))

    if not in_fn:
        return [], [f"x86-64 symbol <{function_name}> not found in disassembly"]

    events: list[X86MemEvent] = []
    for addr, mnem, ops, reloc_sym, raw in raw_insns:
        if mnem == "mfence":
            events.append(X86MemEvent(len(events), addr, "x86_mfence", mnem, ops, None, None, raw))
        elif mnem == "sfence":
            events.append(X86MemEvent(len(events), addr, "x86_sfence", mnem, ops, None, None, raw))
        elif mnem == "lfence":
            events.append(X86MemEvent(len(events), addr, "x86_lfence", mnem, ops, None, None, raw))
        elif mnem.startswith("lock "):
            base = mnem.split(" ", 1)[1]
            parts = _split_att_operands(ops)
            if (
                base in {"orl", "orq", "orb", "orw", "addl", "addq"}
                and len(parts) == 2
                and parts[0] in {"$0x0", "$0"}
                and _is_stack_operand(parts[1])
            ):
                events.append(X86MemEvent(len(events), addr, "x86_lock_or_fence", mnem, ops, None, None, raw))
            else:
                mem_op = next((p for p in parts if "(" in p), "")
                events.append(
                    X86MemEvent(len(events), addr, "x86_lock_rmw", mnem, ops, _parse_att_mem_offset(mem_op), None, raw)
                )
        elif mnem in {"xchg", "xchgb", "xchgw", "xchgl", "xchgq"} and "(" in ops:
            parts = _split_att_operands(ops)
            mem_op = next((p for p in parts if "(" in p), "")
            events.append(
                X86MemEvent(len(events), addr, "x86_xchg", mnem, ops, _parse_att_mem_offset(mem_op), None, raw)
            )
        elif mnem in {"call", "callq", "jmp", "jmpq"}:
            target_sym = reloc_sym
            if target_sym is None:
                m_t = re.search(r"<([^>+]+)", ops)
                if m_t:
                    target_sym = m_t.group(1)
            if target_sym and any(sym in target_sym for sym in barrier_symbols):
                events.append(X86MemEvent(len(events), addr, "x86_sys_barrier", mnem, ops, None, target_sym, raw))
        elif mnem.startswith("mov") and "(" in ops:
            parts = _split_att_operands(ops)
            if len(parts) == 2:
                src, dst = parts
                src_mem = "(" in src and not _is_stack_operand(src)
                dst_mem = "(" in dst and not _is_stack_operand(dst)
                if src_mem and not dst_mem:
                    events.append(
                        X86MemEvent(len(events), addr, "x86_mov_load", mnem, ops, _parse_att_mem_offset(src), None, raw)
                    )
                elif dst_mem and not src_mem:
                    events.append(
                        X86MemEvent(len(events), addr, "x86_mov_store", mnem, ops, _parse_att_mem_offset(dst), None, raw)
                    )

    return events, []


@dataclass(frozen=True)
class PublicationProtocolSpec:
    protocol_id: str
    language: str  # "rust" | "cpp"
    publish_fn: str
    observe_fn: str
    teardown_fn: str
    seqcst_fn: str | None = None
    sys_barrier_fn: str | None = None
    payload_offset: int = 0
    state_offset: int = 8
    required_publish_order: str = "release"
    required_observe_order: str = "acquire"
    required_teardown_order: str = "acq_rel"
    required_teardown_failure_order: str = "acquire"
    require_dekker_sc: bool = True
    barrier_symbols: tuple[str, ...] = DEFAULT_BARRIER_SYMBOLS


@dataclass(frozen=True)
class ExtractedAtomicCheck:
    function_name: str
    role: str
    op_kind: str  # "store" | "load" | "rmw" | "fence"
    required_order: str
    llvm_order: str
    x86_event: str
    x86_fence_event: str = "x86_none"

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "role": self.role,
            "op_kind": self.op_kind,
            "required_order": self.required_order,
            "llvm_order": self.llvm_order,
            "x86_event": self.x86_event,
            "x86_fence_event": self.x86_fence_event,
        }


@dataclass(frozen=True)
class ExtractedMemoryFacts:
    protocol_id: str
    language: str
    checks: tuple[ExtractedAtomicCheck, ...]
    payload_before_pub_ir: bool
    payload_before_pub_x86: bool
    pub_llvm_order: str
    pub_x86_event: str
    pub_x86_fence: str
    obs_llvm_order: str
    obs_x86_event: str
    obs_before_payload_ir: bool
    obs_before_payload_x86: bool
    teardown_synchronized: bool
    teardown_llvm_order: str
    teardown_failure_order: str
    teardown_x86_event: str
    dekker_left_sc_fenced: bool
    dekker_right_sc_fenced: bool
    sys_barrier_observed: bool
    sys_barrier_ordered: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "protocol_id": self.protocol_id,
            "language": self.language,
            "checks": [c.to_dict() for c in self.checks],
            "payload_before_pub_ir": self.payload_before_pub_ir,
            "payload_before_pub_x86": self.payload_before_pub_x86,
            "pub_llvm_order": self.pub_llvm_order,
            "pub_x86_event": self.pub_x86_event,
            "pub_x86_fence": self.pub_x86_fence,
            "obs_llvm_order": self.obs_llvm_order,
            "obs_x86_event": self.obs_x86_event,
            "obs_before_payload_ir": self.obs_before_payload_ir,
            "obs_before_payload_x86": self.obs_before_payload_x86,
            "teardown_synchronized": self.teardown_synchronized,
            "teardown_llvm_order": self.teardown_llvm_order,
            "teardown_failure_order": self.teardown_failure_order,
            "teardown_x86_event": self.teardown_x86_event,
            "dekker_left_sc_fenced": self.dekker_left_sc_fenced,
            "dekker_right_sc_fenced": self.dekker_right_sc_fenced,
            "sys_barrier_observed": self.sys_barrier_observed,
            "sys_barrier_ordered": self.sys_barrier_ordered,
        }


@dataclass(frozen=True)
class MemoryOrderingResult:
    protocol_id: str
    language: str
    status: str  # "proved" | "violated" | "unsupported"
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    dekker_counterexample: dict[str, Any] | None
    extracted_facts: ExtractedMemoryFacts
    fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "protocol_id": self.protocol_id,
            "language": self.language,
            "status": self.status,
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "dekker_counterexample": self.dekker_counterexample,
            "extracted_facts": self.extracted_facts.to_dict(),
            "fingerprint": self.fingerprint,
        }


def compute_memory_result_fingerprint(payload_source: dict[str, Any]) -> str:
    payload = {
        "protocol_id": payload_source.get("protocol_id"),
        "language": payload_source.get("language"),
        "status": payload_source.get("status"),
        "violations": list(payload_source.get("violations") or []),
        "unsupported_constructs": list(payload_source.get("unsupported_constructs") or []),
        "extracted_facts": payload_source.get("extracted_facts"),
    }
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def _weakest_order(orders: list[str], required: str) -> str:
    """Return any order failing `order_ge(o, required)` first, else the first order."""
    if not orders:
        return "nonatomic"
    for o in orders:
        if not order_ge(o, required):
            return o
    return orders[0]


def check_publication_protocol(
    spec: PublicationProtocolSpec,
    llvm_ir_text: str,
    disassembly_text: str,
    *,
    allow_store_load_reordering: bool = False,
) -> MemoryOrderingResult:
    """Verify source -> LLVM IR -> x86-64 TSO memory ordering & publication preservation."""
    violations: list[str] = []
    unsupported: list[str] = []
    checks: list[ExtractedAtomicCheck] = []

    # ------------------------------------------------------------------
    # 1. Publisher: ALL payload plain stores MUST precede ALL >= Release atomic stores
    # ------------------------------------------------------------------
    pub_ir, pub_v, pub_u = extract_llvm_memory_events(
        llvm_ir_text, spec.publish_fn, barrier_symbols=spec.barrier_symbols
    )
    pub_x86, pub_x86_u = extract_x86_memory_events(
        disassembly_text, spec.publish_fn, barrier_symbols=spec.barrier_symbols
    )
    violations.extend(pub_v)
    unsupported.extend(pub_u)
    unsupported.extend(pub_x86_u)

    pub_atomic_stores = [e for e in pub_ir if e.kind == "atomic_store"]
    pub_plain_stores = [e for e in pub_ir if e.kind == "plain_store"]
    pub_llvm_order = _weakest_order(
        [e.ordering for e in pub_atomic_stores], spec.required_publish_order
    )
    # No non-stack plain payload store may appear AFTER the release publication store!
    payload_before_pub_ir = bool(
        pub_plain_stores
        and pub_atomic_stores
        and max(e.index for e in pub_plain_stores) < min(e.index for e in pub_atomic_stores)
    )

    pub_x86_stores = [
        e for e in pub_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"}
    ]
    pub_x86_fences = [e for e in pub_x86 if e.event in STANDALONE_FULL_FENCE_EVENTS]
    payload_stores_x86 = [e for e in pub_x86_stores if e.mem_offset == spec.payload_offset]
    state_stores_x86 = [e for e in pub_x86_stores if e.mem_offset == spec.state_offset]
    if payload_stores_x86 and state_stores_x86:
        payload_before_pub_x86 = max(e.index for e in payload_stores_x86) < min(
            e.index for e in state_stores_x86
        )
        pub_x86_ev = state_stores_x86[-1].event
        pub_store_idx = state_stores_x86[-1].index
    elif state_stores_x86:
        payload_before_pub_x86 = False
        pub_x86_ev = state_stores_x86[-1].event
        pub_store_idx = state_stores_x86[-1].index
    else:
        payload_before_pub_x86 = False
        pub_x86_ev = "x86_none"
        pub_store_idx = -1

    pub_x86_fence = (
        pub_x86_fences[-1].event
        if (pub_x86_fences and pub_store_idx >= 0 and pub_x86_fences[-1].index > pub_store_idx)
        else "x86_none"
    )

    if not pub_atomic_stores:
        violations.append(f"publisher @{spec.publish_fn} missing atomic publication store")
    if not payload_before_pub_ir:
        violations.append(
            f"publisher @{spec.publish_fn} does not write all payload stores strictly before atomic publication in LLVM IR"
        )
    if not payload_before_pub_x86:
        violations.append(
            f"publisher <{spec.publish_fn}> does not emit all payload stores strictly before publication store in x86-64"
        )
    for st in pub_atomic_stores:
        if not order_ge(st.ordering, spec.required_publish_order):
            violations.append(
                f"publisher @{spec.publish_fn} weakens LLVM ordering: got {st.ordering!r}, "
                f"requires >= {spec.required_publish_order!r}"
            )
    if not tso_store_with_fence_ok(spec.required_publish_order, pub_x86_ev, pub_x86_fence):
        violations.append(
            f"publisher <{spec.publish_fn}> x86-64 lowering ({pub_x86_ev}, fence={pub_x86_fence}) "
            f"fails TSO preservation for {spec.required_publish_order!r}"
        )
    if pub_v:
        # Non-system syncscope weakens cross-thread ordering to nonatomic!
        pub_llvm_order = "nonatomic"
    checks.append(
        ExtractedAtomicCheck(
            function_name=spec.publish_fn,
            role="publish",
            op_kind="store",
            required_order=spec.required_publish_order,
            llvm_order=pub_llvm_order,
            x86_event=pub_x86_ev,
            x86_fence_event=pub_x86_fence,
        )
    )

    # ------------------------------------------------------------------
    # 2. Observer: ALL >= Acquire atomic loads MUST precede ALL payload plain loads
    # ------------------------------------------------------------------
    obs_ir, obs_v, obs_u = extract_llvm_memory_events(
        llvm_ir_text, spec.observe_fn, barrier_symbols=spec.barrier_symbols
    )
    obs_x86, obs_x86_u = extract_x86_memory_events(
        disassembly_text, spec.observe_fn, barrier_symbols=spec.barrier_symbols
    )
    violations.extend(obs_v)
    unsupported.extend(obs_u)
    unsupported.extend(obs_x86_u)

    obs_atomic_loads = [e for e in obs_ir if e.kind == "atomic_load"]
    obs_plain_loads = [e for e in obs_ir if e.kind == "plain_load"]
    obs_llvm_order = _weakest_order(
        [e.ordering for e in obs_atomic_loads], spec.required_observe_order
    )
    obs_before_payload_ir = bool(
        obs_atomic_loads
        and obs_plain_loads
        and max(e.index for e in obs_atomic_loads) < min(e.index for e in obs_plain_loads)
    )

    obs_x86_loads = [
        e for e in obs_x86 if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}
    ]
    state_loads_x86 = [e for e in obs_x86_loads if e.mem_offset == spec.state_offset]
    payload_loads_x86 = [e for e in obs_x86_loads if e.mem_offset == spec.payload_offset]
    if state_loads_x86 and payload_loads_x86:
        obs_x86_ev = state_loads_x86[0].event
        obs_before_payload_x86 = max(e.index for e in state_loads_x86) < min(
            e.index for e in payload_loads_x86
        )
    elif state_loads_x86:
        obs_x86_ev = state_loads_x86[0].event
        obs_before_payload_x86 = False
    else:
        obs_x86_ev = "x86_none"
        obs_before_payload_x86 = False

    if not obs_atomic_loads:
        violations.append(f"observer @{spec.observe_fn} missing atomic acquire load")
    if not obs_before_payload_ir:
        violations.append(f"observer @{spec.observe_fn} reads payload before atomic state load in LLVM IR")
    if not obs_before_payload_x86:
        violations.append(f"observer <{spec.observe_fn}> loads payload before atomic state load in x86-64")
    for ld in obs_atomic_loads:
        if not order_ge(ld.ordering, spec.required_observe_order):
            violations.append(
                f"observer @{spec.observe_fn} weakens LLVM ordering: got {ld.ordering!r}, "
                f"requires >= {spec.required_observe_order!r}"
            )
    if not tso_load_ok(spec.required_observe_order, obs_x86_ev):
        violations.append(
            f"observer <{spec.observe_fn}> x86-64 lowering ({obs_x86_ev}) "
            f"fails TSO preservation for {spec.required_observe_order!r}"
        )
    if obs_v:
        obs_llvm_order = "nonatomic"
    checks.append(
        ExtractedAtomicCheck(
            function_name=spec.observe_fn,
            role="observe",
            op_kind="load",
            required_order=spec.required_observe_order,
            llvm_order=obs_llvm_order,
            x86_event=obs_x86_ev,
        )
    )

    # ------------------------------------------------------------------
    # 3. Competing publication & teardown synchronization (success + failure orderings!)
    # ------------------------------------------------------------------
    td_ir, td_v, td_u = extract_llvm_memory_events(
        llvm_ir_text, spec.teardown_fn, barrier_symbols=spec.barrier_symbols
    )
    td_x86, td_x86_u = extract_x86_memory_events(
        disassembly_text, spec.teardown_fn, barrier_symbols=spec.barrier_symbols
    )
    violations.extend(td_v)
    unsupported.extend(td_u)
    unsupported.extend(td_x86_u)

    td_rmws = [e for e in td_ir if e.kind in {"cmpxchg", "atomic_rmw"}]
    td_llvm_order = _weakest_order([e.ordering for e in td_rmws], spec.required_teardown_order)
    td_cmpxchgs = [e for e in td_rmws if e.kind == "cmpxchg"]
    td_fail_order = (
        _weakest_order(
            [e.failure_ordering or "nonatomic" for e in td_cmpxchgs],
            spec.required_teardown_failure_order,
        )
        if td_cmpxchgs
        else td_llvm_order
    )
    td_x86_locked = [e for e in td_x86 if e.event in LOCKED_RMW_EVENTS]
    td_x86_ev = td_x86_locked[0].event if td_x86_locked else (td_x86[0].event if td_x86 else "x86_none")

    if not td_rmws:
        violations.append(
            f"teardown @{spec.teardown_fn} lacks synchronized atomic RMW/CAS against competing publication"
        )
    for rmw in td_rmws:
        if not order_ge(rmw.ordering, spec.required_teardown_order):
            violations.append(
                f"teardown @{spec.teardown_fn} weakens RMW ordering to {rmw.ordering!r} "
                f"(requires >= {spec.required_teardown_order!r}) — competing publication/teardown race admitted"
            )
        if rmw.kind == "cmpxchg":
            f_ord = rmw.failure_ordering or "nonatomic"
            if not order_ge(f_ord, spec.required_teardown_failure_order):
                violations.append(
                    f"teardown @{spec.teardown_fn} weakens cmpxchg failure ordering to {f_ord!r} "
                    f"(requires >= {spec.required_teardown_failure_order!r})"
                )
    if not tso_rmw_ok(spec.required_teardown_order, td_x86_ev):
        violations.append(
            f"teardown <{spec.teardown_fn}> x86-64 lowering ({td_x86_ev}) omits LOCK/XCHG barrier"
        )
    if td_v:
        td_llvm_order = "nonatomic"
        td_fail_order = "nonatomic"
    teardown_synchronized = bool(
        td_rmws
        and not td_v
        and order_ge(td_llvm_order, spec.required_teardown_order)
        and order_ge(td_fail_order, spec.required_teardown_failure_order)
        and tso_rmw_ok(spec.required_teardown_order, td_x86_ev)
    )
    checks.append(
        ExtractedAtomicCheck(
            function_name=spec.teardown_fn,
            role="teardown",
            op_kind="rmw",
            required_order=spec.required_teardown_order,
            llvm_order=td_llvm_order,
            x86_event=td_x86_ev,
        )
    )
    if td_cmpxchgs:
        checks.append(
            ExtractedAtomicCheck(
                function_name=spec.teardown_fn,
                role="teardown_failure_order",
                op_kind="rmw",
                required_order=spec.required_teardown_failure_order,
                llvm_order=td_fail_order,
                x86_event=td_x86_ev,
            )
        )

    # ------------------------------------------------------------------
    # 4. SeqCst store + fence + load with STRICT IR & x86-64 event ordering!
    # ------------------------------------------------------------------
    dekker_left_sc = False
    dekker_right_sc = False
    dekker_ce: dict[str, Any] | None = None
    if spec.seqcst_fn is not None:
        sc_ir, sc_v, sc_u = extract_llvm_memory_events(
            llvm_ir_text, spec.seqcst_fn, barrier_symbols=spec.barrier_symbols
        )
        sc_x86, sc_x86_u = extract_x86_memory_events(
            disassembly_text, spec.seqcst_fn, barrier_symbols=spec.barrier_symbols
        )
        violations.extend(sc_v)
        unsupported.extend(sc_u)
        unsupported.extend(sc_x86_u)

        sc_plain_stores = [e for e in sc_ir if e.kind == "plain_store"]
        sc_stores = [e for e in sc_ir if e.kind == "atomic_store"]
        sc_fences = [e for e in sc_ir if e.kind in {"fence", "sys_barrier"}]
        sc_loads = [e for e in sc_ir if e.kind == "atomic_load"]

        sc_store_ord = _weakest_order([e.ordering for e in sc_stores], "seq_cst")
        sc_fence_ord = _weakest_order([e.ordering for e in sc_fences], "seq_cst")
        sc_load_ord = _weakest_order([e.ordering for e in sc_loads], "seq_cst")
        if sc_v:
            sc_store_ord = "nonatomic"
            sc_fence_ord = "nonatomic"
            sc_load_ord = "nonatomic"

        # Strict LLVM IR ordering: payload_store < seq_cst store < seq_cst fence < seq_cst load
        ir_payload_before_store = bool(
            sc_plain_stores and sc_stores and max(e.index for e in sc_plain_stores) < min(e.index for e in sc_stores)
        )
        ir_store_before_fence_before_load = bool(
            sc_stores
            and sc_fences
            and sc_loads
            and max(e.index for e in sc_stores) < min(e.index for e in sc_fences)
            and max(e.index for e in sc_fences) < min(e.index for e in sc_loads)
        )
        if not ir_payload_before_store:
            violations.append(
                f"seq_cst IR in @{spec.seqcst_fn} does not order payload store before seq_cst store"
            )
        if not ir_store_before_fence_before_load:
            violations.append(
                f"seq_cst IR in @{spec.seqcst_fn} does not strictly order store < fence < load"
            )

        # Strict x86-64 ordering:
        #   payload_store (offset 0) < state_store (offset 8) < peer_load
        #   AND either state_store itself is locked (`x86_xchg`/`x86_lock_rmw`)
        #   OR a full hardware fence (`mfence`/`lock or`/`sys_barrier`) occurs STRICTLY BETWEEN
        #   state_store and peer_load!
        sc_x86_payload_stores = [
            e for e in sc_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"} and e.mem_offset == spec.payload_offset
        ]
        sc_x86_state_stores = [
            e for e in sc_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"} and e.mem_offset == spec.state_offset
        ]
        sc_x86_loads = [e for e in sc_x86 if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}]
        sc_x86_peer_loads = [e for e in sc_x86_loads if e.event == "x86_mov_load"] or sc_x86_loads

        sc_state_store = sc_x86_state_stores[-1] if sc_x86_state_stores else None
        sc_peer_load = sc_x86_peer_loads[0] if sc_x86_peer_loads else None

        sc_x86_store_ev = sc_state_store.event if sc_state_store else "x86_none"
        sc_x86_load_ev = sc_peer_load.event if sc_peer_load else "x86_none"

        max_state_store_idx = max((e.index for e in sc_x86_state_stores), default=-1)
        min_peer_load_idx = min((e.index for e in sc_x86_peer_loads), default=-1)

        x86_payload_before_store = bool(
            sc_x86_payload_stores
            and sc_x86_state_stores
            and max(e.index for e in sc_x86_payload_stores) < min(e.index for e in sc_x86_state_stores)
        )
        # EVERY peer load must occur strictly AFTER EVERY state store (rejecting early peer load!)
        x86_store_before_load = bool(
            sc_x86_state_stores
            and sc_x86_peer_loads
            and max_state_store_idx < min_peer_load_idx
        )
        # Only fences STRICTLY BETWEEN max(state_stores) and min(peer_loads) count!
        between_fences = (
            [
                e
                for e in sc_x86
                if e.event in STANDALONE_FULL_FENCE_EVENTS
                and max_state_store_idx < e.index < min_peer_load_idx
            ]
            if x86_store_before_load
            else []
        )
        sc_x86_fence_ev = between_fences[0].event if between_fences else "x86_none"

        barrier_between_store_and_load = bool(
            x86_store_before_load
            and all(e.event in LOCKED_RMW_EVENTS for e in sc_x86_state_stores)
            or (x86_store_before_load and bool(between_fences))
        )

        if not x86_payload_before_store:
            violations.append(
                f"seq_cst x86-64 in <{spec.seqcst_fn}> does not emit payload store before state store"
            )
        if not x86_store_before_load:
            violations.append(
                f"seq_cst x86-64 in <{spec.seqcst_fn}> does not emit state store before opposite load"
            )
        if not order_ge(sc_store_ord, "seq_cst"):
            violations.append(f"seq_cst store in @{spec.seqcst_fn} weakened to {sc_store_ord!r}")
        if not tso_store_with_fence_ok("seq_cst", sc_x86_store_ev, sc_x86_fence_ev):
            violations.append(
                f"seq_cst store in <{spec.seqcst_fn}> lowered to ({sc_x86_store_ev}, between_fence={sc_x86_fence_ev}) "
                "without XCHG/LOCK or trailing MFENCE between store and load"
            )
        if not order_ge(sc_fence_ord, "seq_cst"):
            violations.append(f"seq_cst fence in @{spec.seqcst_fn} missing or weakened to {sc_fence_ord!r}")
        if not tso_fence_ok("seq_cst", sc_x86_fence_ev):
            violations.append(
                f"seq_cst fence in <{spec.seqcst_fn}> missing hardware full barrier strictly between store and load "
                f"(got {sc_x86_fence_ev!r})"
            )
        if not order_ge(sc_load_ord, "seq_cst"):
            violations.append(f"seq_cst load in @{spec.seqcst_fn} weakened to {sc_load_ord!r}")
        if not tso_load_ok("seq_cst", sc_x86_load_ev):
            violations.append(f"seq_cst load in <{spec.seqcst_fn}> invalid x86 lowering ({sc_x86_load_ev})")
        if not barrier_between_store_and_load:
            violations.append(
                f"<{spec.seqcst_fn}> lacks full hardware barrier strictly between store and opposite-location load"
            )

        checks.extend([
            ExtractedAtomicCheck(
                spec.seqcst_fn,
                "seqcst_store",
                "store",
                "seq_cst",
                sc_store_ord if (ir_payload_before_store and x86_payload_before_store) else "nonatomic",
                sc_x86_store_ev if x86_store_before_load else "x86_none",
                sc_x86_fence_ev,
            ),
            ExtractedAtomicCheck(
                spec.seqcst_fn,
                "seqcst_fence",
                "fence",
                "seq_cst",
                sc_fence_ord if ir_store_before_fence_before_load else "nonatomic",
                sc_x86_fence_ev,
            ),
            ExtractedAtomicCheck(
                spec.seqcst_fn,
                "seqcst_load",
                "load",
                "seq_cst",
                sc_load_ord if ir_store_before_fence_before_load else "nonatomic",
                sc_x86_load_ev if x86_store_before_load else "x86_none",
            ),
        ])

        sc_side_ok = (
            not sc_v
            and ir_payload_before_store
            and ir_store_before_fence_before_load
            and x86_payload_before_store
            and x86_store_before_load
            and order_ge(sc_store_ord, "seq_cst")
            and tso_store_with_fence_ok("seq_cst", sc_x86_store_ev, sc_x86_fence_ev)
            and order_ge(sc_fence_ord, "seq_cst")
            and tso_fence_ok("seq_cst", sc_x86_fence_ev)
            and barrier_between_store_and_load
            and not allow_store_load_reordering
        )
        dekker_left_sc = sc_side_ok
        dekker_right_sc = sc_side_ok
        if spec.require_dekker_sc and not (dekker_left_sc and dekker_right_sc):
            dekker_ce = {
                "left_observes": False,
                "right_observes": False,
                "reason": "store-load reordering admitted under x86-64 TSO without full SC barriers strictly between store and load",
            }
            violations.append(
                "Dekker store-buffering counterexample admitted: both sides observe stale zero "
                "(left_observes=False, right_observes=False)"
            )

    # ------------------------------------------------------------------
    # 5. Seastar systemwide_memory_barrier: STRICT IR & x86-64 event ordering!
    #    payload_store < release_store < systemwide_memory_barrier < acquire_load
    # ------------------------------------------------------------------
    sys_barrier_observed = False
    sys_barrier_ordered = True
    if spec.sys_barrier_fn is not None:
        sb_ir, sb_v, sb_u = extract_llvm_memory_events(
            llvm_ir_text, spec.sys_barrier_fn, barrier_symbols=spec.barrier_symbols
        )
        sb_x86, sb_x86_u = extract_x86_memory_events(
            disassembly_text, spec.sys_barrier_fn, barrier_symbols=spec.barrier_symbols
        )
        violations.extend(sb_v)
        unsupported.extend(sb_u)
        unsupported.extend(sb_x86_u)

        sb_plain = [e for e in sb_ir if e.kind == "plain_store"]
        sb_astores = [e for e in sb_ir if e.kind == "atomic_store"]
        sb_barriers = [e for e in sb_ir if e.kind == "sys_barrier"]
        sb_aloads = [e for e in sb_ir if e.kind == "atomic_load"]

        sb_store_ord = _weakest_order([e.ordering for e in sb_astores], "release")
        sb_load_ord = _weakest_order([e.ordering for e in sb_aloads], "acquire")

        ir_sb_ordered = bool(
            sb_plain
            and sb_astores
            and sb_barriers
            and sb_aloads
            and max(e.index for e in sb_plain) < min(e.index for e in sb_astores)
            and max(e.index for e in sb_astores) < min(e.index for e in sb_barriers)
            and max(e.index for e in sb_barriers) < min(e.index for e in sb_aloads)
            and order_ge(sb_store_ord, "release")
            and order_ge(sb_load_ord, "acquire")
            and not sb_v
        )

        sb_x86_payload = [
            e for e in sb_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"} and e.mem_offset == spec.payload_offset
        ]
        sb_x86_state = [
            e for e in sb_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"} and e.mem_offset == spec.state_offset
        ]
        sb_x86_barriers = [e for e in sb_x86 if e.event == "x86_sys_barrier"]
        sb_x86_loads = [e for e in sb_x86 if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}]

        x86_sb_ordered = bool(
            sb_x86_payload
            and sb_x86_state
            and sb_x86_barriers
            and sb_x86_loads
            and max(e.index for e in sb_x86_payload) < min(e.index for e in sb_x86_state)
            and max(e.index for e in sb_x86_state) < min(e.index for e in sb_x86_barriers)
            and max(e.index for e in sb_x86_barriers) < min(e.index for e in sb_x86_loads)
        )

        sys_barrier_observed = bool(sb_barriers and sb_x86_barriers)
        sys_barrier_ordered = ir_sb_ordered and x86_sb_ordered

        if not sys_barrier_observed:
            violations.append(
                f"Seastar barrier function @{spec.sys_barrier_fn} missing systemwide_memory_barrier "
                f"(ir={bool(sb_barriers)}, x86={bool(sb_x86_barriers)})"
            )
        elif not sys_barrier_ordered:
            violations.append(
                f"Seastar barrier function @{spec.sys_barrier_fn} violates strict "
                f"payload_store < release_store < systemwide_memory_barrier < acquire_load order "
                f"(ir_ordered={ir_sb_ordered}, x86_ordered={x86_sb_ordered})"
            )

        checks.append(
            ExtractedAtomicCheck(
                spec.sys_barrier_fn,
                "sys_barrier",
                "fence",
                "seq_cst",
                "seq_cst" if (sys_barrier_observed and ir_sb_ordered) else "nonatomic",
                "x86_sys_barrier" if (sys_barrier_observed and x86_sb_ordered) else "x86_none",
            )
        )

    facts = ExtractedMemoryFacts(
        protocol_id=spec.protocol_id,
        language=spec.language,
        checks=tuple(checks),
        payload_before_pub_ir=payload_before_pub_ir,
        payload_before_pub_x86=payload_before_pub_x86,
        pub_llvm_order=pub_llvm_order,
        pub_x86_event=pub_x86_ev,
        pub_x86_fence=pub_x86_fence,
        obs_llvm_order=obs_llvm_order,
        obs_x86_event=obs_x86_ev,
        obs_before_payload_ir=obs_before_payload_ir,
        obs_before_payload_x86=obs_before_payload_x86,
        teardown_synchronized=teardown_synchronized,
        teardown_llvm_order=td_llvm_order,
        teardown_failure_order=td_fail_order,
        teardown_x86_event=td_x86_ev,
        dekker_left_sc_fenced=dekker_left_sc,
        dekker_right_sc_fenced=dekker_right_sc,
        sys_barrier_observed=sys_barrier_observed,
        sys_barrier_ordered=sys_barrier_ordered,
    )

    if violations:
        status = "violated"
    elif unsupported:
        status = "unsupported"
    else:
        status = "proved"

    fp_payload = {
        "protocol_id": spec.protocol_id,
        "language": spec.language,
        "status": status,
        "violations": violations,
        "unsupported_constructs": unsupported,
        "extracted_facts": facts.to_dict(),
    }
    return MemoryOrderingResult(
        protocol_id=spec.protocol_id,
        language=spec.language,
        status=status,
        violations=tuple(violations),
        unsupported_constructs=tuple(unsupported),
        dekker_counterexample=dekker_ce,
        extracted_facts=facts,
        fingerprint=compute_memory_result_fingerprint(fp_payload),
    )


def rust_stream_protocol_spec() -> PublicationProtocolSpec:
    """Built-in specification for Rust driver stream publication/observation/teardown."""
    return PublicationProtocolSpec(
        protocol_id="rust-stream-publication-tso",
        language="rust",
        publish_fn="rust_stream_publish",
        observe_fn="rust_stream_observe",
        teardown_fn="rust_stream_teardown_cas",
        seqcst_fn="rust_stream_seqcst_publish",
        sys_barrier_fn=None,
        payload_offset=0,
        state_offset=8,
        required_publish_order="release",
        required_observe_order="acquire",
        required_teardown_order="acq_rel",
        required_teardown_failure_order="acquire",
        require_dekker_sc=True,
    )


def cpp_seastar_protocol_spec() -> PublicationProtocolSpec:
    """Built-in specification for C++/Seastar std::atomic & systemwide_memory_barrier."""
    return PublicationProtocolSpec(
        protocol_id="cpp-seastar-publication-tso",
        language="cpp",
        publish_fn="cpp_seastar_publish",
        observe_fn="cpp_seastar_observe",
        teardown_fn="cpp_seastar_teardown_cas",
        seqcst_fn="cpp_seastar_seqcst_publish",
        sys_barrier_fn="cpp_seastar_sys_barrier_publish",
        payload_offset=0,
        state_offset=8,
        required_publish_order="release",
        required_observe_order="acquire",
        required_teardown_order="acq_rel",
        required_teardown_failure_order="acquire",
        require_dekker_sc=True,
    )
