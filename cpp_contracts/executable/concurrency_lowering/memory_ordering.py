"""Memory ordering & x86-64 TSO synchronization lowering verification (#205).

Extracts real LLVM IR atomic operations (`load atomic`, `store atomic`,
`atomicrmw`, `cmpxchg`, `fence`, barrier calls) AND real x86-64 machine-code
memory/sync events (`mov` load/store, `xchg`, `lock` RMW, `mfence`,
`lock orl $0, offset(%rsp)`, `sfence`, `lfence`, `systemwide_memory_barrier`),
checks cross-level TSO lowering preservation, happens-before publication order,
competing publication/teardown synchronization, and two-location SC Dekker
store-buffer exclusion.
"""

from __future__ import annotations

from dataclasses import dataclass, field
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
    # seq_cst fence REQUIRES a full hardware barrier (mfence / lock or / sys_barrier)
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
    header_re = re.compile(
        rf'^\s*define\b.*@(?:"{escaped}"|{escaped})\s*\('
    )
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


def extract_llvm_memory_events(
    llvm_ir_text: str,
    function_name: str,
    *,
    barrier_symbols: tuple[str, ...] = DEFAULT_BARRIER_SYMBOLS,
) -> tuple[list[LlvmMemEvent], list[str], list[str]]:
    """Extract LLVM IR memory & synchronization events in program order.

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
    store_atomic_re = re.compile(
        r"^\s*store\s+atomic\s+(?:volatile\s+)?.*?(?:syncscope\(\"([^\"]+)\"\)\s+)?(unordered|monotonic|release|seq_cst|acquire|acq_rel)\b"
    )
    load_atomic_re = re.compile(
        r"^\s*(?:%[^\s=]+\s*=\s*)?load\s+atomic\s+(?:volatile\s+)?.*?(?:syncscope\(\"([^\"]+)\"\)\s+)?(unordered|monotonic|acquire|seq_cst|release|acq_rel)\b"
    )
    rmw_re = re.compile(
        r"^\s*(?:%[^\s=]+\s*=\s*)?atomicrmw\s+(?:volatile\s+)?\S+\s+.*?(?:syncscope\(\"([^\"]+)\"\)\s+)?(unordered|monotonic|acquire|release|acq_rel|seq_cst)\b"
    )
    cmpxchg_re = re.compile(
        r"^\s*(?:%[^\s=]+\s*=\s*)?cmpxchg\s+(?:weak\s+)?(?:volatile\s+)?.*?(?:syncscope\(\"([^\"]+)\"\)\s+)?(unordered|monotonic|acquire|release|acq_rel|seq_cst)\s+(unordered|monotonic|acquire|release|acq_rel|seq_cst)\b"
    )
    fence_re = re.compile(
        r"^\s*fence\s+(?:syncscope\(\"([^\"]+)\"\)\s+)?(unordered|monotonic|acquire|release|acq_rel|seq_cst)\b"
    )
    plain_store_re = re.compile(r"^\s*store\s+(?:volatile\s+)?[^,]+,\s*ptr\s+(%[^\s,]+)")
    plain_load_re = re.compile(r"^\s*(?:%[^\s=]+\s*=\s*)?load\s+(?:volatile\s+)?[^,]+,\s*ptr\s+(%[^\s,]+)")
    call_re = re.compile(r"\b(?:call|invoke)\b[^@]*@(?:\"([^\"]+)\"|([^\s(]+))\s*\(")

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

        m_sa = store_atomic_re.match(line)
        if m_sa:
            scope, raw_ord = m_sa.group(1), m_sa.group(2)
            if scope == "singlethread":
                violations.append(
                    f"singlethread syncscope atomic store in @{function_name} cannot synchronize across threads"
                )
            ord_norm = LLVM_ORDER_MAP[raw_ord]
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="atomic_store",
                    ordering=ord_norm,
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        m_la = load_atomic_re.match(line)
        if m_la:
            scope, raw_ord = m_la.group(1), m_la.group(2)
            if scope == "singlethread":
                violations.append(
                    f"singlethread syncscope atomic load in @{function_name} cannot synchronize across threads"
                )
            ord_norm = LLVM_ORDER_MAP[raw_ord]
            events.append(
                LlvmMemEvent(
                    index=len(events),
                    kind="atomic_load",
                    ordering=ord_norm,
                    syncscope=scope,
                    raw=line,
                )
            )
            continue

        m_rmw = rmw_re.match(line)
        if m_rmw:
            scope, raw_ord = m_rmw.group(1), m_rmw.group(2)
            if scope == "singlethread":
                violations.append(
                    f"singlethread syncscope atomicrmw in @{function_name} cannot synchronize across threads"
                )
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

        m_cx = cmpxchg_re.match(line)
        if m_cx:
            scope, succ_ord, fail_ord = m_cx.group(1), m_cx.group(2), m_cx.group(3)
            if scope == "singlethread":
                violations.append(
                    f"singlethread syncscope cmpxchg in @{function_name} cannot synchronize across threads"
                )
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

        m_fence = fence_re.match(line)
        if m_fence:
            scope, raw_ord = m_fence.group(1), m_fence.group(2)
            if scope == "singlethread":
                violations.append(
                    f"singlethread syncscope fence in @{function_name} provides no cross-thread hardware barrier"
                )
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

        # Reject unrecognized atomic/fence syntax fail-closed
        if re.match(r"^\s*(?:%[^\s=]+\s*=\s*)?(?:load\s+atomic|store\s+atomic|atomicrmw|cmpxchg|fence)\b", line):
            unsupported.append(f"unrecognized atomic/fence instruction in @{function_name}: {line}")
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
    # Each entry: (addr, mnemonic, operands, reloc_sym, raw_line)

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
            # LLVM emits `lock orl $0x0, -0x40(%rsp)` (or `lock addl $0x0, ...(%rsp)`) as SC fence!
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
    require_dekker_sc: bool = True
    barrier_symbols: tuple[str, ...] = DEFAULT_BARRIER_SYMBOLS


@dataclass(frozen=True)
class ExtractedAtomicCheck:
    function_name: str
    role: str  # "publish" | "observe" | "teardown" | "seqcst_store" | "seqcst_fence" | "seqcst_load" | "sys_barrier"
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
    teardown_x86_event: str
    dekker_left_sc_fenced: bool
    dekker_right_sc_fenced: bool
    sys_barrier_observed: bool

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
            "teardown_x86_event": self.teardown_x86_event,
            "dekker_left_sc_fenced": self.dekker_left_sc_fenced,
            "dekker_right_sc_fenced": self.dekker_right_sc_fenced,
            "sys_barrier_observed": self.sys_barrier_observed,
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


def _digest(payload: dict[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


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

    # 1. Publisher function: payload write MUST precede >= Release atomic store in BOTH IR and x86-64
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
    pub_llvm_order = pub_atomic_stores[0].ordering if pub_atomic_stores else "nonatomic"
    payload_before_pub_ir = bool(
        pub_plain_stores and pub_atomic_stores and pub_plain_stores[0].index < pub_atomic_stores[0].index
    )

    pub_x86_stores = [
        e for e in pub_x86 if e.event in {"x86_mov_store", "x86_xchg", "x86_lock_rmw"}
    ]
    pub_x86_fences = [e for e in pub_x86 if e.event in FULL_BARRIER_EVENTS and e.event not in LOCKED_RMW_EVENTS]
    payload_store_x86 = next((e for e in pub_x86_stores if e.mem_offset == spec.payload_offset), None)
    state_store_x86 = next((e for e in pub_x86_stores if e.mem_offset == spec.state_offset), None)
    if payload_store_x86 is not None and state_store_x86 is not None:
        payload_before_pub_x86 = payload_store_x86.index < state_store_x86.index
        pub_x86_ev = state_store_x86.event
        pub_store_idx = state_store_x86.index
    elif len(pub_x86_stores) == 1:
        payload_before_pub_x86 = False
        pub_x86_ev = pub_x86_stores[0].event
        pub_store_idx = pub_x86_stores[0].index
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
        violations.append(f"publisher @{spec.publish_fn} does not write payload before atomic publication in LLVM IR")
    if not payload_before_pub_x86:
        violations.append(f"publisher <{spec.publish_fn}> does not emit payload store before publication store in x86-64")
    if not order_ge(pub_llvm_order, spec.required_publish_order):
        violations.append(
            f"publisher @{spec.publish_fn} weakens LLVM ordering: got {pub_llvm_order!r}, "
            f"requires >= {spec.required_publish_order!r}"
        )
    if not tso_store_with_fence_ok(spec.required_publish_order, pub_x86_ev, pub_x86_fence):
        violations.append(
            f"publisher <{spec.publish_fn}> x86-64 lowering ({pub_x86_ev}, fence={pub_x86_fence}) "
            f"fails TSO preservation for {spec.required_publish_order!r}"
        )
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

    # 2. Observer function: >= Acquire atomic load MUST precede payload read in BOTH IR and x86-64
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
    obs_llvm_order = obs_atomic_loads[0].ordering if obs_atomic_loads else "nonatomic"
    obs_before_payload_ir = bool(
        obs_atomic_loads and obs_plain_loads and obs_atomic_loads[0].index < obs_plain_loads[0].index
    )

    obs_x86_loads = [
        e for e in obs_x86 if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}
    ]
    state_load_x86 = next((e for e in obs_x86_loads if e.mem_offset == spec.state_offset), None)
    payload_load_x86 = next((e for e in obs_x86_loads if e.mem_offset == spec.payload_offset), None)
    if state_load_x86 is not None and payload_load_x86 is not None:
        obs_x86_ev = state_load_x86.event
        obs_before_payload_x86 = state_load_x86.index < payload_load_x86.index
    elif state_load_x86 is not None:
        obs_x86_ev = state_load_x86.event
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
    if not order_ge(obs_llvm_order, spec.required_observe_order):
        violations.append(
            f"observer @{spec.observe_fn} weakens LLVM ordering: got {obs_llvm_order!r}, "
            f"requires >= {spec.required_observe_order!r}"
        )
    if not tso_load_ok(spec.required_observe_order, obs_x86_ev):
        violations.append(
            f"observer <{spec.observe_fn}> x86-64 lowering ({obs_x86_ev}) "
            f"fails TSO preservation for {spec.required_observe_order!r}"
        )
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

    # 3. Competing publication & teardown synchronization (cmpxchg / atomicrmw >= AcqRel + locked x86)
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
    td_llvm_order = td_rmws[0].ordering if td_rmws else "nonatomic"
    td_x86_locked = [e for e in td_x86 if e.event in LOCKED_RMW_EVENTS]
    td_x86_ev = td_x86_locked[0].event if td_x86_locked else (td_x86[0].event if td_x86 else "x86_none")
    teardown_synchronized = bool(
        td_rmws
        and order_ge(td_llvm_order, spec.required_teardown_order)
        and tso_rmw_ok(spec.required_teardown_order, td_x86_ev)
    )
    if not td_rmws:
        violations.append(
            f"teardown @{spec.teardown_fn} lacks synchronized atomic RMW/CAS against competing publication"
        )
    elif not order_ge(td_llvm_order, spec.required_teardown_order):
        violations.append(
            f"teardown @{spec.teardown_fn} weakens RMW ordering to {td_llvm_order!r} "
            f"(requires >= {spec.required_teardown_order!r}) — competing publication/teardown race admitted"
        )
    if not tso_rmw_ok(spec.required_teardown_order, td_x86_ev):
        violations.append(
            f"teardown <{spec.teardown_fn}> x86-64 lowering ({td_x86_ev}) omits LOCK/XCHG barrier"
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

    # 4. SeqCst store + fence + load & Dekker store-buffer exclusion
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

        sc_stores = [e for e in sc_ir if e.kind == "atomic_store"]
        sc_fences = [e for e in sc_ir if e.kind in {"fence", "sys_barrier"}]
        sc_loads = [e for e in sc_ir if e.kind == "atomic_load"]

        sc_store_ord = sc_stores[0].ordering if sc_stores else "nonatomic"
        sc_fence_ord = sc_fences[0].ordering if sc_fences else "nonatomic"
        sc_load_ord = sc_loads[0].ordering if sc_loads else "nonatomic"

        sc_x86_store_ev = next(
            (e.event for e in sc_x86 if e.event in LOCKED_RMW_EVENTS),
            next((e.event for e in sc_x86 if e.event == "x86_mov_store"), "x86_none"),
        )
        sc_x86_fence_ev = next(
            (e.event for e in sc_x86 if e.event in {"x86_mfence", "x86_lock_or_fence", "x86_sys_barrier"}),
            next((e.event for e in sc_x86 if e.event in {"x86_sfence", "x86_lfence"}), "x86_none"),
        )
        sc_x86_load_ev = next(
            (e.event for e in reversed(sc_x86) if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}),
            "x86_none",
        )

        # Verify store-load separation in x86-64: a full barrier (locked store OR fence) must precede the load
        load_idx = next(
            (e.index for e in reversed(sc_x86) if e.event in {"x86_mov_load", "x86_xchg", "x86_lock_rmw"}),
            -1,
        )
        barrier_before_load = any(
            e.event in FULL_BARRIER_EVENTS and e.index < load_idx for e in sc_x86
        )

        if not order_ge(sc_store_ord, "seq_cst"):
            violations.append(f"seq_cst store in @{spec.seqcst_fn} weakened to {sc_store_ord!r}")
        if not tso_store_with_fence_ok("seq_cst", sc_x86_store_ev, sc_x86_fence_ev):
            violations.append(
                f"seq_cst store in <{spec.seqcst_fn}> lowered to ({sc_x86_store_ev}, fence={sc_x86_fence_ev}) "
                "without XCHG/LOCK/MFENCE"
            )
        if not order_ge(sc_fence_ord, "seq_cst"):
            violations.append(f"seq_cst fence in @{spec.seqcst_fn} missing or weakened to {sc_fence_ord!r}")
        if not tso_fence_ok("seq_cst", sc_x86_fence_ev):
            violations.append(
                f"seq_cst fence in <{spec.seqcst_fn}> missing hardware full barrier (got {sc_x86_fence_ev!r})"
            )
        if not order_ge(sc_load_ord, "seq_cst"):
            violations.append(f"seq_cst load in @{spec.seqcst_fn} weakened to {sc_load_ord!r}")
        if not tso_load_ok("seq_cst", sc_x86_load_ev):
            violations.append(f"seq_cst load in <{spec.seqcst_fn}> invalid x86 lowering ({sc_x86_load_ev})")
        if not barrier_before_load:
            violations.append(
                f"<{spec.seqcst_fn}> lacks full hardware barrier between store and opposite-location load"
            )

        checks.extend([
            ExtractedAtomicCheck(
                spec.seqcst_fn, "seqcst_store", "store", "seq_cst", sc_store_ord, sc_x86_store_ev, sc_x86_fence_ev
            ),
            ExtractedAtomicCheck(
                spec.seqcst_fn, "seqcst_fence", "fence", "seq_cst", sc_fence_ord, sc_x86_fence_ev
            ),
            ExtractedAtomicCheck(
                spec.seqcst_fn, "seqcst_load", "load", "seq_cst", sc_load_ord, sc_x86_load_ev
            ),
        ])

        sc_side_ok = (
            order_ge(sc_store_ord, "seq_cst")
            and tso_store_with_fence_ok("seq_cst", sc_x86_store_ev, sc_x86_fence_ev)
            and order_ge(sc_fence_ord, "seq_cst")
            and tso_fence_ok("seq_cst", sc_x86_fence_ev)
            and barrier_before_load
            and not allow_store_load_reordering
        )
        dekker_left_sc = sc_side_ok
        dekker_right_sc = sc_side_ok
        if spec.require_dekker_sc and not (dekker_left_sc and dekker_right_sc):
            dekker_ce = {
                "left_observes": False,
                "right_observes": False,
                "reason": "store-load reordering admitted under x86-64 TSO without full SC barriers on both sides",
            }
            violations.append(
                "Dekker store-buffering counterexample admitted: both sides observe stale zero "
                "(left_observes=False, right_observes=False)"
            )

    # 5. Optional Seastar systemwide_memory_barrier check
    sys_barrier_observed = False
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

        ir_has_sb = any(e.kind == "sys_barrier" for e in sb_ir)
        x86_has_sb = any(e.event == "x86_sys_barrier" for e in sb_x86)
        sys_barrier_observed = ir_has_sb and x86_has_sb
        if not sys_barrier_observed:
            violations.append(
                f"Seastar barrier function @{spec.sys_barrier_fn} missing systemwide_memory_barrier "
                f"(ir={ir_has_sb}, x86={x86_has_sb})"
            )
        checks.append(
            ExtractedAtomicCheck(
                spec.sys_barrier_fn,
                "sys_barrier",
                "fence",
                "seq_cst",
                "seq_cst" if ir_has_sb else "nonatomic",
                "x86_sys_barrier" if x86_has_sb else "x86_none",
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
        teardown_x86_event=td_x86_ev,
        dekker_left_sc_fenced=dekker_left_sc,
        dekker_right_sc_fenced=dekker_right_sc,
        sys_barrier_observed=sys_barrier_observed,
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
        fingerprint=_digest(fp_payload),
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
        required_publish_order="release",
        required_observe_order="acquire",
        required_teardown_order="acq_rel",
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
        required_publish_order="release",
        required_observe_order="acquire",
        required_teardown_order="acq_rel",
        require_dekker_sc=True,
    )
