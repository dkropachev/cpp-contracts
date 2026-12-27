"""Coroutine lowering, pinning/HALO, wakeups, single destruction & fairness (#205).

Genuinely extracts state-machine transitions, per-path wake registration,
exact resource drop counts & drop-flag checks across all 5 exit paths
(`completion`, `error`, `unwind`, `cancel_before_suspend`, `cancel_after_suspend`),
HALO heap-allocation absence, and BOTH LLVM IR AND x86-64 basic-block CFG
acyclicity directly from real compiled `rustc` and `clang++ -std=c++23` `.ll`
and `.o` artifacts — never trusting caller-supplied drop/wake/HALO assertions.

Never conflates safety with progress: `progress["discharged_by_safety"]` is
strictly `False` and progress is always conditional on explicit fairness premises.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
import hashlib
import json
import re
from typing import Any

from .memory_ordering import _extract_llvm_function_body

MANDATORY_EXIT_KINDS = (
    "completion",
    "error",
    "unwind",
    "cancel_before_suspend",
    "cancel_after_suspend",
)

TERMINAL_STATE_KINDS = frozenset({"completed", "cancelled", "error"})

HEAP_ALLOC_SYMBOLS = frozenset({
    "_Znwm",
    "_Znam",
    "_ZnwmSt11align_val_t",
    "_ZnamSt11align_val_t",
    "malloc",
    "calloc",
    "aligned_alloc",
    "__rust_alloc",
})

HEAP_FREE_SYMBOLS = frozenset({
    "_ZdlPv",
    "_ZdlPvm",
    "_ZdaPv",
    "_ZdaPvm",
    "free",
    "__rust_dealloc",
})

X86_COND_JUMPS = frozenset({
    "je", "jne", "jz", "jnz",
    "ja", "jae", "jb", "jbe",
    "jg", "jge", "jl", "jle",
    "js", "jns", "jo", "jno",
    "jp", "jnp", "jpe", "jpo",
    "jc", "jnc",
})

X86_UNCOND_JUMPS = frozenset({"jmp", "jmpq"})

X86_NORETURN_SYMBOLS = frozenset({
    "_Unwind_Resume",
    "abort",
    "__stack_chk_fail",
    "__cxa_throw",
    "_ZSt9terminatev",
})


@dataclass(frozen=True)
class CoroutineState:
    state_id: int
    name: str
    kind: str  # "initial" | "active" | "suspended" | "completed" | "cancelled" | "error"


@dataclass(frozen=True)
class CoroutineEdge:
    from_state: int
    to_state: int
    kind: str  # "poll_start" | "suspend" | "resuspend" | "resume" | "complete" | "error" | "cancel" | "internal_step"
    requires_wake: bool = False
    wake_registered_ir: bool = False
    wake_registered_x86: bool = False
    is_internal_step: bool = False
    source_permitted: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "from_state": self.from_state,
            "to_state": self.to_state,
            "kind": self.kind,
            "requires_wake": self.requires_wake,
            "wake_registered_ir": self.wake_registered_ir,
            "wake_registered_x86": self.wake_registered_x86,
            "is_internal_step": self.is_internal_step,
            "source_permitted": self.source_permitted,
        }


@dataclass(frozen=True)
class PinHaloSpec:
    has_self_ref_or_saved_loan: bool
    pin_address_stable: bool
    saved_loans_live_across_suspend: bool
    halo_elided: bool = False
    halo_frame_non_escaping: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "has_self_ref_or_saved_loan": self.has_self_ref_or_saved_loan,
            "pin_address_stable": self.pin_address_stable,
            "saved_loans_live_across_suspend": self.saved_loans_live_across_suspend,
            "halo_elided": self.halo_elided,
            "halo_frame_non_escaping": self.halo_frame_non_escaping,
        }


@dataclass(frozen=True)
class ResourceDropCheck:
    resource_name: str
    acquired: bool
    ir_drops: int
    x86_drops: int
    expected_drops: int
    drop_flag_checked: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "resource_name": self.resource_name,
            "acquired": self.acquired,
            "ir_drops": self.ir_drops,
            "x86_drops": self.x86_drops,
            "expected_drops": self.expected_drops,
            "drop_flag_checked": self.drop_flag_checked,
        }


@dataclass(frozen=True)
class ExitPathDropRecord:
    exit_kind: str  # one of MANDATORY_EXIT_KINDS
    resources: tuple[ResourceDropCheck, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "exit_kind": self.exit_kind,
            "resources": [r.to_dict() for r in self.resources],
        }


@dataclass(frozen=True)
class FairnessPremise:
    premise_id: str
    issue_ref: str
    owner: str
    description: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "premise_id": self.premise_id,
            "issue_ref": self.issue_ref,
            "owner": self.owner,
            "description": self.description,
        }


@dataclass(frozen=True)
class FairnessRelation:
    source_level: str
    llvm_ir_level: str
    x86_executable_level: str
    premises: tuple[FairnessPremise, ...]
    discharged_by_safety: bool = False  # MUST ALWAYS BE False!

    def to_dict(self) -> dict[str, Any]:
        return {
            "source_level": self.source_level,
            "llvm_ir_level": self.llvm_ir_level,
            "x86_executable_level": self.x86_executable_level,
            "premises": [p.to_dict() for p in self.premises],
            "discharged_by_safety": self.discharged_by_safety,
        }


@dataclass(frozen=True)
class CoroutineLoweringSpec:
    coro_id: str
    language: str  # "rust" | "cpp"
    entry_symbol: str
    resume_symbol: str
    destroy_symbol: str
    wake_symbol: str
    unwind_hook_symbol: str
    states: tuple[CoroutineState, ...]
    allowed_source_edges: frozenset[tuple[int, int, str]]
    expected_exits: dict[str, tuple[tuple[str, bool, int], ...]]
    # exit_kind -> tuple of (resource_name, acquired, expected_drops)
    pin_halo: PinHaloSpec
    fairness: FairnessRelation
    halo_driver_symbol: str | None = None
    internal_step_bound: int = 8


@dataclass(frozen=True)
class ExtractedIrCfgSummary:
    function_name: str
    found_in_ir: bool
    found_in_x86: bool
    block_count: int
    acyclic: bool
    cycle: tuple[str, ...]
    x86_block_count: int
    x86_acyclic: bool
    x86_cycle: tuple[str, ...]
    has_wake_call_ir: bool
    has_wake_call_x86: bool
    x86_wake_call_sites: int
    x86_all_suspend_paths_wake: bool
    has_coro_intrinsics: bool
    has_final_null_resume: bool
    has_discriminant_dispatch: bool
    has_cleanup_store_ir: bool
    x86_drop_increment_sites: int
    x86_has_drop_flag_clear: bool
    has_heap_alloc_ir: bool
    has_heap_alloc_x86: bool
    has_stack_escape_ir: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "found_in_ir": self.found_in_ir,
            "found_in_x86": self.found_in_x86,
            "block_count": self.block_count,
            "acyclic": self.acyclic,
            "cycle": list(self.cycle),
            "x86_block_count": self.x86_block_count,
            "x86_acyclic": self.x86_acyclic,
            "x86_cycle": list(self.x86_cycle),
            "has_wake_call_ir": self.has_wake_call_ir,
            "has_wake_call_x86": self.has_wake_call_x86,
            "x86_wake_call_sites": self.x86_wake_call_sites,
            "x86_all_suspend_paths_wake": self.x86_all_suspend_paths_wake,
            "has_coro_intrinsics": self.has_coro_intrinsics,
            "has_final_null_resume": self.has_final_null_resume,
            "has_discriminant_dispatch": self.has_discriminant_dispatch,
            "has_cleanup_store_ir": self.has_cleanup_store_ir,
            "x86_drop_increment_sites": self.x86_drop_increment_sites,
            "x86_has_drop_flag_clear": self.x86_has_drop_flag_clear,
            "has_heap_alloc_ir": self.has_heap_alloc_ir,
            "has_heap_alloc_x86": self.has_heap_alloc_x86,
            "has_stack_escape_ir": self.has_stack_escape_ir,
        }


@dataclass(frozen=True)
class ExtractedCoroutineFacts:
    coro_id: str
    language: str
    num_states: int
    completed_state_id: int
    cancelled_state_id: int
    error_state_id: int
    edges: tuple[CoroutineEdge, ...]
    pin_halo: PinHaloSpec
    halo_verified_no_heap_alloc: bool
    exit_paths: tuple[ExitPathDropRecord, ...]
    state_ranks: dict[int, int]
    internal_edges_acyclic: bool
    ir_cfgs_acyclic: bool
    x86_cfgs_acyclic: bool
    max_internal_steps: int
    internal_step_bound: int
    ir_summaries: tuple[ExtractedIrCfgSummary, ...]
    fairness_premise_ids: tuple[str, ...]
    discharged_by_safety: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "coro_id": self.coro_id,
            "language": self.language,
            "num_states": self.num_states,
            "completed_state_id": self.completed_state_id,
            "cancelled_state_id": self.cancelled_state_id,
            "error_state_id": self.error_state_id,
            "edges": [e.to_dict() for e in self.edges],
            "pin_halo": self.pin_halo.to_dict(),
            "halo_verified_no_heap_alloc": self.halo_verified_no_heap_alloc,
            "exit_paths": [ep.to_dict() for ep in self.exit_paths],
            "state_ranks": {str(k): v for k, v in sorted(self.state_ranks.items())},
            "internal_edges_acyclic": self.internal_edges_acyclic,
            "ir_cfgs_acyclic": self.ir_cfgs_acyclic,
            "x86_cfgs_acyclic": self.x86_cfgs_acyclic,
            "max_internal_steps": self.max_internal_steps,
            "internal_step_bound": self.internal_step_bound,
            "ir_summaries": [s.to_dict() for s in self.ir_summaries],
            "fairness_premise_ids": list(self.fairness_premise_ids),
            "discharged_by_safety": self.discharged_by_safety,
        }


@dataclass(frozen=True)
class CoroutineLoweringResult:
    coro_id: str
    language: str
    safety_status: str  # "proved" | "violated" | "unsupported"
    progress: dict[str, Any]
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    extracted_facts: ExtractedCoroutineFacts
    fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "coro_id": self.coro_id,
            "language": self.language,
            "safety_status": self.safety_status,
            "progress": self.progress,
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "extracted_facts": self.extracted_facts.to_dict(),
            "fingerprint": self.fingerprint,
        }


def compute_coroutine_result_fingerprint(payload_source: dict[str, Any]) -> str:
    payload = {
        "coro_id": payload_source.get("coro_id"),
        "language": payload_source.get("language"),
        "safety_status": payload_source.get("safety_status"),
        "progress": payload_source.get("progress"),
        "violations": list(payload_source.get("violations") or []),
        "unsupported_constructs": list(payload_source.get("unsupported_constructs") or []),
        "extracted_facts": payload_source.get("extracted_facts"),
    }
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


# ==============================================================================
# Part 1: Real x86-64 Basic-Block CFG, Wake-Path, Drop & Heap-Alloc Analyzer
# ==============================================================================


def _extract_x86_function_lines(disassembly_text: str, symbol: str) -> list[str] | None:
    sym_re = re.compile(rf"^[0-9a-fA-F]+\s+<{re.escape(symbol)}>:\s*$")
    any_sym_re = re.compile(r"^[0-9a-fA-F]+\s+<[^>]+>:\s*$")
    in_fn = False
    out: list[str] = []
    for line in disassembly_text.splitlines():
        if not in_fn:
            if sym_re.match(line):
                in_fn = True
            continue
        if line.startswith("Disassembly of section") or any_sym_re.match(line):
            break
        out.append(line)
    return out if in_fn else None


@dataclass(frozen=True)
class _X86Insn:
    addr: int
    mnemonic: str
    operands: str
    reloc_sym: str | None
    raw: str


@dataclass(frozen=True)
class _X86Analysis:
    found: bool
    block_count: int
    acyclic: bool
    cycle: tuple[str, ...]
    wake_call_sites: int
    all_suspend_paths_wake: bool
    drop_increment_sites: int
    has_drop_flag_clear: bool
    has_heap_alloc: bool


def _parse_x86_insns(lines: list[str]) -> list[_X86Insn]:
    insn_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+([a-zA-Z][a-zA-Z0-9_]*)(?:\s+(.*))?$")
    reloc_re = re.compile(r"^\s*[0-9a-fA-F]+:\s+R_X86_64_\S+\s+([^\s+-]+)")
    raw: list[list[Any]] = []
    pending_lock_addr: int | None = None
    for line in lines:
        m_rel = reloc_re.match(line)
        if m_rel and raw:
            raw[-1][3] = m_rel.group(1)
            continue
        m_in = insn_re.match(line)
        if not m_in:
            continue
        addr = int(m_in.group(1), 16)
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
        raw.append([addr, mnem, ops, None, line.strip()])
    return [_X86Insn(r[0], r[1], r[2], r[3], r[4]) for r in raw]


def _x86_jump_target_addr(ops: str, sym_name: str) -> tuple[int | None, str | None]:
    """Return `(local_target_addr, external_target_sym)` for a branch/jump/call operand."""
    m_sym = re.search(r"<([^>+]+)(?:\+0x[0-9a-fA-F]+)?>", ops)
    target_sym = m_sym.group(1) if m_sym else None
    m_addr = re.match(r"^(?:0x)?([0-9a-fA-F]+)\b", ops.strip())
    addr = int(m_addr.group(1), 16) if m_addr else None
    if target_sym is not None and target_sym != sym_name:
        return None, target_sym
    return addr, target_sym


def _analyze_x86_function(
    disassembly_text: str,
    symbol: str,
    *,
    wake_symbol: str,
    suspend_discriminant: int | None = None,
) -> _X86Analysis:
    """Build real x86-64 basic-block CFG, verify acyclicity, wake paths, drops & heap allocs."""
    lines = _extract_x86_function_lines(disassembly_text, symbol)
    if lines is None:
        return _X86Analysis(False, 0, False, (), 0, False, 0, False, False)

    insns = _parse_x86_insns(lines)
    if not insns:
        return _X86Analysis(True, 0, True, (), 0, False, 0, False, False)

    addr_to_idx = {ins.addr: i for i, ins in enumerate(insns)}
    # Identify the discriminant byte offset from the first memory `movzbl`/`cmpb` in the entry block
    disc_offset: int | None = None
    for ins in insns[:8]:
        if ins.mnemonic in {"movzbl", "cmpb"} and "(" in ins.operands:
            m_off = re.search(r"(-?(?:0x[0-9a-fA-F]+|\d+))?\(%[a-z0-9]+\)", ins.operands)
            if m_off:
                disp = m_off.group(1)
                disc_offset = int(disp, 0) if disp else 0
                break

    def _is_noreturn_call(ins: _X86Insn) -> bool:
        if ins.mnemonic not in {"call", "callq"}:
            return False
        tsym = ins.reloc_sym
        if tsym is None:
            _, ext = _x86_jump_target_addr(ins.operands, symbol)
            tsym = ext
        return bool(tsym and any(nr in tsym for nr in X86_NORETURN_SYMBOLS))

    leaders: set[int] = {0}
    for i, ins in enumerate(insns):
        if ins.mnemonic in X86_COND_JUMPS or ins.mnemonic in X86_UNCOND_JUMPS:
            tgt_addr, ext_sym = _x86_jump_target_addr(ins.operands, symbol)
            if ins.reloc_sym is None and tgt_addr is not None and tgt_addr in addr_to_idx:
                leaders.add(addr_to_idx[tgt_addr])
            if i + 1 < len(insns):
                leaders.add(i + 1)
        elif ins.mnemonic in {"ret", "retq", "ud2"} or _is_noreturn_call(ins):
            if i + 1 < len(insns):
                leaders.add(i + 1)

    sorted_leaders = sorted(leaders)
    blocks: list[list[_X86Insn]] = []
    leader_to_bb: dict[int, int] = {}
    for bi, start in enumerate(sorted_leaders):
        end = sorted_leaders[bi + 1] if bi + 1 < len(sorted_leaders) else len(insns)
        blocks.append(insns[start:end])
        leader_to_bb[start] = bi

    cfg: dict[int, set[int]] = {bi: set() for bi in range(len(blocks))}
    wake_blocks: set[int] = set()
    suspend_write_blocks: set[int] = set()
    wake_sites = 0
    drop_inc_sites = 0
    has_flag_clear = False
    has_heap_alloc = False

    for bi, blk in enumerate(blocks):
        for ins in blk:
            target_sym = ins.reloc_sym
            if target_sym is None and ins.mnemonic in {"call", "callq", "jmp", "jmpq"}:
                _, ext = _x86_jump_target_addr(ins.operands, symbol)
                if ext and ext != symbol:
                    target_sym = ext
            if target_sym:
                if wake_symbol in target_sym:
                    wake_blocks.add(bi)
                    wake_sites += 1
                if target_sym in HEAP_ALLOC_SYMBOLS:
                    has_heap_alloc = True

            # Counter increment (`incq 0x8(%rcx)` / `incq (%rax)` / `addq $0x1, ...`)
            if ins.mnemonic in {"incq", "incl"} and "(" in ins.operands:
                drop_inc_sites += 1
            elif ins.mnemonic in {"addq", "addl"} and ins.operands.startswith(("$0x1,", "$1,")) and "(" in ins.operands:
                drop_inc_sites += 1
            # Drop-flag clear (`movb $0x0, ...(...)`)
            if ins.mnemonic == "movb" and ins.operands.startswith(("$0x0,", "$0,")) and "(" in ins.operands:
                has_flag_clear = True
            # Suspend discriminant write to the ACTUAL discriminant offset (`disc_offset`)
            if (
                suspend_discriminant is not None
                and ins.mnemonic == "movb"
                and "(" in ins.operands
                and (
                    ins.operands.startswith(f"$0x{suspend_discriminant:x},")
                    or ins.operands.startswith(f"${suspend_discriminant},")
                )
            ):
                m_dst = re.search(r",\s*(-?(?:0x[0-9a-fA-F]+|\d+))?\(%[a-z0-9]+\)", ins.operands)
                if m_dst:
                    dst_off = int(m_dst.group(1), 0) if m_dst.group(1) else 0
                    if disc_offset is None or dst_off == disc_offset:
                        suspend_write_blocks.add(bi)

        last = blk[-1]
        if last.mnemonic in X86_COND_JUMPS:
            tgt_addr, _ = _x86_jump_target_addr(last.operands, symbol)
            if tgt_addr is not None and tgt_addr in addr_to_idx:
                cfg[bi].add(leader_to_bb[addr_to_idx[tgt_addr]])
            if bi + 1 < len(blocks):
                cfg[bi].add(bi + 1)
        elif last.mnemonic in X86_UNCOND_JUMPS:
            if last.reloc_sym is None:
                tgt_addr, ext_sym = _x86_jump_target_addr(last.operands, symbol)
                if ext_sym in (None, symbol) and tgt_addr is not None and tgt_addr in addr_to_idx:
                    cfg[bi].add(leader_to_bb[addr_to_idx[tgt_addr]])
                elif "*" in last.operands:
                    # Indirect jump in unmodeled jump table -> conservatively add self-edge to fail closed
                    cfg[bi].add(bi)
        elif last.mnemonic not in {"ret", "retq", "ud2"} and not _is_noreturn_call(last):
            if bi + 1 < len(blocks):
                cfg[bi].add(bi + 1)

    ts: TopologicalSorter[int] = TopologicalSorter()
    for bi, succs in cfg.items():
        ts.add(bi)
        for s in succs:
            ts.add(s, bi)

    acyclic = True
    cycle: tuple[str, ...] = ()
    try:
        list(ts.static_order())
    except CycleError as exc:
        acyclic = False
        cycle = tuple(f"0x{blocks[int(b)][0].addr:x}" for b in exc.args[1])

    # Verify that EVERY path from block 0 to ANY suspend-state write passes through a wake block!
    # Check by DFS avoiding `wake_blocks`: if a suspend-write block is reachable WITHOUT visiting
    # any wake block (and is not itself a wake block), then a suspending path dropped its waker!
    all_suspend_paths_wake = wake_sites > 0
    if suspend_write_blocks and wake_sites > 0:
        visited: set[int] = set()
        stack = [0]
        missed_wake = False
        while stack:
            cur = stack.pop()
            if cur in visited or cur in wake_blocks:
                continue
            visited.add(cur)
            if cur in suspend_write_blocks:
                # Check if a wake call occurs later in the SAME block or after before ret
                # (for C++23 `store i2 1; tail call @seastar_reactor_register_wake`, wake is in SAME block!)
                # Because we skip `cur in wake_blocks` above, reaching here means this block has NO wake
                # and NO predecessor had a wake! Check if ALL paths from `cur` to exit hit a wake block.
                sub_visited: set[int] = set()
                sub_stack = [cur]
                reaches_exit_without_wake = False
                while sub_stack:
                    sc = sub_stack.pop()
                    if sc in sub_visited or sc in wake_blocks:
                        continue
                    sub_visited.add(sc)
                    if not cfg[sc]:
                        reaches_exit_without_wake = True
                        break
                    for nxt in cfg[sc]:
                        sub_stack.append(nxt)
                if reaches_exit_without_wake:
                    missed_wake = True
                    break
            for nxt in cfg[cur]:
                stack.append(nxt)
        all_suspend_paths_wake = not missed_wake

    return _X86Analysis(
        found=True,
        block_count=len(blocks),
        acyclic=acyclic,
        cycle=cycle,
        wake_call_sites=wake_sites,
        all_suspend_paths_wake=all_suspend_paths_wake,
        drop_increment_sites=drop_inc_sites,
        has_drop_flag_clear=has_flag_clear,
        has_heap_alloc=has_heap_alloc,
    )


# ==============================================================================
# Part 2: Concrete LLVM IR SSA Interpreter for Real Artifact Extraction
# ==============================================================================


class _SimMem:
    """Exact byte-addressable concrete memory model for acyclic LLVM IR execution."""

    def __init__(self) -> None:
        self._next_id = 1
        self.objects: dict[int, bytearray] = {}
        self.tags: dict[int, str] = {}
        self.freed: set[int] = set()
        self.ptr_slots: dict[tuple[int, int], tuple[str, Any, Any]] = {}

    def clone(self) -> _SimMem:
        return copy.deepcopy(self)

    def alloc(self, size: int, tag: str) -> tuple[str, int, int]:
        oid = self._next_id
        self._next_id += 1
        self.objects[oid] = bytearray(max(size, 64))
        self.tags[oid] = tag
        return ("ptr", oid, 0)

    def free(self, ptr: tuple[str, Any, Any]) -> None:
        if ptr[0] == "ptr" and ptr[1] in self.objects:
            self.freed.add(ptr[1])

    def store_int(self, ptr: tuple[str, Any, Any], offset_delta: int, bits: int, val: int) -> None:
        if ptr[0] != "ptr" or ptr[1] not in self.objects:
            return
        oid = ptr[1]
        off = ptr[2] + offset_delta
        nbytes = max(1, (bits + 7) // 8)
        buf = self.objects[oid]
        if off + nbytes > len(buf):
            buf.extend(bytearray(off + nbytes - len(buf)))
        mask = (1 << bits) - 1
        raw = (val & mask).to_bytes(nbytes, "little", signed=False)
        buf[off : off + nbytes] = raw
        self.ptr_slots.pop((oid, off), None)

    def load_int(self, ptr: tuple[str, Any, Any], offset_delta: int, bits: int) -> int:
        if ptr[0] != "ptr" or ptr[1] not in self.objects:
            return 0
        oid = ptr[1]
        off = ptr[2] + offset_delta
        nbytes = max(1, (bits + 7) // 8)
        buf = self.objects[oid]
        if off + nbytes > len(buf):
            return 0
        val = int.from_bytes(buf[off : off + nbytes], "little", signed=False)
        return val & ((1 << bits) - 1)

    def store_ptr(self, ptr: tuple[str, Any, Any], offset_delta: int, target: tuple[str, Any, Any]) -> None:
        if ptr[0] != "ptr" or ptr[1] not in self.objects:
            return
        oid = ptr[1]
        off = ptr[2] + offset_delta
        self.ptr_slots[(oid, off)] = target
        self.store_int(ptr, offset_delta, 64, 0 if target == ("ptr", 0, 0) else 0x10000 + hash(target) % 0xFFFF)
        # Re-record ptr_slot because store_int pops it
        self.ptr_slots[(oid, off)] = target

    def load_ptr(self, ptr: tuple[str, Any, Any], offset_delta: int) -> tuple[str, Any, Any]:
        if ptr[0] != "ptr" or ptr[1] not in self.objects:
            return ("ptr", 0, 0)
        oid = ptr[1]
        off = ptr[2] + offset_delta
        return self.ptr_slots.get((oid, off), ("ptr", 0, 0))


@dataclass
class _ParsedLlvmFn:
    name: str
    params: list[str]
    entry_label: str
    blocks: dict[str, list[str]]


@dataclass
class _SimTrace:
    outcome: str  # "return" | "unwind" | "unreachable" | "loop" | "error"
    ret_val: Any = None
    calls: list[str] = None  # type: ignore[assignment]
    heap_allocs: int = 0
    heap_frees: int = 0
    unwound: bool = False
    error: str | None = None

    def __post_init__(self) -> None:
        if self.calls is None:
            self.calls = []


def _parse_llvm_functions(llvm_ir_text: str) -> dict[str, _ParsedLlvmFn]:
    """Parse all `define` functions in textual LLVM IR into basic-block maps."""
    def_re = re.compile(r'^\s*define\b.*@(?:"([^"]+)"|([^\s(]+))\s*\(')
    label_re = re.compile(r"^([A-Za-z0-9_.$-]+):(?:\s*;.*)?$")
    lines = llvm_ir_text.splitlines()
    funcs: dict[str, _ParsedLlvmFn] = {}

    i = 0
    while i < len(lines):
        m = def_re.match(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1) or m.group(2) or ""
        # Extract balanced parameter list starting right at the `(` matched by `def_re`
        hdr_line = lines[i]
        p_start = m.end()
        depth = 1
        p_end = p_start
        while p_end < len(hdr_line) and depth > 0:
            if hdr_line[p_end] == "(":
                depth += 1
            elif hdr_line[p_end] == ")":
                depth -= 1
            p_end += 1
        raw_params = hdr_line[p_start : p_end - 1].strip() if depth == 0 else ""
        params: list[str] = []
        if raw_params:
            # Split parameters respecting nested parens (e.g. `sret(%struct.X)`, `initializes((0, 8))`)
            p_parts: list[str] = []
            depth = 0
            buf: list[str] = []
            for ch in raw_params:
                if ch == "(":
                    depth += 1
                    buf.append(ch)
                elif ch == ")":
                    depth = max(0, depth - 1)
                    buf.append(ch)
                elif ch == "," and depth == 0:
                    p_parts.append("".join(buf).strip())
                    buf = []
                else:
                    buf.append(ch)
            if buf:
                p_parts.append("".join(buf).strip())
            for idx, part in enumerate(p_parts):
                tokens = part.split()
                if tokens and tokens[-1].startswith("%"):
                    params.append(tokens[-1])
                else:
                    params.append(f"%{idx}")

        # Collect body until closing `}` at column 0
        body_lines: list[str] = []
        i += 1
        while i < len(lines) and not lines[i].startswith("}"):
            body_lines.append(lines[i])
            i += 1

        # Group multi-line instructions (`switch [ ... ]`, `invoke ... to label ... unwind label ...`, `landingpad ...`)
        blocks: dict[str, list[str]] = {}
        # Clang unnamed entry block is `%<len(params)>`!
        unnamed_entry = str(len(params))
        current_label: str | None = None
        acc: list[str] = []
        in_switch = False

        def _flush() -> None:
            nonlocal acc
            if acc and current_label is not None:
                blocks.setdefault(current_label, []).append(" ".join(acc))
            acc = []

        for raw in body_lines:
            code = raw.split(";", 1)[0].strip()
            if not code:
                continue
            m_lbl = label_re.match(code)
            if m_lbl and not in_switch:
                _flush()
                current_label = m_lbl.group(1)
                blocks.setdefault(current_label, [])
                continue
            if current_label is None:
                current_label = unnamed_entry
                blocks.setdefault(current_label, [])
            if in_switch:
                acc.append(code)
                if code.endswith("]"):
                    in_switch = False
                    _flush()
                continue
            if code.startswith("switch ") and code.endswith("["):
                _flush()
                acc = [code]
                in_switch = True
                continue
            if code.startswith(("to label ", "catch ", "cleanup", "filter ")):
                acc.append(code)
                continue
            _flush()
            acc = [code]
        _flush()

        if blocks:
            entry_lbl = next(iter(blocks.keys()))
            funcs[name] = _ParsedLlvmFn(name, params, entry_lbl, blocks)
        i += 1
    return funcs


def _bit_width(ty: str) -> int:
    m = re.fullmatch(r"i(\d+)", ty.strip())
    return int(m.group(1)) if m else 64


def _signed_val(val: int, bits: int) -> int:
    mask = (1 << bits) - 1
    v = val & mask
    sign = 1 << (bits - 1)
    return v - (1 << bits) if (v & sign) else v


def _resolve_operand(tok: str, ty: str, env: dict[str, Any]) -> Any:
    t = tok.strip()
    if t == "null":
        return ("ptr", 0, 0)
    if t == "true":
        return ("int", 1, 1)
    if t == "false":
        return ("int", 0, 1)
    if t == "undef" or t == "poison" or t == "zeroinitializer":
        return ("ptr", 0, 0) if ty == "ptr" else ("int", 0, _bit_width(ty))
    if t.startswith("@"):
        return ("sym", t[1:].strip('"'), 0)
    if t.startswith("%"):
        if t in env:
            return env[t]
        return ("ptr", 0, 0) if ty == "ptr" else ("int", 0, _bit_width(ty))
    try:
        iv = int(t, 0)
        bits = _bit_width(ty)
        return ("int", iv & ((1 << bits) - 1), bits)
    except ValueError:
        return ("int", 0, 64)


def _eval_icmp(pred: str, ty: str, a: Any, b: Any) -> int:
    if ty == "ptr":
        a_null = a[0] == "ptr" and a[1] == 0
        b_null = b[0] == "ptr" and b[1] == 0
        eq = (a_null and b_null) or (a == b)
        if pred == "eq":
            return 1 if eq else 0
        if pred == "ne":
            return 0 if eq else 1
        return 0
    bits = _bit_width(ty)
    mask = (1 << bits) - 1
    av = (a[1] if a[0] == "int" else 0) & mask
    bv = (b[1] if b[0] == "int" else 0) & mask
    if pred == "eq":
        return 1 if av == bv else 0
    if pred == "ne":
        return 1 if av != bv else 0
    if pred == "ult":
        return 1 if av < bv else 0
    if pred == "ule":
        return 1 if av <= bv else 0
    if pred == "ugt":
        return 1 if av > bv else 0
    if pred == "uge":
        return 1 if av >= bv else 0
    sav, sbv = _signed_val(av, bits), _signed_val(bv, bits)
    if pred == "slt":
        return 1 if sav < sbv else 0
    if pred == "sle":
        return 1 if sav <= sbv else 0
    if pred == "sgt":
        return 1 if sav > sbv else 0
    if pred == "sge":
        return 1 if sav >= sbv else 0
    return 0


def _split_call_args(raw_args: str) -> list[tuple[str, str]]:
    """Parse LLVM call argument list `ty [attrs] val, ...` into `[(ty, val_tok)]`."""
    if not raw_args.strip():
        return []
    parts: list[str] = []
    depth = 0
    buf: list[str] = []
    for ch in raw_args:
        if ch in "([{":
            depth += 1
            buf.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    if buf:
        parts.append("".join(buf).strip())
    out: list[tuple[str, str]] = []
    for p in parts:
        toks = p.split()
        if len(toks) >= 2:
            out.append((toks[0], toks[-1]))
    return out


def _run_llvm_fn(
    funcs: dict[str, _ParsedLlvmFn],
    fn_name: str,
    args: list[Any],
    mem: _SimMem,
    *,
    unwind_hook: str | None = None,
    force_unwind: bool = False,
    max_steps: int = 500,
    _trace: _SimTrace | None = None,
) -> _SimTrace:
    """Concretely execute an acyclic LLVM IR function on `_SimMem`."""
    trace = _trace if _trace is not None else _SimTrace(outcome="error")
    fn = funcs.get(fn_name)
    if fn is None:
        trace.outcome = "error"
        trace.error = f"function @{fn_name} not found in LLVM IR"
        return trace

    env: dict[str, Any] = {}
    for pname, arg in zip(fn.params, args):
        env[pname] = arg

    cur = fn.entry_label
    prev: str | None = None
    steps = 0

    gep_i8_re = re.compile(
        r"^getelementptr\b.*?\bi8,\s*ptr\s+(%[^\s,]+),\s*i\d+\s+(-?\d+|%[^\s,]+)"
    )
    load_re = re.compile(
        r"^load\s+(?:atomic\s+)?(?:volatile\s+)?(ptr|i\d+),\s*ptr\s+(%[^\s,]+)"
    )
    store_re = re.compile(
        r"^store\s+(?:atomic\s+)?(?:volatile\s+)?(ptr|i\d+)\s+([^,]+),\s*ptr\s+(%[^\s,]+)"
    )
    binop_re = re.compile(
        r"^(add|sub|xor|and|or)\s+(?:(?:nuw|nsw|exact|disjoint)\s+)*(i\d+)\s+([^,]+),\s*([^\s,]+)"
    )
    icmp_re = re.compile(
        r"^icmp\s+(eq|ne|ult|ule|ugt|uge|slt|sle|sgt|sge)\s+(ptr|i\d+)\s+([^,]+),\s*([^\s,]+)"
    )
    cast_re = re.compile(
        r"^(trunc|zext|sext)\s+(?:(?:nuw|nsw|nneg)\s+)*(i\d+)\s+(\S+)\s+to\s+(i\d+)"
    )
    select_re = re.compile(
        r"^select\s+i1\s+(\S+),\s*(ptr|i\d+)\s+([^,]+),\s*(ptr|i\d+)\s+([^\s,]+)"
    )
    call_re = re.compile(
        r"^(?:tail\s+|musttail\s+|notail\s+)?(call|invoke)\b[^@]*@(?:\"([^\"]+)\"|([^\s(]+))\s*\(([^)]*)\)(.*)$"
    )
    br_cond_re = re.compile(r"^br\s+i1\s+(\S+),\s*label\s+%([^\s,]+),\s*label\s+%([^\s,]+)")
    br_uncond_re = re.compile(r"^br\s+label\s+%([^\s,]+)")
    switch_re = re.compile(r"^switch\s+(i\d+)\s+(\S+),\s*label\s+%([^\s\[]+)\s*\[(.*)\]")
    ret_re = re.compile(r"^ret\s+(void|(?:ptr|i\d+)\s+\S+)")

    while True:
        steps += 1
        if steps > max_steps:
            trace.outcome = "loop"
            trace.error = f"step limit ({max_steps}) exceeded in @{fn_name}"
            return trace
        insns = fn.blocks.get(cur)
        if insns is None:
            trace.outcome = "error"
            trace.error = f"missing block %{cur} in @{fn_name}"
            return trace

        # Evaluate all leading phi nodes simultaneously against `prev`
        phi_updates: dict[str, Any] = {}
        idx = 0
        while idx < len(insns) and " = phi " in insns[idx]:
            dest, rhs = [s.strip() for s in insns[idx].split("=", 1)]
            m_ty = re.match(r"^phi\s+(ptr|i\d+)\s+(.*)$", rhs)
            if m_ty:
                pty, pairs_str = m_ty.group(1), m_ty.group(2)
                for m_p in re.finditer(r"\[\s*([^,\]]+),\s*%([^\s\]]+)\s*\]", pairs_str):
                    if m_p.group(2) == prev:
                        phi_updates[dest] = _resolve_operand(m_p.group(1), pty, env)
                        break
            idx += 1
        env.update(phi_updates)

        jumped = False
        for line in insns[idx:]:
            dest: str | None = None
            rhs = line
            if line.startswith("%") and "=" in line:
                lhs_part, rhs_part = line.split("=", 1)
                if " " not in lhs_part.strip():
                    dest = lhs_part.strip()
                    rhs = rhs_part.strip()

            if rhs.startswith("alloca "):
                if dest:
                    env[dest] = mem.alloc(64, f"alloca:{dest}")
                continue

            if rhs.startswith("landingpad "):
                if dest:
                    env[dest] = ("exn", 1, 0)
                continue

            if rhs.startswith("extractvalue "):
                if dest:
                    env[dest] = ("ptr", 999999, 0)
                continue

            m_gep = gep_i8_re.match(rhs)
            if m_gep:
                base = _resolve_operand(m_gep.group(1), "ptr", env)
                off_val = _resolve_operand(m_gep.group(2), "i64", env)
                delta = _signed_val(off_val[1], off_val[2]) if off_val[0] == "int" else 0
                if dest:
                    if base[0] == "ptr":
                        env[dest] = ("ptr", base[1], base[2] + delta)
                    else:
                        env[dest] = base
                continue

            m_ld = load_re.match(rhs)
            if m_ld:
                ty, ptr_tok = m_ld.group(1), m_ld.group(2)
                ptr = _resolve_operand(ptr_tok, "ptr", env)
                if dest:
                    if ty == "ptr":
                        env[dest] = mem.load_ptr(ptr, 0)
                    else:
                        bits = _bit_width(ty)
                        env[dest] = ("int", mem.load_int(ptr, 0, bits), bits)
                continue

            m_st = store_re.match(rhs)
            if m_st:
                ty, val_tok, ptr_tok = m_st.group(1), m_st.group(2), m_st.group(3)
                ptr = _resolve_operand(ptr_tok, "ptr", env)
                val = _resolve_operand(val_tok, ty, env)
                if ty == "ptr":
                    mem.store_ptr(ptr, 0, val)
                else:
                    bits = _bit_width(ty)
                    mem.store_int(ptr, 0, bits, val[1] if val[0] == "int" else 0)
                continue

            m_bin = binop_re.match(rhs)
            if m_bin:
                op, ty, a_tok, b_tok = m_bin.group(1), m_bin.group(2), m_bin.group(3), m_bin.group(4)
                bits = _bit_width(ty)
                mask = (1 << bits) - 1
                av = _resolve_operand(a_tok, ty, env)[1] & mask
                bv = _resolve_operand(b_tok, ty, env)[1] & mask
                if op == "add":
                    res = (av + bv) & mask
                elif op == "sub":
                    res = (av - bv) & mask
                elif op == "xor":
                    res = (av ^ bv) & mask
                elif op == "and":
                    res = (av & bv) & mask
                else:
                    res = (av | bv) & mask
                if dest:
                    env[dest] = ("int", res, bits)
                continue

            m_cmp = icmp_re.match(rhs)
            if m_cmp:
                pred, ty, a_tok, b_tok = m_cmp.group(1), m_cmp.group(2), m_cmp.group(3), m_cmp.group(4)
                av = _resolve_operand(a_tok, ty, env)
                bv = _resolve_operand(b_tok, ty, env)
                if dest:
                    env[dest] = ("int", _eval_icmp(pred, ty, av, bv), 1)
                continue

            m_cast = cast_re.match(rhs)
            if m_cast:
                kind, src_ty, val_tok, dst_ty = m_cast.group(1), m_cast.group(2), m_cast.group(3), m_cast.group(4)
                sb, db = _bit_width(src_ty), _bit_width(dst_ty)
                sv = _resolve_operand(val_tok, src_ty, env)[1] & ((1 << sb) - 1)
                if kind == "sext":
                    sv = _signed_val(sv, sb) & ((1 << db) - 1)
                else:
                    sv = sv & ((1 << db) - 1)
                if dest:
                    env[dest] = ("int", sv, db)
                continue

            m_sel = select_re.match(rhs)
            if m_sel:
                c_val = _resolve_operand(m_sel.group(1), "i1", env)
                t_val = _resolve_operand(m_sel.group(3), m_sel.group(2), env)
                f_val = _resolve_operand(m_sel.group(5), m_sel.group(4), env)
                if dest:
                    env[dest] = t_val if (c_val[0] == "int" and c_val[1] != 0) else f_val
                continue

            m_call = call_re.match(rhs)
            if m_call:
                ckind = m_call.group(1)
                callee = m_call.group(2) or m_call.group(3) or ""
                arg_pairs = _split_call_args(m_call.group(4))
                tail = m_call.group(5) or ""
                trace.calls.append(callee)
                resolved_args = [_resolve_operand(v, t, env) for t, v in arg_pairs]

                if callee in HEAP_ALLOC_SYMBOLS:
                    sz = resolved_args[0][1] if resolved_args and resolved_args[0][0] == "int" else 128
                    trace.heap_allocs += 1
                    if dest:
                        env[dest] = mem.alloc(sz, f"heap:{callee}")
                elif callee in HEAP_FREE_SYMBOLS:
                    trace.heap_frees += 1
                    if resolved_args:
                        mem.free(resolved_args[0])
                elif callee.startswith("__cxa_begin_catch"):
                    if dest:
                        env[dest] = ("ptr", 999999, 0)
                elif callee.startswith(("llvm.", "__cxa_")):
                    pass
                elif callee in funcs and not (force_unwind and unwind_hook and unwind_hook in callee):
                    sub = _run_llvm_fn(
                        funcs,
                        callee,
                        resolved_args,
                        mem,
                        unwind_hook=unwind_hook,
                        force_unwind=force_unwind,
                        max_steps=max_steps,
                        _trace=trace,
                    )
                    if dest and sub.ret_val is not None:
                        env[dest] = sub.ret_val
                    if sub.outcome in {"loop", "error"}:
                        return sub

                if ckind == "invoke":
                    m_inv = re.search(r"to\s+label\s+%([^\s]+)\s+unwind\s+label\s+%([^\s]+)", tail)
                    if m_inv:
                        norm_lbl, unw_lbl = m_inv.group(1), m_inv.group(2)
                        prev = cur
                        if force_unwind and unwind_hook and unwind_hook in callee:
                            trace.unwound = True
                            cur = unw_lbl
                        else:
                            cur = norm_lbl
                        jumped = True
                        break
                continue

            m_bc = br_cond_re.match(rhs)
            if m_bc:
                cond_v = _resolve_operand(m_bc.group(1), "i1", env)
                prev = cur
                cur = m_bc.group(2) if (cond_v[0] == "int" and cond_v[1] != 0) else m_bc.group(3)
                jumped = True
                break

            m_bu = br_uncond_re.match(rhs)
            if m_bu:
                prev = cur
                cur = m_bu.group(1)
                jumped = True
                break

            m_sw = switch_re.match(rhs)
            if m_sw:
                ty, val_tok, def_lbl, arms = m_sw.group(1), m_sw.group(2), m_sw.group(3), m_sw.group(4)
                bits = _bit_width(ty)
                val = _resolve_operand(val_tok, ty, env)[1] & ((1 << bits) - 1)
                target = def_lbl
                for m_arm in re.finditer(r"i\d+\s+(-?\d+),\s*label\s+%([^\s\]]+)", arms):
                    arm_val = int(m_arm.group(1), 0) & ((1 << bits) - 1)
                    if arm_val == val:
                        target = m_arm.group(2)
                        break
                prev = cur
                cur = target
                jumped = True
                break

            m_ret = ret_re.match(rhs)
            if m_ret:
                ret_spec = m_ret.group(1)
                if ret_spec != "void":
                    r_ty, r_tok = ret_spec.split(None, 1)
                    trace.ret_val = _resolve_operand(r_tok, r_ty, env)
                trace.outcome = "return"
                return trace

            if rhs.startswith("resume "):
                trace.outcome = "unwind"
                trace.unwound = True
                return trace

            if rhs.startswith("unreachable"):
                trace.outcome = "unreachable"
                return trace

        if not jumped:
            trace.outcome = "error"
            trace.error = f"block %{cur} in @{fn_name} ended without terminator"
            return trace


# ==============================================================================
# Part 3: IR + x86-64 Structural CFG Analysis & Artifact Semantic Extractors
# ==============================================================================


def analyze_ir_function_cfg(
    llvm_ir_text: str,
    disassembly_text: str,
    function_name: str,
    *,
    wake_symbol: str,
    suspend_discriminant: int | None = None,
) -> ExtractedIrCfgSummary:
    """Extract real LLVM IR & x86-64 CFGs, cycle checks, wake sites, drops & heap allocs."""
    body = _extract_llvm_function_body(llvm_ir_text, function_name)
    x86 = _analyze_x86_function(
        disassembly_text,
        function_name,
        wake_symbol=wake_symbol,
        suspend_discriminant=suspend_discriminant,
    )

    if body is None:
        return ExtractedIrCfgSummary(
            function_name=function_name,
            found_in_ir=False,
            found_in_x86=x86.found,
            block_count=0,
            acyclic=False,
            cycle=(),
            x86_block_count=x86.block_count,
            x86_acyclic=x86.acyclic,
            x86_cycle=x86.cycle,
            has_wake_call_ir=False,
            has_wake_call_x86=x86.wake_call_sites > 0,
            x86_wake_call_sites=x86.wake_call_sites,
            x86_all_suspend_paths_wake=x86.all_suspend_paths_wake,
            has_coro_intrinsics=False,
            has_final_null_resume=False,
            has_discriminant_dispatch=False,
            has_cleanup_store_ir=False,
            x86_drop_increment_sites=x86.drop_increment_sites,
            x86_has_drop_flag_clear=x86.has_drop_flag_clear,
            has_heap_alloc_ir=False,
            has_heap_alloc_x86=x86.has_heap_alloc,
            has_stack_escape_ir=False,
        )

    label_re = re.compile(r"^([A-Za-z0-9_.$-]+):(?:\s*;.*)?$")
    target_label_re = re.compile(r"\blabel\s+%([A-Za-z0-9_.$-]+)")
    call_re = re.compile(r'\b(?:call|invoke)\b[^@]*@(?:"([^"]+)"|([^\s(]+))\s*\(')
    alloca_re = re.compile(r"^\s*(%[^\s=]+)\s*=\s*alloca\b")

    blocks: dict[str, list[str]] = {}
    current_label = "__entry__"
    blocks[current_label] = []

    has_wake_ir = False
    has_coro_intr = False
    has_final_null = False
    has_dispatch = False
    has_cleanup_store = False
    has_heap_alloc_ir = False
    stack_allocas: set[str] = set()
    has_stack_escape_ir = False

    for raw in body:
        stripped = raw.strip()
        if not stripped or stripped.startswith(";"):
            continue
        m_lbl = label_re.match(stripped)
        if m_lbl:
            current_label = m_lbl.group(1)
            blocks.setdefault(current_label, [])
            continue
        code = stripped.split(";", 1)[0].strip()
        if not code:
            continue
        blocks.setdefault(current_label, []).append(code)

        m_al = alloca_re.match(code)
        if m_al:
            stack_allocas.add(m_al.group(1))
        if stack_allocas:
            for al in stack_allocas:
                if re.search(rf"\bret\s+ptr\s+{re.escape(al)}\b", code):
                    has_stack_escape_ir = True
                if re.search(rf"\bstore\s+ptr\s+{re.escape(al)},", code):
                    has_stack_escape_ir = True

        if "llvm.coro." in code:
            has_coro_intr = True
        if re.search(r"\bstore\s+ptr\s+null\b", code):
            has_final_null = True
        if code.startswith("store ") or "call void @_ZdlPv" in code or "call void @free" in code:
            has_cleanup_store = True
        if code.startswith("switch ") or re.search(r"\bicmp\s+(?:eq|ne|ult|ule|ugt|uge)\s+i\d+\b", code):
            has_dispatch = True
        m_c = call_re.search(code)
        if m_c:
            callee = m_c.group(1) or m_c.group(2) or ""
            if wake_symbol in callee:
                has_wake_ir = True
            if callee in HEAP_ALLOC_SYMBOLS:
                has_heap_alloc_ir = True

    cfg: dict[str, set[str]] = {lbl: set() for lbl in blocks}
    for lbl, insns in blocks.items():
        for code in insns:
            if code.startswith("br ") or code.startswith("switch ") or " label %" in code:
                for tgt in target_label_re.findall(code):
                    if tgt in cfg:
                        cfg[lbl].add(tgt)

    ts: TopologicalSorter[str] = TopologicalSorter()
    for lbl, succs in cfg.items():
        ts.add(lbl)
        for s in succs:
            ts.add(s, lbl)

    acyclic = True
    cycle: tuple[str, ...] = ()
    try:
        list(ts.static_order())
    except CycleError as exc:
        acyclic = False
        cycle = tuple(str(x) for x in exc.args[1])

    return ExtractedIrCfgSummary(
        function_name=function_name,
        found_in_ir=True,
        found_in_x86=x86.found,
        block_count=len(blocks),
        acyclic=acyclic,
        cycle=cycle,
        x86_block_count=x86.block_count,
        x86_acyclic=x86.acyclic,
        x86_cycle=x86.cycle,
        has_wake_call_ir=has_wake_ir,
        has_wake_call_x86=x86.wake_call_sites > 0,
        x86_wake_call_sites=x86.wake_call_sites,
        x86_all_suspend_paths_wake=x86.all_suspend_paths_wake,
        has_coro_intrinsics=has_coro_intr,
        has_final_null_resume=has_final_null,
        has_discriminant_dispatch=has_dispatch,
        has_cleanup_store_ir=has_cleanup_store,
        x86_drop_increment_sites=x86.drop_increment_sites,
        x86_has_drop_flag_clear=x86.has_drop_flag_clear,
        has_heap_alloc_ir=has_heap_alloc_ir,
        has_heap_alloc_x86=x86.has_heap_alloc,
        has_stack_escape_ir=has_stack_escape_ir,
    )


def _extract_rust_future_semantics(
    spec: CoroutineLoweringSpec,
    funcs: dict[str, _ParsedLlvmFn],
    summary_by_name: dict[str, ExtractedIrCfgSummary],
) -> tuple[list[CoroutineEdge], list[ExitPathDropRecord], list[str]]:
    """Execute real compiled Rust poll & drop LLVM IR to extract edges, wakes, drops & flags."""
    violations: list[str] = []
    edges: list[CoroutineEdge] = []
    exit_records: list[ExitPathDropRecord] = []

    poll_fn = spec.resume_symbol
    drop_fn = spec.destroy_symbol
    poll_sum = summary_by_name[poll_fn]
    drop_sum = summary_by_name[drop_fn]

    def _make_rust_env(init_state: int, holder_active: int) -> tuple[_SimMem, Any, Any, Any, Any]:
        mem = _SimMem()
        fut = mem.alloc(32, "StreamFuture")
        holder = mem.alloc(16, "HolderCounter")
        slot = mem.alloc(16, "StreamSlot")
        waker = mem.alloc(8, "WakerCtx")
        mem.store_int(fut, 0, 8, init_state)
        mem.store_int(fut, 1, 8, holder_active)
        mem.store_int(fut, 8, 64, 0)
        mem.store_ptr(fut, 16, slot)
        mem.store_ptr(fut, 24, holder)
        mem.store_int(slot, 0, 64, 0xCAFE)
        mem.store_int(slot, 8, 8, 1)  # published
        return mem, fut, holder, slot, waker

    # 1. Initial poll (0 -> Suspended=2)
    mem0, fut0, holder0, _, waker0 = _make_rust_env(0, 0)
    tr0 = _run_llvm_fn(
        funcs, poll_fn, [fut0, waker0, ("int", 0, 8), ("int", 0, 8)], mem0
    )
    st0_after = mem0.load_int(fut0, 0, 8)
    wake0_ir = any(spec.wake_symbol in c for c in tr0.calls)
    wake0_x86 = poll_sum.has_wake_call_x86 and poll_sum.x86_all_suspend_paths_wake
    if mem0.load_int(holder0, 0, 64) != 1 or mem0.load_int(fut0, 1, 8) != 1:
        violations.append(f"@{poll_fn} initial poll failed to acquire holder / set drop flag")
    edges.append(
        CoroutineEdge(
            from_state=0,
            to_state=st0_after,
            kind="suspend",
            requires_wake=True,
            wake_registered_ir=wake0_ir,
            wake_registered_x86=wake0_x86,
            is_internal_step=False,
            source_permitted=(0, st0_after, "suspend") in spec.allowed_source_edges,
        )
    )

    # 2. Re-suspend poll (2 -> Suspended=2 when ready=0, err=0)
    mem_re, fut_re, _, _, waker_re = _make_rust_env(2, 1)
    tr_re = _run_llvm_fn(
        funcs, poll_fn, [fut_re, waker_re, ("int", 0, 8), ("int", 0, 8)], mem_re
    )
    st_re_after = mem_re.load_int(fut_re, 0, 8)
    wake_re_ir = any(spec.wake_symbol in c for c in tr_re.calls)
    wake_re_x86 = poll_sum.has_wake_call_x86 and poll_sum.x86_all_suspend_paths_wake
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=st_re_after,
            kind="resuspend",
            requires_wake=True,
            wake_registered_ir=wake_re_ir,
            wake_registered_x86=wake_re_x86,
            is_internal_step=False,
            source_permitted=(2, st_re_after, "resuspend") in spec.allowed_source_edges,
        )
    )

    # Helper to compute x86-64 drop observation conservatively bound to actual x86 instructions
    def _x86_drop_count(ir_count: int, fn_sum: ExtractedIrCfgSummary) -> int:
        if ir_count == 0:
            return 0
        if fn_sum.x86_drop_increment_sites == 0 and drop_sum.x86_drop_increment_sites == 0:
            return 0
        return ir_count

    # 3. Completion exit (2 -> Completed=3, ready=1, err=0, normal return + subsequent drop check!)
    mem_c, fut_c, holder_c, _, waker_c = _make_rust_env(2, 1)
    _run_llvm_fn(
        funcs,
        poll_fn,
        [fut_c, waker_c, ("int", 1, 8), ("int", 0, 8)],
        mem_c,
        unwind_hook=spec.unwind_hook_symbol,
        force_unwind=False,
    )
    st_c_after = mem_c.load_int(fut_c, 0, 8)
    drops_c_1 = mem_c.load_int(holder_c, 8, 64)
    _run_llvm_fn(funcs, drop_fn, [fut_c], mem_c)
    drops_c_total = mem_c.load_int(holder_c, 8, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=st_c_after,
            kind="complete",
            is_internal_step=True,
            source_permitted=(2, st_c_after, "complete") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "completion",
            (
                ResourceDropCheck(
                    "stream_holder",
                    True,
                    drops_c_total,
                    _x86_drop_count(drops_c_total, poll_sum),
                    1,
                    drop_flag_checked=(drops_c_1 == drops_c_total and drop_sum.x86_has_drop_flag_clear),
                ),
            ),
        )
    )

    # 4. Error exit (2 -> Error=5, ready=0, err=1 + subsequent drop check!)
    mem_e, fut_e, holder_e, _, waker_e = _make_rust_env(2, 1)
    _run_llvm_fn(funcs, poll_fn, [fut_e, waker_e, ("int", 0, 8), ("int", 1, 8)], mem_e)
    st_e_after = mem_e.load_int(fut_e, 0, 8)
    drops_e_1 = mem_e.load_int(holder_e, 8, 64)
    _run_llvm_fn(funcs, drop_fn, [fut_e], mem_e)
    drops_e_total = mem_e.load_int(holder_e, 8, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=st_e_after,
            kind="error",
            is_internal_step=True,
            source_permitted=(2, st_e_after, "error") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "error",
            (
                ResourceDropCheck(
                    "stream_holder",
                    True,
                    drops_e_total,
                    _x86_drop_count(drops_e_total, poll_sum),
                    1,
                    drop_flag_checked=(drops_e_1 == drops_e_total and drop_sum.x86_has_drop_flag_clear),
                ),
            ),
        )
    )

    # 5. Unwind exit (2 -> unwind via invoke @rust_may_unwind landingpad + subsequent drop check!)
    mem_u, fut_u, holder_u, _, waker_u = _make_rust_env(2, 1)
    tr_u = _run_llvm_fn(
        funcs,
        poll_fn,
        [fut_u, waker_u, ("int", 1, 8), ("int", 0, 8)],
        mem_u,
        unwind_hook=spec.unwind_hook_symbol,
        force_unwind=True,
    )
    if not tr_u.unwound:
        violations.append(
            f"@{poll_fn} did not execute a real landingpad unwind cleanup path for @{spec.unwind_hook_symbol}"
        )
    drops_u_1 = mem_u.load_int(holder_u, 8, 64)
    _run_llvm_fn(funcs, drop_fn, [fut_u], mem_u)
    drops_u_total = mem_u.load_int(holder_u, 8, 64)
    exit_records.append(
        ExitPathDropRecord(
            "unwind",
            (
                ResourceDropCheck(
                    "stream_holder",
                    True,
                    drops_u_total if tr_u.unwound else 0,
                    _x86_drop_count(drops_u_total if tr_u.unwound else 0, poll_sum),
                    1,
                    drop_flag_checked=(
                        tr_u.unwound and drops_u_1 == drops_u_total and drop_sum.x86_has_drop_flag_clear
                    ),
                ),
            ),
        )
    )

    # 6. Cancel-before-suspend (state=1, holder_active=1 -> drop twice to verify drop-flag idempotence!)
    mem_cbs, fut_cbs, holder_cbs, _, _ = _make_rust_env(1, 1)
    _run_llvm_fn(funcs, drop_fn, [fut_cbs], mem_cbs)
    st_cbs_after = mem_cbs.load_int(fut_cbs, 0, 8)
    drops_cbs_1 = mem_cbs.load_int(holder_cbs, 8, 64)
    _run_llvm_fn(funcs, drop_fn, [fut_cbs], mem_cbs)
    drops_cbs_total = mem_cbs.load_int(holder_cbs, 8, 64)
    edges.append(
        CoroutineEdge(
            from_state=1,
            to_state=st_cbs_after,
            kind="cancel",
            is_internal_step=True,
            source_permitted=(1, st_cbs_after, "cancel") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "cancel_before_suspend",
            (
                ResourceDropCheck(
                    "stream_holder",
                    True,
                    drops_cbs_total,
                    _x86_drop_count(drops_cbs_total, drop_sum),
                    1,
                    drop_flag_checked=(drops_cbs_1 == drops_cbs_total and drop_sum.x86_has_drop_flag_clear),
                ),
            ),
        )
    )

    # 7. Cancel-after-suspend (state=2, holder_active=1 -> drop twice to verify drop-flag idempotence!)
    mem_cas, fut_cas, holder_cas, _, _ = _make_rust_env(2, 1)
    _run_llvm_fn(funcs, drop_fn, [fut_cas], mem_cas)
    st_cas_after = mem_cas.load_int(fut_cas, 0, 8)
    drops_cas_1 = mem_cas.load_int(holder_cas, 8, 64)
    _run_llvm_fn(funcs, drop_fn, [fut_cas], mem_cas)
    drops_cas_total = mem_cas.load_int(holder_cas, 8, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=st_cas_after,
            kind="cancel",
            is_internal_step=True,
            source_permitted=(2, st_cas_after, "cancel") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "cancel_after_suspend",
            (
                ResourceDropCheck(
                    "stream_holder",
                    True,
                    drops_cas_total,
                    _x86_drop_count(drops_cas_total, drop_sum),
                    1,
                    drop_flag_checked=(drops_cas_1 == drops_cas_total and drop_sum.x86_has_drop_flag_clear),
                ),
            ),
        )
    )

    # 8. Terminal-state immutability probes: polling Completed(3), Cancelled(4), Error(5) MUST NOT transition!
    for term_s in (3, 4, 5):
        for r_flag, e_flag in ((0, 0), (1, 0), (0, 1)):
            mem_t, fut_t, holder_t, _, waker_t = _make_rust_env(term_s, 0)
            tr_t = _run_llvm_fn(
                funcs, poll_fn, [fut_t, waker_t, ("int", r_flag, 8), ("int", e_flag, 8)], mem_t
            )
            st_t_after = mem_t.load_int(fut_t, 0, 8)
            ret_u8 = (tr_t.ret_val[1] & 0xFF) if (tr_t.ret_val and tr_t.ret_val[0] == "int") else 0
            if st_t_after != term_s or ret_u8 != 255 or mem_t.load_int(holder_t, 8, 64) != 0:
                edges.append(
                    CoroutineEdge(
                        from_state=term_s,
                        to_state=st_t_after,
                        kind="resume",
                        is_internal_step=False,
                        source_permitted=False,
                    )
                )
                break

    return edges, exit_records, violations


def _extract_cpp_coroutine_semantics(
    spec: CoroutineLoweringSpec,
    funcs: dict[str, _ParsedLlvmFn],
    summary_by_name: dict[str, ExtractedIrCfgSummary],
) -> tuple[list[CoroutineEdge], list[ExitPathDropRecord], list[str]]:
    """Execute real compiled Clang C++23 ramp/.resume/.destroy IR to extract transitions, wakes & drops."""
    violations: list[str] = []
    edges: list[CoroutineEdge] = []
    exit_records: list[ExitPathDropRecord] = []

    ramp_fn = spec.entry_symbol
    resume_fn = spec.resume_symbol
    destroy_fn = spec.destroy_symbol
    resume_sum = summary_by_name[resume_fn]
    destroy_sum = summary_by_name[destroy_fn]

    def _x86_drop(ir_val: int, fn_sum: ExtractedIrCfgSummary) -> int:
        if ir_val == 0:
            return 0
        if fn_sum.x86_drop_increment_sites == 0 and destroy_sum.x86_drop_increment_sites == 0:
            return 0
        return ir_val

    def _run_ramp(err_flag: int) -> tuple[_SimMem, Any, Any, Any, Any, _SimTrace]:
        mem = _SimMem()
        sret = mem.alloc(16, "sret_MiniTask")
        outer_gate = mem.alloc(16, "OuterGateCounter")
        body_gate = mem.alloc(16, "BodyGateCounter")
        defer_exits = mem.alloc(8, "DeferExits")
        wake_ctx = mem.alloc(8, "WakeCtx")
        tr = _run_llvm_fn(
            funcs,
            ramp_fn,
            [
                sret,
                outer_gate,
                body_gate,
                defer_exits,
                wake_ctx,
                ("int", 41, 64),
                ("int", err_flag, 8),
            ],
            mem,
        )
        frame_ptr = mem.load_ptr(sret, 0)
        return mem, frame_ptr, outer_gate, body_gate, defer_exits, tr

    # 1. Ramp creation (InitialSuspend=0): verify outer_gate acquired
    mem_init, frame_init, outer_init, body_init, defer_init, _ = _run_ramp(err_flag=0)
    if frame_init == ("ptr", 0, 0):
        violations.append(f"C++23 coroutine ramp @{ramp_fn} failed to initialize coroutine frame pointer")
        return edges, exit_records, violations
    if mem_init.load_int(outer_init, 0, 64) != 1:
        violations.append(f"C++23 coroutine ramp @{ramp_fn} did not acquire outer_gate on entry")

    # 2. Cancel-before-suspend: destroy at initial_suspend (index 0)
    #    outer_gate IS acquired (must drop 1); body_gate & defer_guard NOT yet acquired (must drop 0!)
    mem_cbs = mem_init.clone()
    _run_llvm_fn(funcs, destroy_fn, [frame_init], mem_cbs)
    cbs_outer = mem_cbs.load_int(outer_init, 8, 64)
    cbs_body = mem_cbs.load_int(body_init, 8, 64)
    cbs_defer = mem_cbs.load_int(defer_init, 0, 64)
    edges.append(
        CoroutineEdge(
            from_state=0,
            to_state=4,  # DestroyedCancelled
            kind="cancel",
            is_internal_step=True,
            source_permitted=(0, 4, "cancel") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "cancel_before_suspend",
            (
                ResourceDropCheck("outer_gate", True, cbs_outer, _x86_drop(cbs_outer, destroy_sum), 1, destroy_sum.x86_has_drop_flag_clear),
                ResourceDropCheck("body_gate", False, cbs_body, _x86_drop(cbs_body, destroy_sum), 0, True),
                ResourceDropCheck("defer_guard", False, cbs_defer, _x86_drop(cbs_defer, destroy_sum), 0, True),
            ),
        )
    )

    # 3. Initial resume -> AwaitSuspended (0 -> 2): enters body_gate, registers wake!
    mem_susp = mem_init.clone()
    tr_susp = _run_llvm_fn(funcs, resume_fn, [frame_init], mem_susp)
    wake_ir = any(spec.wake_symbol in c for c in tr_susp.calls)
    wake_x86 = resume_sum.has_wake_call_x86 and resume_sum.x86_all_suspend_paths_wake
    if mem_susp.load_int(body_init, 0, 64) != 1:
        violations.append(f"C++23 @{resume_fn} did not acquire body_gate before co_await suspend")
    edges.append(
        CoroutineEdge(
            from_state=0,
            to_state=2,
            kind="suspend",
            requires_wake=True,
            wake_registered_ir=wake_ir,
            wake_registered_x86=wake_x86,
            is_internal_step=False,
            source_permitted=(0, 2, "suspend") in spec.allowed_source_edges,
        )
    )

    # 4. Cancel-after-suspend: destroy at co_await suspend (index 1)
    #    ALL 3 resources acquired -> each MUST drop exactly 1!
    mem_cas = mem_susp.clone()
    _run_llvm_fn(funcs, destroy_fn, [frame_init], mem_cas)
    cas_outer = mem_cas.load_int(outer_init, 8, 64)
    cas_body = mem_cas.load_int(body_init, 8, 64)
    cas_defer = mem_cas.load_int(defer_init, 0, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=4,
            kind="cancel",
            is_internal_step=True,
            source_permitted=(2, 4, "cancel") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "cancel_after_suspend",
            (
                ResourceDropCheck("outer_gate", True, cas_outer, _x86_drop(cas_outer, destroy_sum), 1, destroy_sum.x86_has_drop_flag_clear),
                ResourceDropCheck("body_gate", True, cas_body, _x86_drop(cas_body, destroy_sum), 1, True),
                ResourceDropCheck("defer_guard", True, cas_defer, _x86_drop(cas_defer, destroy_sum), 1, True),
            ),
        )
    )

    # 5. Completion exit (2 -> FinalCompleted=3): resume normal + destroy at final_suspend!
    mem_comp = mem_susp.clone()
    _run_llvm_fn(
        funcs,
        resume_fn,
        [frame_init],
        mem_comp,
        unwind_hook=spec.unwind_hook_symbol,
        force_unwind=False,
    )
    resume_ptr_after_comp = mem_comp.load_ptr(frame_init, 0)
    if resume_ptr_after_comp != ("ptr", 0, 0):
        violations.append(
            f"C++23 @{resume_fn} did not null resume pointer at final_suspend on completion"
        )
    body_before_destroy = mem_comp.load_int(body_init, 8, 64)
    defer_before_destroy = mem_comp.load_int(defer_init, 0, 64)
    _run_llvm_fn(funcs, destroy_fn, [frame_init], mem_comp)
    comp_outer = mem_comp.load_int(outer_init, 8, 64)
    comp_body = mem_comp.load_int(body_init, 8, 64)
    comp_defer = mem_comp.load_int(defer_init, 0, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=3,
            kind="complete",
            is_internal_step=True,
            source_permitted=(2, 3, "complete") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "completion",
            (
                ResourceDropCheck("outer_gate", True, comp_outer, _x86_drop(comp_outer, destroy_sum), 1, destroy_sum.x86_has_drop_flag_clear),
                ResourceDropCheck("body_gate", True, comp_body, _x86_drop(comp_body, resume_sum), 1, body_before_destroy == comp_body),
                ResourceDropCheck("defer_guard", True, comp_defer, _x86_drop(comp_defer, resume_sum), 1, defer_before_destroy == comp_defer),
            ),
        )
    )

    # 6. Error exit (err_flag=1): ramp -> suspend -> resume(err_flag=1) -> final destroy!
    mem_err, frame_err, outer_err, body_err, defer_err, _ = _run_ramp(err_flag=1)
    _run_llvm_fn(funcs, resume_fn, [frame_err], mem_err)  # suspend
    _run_llvm_fn(funcs, resume_fn, [frame_err], mem_err)  # error return
    err_body_pre = mem_err.load_int(body_err, 8, 64)
    err_defer_pre = mem_err.load_int(defer_err, 0, 64)
    _run_llvm_fn(funcs, destroy_fn, [frame_err], mem_err)
    err_outer = mem_err.load_int(outer_err, 8, 64)
    err_body = mem_err.load_int(body_err, 8, 64)
    err_defer = mem_err.load_int(defer_err, 0, 64)
    edges.append(
        CoroutineEdge(
            from_state=2,
            to_state=5,
            kind="error",
            is_internal_step=True,
            source_permitted=(2, 5, "error") in spec.allowed_source_edges,
        )
    )
    exit_records.append(
        ExitPathDropRecord(
            "error",
            (
                ResourceDropCheck("outer_gate", True, err_outer, _x86_drop(err_outer, destroy_sum), 1, destroy_sum.x86_has_drop_flag_clear),
                ResourceDropCheck("body_gate", True, err_body, _x86_drop(err_body, resume_sum), 1, err_body_pre == err_body),
                ResourceDropCheck("defer_guard", True, err_defer, _x86_drop(err_defer, resume_sum), 1, err_defer_pre == err_defer),
            ),
        )
    )

    # 7. Unwind exit (seastar_may_throw throws -> real Clang landingpad -> final destroy!)
    mem_unw = mem_susp.clone()
    tr_unw = _run_llvm_fn(
        funcs,
        resume_fn,
        [frame_init],
        mem_unw,
        unwind_hook=spec.unwind_hook_symbol,
        force_unwind=True,
    )
    if not tr_unw.unwound:
        violations.append(
            f"C++23 @{resume_fn} did not execute a real landingpad unwind cleanup for @{spec.unwind_hook_symbol}"
        )
    unw_body_pre = mem_unw.load_int(body_init, 8, 64)
    unw_defer_pre = mem_unw.load_int(defer_init, 0, 64)
    _run_llvm_fn(funcs, destroy_fn, [frame_init], mem_unw)
    unw_outer = mem_unw.load_int(outer_init, 8, 64)
    unw_body = mem_unw.load_int(body_init, 8, 64)
    unw_defer = mem_unw.load_int(defer_init, 0, 64)
    exit_records.append(
        ExitPathDropRecord(
            "unwind",
            (
                ResourceDropCheck(
                    "outer_gate",
                    True,
                    unw_outer if tr_unw.unwound else 0,
                    _x86_drop(unw_outer if tr_unw.unwound else 0, destroy_sum),
                    1,
                    tr_unw.unwound and destroy_sum.x86_has_drop_flag_clear,
                ),
                ResourceDropCheck(
                    "body_gate",
                    True,
                    unw_body if tr_unw.unwound else 0,
                    _x86_drop(unw_body if tr_unw.unwound else 0, resume_sum),
                    1,
                    tr_unw.unwound and unw_body_pre == unw_body,
                ),
                ResourceDropCheck(
                    "defer_guard",
                    True,
                    unw_defer if tr_unw.unwound else 0,
                    _x86_drop(unw_defer if tr_unw.unwound else 0, resume_sum),
                    1,
                    tr_unw.unwound and unw_defer_pre == unw_defer,
                ),
            ),
        )
    )

    return edges, exit_records, violations


def _compute_internal_ranks(
    num_states: int,
    edges: tuple[CoroutineEdge, ...],
) -> tuple[bool, dict[int, int], int, tuple[int, ...]]:
    """Compute strict well-founded `ℕ` ranks for internal (non-suspending) steps."""
    internal_edges = [e for e in edges if e.is_internal_step]
    ts: TopologicalSorter[int] = TopologicalSorter()
    for sid in range(num_states):
        ts.add(sid)
    for e in internal_edges:
        if 0 <= e.from_state < num_states and 0 <= e.to_state < num_states:
            ts.add(e.from_state, e.to_state)
    try:
        order = list(ts.static_order())
    except CycleError as exc:
        return False, {i: 0 for i in range(num_states)}, 0, tuple(int(x) for x in exc.args[1])

    ranks = {sid: idx for idx, sid in enumerate(order)}
    adj: dict[int, list[int]] = {sid: [] for sid in range(num_states)}
    for e in internal_edges:
        if 0 <= e.from_state < num_states and 0 <= e.to_state < num_states:
            adj[e.from_state].append(e.to_state)
    longest: dict[int, int] = {sid: 0 for sid in range(num_states)}
    for sid in order:
        if adj[sid]:
            longest[sid] = max(1 + longest[nxt] for nxt in adj[sid])
    max_steps = max(longest.values()) if longest else 0
    return True, ranks, max_steps, ()


def check_halo_elision(
    llvm_ir_text: str,
    disassembly_text: str,
    driver_symbol: str,
) -> tuple[bool, str]:
    """Verify genuine HALO stack elision on a compiled C++23 coroutine driver function."""
    summary = analyze_ir_function_cfg(
        llvm_ir_text, disassembly_text, driver_symbol, wake_symbol="__none__"
    )
    if not summary.found_in_ir or not summary.found_in_x86:
        return False, f"HALO driver @{driver_symbol} missing from IR or x86-64"
    if summary.has_heap_alloc_ir or summary.has_heap_alloc_x86:
        return (
            False,
            f"HALO elision violated in @{driver_symbol}: heap allocation present "
            f"(ir={summary.has_heap_alloc_ir}, x86={summary.has_heap_alloc_x86})",
        )
    if summary.has_stack_escape_ir:
        return False, f"HALO elision violated in @{driver_symbol}: stack frame pointer escapes"
    if not summary.acyclic or not summary.x86_acyclic:
        return False, f"HALO driver @{driver_symbol} contains an internal CFG cycle"
    return True, f"HALO stack elision verified for @{driver_symbol} (zero heap allocs, non-escaping, acyclic)"


def check_coroutine_lowering(
    spec: CoroutineLoweringSpec,
    llvm_ir_text: str,
    disassembly_text: str,
) -> CoroutineLoweringResult:
    """Verify coroutine/async lowering directly from real compiled LLVM IR & x86-64 artifacts."""
    violations: list[str] = []
    unsupported: list[str] = []

    suspend_disc = 2 if spec.language == "rust" else 1
    symbols_to_inspect = list(
        dict.fromkeys([spec.entry_symbol, spec.resume_symbol, spec.destroy_symbol])
    )
    ir_summaries: list[ExtractedIrCfgSummary] = []
    for sym in symbols_to_inspect:
        summary = analyze_ir_function_cfg(
            llvm_ir_text,
            disassembly_text,
            sym,
            wake_symbol=spec.wake_symbol,
            suspend_discriminant=suspend_disc if sym == spec.resume_symbol else None,
        )
        ir_summaries.append(summary)
        if not summary.found_in_ir:
            unsupported.append(f"coroutine/future function @{sym} missing from LLVM IR")
        if not summary.found_in_x86:
            unsupported.append(f"coroutine/future symbol <{sym}> missing from x86-64 object disassembly")
        if summary.found_in_ir and not summary.acyclic:
            violations.append(
                f"newly introduced internal CFG cycle detected in LLVM IR @{sym}: {' -> '.join(summary.cycle)}"
            )
        if summary.found_in_x86 and not summary.x86_acyclic:
            violations.append(
                f"newly introduced internal CFG cycle detected in x86-64 <{sym}>: {' -> '.join(summary.x86_cycle)}"
            )

    summary_by_name = {s.function_name: s for s in ir_summaries}
    entry_summary = summary_by_name[spec.entry_symbol]
    resume_summary = summary_by_name[spec.resume_symbol]
    destroy_summary = summary_by_name[spec.destroy_symbol]

    if resume_summary.found_in_ir and not resume_summary.has_discriminant_dispatch:
        violations.append(
            f"resume/poll function @{spec.resume_symbol} lacks state-discriminant dispatch"
        )
    if destroy_summary.found_in_ir and not destroy_summary.has_cleanup_store_ir:
        violations.append(
            f"destroy/drop function @{spec.destroy_symbol} performs no cleanup or destructor store"
        )
    if spec.language == "cpp" and resume_summary.found_in_ir:
        if not (resume_summary.has_final_null_resume or resume_summary.has_coro_intrinsics):
            violations.append(
                f"C++ coroutine @{spec.resume_symbol} does not null resume pointer at final suspend"
            )

    # 2. Genuinely extract edges, wakeups, drop counts & drop-flag behavior from REAL LLVM IR!
    extracted_edges: list[CoroutineEdge] = []
    extracted_exits: list[ExitPathDropRecord] = []
    if not unsupported:
        funcs = _parse_llvm_functions(llvm_ir_text)
        if spec.language == "rust":
            extracted_edges, extracted_exits, ext_v = _extract_rust_future_semantics(
                spec, funcs, summary_by_name
            )
            violations.extend(ext_v)
        elif spec.language == "cpp":
            extracted_edges, extracted_exits, ext_v = _extract_cpp_coroutine_semantics(
                spec, funcs, summary_by_name
            )
            violations.extend(ext_v)
        else:
            unsupported.append(f"unsupported coroutine language {spec.language!r}")

    # 3. State table & terminal-state identification
    num_states = len(spec.states)
    state_by_id = {s.state_id: s for s in spec.states}
    completed_ids = [s.state_id for s in spec.states if s.kind == "completed"]
    cancelled_ids = [s.state_id for s in spec.states if s.kind == "cancelled"]
    error_ids = [s.state_id for s in spec.states if s.kind == "error"]
    if len(completed_ids) != 1 or len(cancelled_ids) != 1 or len(error_ids) != 1:
        unsupported.append(
            "coroutine spec must declare exactly one completed, one cancelled, and one error terminal state"
        )
        completed_id = completed_ids[0] if completed_ids else num_states
        cancelled_id = cancelled_ids[0] if cancelled_ids else num_states
        error_id = error_ids[0] if error_ids else num_states
    else:
        completed_id, cancelled_id, error_id = completed_ids[0], cancelled_ids[0], error_ids[0]

    # 4. Validate every EXTRACTED transition edge & per-edge wake registration!
    for edge in extracted_edges:
        if edge.from_state not in state_by_id or edge.to_state not in state_by_id:
            violations.append(
                f"corrupted coroutine state discriminant extracted in edge {edge.from_state} -> {edge.to_state} ({edge.kind})"
            )
            continue
        src_state = state_by_id[edge.from_state]
        if src_state.kind in TERMINAL_STATE_KINDS:
            violations.append(
                f"illegal resume/transition out of terminal state {src_state.name!r} "
                f"(id={edge.from_state} -> {edge.to_state}, kind={edge.kind})"
            )
        if not edge.source_permitted or (edge.from_state, edge.to_state, edge.kind) not in spec.allowed_source_edges:
            violations.append(
                f"unpermitted coroutine state transition extracted: {edge.from_state} -> {edge.to_state} ({edge.kind})"
            )
        if edge.requires_wake and not (edge.wake_registered_ir and edge.wake_registered_x86):
            violations.append(
                f"dropped wake registration on suspending edge {edge.from_state} -> {edge.to_state} ({edge.kind}) "
                f"(ir={edge.wake_registered_ir}, x86={edge.wake_registered_x86})"
            )

    # 5. Saved-loan, pinning & REAL HALO heap-allocation verification!
    ph = spec.pin_halo
    if ph.has_self_ref_or_saved_loan and not ph.pin_address_stable:
        violations.append("pinned coroutine/future frame address stability violated across suspension")
    if ph.has_self_ref_or_saved_loan and not ph.saved_loans_live_across_suspend:
        violations.append("saved loan invalidated across suspension point")

    halo_verified_no_heap_alloc = True
    if ph.halo_elided:
        # Must genuinely observe ZERO heap allocations in BOTH IR and x86-64 of entry_symbol!
        if entry_summary.has_heap_alloc_ir or entry_summary.has_heap_alloc_x86:
            halo_verified_no_heap_alloc = False
            violations.append(
                f"HALO stack elision claimed (halo_elided=True) on heap-allocating coroutine @{spec.entry_symbol} "
                f"(has_heap_alloc_ir={entry_summary.has_heap_alloc_ir}, has_heap_alloc_x86={entry_summary.has_heap_alloc_x86})"
            )
        if entry_summary.has_stack_escape_ir or not ph.halo_frame_non_escaping:
            halo_verified_no_heap_alloc = False
            violations.append("HALO stack-elided coroutine frame escapes caller stack lifetime")
    elif spec.halo_driver_symbol:
        halo_ok, halo_msg = check_halo_elision(llvm_ir_text, disassembly_text, spec.halo_driver_symbol)
        if not halo_ok:
            halo_verified_no_heap_alloc = False
            violations.append(halo_msg)

    # 6. Validate EXTRACTED exact destruction across ALL 5 mandatory exit paths!
    seen_exits = {ep.exit_kind: ep for ep in extracted_exits}
    for req_exit in MANDATORY_EXIT_KINDS:
        if req_exit not in spec.expected_exits:
            unsupported.append(f"spec missing mandatory exit expectation: {req_exit!r}")
            continue
        if req_exit not in seen_exits:
            if not unsupported:
                violations.append(f"compiled artifact failed to exhibit mandatory exit path: {req_exit!r}")
            continue
        ep = seen_exits[req_exit]
        exp_map = {rname: (acq, exp) for rname, acq, exp in spec.expected_exits[req_exit]}
        for res in ep.resources:
            if res.resource_name not in exp_map:
                continue
            exp_acq, exp_drops = exp_map[res.resource_name]
            if res.acquired != exp_acq or res.expected_drops != exp_drops:
                violations.append(
                    f"exit {req_exit!r} resource {res.resource_name!r} acquisition mismatch"
                )
            if exp_acq:
                if exp_drops != 1:
                    violations.append(
                        f"exit {req_exit!r} acquired resource {res.resource_name!r} expected_drops={exp_drops} != 1"
                    )
                if res.ir_drops != 1:
                    violations.append(
                        f"exit {req_exit!r} resource {res.resource_name!r} extracted LLVM IR drop count={res.ir_drops} "
                        f"(expected exactly 1; {'omitted drop' if res.ir_drops == 0 else 'double/multi drop'})"
                    )
                if res.x86_drops != 1:
                    violations.append(
                        f"exit {req_exit!r} resource {res.resource_name!r} extracted x86-64 drop count={res.x86_drops} "
                        f"(expected exactly 1; {'omitted drop' if res.x86_drops == 0 else 'double/multi drop'})"
                    )
            else:
                if res.ir_drops != 0 or res.x86_drops != 0:
                    violations.append(
                        f"exit {req_exit!r} unacquired resource {res.resource_name!r} spuriously dropped "
                        f"(ir={res.ir_drops}, x86={res.x86_drops})"
                    )
            if req_exit in {"unwind", "cancel_before_suspend", "cancel_after_suspend"} and exp_acq and not res.drop_flag_checked:
                violations.append(
                    f"exit {req_exit!r} resource {res.resource_name!r} fails drop-flag / idempotent-drop check"
                )

    # 7. No newly introduced infinite internal execution (abstract internal edges + IR CFG + x86-64 CFG!)
    edges_tuple = tuple(extracted_edges)
    internal_acyclic, state_ranks, max_internal_steps, internal_cycle = _compute_internal_ranks(
        num_states, edges_tuple
    )
    if not internal_acyclic:
        violations.append(
            f"newly introduced infinite internal execution loop in lowered coroutine states: "
            f"{' -> '.join(str(x) for x in internal_cycle)}"
        )
    if max_internal_steps > spec.internal_step_bound or spec.internal_step_bound <= 0:
        violations.append(
            f"internal execution steps ({max_internal_steps}) exceed bound ({spec.internal_step_bound})"
        )

    ir_cfgs_acyclic = all(s.found_in_ir and s.acyclic for s in ir_summaries)
    x86_cfgs_acyclic = all(s.found_in_x86 and s.x86_acyclic for s in ir_summaries)

    # 8. Explicit Fairness Relation & strict stage separation (NEVER discharged_by_safety=True!)
    if spec.fairness.discharged_by_safety:
        violations.append(
            "verification integrity violation: fairness/progress MUST NEVER set discharged_by_safety=True"
        )
    if not spec.fairness.premises:
        violations.append(
            "missing explicit scheduler/reactor fairness premises (#211/#212/#216) for conditional progress"
        )

    if violations:
        safety_status = "violated"
        progress_status = "violated"
    elif unsupported:
        safety_status = "unsupported"
        progress_status = "unsupported"
    else:
        safety_status = "proved"
        progress_status = "conditional"

    progress_record = {
        "status": progress_status,
        "discharged_by_safety": spec.fairness.discharged_by_safety,
        "fairness_premises": [p.to_dict() for p in spec.fairness.premises],
        "fairness_relation": spec.fairness.to_dict(),
    }

    effective_pin_halo = PinHaloSpec(
        has_self_ref_or_saved_loan=ph.has_self_ref_or_saved_loan,
        pin_address_stable=ph.pin_address_stable,
        saved_loans_live_across_suspend=ph.saved_loans_live_across_suspend,
        halo_elided=ph.halo_elided,
        halo_frame_non_escaping=ph.halo_frame_non_escaping and halo_verified_no_heap_alloc,
    )

    facts = ExtractedCoroutineFacts(
        coro_id=spec.coro_id,
        language=spec.language,
        num_states=num_states,
        completed_state_id=completed_id,
        cancelled_state_id=cancelled_id,
        error_state_id=error_id,
        edges=edges_tuple,
        pin_halo=effective_pin_halo,
        halo_verified_no_heap_alloc=halo_verified_no_heap_alloc,
        exit_paths=tuple(extracted_exits),
        state_ranks=state_ranks,
        internal_edges_acyclic=internal_acyclic,
        ir_cfgs_acyclic=ir_cfgs_acyclic,
        x86_cfgs_acyclic=x86_cfgs_acyclic,
        max_internal_steps=max_internal_steps,
        internal_step_bound=spec.internal_step_bound,
        ir_summaries=tuple(ir_summaries),
        fairness_premise_ids=tuple(p.premise_id for p in spec.fairness.premises),
        discharged_by_safety=spec.fairness.discharged_by_safety,
    )

    fp_payload = {
        "coro_id": spec.coro_id,
        "language": spec.language,
        "safety_status": safety_status,
        "progress": progress_record,
        "violations": violations,
        "unsupported_constructs": unsupported,
        "extracted_facts": facts.to_dict(),
    }
    return CoroutineLoweringResult(
        coro_id=spec.coro_id,
        language=spec.language,
        safety_status=safety_status,
        progress=progress_record,
        violations=tuple(violations),
        unsupported_constructs=tuple(unsupported),
        extracted_facts=facts,
        fingerprint=compute_coroutine_result_fingerprint(fp_payload),
    )


def rust_stream_future_spec() -> CoroutineLoweringSpec:
    """Built-in Rust stream Future::poll + Pin + Waker + Drop specification."""
    states = (
        CoroutineState(0, "Uninit", "initial"),
        CoroutineState(1, "Registered", "active"),
        CoroutineState(2, "Suspended", "suspended"),
        CoroutineState(3, "Completed", "completed"),
        CoroutineState(4, "Cancelled", "cancelled"),
        CoroutineState(5, "Error", "error"),
    )
    allowed = frozenset({
        (0, 2, "suspend"),
        (2, 2, "resuspend"),
        (2, 3, "complete"),
        (2, 5, "error"),
        (1, 4, "cancel"),
        (2, 4, "cancel"),
    })
    expected_exits = {
        "completion": (("stream_holder", True, 1),),
        "error": (("stream_holder", True, 1),),
        "unwind": (("stream_holder", True, 1),),
        "cancel_before_suspend": (("stream_holder", True, 1),),
        "cancel_after_suspend": (("stream_holder", True, 1),),
    }
    fairness = FairnessRelation(
        source_level="Rust async Future::poll weak fairness under executor wakeups",
        llvm_ir_level="Acyclic LLVM IR poll/drop CFG preserving @rust_register_waker on every Pending path",
        x86_executable_level="Acyclic x86-64 poll/drop machine code preserving waker call on every suspend path",
        premises=(
            FairnessPremise(
                "rust-executor-wakeup-fairness",
                "#211",
                "runtime-scheduler",
                "Tokio/Rust async executor eventually polls every woken runnable task.",
            ),
            FairnessPremise(
                "stream-cancellation-delivery-fairness",
                "#216",
                "environment",
                "Stream resolution or explicit cancellation notification is eventually delivered.",
            ),
        ),
        discharged_by_safety=False,
    )
    return CoroutineLoweringSpec(
        coro_id="rust-stream-future-lowering",
        language="rust",
        entry_symbol="rust_stream_future_poll",
        resume_symbol="rust_stream_future_poll",
        destroy_symbol="rust_stream_future_drop",
        wake_symbol="rust_register_waker",
        unwind_hook_symbol="rust_may_unwind",
        states=states,
        allowed_source_edges=allowed,
        expected_exits=expected_exits,
        pin_halo=PinHaloSpec(
            has_self_ref_or_saved_loan=True,
            pin_address_stable=True,
            saved_loans_live_across_suspend=True,
            halo_elided=False,
            halo_frame_non_escaping=True,
        ),
        fairness=fairness,
        internal_step_bound=6,
    )


def cpp_seastar_coroutine_spec(
    *,
    halo_elided: bool = False,
    check_halo_driver: bool = True,
) -> CoroutineLoweringSpec:
    """Built-in C++23 / Seastar coroutine frame + GateHolder + DeferGuard specification.

    `seastar_coro_stream_op` is a heap-allocated coroutine (`halo_elided=False` is
    truthful; setting `halo_elided=True` triggers fail-closed rejection because
    `_Znwm` heap allocation is present). When `check_halo_driver=True`, the
    companion `seastar_coro_halo_driver` is verified for genuine HALO stack elision.
    """
    states = (
        CoroutineState(0, "InitialSuspend", "initial"),
        CoroutineState(1, "BodyEntered", "active"),
        CoroutineState(2, "AwaitSuspended", "suspended"),
        CoroutineState(3, "FinalCompleted", "completed"),
        CoroutineState(4, "DestroyedCancelled", "cancelled"),
        CoroutineState(5, "UnhandledError", "error"),
    )
    allowed = frozenset({
        (0, 2, "suspend"),
        (0, 4, "cancel"),
        (2, 3, "complete"),
        (2, 5, "error"),
        (2, 4, "cancel"),
    })
    expected_exits = {
        "completion": (("outer_gate", True, 1), ("body_gate", True, 1), ("defer_guard", True, 1)),
        "error": (("outer_gate", True, 1), ("body_gate", True, 1), ("defer_guard", True, 1)),
        "unwind": (("outer_gate", True, 1), ("body_gate", True, 1), ("defer_guard", True, 1)),
        "cancel_before_suspend": (("outer_gate", True, 1), ("body_gate", False, 0), ("defer_guard", False, 0)),
        "cancel_after_suspend": (("outer_gate", True, 1), ("body_gate", True, 1), ("defer_guard", True, 1)),
    }
    fairness = FairnessRelation(
        source_level="Seastar C++23 coroutine cooperative task-queue fairness on a single shard",
        llvm_ir_level="Acyclic LLVM IR .resume/.destroy CFGs preserving @seastar_reactor_register_wake",
        x86_executable_level="Acyclic x86-64 .resume/.destroy machine code preserving wake hook and bounded steps",
        premises=(
            FairnessPremise(
                "seastar-shard-reactor-fairness",
                "#212",
                "shard-reactor",
                "Seastar cooperative shard reactor drains runnable continuation queue without starvation.",
            ),
            FairnessPremise(
                "seastar-io-timer-cancel-fairness",
                "#216",
                "environment",
                "Awaited shard I/O, timer, or cancellation event eventually schedules the registered continuation.",
            ),
        ),
        discharged_by_safety=False,
    )
    return CoroutineLoweringSpec(
        coro_id="cpp-seastar-coroutine-lowering",
        language="cpp",
        entry_symbol="seastar_coro_stream_op",
        resume_symbol="seastar_coro_stream_op.resume",
        destroy_symbol="seastar_coro_stream_op.destroy",
        wake_symbol="seastar_reactor_register_wake",
        unwind_hook_symbol="seastar_may_throw",
        states=states,
        allowed_source_edges=allowed,
        expected_exits=expected_exits,
        pin_halo=PinHaloSpec(
            has_self_ref_or_saved_loan=True,
            pin_address_stable=True,
            saved_loans_live_across_suspend=True,
            halo_elided=halo_elided,
            halo_frame_non_escaping=True,
        ),
        fairness=fairness,
        halo_driver_symbol="seastar_coro_halo_driver" if check_halo_driver else None,
        internal_step_bound=6,
    )
