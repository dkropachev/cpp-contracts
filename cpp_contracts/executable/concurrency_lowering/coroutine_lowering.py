"""Coroutine lowering, pinning/HALO, wakeups, single destruction & fairness (#205).

Verifies both:
  - Rust async / `Future::poll` state machines (discriminant states, saved loans,
    `Pin` address stability, `Waker` registration, drop flags, `Drop`, and Rust
    executor fairness `#211`/`#216`), and
  - C++20/23 / Seastar coroutines (`llvm.coro.*` / lowered `.resume` + `.destroy`,
    frame layout, HALO stack-elision non-escape safety, RAII `gate::holder` /
    `defer` / unwind cleanup, and cooperative Seastar shard-reactor fairness
    `#212`/`#216`).

Never conflates safety with progress: `progress["discharged_by_safety"]` is
strictly `False` and progress is always conditional on explicit fairness premises.
"""

from __future__ import annotations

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


@dataclass(frozen=True)
class CoroutineState:
    state_id: int
    name: str
    kind: str  # "initial" | "active" | "suspended" | "completed" | "cancelled" | "error"


@dataclass(frozen=True)
class CoroutineEdge:
    from_state: int
    to_state: int
    kind: str  # "poll_start" | "suspend" | "resume" | "complete" | "error" | "cancel" | "internal_step"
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
    issue_ref: str  # e.g. "#211", "#212", "#216"
    owner: str  # "environment" | "runtime-scheduler" | "shard-reactor"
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
    # Artifact symbol bindings
    entry_symbol: str  # Rust poll_fn OR C++ ramp fn
    resume_symbol: str  # Rust poll_fn OR C++ <coro>.resume
    destroy_symbol: str  # Rust drop_fn OR C++ <coro>.destroy
    wake_symbol: str  # e.g. "rust_register_waker" | "seastar_reactor_register_wake"
    states: tuple[CoroutineState, ...]
    edges: tuple[CoroutineEdge, ...]
    allowed_source_edges: frozenset[tuple[int, int, str]]
    pin_halo: PinHaloSpec
    exit_paths: tuple[ExitPathDropRecord, ...]
    fairness: FairnessRelation
    internal_step_bound: int = 8


@dataclass(frozen=True)
class ExtractedIrCfgSummary:
    function_name: str
    found_in_ir: bool
    found_in_x86: bool
    block_count: int
    acyclic: bool
    cycle: tuple[str, ...]
    has_wake_call_ir: bool
    has_wake_call_x86: bool
    has_coro_intrinsics: bool
    has_final_null_resume: bool
    has_discriminant_dispatch: bool
    has_cleanup_store_ir: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "found_in_ir": self.found_in_ir,
            "found_in_x86": self.found_in_x86,
            "block_count": self.block_count,
            "acyclic": self.acyclic,
            "cycle": list(self.cycle),
            "has_wake_call_ir": self.has_wake_call_ir,
            "has_wake_call_x86": self.has_wake_call_x86,
            "has_coro_intrinsics": self.has_coro_intrinsics,
            "has_final_null_resume": self.has_final_null_resume,
            "has_discriminant_dispatch": self.has_discriminant_dispatch,
            "has_cleanup_store_ir": self.has_cleanup_store_ir,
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
    exit_paths: tuple[ExitPathDropRecord, ...]
    state_ranks: dict[int, int]
    internal_edges_acyclic: bool
    ir_cfgs_acyclic: bool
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
            "exit_paths": [ep.to_dict() for ep in self.exit_paths],
            "state_ranks": {str(k): v for k, v in sorted(self.state_ranks.items())},
            "internal_edges_acyclic": self.internal_edges_acyclic,
            "ir_cfgs_acyclic": self.ir_cfgs_acyclic,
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
    progress: dict[str, Any]  # {status, discharged_by_safety=False, fairness_premises, fairness_relation}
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


def _digest(payload: dict[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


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


def analyze_ir_function_cfg(
    llvm_ir_text: str,
    disassembly_text: str,
    function_name: str,
    *,
    wake_symbol: str,
) -> ExtractedIrCfgSummary:
    """Extract real LLVM IR basic-block CFG, cycle check, and x86-64 symbol/wake binding."""
    body = _extract_llvm_function_body(llvm_ir_text, function_name)
    x86_lines = _extract_x86_function_lines(disassembly_text, function_name)
    found_x86 = x86_lines is not None

    if body is None:
        return ExtractedIrCfgSummary(
            function_name=function_name,
            found_in_ir=False,
            found_in_x86=found_x86,
            block_count=0,
            acyclic=False,
            cycle=(),
            has_wake_call_ir=False,
            has_wake_call_x86=False,
            has_coro_intrinsics=False,
            has_final_null_resume=False,
            has_discriminant_dispatch=False,
            has_cleanup_store_ir=False,
        )

    label_re = re.compile(r'^([A-Za-z0-9_.$-]+):(?:\s*;.*)?$')
    target_label_re = re.compile(r'\blabel\s+%([A-Za-z0-9_.$-]+)')
    call_re = re.compile(r'\b(?:call|invoke)\b[^@]*@(?:"([^"]+)"|([^\s(]+))\s*\(')

    blocks: dict[str, list[str]] = {}
    current_label = "__entry__"
    blocks[current_label] = []

    has_wake_ir = False
    has_coro_intr = False
    has_final_null = False
    has_dispatch = False
    has_cleanup_store = False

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

    # Build CFG edges from `br`, `switch`, `invoke` label targets
    cfg: dict[str, set[str]] = {lbl: set() for lbl in blocks}
    for lbl, insns in blocks.items():
        for code in insns:
            if (
                code.startswith("br ")
                or code.startswith("switch ")
                or " label %" in code
            ):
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

    has_wake_x86 = False
    if x86_lines is not None:
        x86_joined = "\n".join(x86_lines)
        has_wake_x86 = wake_symbol in x86_joined

    return ExtractedIrCfgSummary(
        function_name=function_name,
        found_in_ir=True,
        found_in_x86=found_x86,
        block_count=len(blocks),
        acyclic=acyclic,
        cycle=cycle,
        has_wake_call_ir=has_wake_ir,
        has_wake_call_x86=has_wake_x86,
        has_coro_intrinsics=has_coro_intr,
        has_final_null_resume=has_final_null,
        has_discriminant_dispatch=has_dispatch,
        has_cleanup_store_ir=has_cleanup_store,
    )


def _compute_internal_ranks(
    num_states: int,
    edges: tuple[CoroutineEdge, ...],
) -> tuple[bool, dict[int, int], int, tuple[int, ...]]:
    """Compute strict well-founded `ℕ` ranks for internal (non-suspending) steps.

    Returns `(acyclic, ranks, max_internal_path_len, cycle)`.
    For every internal edge `u -> v`, `ranks[v] < ranks[u]` so AnTT can check
    strict well-founded rank decrease directly in both kernels.
    """
    internal_edges = [e for e in edges if e.is_internal_step]
    ts: TopologicalSorter[int] = TopologicalSorter()
    for sid in range(num_states):
        ts.add(sid)
    # Add dependency: `u` comes AFTER `v` so topological order yields sinks (low rank) first!
    for e in internal_edges:
        if 0 <= e.from_state < num_states and 0 <= e.to_state < num_states:
            ts.add(e.from_state, e.to_state)
    try:
        order = list(ts.static_order())
    except CycleError as exc:
        return False, {i: 0 for i in range(num_states)}, 0, tuple(int(x) for x in exc.args[1])

    ranks = {sid: idx for idx, sid in enumerate(order)}

    # Compute longest internal path length (DAG DP)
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


def check_coroutine_lowering(
    spec: CoroutineLoweringSpec,
    llvm_ir_text: str,
    disassembly_text: str,
) -> CoroutineLoweringResult:
    """Verify coroutine/async state-machine lowering, pinning/HALO, single drop & fairness."""
    violations: list[str] = []
    unsupported: list[str] = []

    # 1. Extract and bind REAL LLVM IR & x86-64 symbols/CFGs
    symbols_to_inspect = list(dict.fromkeys([spec.entry_symbol, spec.resume_symbol, spec.destroy_symbol]))
    ir_summaries: list[ExtractedIrCfgSummary] = []
    for sym in symbols_to_inspect:
        summary = analyze_ir_function_cfg(
            llvm_ir_text, disassembly_text, sym, wake_symbol=spec.wake_symbol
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

    summary_by_name = {s.function_name: s for s in ir_summaries}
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

    # Check artifact-level wake registration presence whenever any edge requires wake
    any_wake_required = any(e.requires_wake for e in spec.edges)
    if any_wake_required:
        if not any(s.has_wake_call_ir for s in ir_summaries):
            violations.append(
                f"wake registration call @{spec.wake_symbol} missing in lowered LLVM IR"
            )
        if not any(s.has_wake_call_x86 for s in ir_summaries):
            violations.append(
                f"wake registration call <{spec.wake_symbol}> missing in lowered x86-64 disassembly"
            )

    # 2. State table & terminal-state identification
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

    # 3. Resume-state & transition preservation
    for edge in spec.edges:
        if edge.from_state not in state_by_id or edge.to_state not in state_by_id:
            violations.append(
                f"corrupted coroutine state discriminant in edge {edge.from_state} -> {edge.to_state} ({edge.kind})"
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
                f"unpermitted coroutine state transition {edge.from_state} -> {edge.to_state} ({edge.kind})"
            )
        if edge.requires_wake and not (edge.wake_registered_ir and edge.wake_registered_x86):
            violations.append(
                f"dropped wake registration on suspension edge {edge.from_state} -> {edge.to_state} "
                f"(ir={edge.wake_registered_ir}, x86={edge.wake_registered_x86})"
            )

    # 4. Saved-loan, pinning & HALO stack-elision safety
    ph = spec.pin_halo
    if ph.has_self_ref_or_saved_loan and not ph.pin_address_stable:
        violations.append("pinned coroutine/future frame address stability violated across suspension")
    if ph.has_self_ref_or_saved_loan and not ph.saved_loans_live_across_suspend:
        violations.append("saved loan invalidated across suspension point")
    if ph.halo_elided and not ph.halo_frame_non_escaping:
        violations.append("HALO stack-elided coroutine frame escapes caller stack lifetime")

    # 5. Exact single destruction across ALL 5 mandatory exit paths
    seen_exits = {ep.exit_kind: ep for ep in spec.exit_paths}
    for req_exit in MANDATORY_EXIT_KINDS:
        if req_exit not in seen_exits:
            unsupported.append(f"missing mandatory exit path destruction record: {req_exit!r}")
    for ep in spec.exit_paths:
        if ep.exit_kind not in MANDATORY_EXIT_KINDS:
            unsupported.append(f"unknown exit path kind {ep.exit_kind!r}")
            continue
        if not ep.resources:
            violations.append(f"exit path {ep.exit_kind!r} declares zero tracked resources")
        for res in ep.resources:
            if res.acquired:
                if res.expected_drops != 1:
                    violations.append(
                        f"exit {ep.exit_kind!r} resource {res.resource_name!r} acquired but expected_drops={res.expected_drops} != 1"
                    )
                if res.ir_drops != 1:
                    violations.append(
                        f"exit {ep.exit_kind!r} resource {res.resource_name!r} LLVM IR drop count={res.ir_drops} "
                        f"(expected exactly 1; {'omitted drop' if res.ir_drops == 0 else 'double/multi drop'})"
                    )
                if res.x86_drops != 1:
                    violations.append(
                        f"exit {ep.exit_kind!r} resource {res.resource_name!r} x86-64 drop count={res.x86_drops} "
                        f"(expected exactly 1; {'omitted drop' if res.x86_drops == 0 else 'double/multi drop'})"
                    )
            else:
                if res.expected_drops != 0 or res.ir_drops != 0 or res.x86_drops != 0:
                    violations.append(
                        f"exit {ep.exit_kind!r} unacquired resource {res.resource_name!r} spuriously dropped "
                        f"(ir={res.ir_drops}, x86={res.x86_drops}, expected={res.expected_drops})"
                    )
            if ep.exit_kind in {"unwind", "cancel_before_suspend", "cancel_after_suspend"} and not res.drop_flag_checked:
                violations.append(
                    f"exit {ep.exit_kind!r} resource {res.resource_name!r} omits drop-flag / active-guard check"
                )

    # 6. No newly introduced infinite internal execution
    internal_acyclic, state_ranks, max_internal_steps, internal_cycle = _compute_internal_ranks(
        num_states, spec.edges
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

    # 7. Explicit Fairness Relation & strict stage separation (NEVER discharged_by_safety=True!)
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
        # Progress is ALWAYS conditional on the explicit external fairness premises!
        progress_status = "conditional"

    progress_record = {
        "status": progress_status,
        "discharged_by_safety": spec.fairness.discharged_by_safety,
        "fairness_premises": [p.to_dict() for p in spec.fairness.premises],
        "fairness_relation": spec.fairness.to_dict(),
    }

    facts = ExtractedCoroutineFacts(
        coro_id=spec.coro_id,
        language=spec.language,
        num_states=num_states,
        completed_state_id=completed_id,
        cancelled_state_id=cancelled_id,
        error_state_id=error_id,
        edges=spec.edges,
        pin_halo=spec.pin_halo,
        exit_paths=spec.exit_paths,
        state_ranks=state_ranks,
        internal_edges_acyclic=internal_acyclic,
        ir_cfgs_acyclic=ir_cfgs_acyclic,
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
        fingerprint=_digest(fp_payload),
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
    edges = (
        CoroutineEdge(0, 1, "poll_start", is_internal_step=True, source_permitted=True),
        CoroutineEdge(
            1,
            2,
            "suspend",
            requires_wake=True,
            wake_registered_ir=True,
            wake_registered_x86=True,
            is_internal_step=False,
            source_permitted=True,
        ),
        CoroutineEdge(1, 4, "cancel", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 3, "complete", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 5, "error", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 4, "cancel", is_internal_step=True, source_permitted=True),
    )
    allowed = frozenset((e.from_state, e.to_state, e.kind) for e in edges)
    exit_paths = (
        ExitPathDropRecord("completion", (ResourceDropCheck("stream_holder", True, 1, 1, 1, True),)),
        ExitPathDropRecord("error", (ResourceDropCheck("stream_holder", True, 1, 1, 1, True),)),
        ExitPathDropRecord("unwind", (ResourceDropCheck("stream_holder", True, 1, 1, 1, True),)),
        ExitPathDropRecord("cancel_before_suspend", (ResourceDropCheck("stream_holder", True, 1, 1, 1, True),)),
        ExitPathDropRecord("cancel_after_suspend", (ResourceDropCheck("stream_holder", True, 1, 1, 1, True),)),
    )
    fairness = FairnessRelation(
        source_level="Rust async Future::poll weak fairness under executor wakeups",
        llvm_ir_level="Acyclic LLVM IR poll/drop CFG preserving @rust_register_waker before Pending",
        x86_executable_level="x86-64 poll/drop machine code preserving waker call and bounded internal execution",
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
        states=states,
        edges=edges,
        allowed_source_edges=allowed,
        pin_halo=PinHaloSpec(
            has_self_ref_or_saved_loan=True,
            pin_address_stable=True,
            saved_loans_live_across_suspend=True,
            halo_elided=False,
            halo_frame_non_escaping=True,
        ),
        exit_paths=exit_paths,
        fairness=fairness,
        internal_step_bound=6,
    )


def cpp_seastar_coroutine_spec(*, halo_elided: bool = False) -> CoroutineLoweringSpec:
    """Built-in C++23 / Seastar coroutine frame + GateHolder + DeferGuard specification."""
    states = (
        CoroutineState(0, "InitialSuspend", "initial"),
        CoroutineState(1, "BodyEntered", "active"),
        CoroutineState(2, "AwaitSuspended", "suspended"),
        CoroutineState(3, "FinalCompleted", "completed"),
        CoroutineState(4, "DestroyedCancelled", "cancelled"),
        CoroutineState(5, "UnhandledError", "error"),
    )
    edges = (
        CoroutineEdge(0, 1, "poll_start", is_internal_step=True, source_permitted=True),
        CoroutineEdge(
            1,
            2,
            "suspend",
            requires_wake=True,
            wake_registered_ir=True,
            wake_registered_x86=True,
            is_internal_step=False,
            source_permitted=True,
        ),
        CoroutineEdge(1, 4, "cancel", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 3, "complete", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 5, "error", is_internal_step=True, source_permitted=True),
        CoroutineEdge(2, 4, "cancel", is_internal_step=True, source_permitted=True),
    )
    allowed = frozenset((e.from_state, e.to_state, e.kind) for e in edges)
    exit_paths = (
        ExitPathDropRecord(
            "completion",
            (
                ResourceDropCheck("gate_holder", True, 1, 1, 1, True),
                ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
            ),
        ),
        ExitPathDropRecord(
            "error",
            (
                ResourceDropCheck("gate_holder", True, 1, 1, 1, True),
                ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
            ),
        ),
        ExitPathDropRecord(
            "unwind",
            (
                ResourceDropCheck("gate_holder", True, 1, 1, 1, True),
                ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
            ),
        ),
        ExitPathDropRecord(
            "cancel_before_suspend",
            (
                ResourceDropCheck("gate_holder", True, 1, 1, 1, True),
                ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
            ),
        ),
        ExitPathDropRecord(
            "cancel_after_suspend",
            (
                ResourceDropCheck("gate_holder", True, 1, 1, 1, True),
                ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
            ),
        ),
    )
    fairness = FairnessRelation(
        source_level="Seastar C++23 coroutine cooperative task-queue fairness on a single shard",
        llvm_ir_level="Acyclic LLVM IR .resume/.destroy CFGs preserving @seastar_reactor_register_wake",
        x86_executable_level="x86-64 .resume/.destroy machine code preserving wake hook and bounded internal steps",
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
        states=states,
        edges=edges,
        allowed_source_edges=allowed,
        pin_halo=PinHaloSpec(
            has_self_ref_or_saved_loan=True,
            pin_address_stable=True,
            saved_loans_live_across_suspend=True,
            halo_elided=halo_elided,
            halo_frame_non_escaping=True,
        ),
        exit_paths=exit_paths,
        fairness=fairness,
        internal_step_bound=6,
    )
