"""Extracted-artifact-bound dual-kernel AnTT replay & receipt validation (#205).

Generates concrete AnTT proof projects bound directly to actual extracted LLVM
IR and x86-64 concurrency/coroutine facts, replays them through BOTH AnTT
kernels (`antt-core --kernel both --allow-native-ext nat`) with ZERO axioms and
ZERO holes, and cryptographically validates `ConcurrencyLoweringReceipt` and
evidence records fail-closed.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

from .coroutine_lowering import (
    CoroutineLoweringResult,
    compute_coroutine_result_fingerprint,
)
from .extract import DEFAULT_TOOLCHAIN_IMAGE, ExtractionArtifact
from .memory_ordering import (
    ANTT_ORDER_CTOR,
    MemoryOrderingResult,
    compute_memory_result_fingerprint,
)

DEFAULT_CONTAINER_ANTT_ROOT = "/opt/rattle/antt"
RULES_MODULE = Path(__file__).with_name("ConcurrencyLowering.antt")

OUTCOMES = frozenset({"proved", "conditional", "violated", "unproved", "unsupported", "tool-error"})
VALID_LANGUAGES = frozenset({"rust", "cpp"})
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

REQUIRED_THEOREM_SUFFIXES = (
    "memory_ordering_preserved",
    "publication_hb_preserved",
    "sc_dekker_both_miss_excluded",
    "coroutine_transitions_preserved",
    "pin_and_halo_preserved",
    "single_destruction_all_exits",
    "wake_registration_preserved",
    "no_new_internal_divergence",
    "progress_conditional_on_fairness",
    "progress_stage_separation",
)

REQUIRED_INPUT_HASH_FILES = (
    "antt-project.json",
    "src/Lib.antt",
    "src/ConcurrencyLowering.antt",
    "inputs.json",
)

TRUST_BOUNDARY_ITEMS = (
    "LLVM IR textual atomic/CFG parser, IR evaluator, and x86-64 objdump extractor fidelity (#219)",
    "x86-64 TSO hardware memory model and Linux kernel membarrier/systemwide_memory_barrier semantics (#218)",
    "Rust async executor wakeup & timer/I/O scheduling fairness premises (#211, #216)",
    "Seastar cooperative shard-reactor poll queue & continuation fairness premises (#212, #216)",
    "Upstream source-to-MIR/AST correspondence tracked independently in source_correspondence",
    "AnTT elaborator and dual-kernel checker (antt-core --kernel both) + native Nat extension",
)


class ConcurrencyProofError(ValueError):
    """Invalid proof generation request, tampered inputs, or mismatched receipt binding."""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _canonical_sha256(payload: dict[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(HEX64_RE.match(val))


def _bool_antt(val: bool) -> str:
    return "true" if val else "false"


@dataclass(frozen=True)
class ConcurrencyLoweringAnalysis:
    artifact_id: str
    language: str
    profile_id: str
    source_correspondence: str
    memory_result: MemoryOrderingResult
    coroutine_result: CoroutineLoweringResult
    llvm_ir_sha256: str
    object_sha256: str
    disassembly_sha256: str
    safety_status: str  # "proved" | "violated" | "unsupported"
    progress: dict[str, Any]
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    trust_boundary: tuple[str, ...]
    analysis_fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "artifact_id": self.artifact_id,
            "language": self.language,
            "profile_id": self.profile_id,
            "source_correspondence": self.source_correspondence,
            "memory_ordering": self.memory_result.to_dict(),
            "coroutine_lowering": self.coroutine_result.to_dict(),
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "object_sha256": self.object_sha256,
            "disassembly_sha256": self.disassembly_sha256,
            "safety_status": self.safety_status,
            "progress": self.progress,
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "trust_boundary": list(self.trust_boundary),
            "analysis_fingerprint": self.analysis_fingerprint,
        }


def compute_analysis_fingerprint(payload_source: dict[str, Any]) -> str:
    payload = {
        "artifact_id": payload_source.get("artifact_id"),
        "language": payload_source.get("language"),
        "profile_id": payload_source.get("profile_id"),
        "llvm_ir_sha256": payload_source.get("llvm_ir_sha256"),
        "object_sha256": payload_source.get("object_sha256"),
        "disassembly_sha256": payload_source.get("disassembly_sha256"),
        "memory_ordering": payload_source.get("memory_ordering"),
        "coroutine_lowering": payload_source.get("coroutine_lowering"),
        "safety_status": payload_source.get("safety_status"),
        "progress": payload_source.get("progress"),
    }
    return _canonical_sha256(payload)


def compute_concurrency_evidence_fingerprint(evidence: dict[str, Any]) -> str:
    payload = {
        "evidence_kind": evidence.get("evidence_kind"),
        "artifact_id": evidence.get("artifact_id"),
        "language": evidence.get("language"),
        "profile_id": evidence.get("profile_id"),
        "source_correspondence": evidence.get("source_correspondence"),
        "safety_status": evidence.get("safety_status"),
        "dual_kernel_replay": evidence.get("dual_kernel_replay"),
        "overall_outcome": evidence.get("overall_outcome"),
        "progress": evidence.get("progress"),
        "violations": list(evidence.get("violations") or []),
        "unsupported_constructs": list(evidence.get("unsupported_constructs") or []),
        "llvm_ir_sha256": evidence.get("llvm_ir_sha256"),
        "object_sha256": evidence.get("object_sha256"),
        "disassembly_sha256": evidence.get("disassembly_sha256"),
        "analysis_fingerprint": evidence.get("analysis_fingerprint"),
    }
    return _canonical_sha256(payload)


def compute_receipt_fingerprint(receipt: dict[str, Any]) -> str:
    payload = {k: v for k, v in receipt.items() if k != "receipt_fingerprint"}
    return _canonical_sha256(payload)


def build_concurrency_analysis(
    artifact: ExtractionArtifact,
    memory_result: MemoryOrderingResult,
    coroutine_result: CoroutineLoweringResult,
    *,
    source_correspondence: str = "unproved",
) -> ConcurrencyLoweringAnalysis:
    """Combine extracted memory-ordering and coroutine-lowering analyses."""
    if source_correspondence not in OUTCOMES:
        raise ConcurrencyProofError(f"invalid source_correspondence status {source_correspondence!r}")
    if artifact.language != memory_result.language or artifact.language != coroutine_result.language:
        raise ConcurrencyProofError("language mismatch across artifact, memory_result, and coroutine_result")

    violations = tuple(memory_result.violations) + tuple(coroutine_result.violations)
    unsupported = tuple(memory_result.unsupported_constructs) + tuple(
        coroutine_result.unsupported_constructs
    )

    if violations:
        safety_status = "violated"
    elif unsupported:
        safety_status = "unsupported"
    else:
        safety_status = "proved"

    progress = dict(coroutine_result.progress)
    if safety_status in {"violated", "unsupported"}:
        progress["status"] = safety_status

    fp = compute_analysis_fingerprint({
        "artifact_id": artifact.artifact_id,
        "language": artifact.language,
        "profile_id": artifact.profile_id,
        "llvm_ir_sha256": artifact.llvm_ir_sha256,
        "object_sha256": artifact.object_sha256,
        "disassembly_sha256": artifact.disassembly_sha256,
        "memory_ordering": memory_result.to_dict(),
        "coroutine_lowering": coroutine_result.to_dict(),
        "safety_status": safety_status,
        "progress": progress,
    })

    return ConcurrencyLoweringAnalysis(
        artifact_id=artifact.artifact_id,
        language=artifact.language,
        profile_id=artifact.profile_id,
        source_correspondence=source_correspondence,
        memory_result=memory_result,
        coroutine_result=coroutine_result,
        llvm_ir_sha256=artifact.llvm_ir_sha256,
        object_sha256=artifact.object_sha256,
        disassembly_sha256=artifact.disassembly_sha256,
        safety_status=safety_status,
        progress=progress,
        violations=violations,
        unsupported_constructs=unsupported,
        trust_boundary=TRUST_BOUNDARY_ITEMS,
        analysis_fingerprint=fp,
    )


@dataclass(frozen=True)
class GeneratedConcurrencyProject:
    project_dir: Path
    package: str
    theorems: tuple[str, ...]
    input_hashes: dict[str, str]
    artifact_id: str
    language: str
    profile_id: str
    llvm_ir_sha256: str
    object_sha256: str
    disassembly_sha256: str
    analysis_fingerprint: str


@dataclass(frozen=True)
class ConcurrencyLoweringReceipt:
    status: str  # "proved" | "unproved" | "tool-error"
    kernel_mode: str  # "both"
    axioms_none: bool
    holes_zero: bool
    theorems_verified: tuple[str, ...]
    elaboration_exit_code: int | None
    kernel_exit_code: int | None
    elaboration_log: str
    kernel_log: str
    input_hashes: dict[str, str]
    artifact_id: str
    language: str
    profile_id: str
    llvm_ir_sha256: str
    object_sha256: str
    disassembly_sha256: str
    analysis_fingerprint: str
    receipt_fingerprint: str
    reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "kernel_mode": self.kernel_mode,
            "axioms_none": self.axioms_none,
            "holes_zero": self.holes_zero,
            "theorems_verified": list(self.theorems_verified),
            "elaboration_exit_code": self.elaboration_exit_code,
            "kernel_exit_code": self.kernel_exit_code,
            "input_hashes": dict(self.input_hashes),
            "artifact_id": self.artifact_id,
            "language": self.language,
            "profile_id": self.profile_id,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "object_sha256": self.object_sha256,
            "disassembly_sha256": self.disassembly_sha256,
            "analysis_fingerprint": self.analysis_fingerprint,
            "receipt_fingerprint": self.receipt_fingerprint,
            "reason": self.reason,
        }


def _make_receipt(**kwargs: Any) -> ConcurrencyLoweringReceipt:
    base = {
        "status": kwargs["status"],
        "kernel_mode": kwargs["kernel_mode"],
        "axioms_none": kwargs["axioms_none"],
        "holes_zero": kwargs["holes_zero"],
        "theorems_verified": list(kwargs["theorems_verified"]),
        "elaboration_exit_code": kwargs["elaboration_exit_code"],
        "kernel_exit_code": kwargs["kernel_exit_code"],
        "input_hashes": dict(kwargs["input_hashes"]),
        "artifact_id": kwargs["artifact_id"],
        "language": kwargs["language"],
        "profile_id": kwargs["profile_id"],
        "llvm_ir_sha256": kwargs["llvm_ir_sha256"],
        "object_sha256": kwargs["object_sha256"],
        "disassembly_sha256": kwargs["disassembly_sha256"],
        "analysis_fingerprint": kwargs["analysis_fingerprint"],
        "reason": kwargs.get("reason"),
    }
    return ConcurrencyLoweringReceipt(**kwargs, receipt_fingerprint=compute_receipt_fingerprint(base))


def generate_concurrency_obligations(
    analysis: ConcurrencyLoweringAnalysis,
    output_dir: Path | str,
    *,
    antt_root: str | Path = DEFAULT_CONTAINER_ANTT_ROOT,
    package: str = "concurrency_obligations",
    allow_violated_probe: bool = False,
) -> GeneratedConcurrencyProject:
    """Emit a concrete AnTT project bound directly to extracted IR/x86-64 concurrency facts."""
    if analysis.safety_status != "proved" and not allow_violated_probe:
        raise ConcurrencyProofError(
            f"refusing to generate positive AnTT obligations for non-proved safety_status ({analysis.safety_status})"
        )

    root = Path(output_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    src = root / "src"
    src.mkdir(exist_ok=True)
    shutil.copyfile(RULES_MODULE, src / "ConcurrencyLowering.antt")

    mf = analysis.memory_result.extracted_facts
    cf = analysis.coroutine_result.extracted_facts

    # 1. Per-operation memory ordering + TSO lowering terms
    mem_terms: list[str] = []
    for chk in mf.checks:
        req = ANTT_ORDER_CTOR.get(chk.required_order, "mo_seq_cst")
        act = ANTT_ORDER_CTOR.get(chk.llvm_order, "mo_nonatomic")
        ord_term = f"order_ge {act} {req}"
        if chk.op_kind == "store":
            tso_term = f"tso_store_with_fence_ok {req} {chk.x86_event} {chk.x86_fence_event}"
        elif chk.op_kind == "load":
            tso_term = f"tso_load_ok {req} {chk.x86_event}"
        elif chk.op_kind == "rmw":
            tso_term = f"tso_rmw_ok {req} {chk.x86_event}"
        else:
            tso_term = f"tso_fence_ok {req} {chk.x86_event}"
        mem_terms.append(f"({ord_term} && {tso_term})")
    mem_expr = " && ".join(mem_terms) if mem_terms else "false"

    # 2. Publication happens-before & competing teardown expression
    payload_before_pub = _bool_antt(mf.payload_before_pub_ir and mf.payload_before_pub_x86)
    obs_before_payload = _bool_antt(mf.obs_before_payload_ir and mf.obs_before_payload_x86)
    pub_ord = ANTT_ORDER_CTOR.get(mf.pub_llvm_order, "mo_nonatomic")
    obs_ord = ANTT_ORDER_CTOR.get(mf.obs_llvm_order, "mo_nonatomic")
    td_ord = ANTT_ORDER_CTOR.get(mf.teardown_llvm_order, "mo_nonatomic")
    pub_hb_expr = (
        f"publication_hb_ok {payload_before_pub} {pub_ord} {mf.pub_x86_event} {mf.pub_x86_fence} "
        f"{obs_ord} {mf.obs_x86_event} {obs_before_payload} "
        f"{_bool_antt(mf.teardown_synchronized)} {td_ord} {mf.teardown_x86_event}"
    )

    # 3. Extracted coroutine state transition terms
    edge_terms = [
        (
            f"transition_edge_ok {e.from_state} {e.to_state} {cf.num_states} "
            f"{cf.completed_state_id} {cf.cancelled_state_id} {cf.error_state_id} "
            f"{_bool_antt(e.source_permitted)}"
        )
        for e in cf.edges
    ]
    edges_expr = " && ".join(edge_terms) if edge_terms else "false"

    # 4. Pinning, saved loans & verified HALO stack-elision safety
    ph = cf.pin_halo
    saved_ok = _bool_antt((not ph.has_self_ref_or_saved_loan) or ph.saved_loans_live_across_suspend)
    pin_ok = _bool_antt((not ph.has_self_ref_or_saved_loan) or ph.pin_address_stable)
    halo_ok = _bool_antt(cf.halo_verified_no_heap_alloc and ((not ph.halo_elided) or ph.halo_frame_non_escaping))
    pin_halo_expr = f"pin_halo_ok {saved_ok} {pin_ok} {halo_ok}"

    # 5. Extracted exact destruction across ALL 5 mandatory exit paths
    exit_map = {ep.exit_kind: ep for ep in cf.exit_paths}

    def _exit_expr(kind: str) -> str:
        ep = exit_map.get(kind)
        if ep is None or not ep.resources:
            return "false"
        terms = []
        for r in ep.resources:
            flag_ok = (
                _bool_antt(r.drop_flag_checked)
                if (r.acquired and kind in {"unwind", "cancel_before_suspend", "cancel_after_suspend"})
                else "true"
            )
            terms.append(
                f"(exit_drop_ok {_bool_antt(r.acquired)} {r.ir_drops} {r.x86_drops} {r.expected_drops} && {flag_ok})"
            )
        return "(" + " && ".join(terms) + ")"

    drops_expr = (
        f"all_five_exits_ok "
        f"{_exit_expr('completion')} "
        f"{_exit_expr('error')} "
        f"{_exit_expr('unwind')} "
        f"{_exit_expr('cancel_before_suspend')} "
        f"{_exit_expr('cancel_after_suspend')}"
    )

    # 6. Extracted per-edge wake registration preservation (IR + x86-64!)
    any_wake_req = any(e.requires_wake for e in cf.edges)
    artifact_wake_ir = any(s.has_wake_call_ir for s in cf.ir_summaries)
    artifact_wake_x86 = any(s.has_wake_call_x86 and s.x86_all_suspend_paths_wake for s in cf.ir_summaries)
    wake_terms = [
        f"wake_preserved_ok {_bool_antt(e.requires_wake)} {_bool_antt(e.wake_registered_ir)} {_bool_antt(e.wake_registered_x86)}"
        for e in cf.edges
    ]
    wake_terms.append(
        f"wake_preserved_ok {_bool_antt(any_wake_req)} {_bool_antt(artifact_wake_ir)} {_bool_antt(artifact_wake_x86)}"
    )
    wake_expr = " && ".join(wake_terms)

    # 7. No newly introduced infinite internal execution (internal edges + IR CFGs + x86-64 CFGs!)
    rank_terms = [
        f"rank_decreases {cf.state_ranks.get(e.from_state, 0)} {cf.state_ranks.get(e.to_state, 0)}"
        for e in cf.edges
        if e.is_internal_step
    ]
    acyclic_all = cf.internal_edges_acyclic and cf.ir_cfgs_acyclic and cf.x86_cfgs_acyclic
    loop_term = f"no_new_internal_loop_ok {_bool_antt(acyclic_all)} {cf.max_internal_steps} {cf.internal_step_bound}"
    no_div_expr = " && ".join([*rank_terms, loop_term])

    # 8. Conditional progress (explicitly bound to safety, wake, acyclicity, and fairness!)
    safety_bool = _bool_antt(analysis.safety_status == "proved" and not cf.discharged_by_safety)
    wake_bool = _bool_antt(
        all((not e.requires_wake) or (e.wake_registered_ir and e.wake_registered_x86) for e in cf.edges)
        and ((not any_wake_req) or (artifact_wake_ir and artifact_wake_x86))
    )
    acyclic_bool = _bool_antt(acyclic_all and cf.max_internal_steps <= cf.internal_step_bound)

    lines: list[str] = [
        f"-- Auto-generated artifact-bound concurrency lowering obligations for {analysis.artifact_id}",
        f"-- Language: {analysis.language} | Profile: {analysis.profile_id}",
        f"-- LLVM IR SHA-256: {analysis.llvm_ir_sha256}",
        f"-- ELF Object SHA-256: {analysis.object_sha256}",
        "pub mod ConcurrencyLowering",
        "from std.Bool use Bool, true, false, ◌&&◌, false≢true",
        "from std.Path use ◌≡◌, refl",
        (
            f"from {package}.ConcurrencyLowering use "
            "mo_nonatomic, mo_relaxed, mo_acquire, mo_release, mo_acq_rel, mo_seq_cst, "
            "x86_none, x86_mov_load, x86_mov_store, x86_xchg, x86_lock_rmw, "
            "x86_mfence, x86_lock_or_fence, x86_sfence, x86_lfence, "
            "x86_compiler_barrier, x86_sys_barrier, "
            "order_ge, tso_load_ok, tso_store_with_fence_ok, tso_rmw_ok, tso_fence_ok, "
            "publication_hb_ok, dekker_outcome_admitted, "
            "transition_edge_ok, pin_halo_ok, exit_drop_ok, all_five_exits_ok, "
            "wake_preserved_ok, rank_decreases, no_new_internal_loop_ok, "
            "progress_conditional_ok, progress_not_discharged_by_safety"
        ),
        "",
        f"pub memory_ordering_preserved : ({mem_expr}) ≡ true",
        "memory_ordering_preserved = refl",
        "",
        f"pub publication_hb_preserved : ({pub_hb_expr}) ≡ true",
        "publication_hb_preserved = refl",
        "",
        (
            f"pub sc_dekker_both_miss_excluded : (first_left : Bool) → "
            f"dekker_outcome_admitted {_bool_antt(mf.dekker_left_sc_fenced)} "
            f"{_bool_antt(mf.dekker_right_sc_fenced)} first_left false false ≡ false"
        ),
        "sc_dekker_both_miss_excluded true = refl",
        "sc_dekker_both_miss_excluded false = refl",
        "",
        f"pub coroutine_transitions_preserved : ({edges_expr}) ≡ true",
        "coroutine_transitions_preserved = refl",
        "",
        f"pub pin_and_halo_preserved : ({pin_halo_expr}) ≡ true",
        "pin_and_halo_preserved = refl",
        "",
        f"pub single_destruction_all_exits : ({drops_expr}) ≡ true",
        "single_destruction_all_exits = refl",
        "",
        f"pub wake_registration_preserved : ({wake_expr}) ≡ true",
        "wake_registration_preserved = refl",
        "",
        f"pub no_new_internal_divergence : ({no_div_expr}) ≡ true",
        "no_new_internal_divergence = refl",
        "",
        (
            f"pub progress_conditional_on_fairness : (fair : Bool) → fair ≡ true → "
            f"progress_conditional_ok {safety_bool} {wake_bool} {acyclic_bool} fair ≡ true"
        ),
        "progress_conditional_on_fairness true _ = refl",
        "progress_conditional_on_fairness false hf = absurd (false≢true hf)",
        "",
        "pub progress_stage_separation : progress_conditional_ok true true true false ≡ false",
        "progress_stage_separation = progress_not_discharged_by_safety",
        "",
    ]

    theorems = tuple(f"{package}.{suffix}" for suffix in REQUIRED_THEOREM_SUFFIXES)

    lib_path = src / "Lib.antt"
    lib_path.write_text("\n".join(lines), encoding="utf-8")

    antt_root_str = str(antt_root)
    project_json = root / "antt-project.json"
    project_json.write_text(
        json.dumps(
            {
                "name": package,
                "native-extensions": ["nat"],
                "mounts": {
                    "std": f"{antt_root_str}/lib",
                    "native": f"{antt_root_str}/lib/native",
                },
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    inputs_json = root / "inputs.json"
    inputs_json.write_text(
        json.dumps(
            {
                "analysis": analysis.to_dict(),
                "theorems": list(theorems),
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )

    tracked = [project_json, lib_path, src / "ConcurrencyLowering.antt", inputs_json]
    input_hashes = {str(p.relative_to(root)): _file_sha256(p) for p in tracked}

    return GeneratedConcurrencyProject(
        project_dir=root,
        package=package,
        theorems=theorems,
        input_hashes=input_hashes,
        artifact_id=analysis.artifact_id,
        language=analysis.language,
        profile_id=analysis.profile_id,
        llvm_ir_sha256=analysis.llvm_ir_sha256,
        object_sha256=analysis.object_sha256,
        disassembly_sha256=analysis.disassembly_sha256,
        analysis_fingerprint=analysis.analysis_fingerprint,
    )


def _run_cmd(
    argv: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> tuple[int | None, str]:
    try:
        proc = subprocess.run(
            argv,
            cwd=str(cwd),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout
    except subprocess.TimeoutExpired as exc:
        return None, f"TIMEOUT after {timeout}s: {exc.output or ''}"
    except OSError as exc:
        return None, f"OS_ERROR: {exc}"


def verify_concurrency_obligations(
    generated: GeneratedConcurrencyProject,
    *,
    container_image: str | None = None,
    antt_bin: str = "antt",
    antt_core_bin: str = "antt-core",
    timeout: int = 300,
) -> ConcurrencyLoweringReceipt:
    """Replay generated concurrency obligations through `antt` AND `antt-core --kernel both`."""
    root = generated.project_dir
    cache = root / "proof-cache"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)

    before = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if before != generated.input_hashes:
        raise ConcurrencyProofError("proof project inputs modified before verification")

    show_args: list[str] = []
    for thm in generated.theorems:
        show_args.extend(["--show", thm])

    if container_image:
        mount_spec = f"{root}:{root}:rw"
        elab_cmd = [
            "podman",
            "run",
            "--rm",
            "--network",
            "none",
            "--userns=keep-id",
            "-v",
            mount_spec,
            "-w",
            str(root),
            "-e",
            f"ANTT_CACHE_DIR={cache}",
            container_image,
            antt_bin,
            "check",
            "src",
        ]
        kernel_cmd = [
            "podman",
            "run",
            "--rm",
            "--network",
            "none",
            "--userns=keep-id",
            "-v",
            mount_spec,
            "-w",
            str(root),
            container_image,
            antt_core_bin,
            "--kernel",
            "both",
            "--allow-native-ext",
            "nat",
            *show_args,
            str(cache),
        ]
        elab_rc, elab_out = _run_cmd(elab_cmd, cwd=root, timeout=timeout)
    else:
        env = {**os.environ, "ANTT_CACHE_DIR": str(cache)}
        elab_rc, elab_out = _run_cmd([antt_bin, "check", "src"], cwd=root, env=env, timeout=timeout)
        kernel_cmd = [
            antt_core_bin,
            "--kernel",
            "both",
            "--allow-native-ext",
            "nat",
            *show_args,
            str(cache),
        ]

    (root / "antt.log").write_text(elab_out, encoding="utf-8")

    binding = dict(
        artifact_id=generated.artifact_id,
        language=generated.language,
        profile_id=generated.profile_id,
        llvm_ir_sha256=generated.llvm_ir_sha256,
        object_sha256=generated.object_sha256,
        disassembly_sha256=generated.disassembly_sha256,
        analysis_fingerprint=generated.analysis_fingerprint,
    )

    if elab_rc is None:
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=False,
            theorems_verified=(),
            elaboration_exit_code=None,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log="",
            input_hashes=before,
            reason="antt elaboration failed to execute or timed out",
            **binding,
        )

    if elab_rc != 0:
        return _make_receipt(
            status="unproved" if elab_rc in {1, 3} else "tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=False,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log="",
            input_hashes=before,
            reason=f"antt elaboration rejected concurrency obligations (exit={elab_rc})",
            **binding,
        )

    holes_zero = "0 with holes" in elab_out

    kern_rc, kern_out = _run_cmd(kernel_cmd, cwd=root, timeout=timeout)
    (root / "antt-core.log").write_text(kern_out, encoding="utf-8")

    after = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if after != before:
        raise ConcurrencyProofError("proof project inputs changed during dual-kernel verification")

    if kern_rc is None:
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=holes_zero,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason="antt-core failed to execute or timed out",
            **binding,
        )

    if kern_rc != 0:
        return _make_receipt(
            status="unproved" if kern_rc in {1, 3} else "tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=holes_zero,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=kern_rc,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason=f"antt-core dual-kernel check refused concurrency proofs (exit={kern_rc})",
            **binding,
        )

    both_kernels_ran = ("kernel: new" in kern_out) and ("kernel: proved" in kern_out)
    axioms_none = "axioms: none" in kern_out
    passed_marker = kern_out.rstrip().endswith("passed")
    verified = tuple(thm for thm in generated.theorems if f'"{thm}" :' in kern_out)

    if not (
        both_kernels_ran
        and axioms_none
        and holes_zero
        and passed_marker
        and len(verified) == len(generated.theorems)
    ):
        missing = [t for t in generated.theorems if t not in verified]
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=axioms_none,
            holes_zero=holes_zero,
            theorems_verified=verified,
            elaboration_exit_code=elab_rc,
            kernel_exit_code=kern_rc,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason=(
                f"incomplete dual-kernel receipt: both_kernels={both_kernels_ran}, "
                f"axioms_none={axioms_none}, holes_zero={holes_zero}, missing={missing}"
            ),
            **binding,
        )

    return _make_receipt(
        status="proved",
        kernel_mode="both",
        axioms_none=True,
        holes_zero=True,
        theorems_verified=verified,
        elaboration_exit_code=elab_rc,
        kernel_exit_code=kern_rc,
        elaboration_log=elab_out,
        kernel_log=kern_out,
        input_hashes=after,
        reason=None,
        **binding,
    )


def attach_concurrency_replay(
    analysis: ConcurrencyLoweringAnalysis,
    receipt: ConcurrencyLoweringReceipt,
) -> dict[str, Any]:
    """Cryptographically bind a dual-kernel receipt to a ConcurrencyLoweringAnalysis."""
    if receipt.artifact_id != analysis.artifact_id:
        raise ConcurrencyProofError(
            f"receipt artifact_id {receipt.artifact_id!r} != analysis {analysis.artifact_id!r}"
        )
    if receipt.language != analysis.language:
        raise ConcurrencyProofError("receipt language does not match analysis")
    if receipt.profile_id != analysis.profile_id:
        raise ConcurrencyProofError("receipt profile_id does not match analysis")
    if receipt.llvm_ir_sha256 != analysis.llvm_ir_sha256:
        raise ConcurrencyProofError("receipt llvm_ir_sha256 does not match analysis")
    if receipt.object_sha256 != analysis.object_sha256:
        raise ConcurrencyProofError("receipt object_sha256 does not match analysis")
    if receipt.disassembly_sha256 != analysis.disassembly_sha256:
        raise ConcurrencyProofError("receipt disassembly_sha256 does not match analysis")
    if receipt.analysis_fingerprint != analysis.analysis_fingerprint:
        raise ConcurrencyProofError("receipt analysis_fingerprint does not match analysis")
    if receipt.receipt_fingerprint != compute_receipt_fingerprint(receipt.to_dict()):
        raise ConcurrencyProofError("concurrency receipt_fingerprint tampered")

    if analysis.safety_status in {"violated", "unsupported", "tool-error"}:
        overall = analysis.safety_status
    elif receipt.status == "tool-error":
        overall = "tool-error"
    elif receipt.status != "proved":
        overall = "unproved"
    elif analysis.source_correspondence in {"violated", "unsupported", "tool-error"}:
        overall = analysis.source_correspondence
    else:
        overall = "conditional"

    out = analysis.to_dict()
    out["evidence_kind"] = "checked-concurrency-lowering"
    out["dual_kernel_replay"] = receipt.status
    out["overall_outcome"] = overall
    out["evidence_fingerprint"] = compute_concurrency_evidence_fingerprint(out)
    out["kernel_receipt"] = receipt.to_dict()
    return out


def validate_concurrency_lowering_evidence(evidence: dict[str, Any]) -> tuple[bool, str]:
    """Fail-closed allowlist validator for concurrency-lowering preservation evidence."""
    if not isinstance(evidence, dict):
        return False, "concurrency lowering evidence must be a structured mapping"

    kind = evidence.get("evidence_kind")
    if kind != "checked-concurrency-lowering":
        return (
            False,
            f"evidence_kind={kind!r} cannot establish concurrency preservation; "
            "requires 'checked-concurrency-lowering' with dual-kernel AnTT replay",
        )

    # Strict top-level identity and SHA-256 format checks
    artifact_id = evidence.get("artifact_id")
    if not isinstance(artifact_id, str) or not artifact_id.strip():
        return False, "artifact_id must be a nonempty string"
    language = evidence.get("language")
    if language not in VALID_LANGUAGES:
        return False, f"invalid language={language!r}; expected one of {sorted(VALID_LANGUAGES)}"
    profile_id = evidence.get("profile_id")
    if not isinstance(profile_id, str) or not profile_id.strip():
        return False, "profile_id must be a nonempty string"
    for sha_field in ("llvm_ir_sha256", "object_sha256", "disassembly_sha256"):
        if not _is_hex64(evidence.get(sha_field)):
            return False, f"invalid or missing 64-hex SHA-256 digest for {sha_field}"

    src_corr = evidence.get("source_correspondence")
    if src_corr not in {"proved", "conditional", "unproved"}:
        return False, f"invalid source_correspondence={src_corr!r}"

    if evidence.get("safety_status") != "proved":
        return False, f"safety_status is {evidence.get('safety_status')!r}, not 'proved'"

    if evidence.get("dual_kernel_replay") != "proved":
        return False, f"dual_kernel_replay is {evidence.get('dual_kernel_replay')!r}, not 'proved'"

    if evidence.get("violations"):
        return False, "evidence contains unresolved violations"
    if evidence.get("unsupported_constructs"):
        return False, "evidence contains unsupported constructs"

    # Strict nested memory_ordering & coroutine_lowering verification (with fingerprint recomputation!)
    mem = evidence.get("memory_ordering")
    if not isinstance(mem, dict):
        return False, "missing nested memory_ordering record"
    if mem.get("status") != "proved":
        return False, f"nested memory_ordering.status={mem.get('status')!r} != 'proved'"
    if mem.get("violations") or mem.get("unsupported_constructs"):
        return False, "nested memory_ordering contains unresolved violations or unsupported constructs"
    if mem.get("fingerprint") != compute_memory_result_fingerprint(mem):
        return False, "nested memory_ordering.fingerprint mismatch (tampered)"

    coro = evidence.get("coroutine_lowering")
    if not isinstance(coro, dict):
        return False, "missing nested coroutine_lowering record"
    if coro.get("safety_status") != "proved":
        return False, f"nested coroutine_lowering.safety_status={coro.get('safety_status')!r} != 'proved'"
    if coro.get("violations") or coro.get("unsupported_constructs"):
        return False, "nested coroutine_lowering contains unresolved violations or unsupported constructs"
    coro_facts = coro.get("extracted_facts")
    if not isinstance(coro_facts, dict) or coro_facts.get("discharged_by_safety") is not False:
        return False, "nested coroutine_lowering.extracted_facts.discharged_by_safety MUST be False"
    if coro.get("fingerprint") != compute_coroutine_result_fingerprint(coro):
        return False, "nested coroutine_lowering.fingerprint mismatch (tampered)"

    # Strict progress / fairness stage separation: NEVER discharged by safety!
    progress = evidence.get("progress")
    if not isinstance(progress, dict):
        return False, "missing progress record"
    if progress.get("discharged_by_safety") is not False:
        return False, "verification integrity violation: progress.discharged_by_safety MUST be False"
    if progress.get("status") != "conditional":
        return (
            False,
            f"progress.status={progress.get('status')!r} must be 'conditional' under explicit fairness premises",
        )
    fair_rel = progress.get("fairness_relation")
    if not isinstance(fair_rel, dict) or fair_rel.get("discharged_by_safety") is not False:
        return False, "progress.fairness_relation.discharged_by_safety MUST be False"
    premises = progress.get("fairness_premises")
    if not isinstance(premises, list) or not premises:
        return False, "progress.fairness_premises must be a nonempty list of explicit fairness premises"
    for p in premises:
        if not isinstance(p, dict) or not all(
            isinstance(p.get(k), str) and p.get(k) for k in ("premise_id", "issue_ref", "owner", "description")
        ):
            return False, "malformed fairness premise entry in progress.fairness_premises"

    if evidence.get("overall_outcome") != "conditional":
        return (
            False,
            f"inconsistent stage separation: conditional progress requires overall_outcome='conditional', "
            f"got {evidence.get('overall_outcome')!r}",
        )

    # Recompute cryptographic fingerprints over analysis AND top-level evidence
    if evidence.get("analysis_fingerprint") != compute_analysis_fingerprint(evidence):
        return False, "analysis_fingerprint mismatch (extracted concurrency/coroutine facts tampered)"

    if evidence.get("evidence_fingerprint") != compute_concurrency_evidence_fingerprint(evidence):
        return False, "evidence_fingerprint mismatch (evidence payload tampered)"

    # Validate dual-kernel receipt, required theorems, input_hashes, and cross-artifact bindings
    kr = evidence.get("kernel_receipt")
    if not isinstance(kr, dict):
        return False, "missing kernel_receipt"
    if kr.get("status") != "proved":
        return False, f"kernel_receipt.status={kr.get('status')!r} != 'proved'"
    if kr.get("kernel_mode") != "both":
        return False, "dual-kernel replay must use --kernel both"
    if kr.get("axioms_none") is not True:
        return False, "missing verified dual-kernel axioms_none=True"
    if kr.get("holes_zero") is not True:
        return False, "missing verified dual-kernel holes_zero=True"
    if kr.get("elaboration_exit_code") != 0 or kr.get("kernel_exit_code") != 0:
        return False, "dual-kernel elaboration and kernel exit codes must both be 0"

    thms = kr.get("theorems_verified")
    if not isinstance(thms, list) or not all(isinstance(t, str) and "." in t for t in thms):
        return False, "kernel_receipt.theorems_verified must be a list of qualified theorem names"
    suffixes = {t.rsplit(".", 1)[-1] for t in thms}
    missing_thms = [s for s in REQUIRED_THEOREM_SUFFIXES if s not in suffixes]
    if missing_thms:
        return False, f"kernel_receipt.theorems_verified missing required theorems: {missing_thms}"

    in_hashes = kr.get("input_hashes")
    if not isinstance(in_hashes, dict) or not in_hashes:
        return False, "kernel_receipt.input_hashes must be a nonempty digest mapping"
    for req_file in REQUIRED_INPUT_HASH_FILES:
        if req_file not in in_hashes or not _is_hex64(in_hashes[req_file]):
            return False, f"kernel_receipt.input_hashes missing valid 64-hex digest for {req_file!r}"

    if kr.get("receipt_fingerprint") != compute_receipt_fingerprint(kr):
        return False, "kernel_receipt.receipt_fingerprint mismatch (receipt tampered)"

    for field_name in (
        "artifact_id",
        "language",
        "profile_id",
        "llvm_ir_sha256",
        "object_sha256",
        "disassembly_sha256",
        "analysis_fingerprint",
    ):
        if kr.get(field_name) != evidence.get(field_name):
            return False, f"kernel_receipt.{field_name} does not match evidence (cross-artifact replay rejected)"

    return True, "checked concurrency lowering, stage separation, cryptographic bindings, and dual-kernel replay verified"
