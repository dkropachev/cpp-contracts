"""Positive and negative control tests for the complete-coverage CI gate (#189).

Exercises both C++/Seastar 6-profile fixtures and Rust dev+release fixtures,
independent replay verification (#186), clean-vs-incremental equivalence,
immutable evidence store cross-checks, and Seastar-compatible boundary
registry enforcement (#219).
"""

import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts import cli
from cpp_contracts.coverage_gate import (
    GATE_REPORT_KIND,
    CoverageGateError,
    evaluate_coverage_gate,
    render_gate_markdown,
    render_gate_text,
    validate_gate_report,
)
from cpp_contracts.incremental import (
    build_replay_bundle,
    store_checked_evidence,
)
from cpp_contracts.incremental.keys import compute_theorem_digest
from cpp_contracts.reports import overview
from cpp_contracts.shared.schema import canonical_digest


SEASTAR_PROFILES = (
    "c++23-dev",
    "c++23-debug",
    "c++23-release",
    "c++26-dev",
    "c++26-debug",
    "c++26-release",
)

RUST_PROFILES = ("rust-dev", "rust-release")


def _hex64(seed: str) -> str:
    return canonical_digest(seed)


def _invoke_cli(argv):
    stdout, stderr = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        code = cli.main(list(argv))
    return code, stdout.getvalue(), stderr.getvalue()


def _make_checked_checks(outcome: str, *, seed: str):
    if outcome in {"proved", "conditional"}:
        verdict_sha = _hex64(f"verdict:{seed}")
        return {
            "source_contract": {"status": "checked", "log_sha256": _hex64(f"sc:{seed}")},
            "source_contract_kernel": {"status": "checked", "log_sha256": _hex64(f"sck:{seed}")},
            "ir_to_rattle_mir": {
                "status": "checked",
                "log_sha256": _hex64(f"mir:{seed}"),
                "retained_artifacts": {
                    "checked-artifacts/checked": verdict_sha,
                    "checked-artifacts/checked.verdict": verdict_sha,
                    "checked-artifacts/checked.theorem": _hex64(f"thm:{seed}"),
                },
            },
            "backend_action_graph": {
                "status": "checked",
                "selected_verdict": f"//{seed}:checked",
                "log_sha256": _hex64(f"bag:{seed}"),
            },
        }
    if outcome == "violated":
        return {
            "source_contract": {"status": "refused", "log_sha256": _hex64(f"sc:{seed}")},
            "source_contract_kernel": {"status": "refused", "log_sha256": _hex64(f"sck:{seed}")},
            "ir_to_rattle_mir": {"status": "checked", "log_sha256": _hex64(f"mir:{seed}")},
            "backend_action_graph": {
                "status": "checked",
                "selected_verdict": f"//{seed}:violated",
                "log_sha256": _hex64(f"bag:{seed}"),
            },
        }
    return {
        "source_contract": {"status": outcome, "log_sha256": _hex64(f"sc:{seed}")},
    }


def _make_counterevidence(seed: str):
    return {
        "status": "checked",
        "arguments": [0, 42],
        "checks": {
            "elaboration": {"status": "checked", "log_sha256": _hex64(f"ce-elab:{seed}")},
            "kernels": {"status": "checked", "log_sha256": _hex64(f"ce-kern:{seed}")},
        },
    }


def _make_seastar_boundary_registry():
    """Minimal Seastar-schema boundary registry covering all key #219 boundary kinds."""
    return {
        "schema_version": 1,
        "kind": "seastar-boundary-registry",
        "repository": "dkropachev/seastar",
        "scope": {
            "branch": "experiments/cpp-contracts",
            "declared_profiles": list(SEASTAR_PROFILES),
            "policy_statement": (
                "Catalogs impossible unconditional guarantees, externally trusted components, "
                "unverified optimizing compilers, and unexamined configuration dimensions. "
                "progress.discharged_by_safety is always false."
            ),
        },
        "verdict_vocabulary": {
            "all": ["proved", "conditional", "violated", "unproved", "unsupported", "tool-error", "unexamined"],
            "allowed_for_boundaries": ["conditional", "unsupported", "unexamined"],
            "unconditionally_forbidden_for_boundaries": ["proved"],
            "annotation_readiness_separate": ["ready", "pending"],
        },
        "categories": [
            {"id": "third-party-ffi-and-libraries", "title": "FFI", "description": "External FFI."},
            {"id": "optimizing-compiler-and-coroutine-lowering", "title": "Compiler", "description": "Compiler."},
            {"id": "undecidable-environment-and-caller-generality", "title": "Env", "description": "Environment."},
            {"id": "generated-and-unexamined-dimensions", "title": "Dims", "description": "Dimensions."},
        ],
        "entries": [
            {
                "id": "compiler/ordinary-clang-seastar-executable",
                "category": "optimizing-compiler-and-coroutine-lowering",
                "title": "Ordinary optimizing clang++ Seastar executable",
                "boundary_kind": "unverified-toolchain",
                "sources": [{"path": "CMakeLists.txt", "generated": False, "scope": "symbol-scoped"}],
                "target_patterns": ["ordinary_clang_seastar_executable", "clang++:-O2"],
                "rationale": "Upstream optimizing clang++ is unverified.",
                "strongest_achievable_guarantee": "Remains unsupported absent checked M2 translation evidence.",
                "issues": ["dkropachev/cpp-contracts#219", "dkropachev/cpp-contracts#189"],
                "required_assumptions": [
                    {
                        "id": "checked_m2_translation_evidence_required",
                        "category": "compiler_translation",
                        "description": "No assurance claim applies to ordinary clang++ binaries without checked M2 evidence.",
                        "discharge_path": "Checked M2 translation validation.",
                    }
                ],
                "allowed_verdicts": ["unsupported"],
                "forbidden_verdicts": ["proved", "conditional"],
                "progress_policy": {
                    "discharged_by_safety": False,
                    "requires_separate_progress_premises": False,
                    "note": "Ordinary clang-compiled executables remain unsupported.",
                },
            },
            {
                "id": "environment/scheduler-and-resource-starvation",
                "category": "undecidable-environment-and-caller-generality",
                "title": "OS/shard scheduler starvation and unreleased permits",
                "boundary_kind": "impossible-unconditional-guarantee",
                "sources": [{"path": "include/seastar/core/gate.hh", "generated": False, "scope": "symbol-scoped"}],
                "target_patterns": ["seastar::gate::close", "seastar::basic_semaphore::wait*"],
                "rationale": "Cooperative shard scheduling and holder release cannot be proved unconditionally.",
                "strongest_achievable_guarantee": "Conditional progress strictly separated from safety.",
                "issues": ["dkropachev/cpp-contracts#216", "dkropachev/cpp-contracts#219", "dkropachev/cpp-contracts#189"],
                "required_assumptions": [
                    {
                        "id": "os_and_shard_scheduler_fairness",
                        "category": "scheduler_fairness",
                        "description": "OS schedules runnable shard threads fairly and reactor polls ready queues.",
                        "discharge_path": "Fair scheduling groups and OS scheduling contract.",
                    },
                    {
                        "id": "resource_and_permit_release_liveness",
                        "category": "scheduler_fairness",
                        "description": "Active gate holders eventually release permits.",
                        "discharge_path": "Prove holder-side release in closed subsystems.",
                    },
                ],
                "allowed_verdicts": ["conditional", "unsupported"],
                "forbidden_verdicts": ["proved"],
                "progress_policy": {
                    "discharged_by_safety": False,
                    "requires_separate_progress_premises": True,
                    "note": "Gate safety never discharges liveness or absence of starvation.",
                },
            },
            {
                "id": "ffi/c-ares",
                "category": "third-party-ffi-and-libraries",
                "title": "c-ares asynchronous DNS resolver FFI internals",
                "boundary_kind": "external-trusted-component",
                "sources": [{"path": "src/net/dns.cc", "generated": False, "scope": "whole-file"}],
                "target_patterns": ["seastar::net::dns_resolver::*", "ares_*"],
                "rationale": "External c-ares library lies outside first-party source verification.",
                "strongest_achievable_guarantee": "Conditional on explicit c-ares FFI/ABI contract.",
                "issues": ["dkropachev/cpp-contracts#219", "dkropachev/cpp-contracts#189"],
                "required_assumptions": [
                    {
                        "id": "c_ares_ffi_abi_and_callback_contract",
                        "category": "external_ffi_abi",
                        "description": "Pinned c-ares obeys C ABI and invokes callbacks safely on owning shard.",
                        "discharge_path": "Replace with verified DNS implementation.",
                    }
                ],
                "allowed_verdicts": ["conditional", "unsupported"],
                "forbidden_verdicts": ["proved"],
                "progress_policy": {
                    "discharged_by_safety": False,
                    "requires_separate_progress_premises": True,
                    "note": "DNS wrapper safety never discharges upstream DNS responsiveness.",
                },
            },
            {
                "id": "dimensions/non-x86-and-dpdk-modes",
                "category": "generated-and-unexamined-dimensions",
                "title": "Unexamined non-x86 architectures and optional DPDK modes",
                "boundary_kind": "unexamined-configuration-dimension",
                "sources": [{"path": "configure.py", "generated": False, "scope": "symbol-scoped"}],
                "target_patterns": ["dimension::aarch64", "dimension::dpdk"],
                "rationale": "Combinatorial build dimensions outside the 6 Linux x86_64 profiles are unexamined.",
                "strongest_achievable_guarantee": "Explicitly unexamined.",
                "issues": ["dkropachev/cpp-contracts#219", "dkropachev/cpp-contracts#189"],
                "required_assumptions": [
                    {
                        "id": "configuration_dimension_out_of_scope",
                        "category": "build_configuration_scope",
                        "description": "Assurance claims apply strictly to the 6 examined Linux x86_64 profiles.",
                        "discharge_path": "Expand CI configuration matrix to cover additional dimensions.",
                    }
                ],
                "allowed_verdicts": ["unexamined"],
                "forbidden_verdicts": ["proved", "conditional", "unsupported"],
                "progress_policy": {
                    "discharged_by_safety": False,
                    "requires_separate_progress_premises": False,
                    "note": "Unexamined dimensions carry no safety or progress claims.",
                },
            },
        ],
    }


def _make_compliant_boundary_report(registry):
    boundaries = []
    for entry in registry["entries"]:
        allowed = entry["allowed_verdicts"]
        if "conditional" in allowed:
            boundaries.append({
                "id": entry["id"],
                "verdict": "conditional",
                "assumptions": [
                    {
                        "id": a["id"],
                        "category": a["category"],
                        "description": a["description"],
                        "strength": "required",
                    }
                    for a in entry["required_assumptions"]
                ],
                "progress": {
                    "outcome": "unproved",
                    "discharged_by_safety": False,
                    "premises": [entry["progress_policy"]["note"]],
                },
            })
        else:
            v = "unexamined" if "unexamined" in allowed else "unsupported"
            boundaries.append({
                "id": entry["id"],
                "verdict": v,
                "progress": {"outcome": v, "discharged_by_safety": False},
            })
    return {
        "schema_version": 1,
        "kind": "seastar-verification-report",
        "overall_verdict": "conditional",
        "progress": {
            "outcome": "unproved",
            "discharged_by_safety": False,
            "premises": ["safety proofs never discharge scheduler fairness or wakeup delivery"],
        },
        "boundaries": boundaries,
        "targets": [],
    }


def _build_cpp_6profile_fixture(
    *,
    with_boundaries: bool = True,
    reused: bool = False,
    evidence_store: Path | None = None,
    profiles: tuple[str, ...] = SEASTAR_PROFILES,
    source_revision: str = "a" * 40,
    source_dirty: bool = False,
    extra_targets: list[dict] | None = None,
    override_outcomes: dict[tuple[str, str], str] | None = None,
    pending_targets: set[tuple[str, str]] | None = None,
    unobserved_files_by_profile: dict[str, list[str]] | None = None,
    drop_helper_from_proof: bool = False,
    helper_used_as_axiom: bool = False,
    incomplete_closure_profile: str | None = None,
    proof_scope: str = "full",
    report_status_override: str | None = None,
):
    """Build a complete, self-consistent 6-profile C++/Seastar fixture for gate testing."""
    override_outcomes = override_outcomes or {}
    pending_targets = pending_targets or set()
    unobserved_files_by_profile = unobserved_files_by_profile or {}

    helper_id = "clang:" + _hex64("seastar::internal::gate_dec")
    entry_id = "clang:" + _hex64("seastar::gate::try_enter")
    gate_close_id = "clang:" + _hex64("seastar::gate::close")
    clang_exec_id = "clang:" + _hex64("ordinary_clang_seastar_executable")

    base_targets = [
        {
            "target_id": helper_id,
            "qualified_name": "seastar::internal::gate_dec",
            "source": {"file": "include/seastar/core/gate.hh", "line": 40},
            "default_outcome": "proved",
            "assumptions": [],
            "progress_premises": [],
            "is_helper": True,
            "dependencies": [],
        },
        {
            "target_id": entry_id,
            "qualified_name": "seastar::gate::try_enter",
            "source": {"file": "include/seastar/core/gate.hh", "line": 75},
            "default_outcome": "proved",
            "assumptions": [],
            "progress_premises": [],
            "is_helper": False,
            "dependencies": [
                {
                    "target_id": helper_id,
                    "qualified_name": "seastar::internal::gate_dec",
                    "kind": "internal",
                    "status": "extracted",
                    "used_as_axiom": helper_used_as_axiom,
                }
            ],
        },
    ]
    if with_boundaries:
        base_targets.extend([
            {
                "target_id": gate_close_id,
                "qualified_name": "seastar::gate::close",
                "source": {"file": "include/seastar/core/gate.hh", "line": 120},
                "default_outcome": "conditional",
                "assumptions": [
                    "os_and_shard_scheduler_fairness",
                    "resource_and_permit_release_liveness",
                ],
                "progress_premises": ["fair-shard-scheduler"],
                "is_helper": False,
                "dependencies": [],
            },
            {
                "target_id": clang_exec_id,
                "qualified_name": "ordinary_clang_seastar_executable",
                "source": {"file": "CMakeLists.txt", "line": 1},
                "default_outcome": "unsupported",
                "assumptions": [],
                "progress_premises": [],
                "is_helper": False,
                "dependencies": [],
            },
        ])
    if extra_targets:
        base_targets.extend(extra_targets)

    # Profile matrix
    matrix_profiles = []
    for pid in SEASTAR_PROFILES:
        cfg = {"profile_id": pid, "arch": "x86_64", "os": "linux"}
        matrix_profiles.append({
            "id": pid,
            "required": True,
            "configuration": cfg,
            "configuration_fingerprint": canonical_digest(cfg),
            "replay_command": f"python3 -m cpp_contracts replay --bundle build/ci/{pid}/replay-bundle.json",
        })
    profile_matrix = {
        "schema_version": 1,
        "kind": "profile-matrix",
        "language": "cpp",
        "source_revision": source_revision,
        "profiles": matrix_profiles,
        "unexamined_dimensions": ["aarch64", "dpdk"] if with_boundaries else [],
    }
    cfg_by_pid = {p["id"]: p["configuration"] for p in matrix_profiles}

    # Coverage manifest (annotation-coverage)
    cov_profiles = []
    cov_functions = []
    for pid in SEASTAR_PROFILES:
        examined = pid in profiles
        cov_profiles.append({
            "id": pid,
            "status": "inventoried" if examined else "unexamined",
            "reason": None if examined else "not selected",
            "input_fingerprint": _hex64(f"input:{pid}") if examined else None,
            "function_count": len(base_targets) if examined else 0,
            "unobserved_source_files": list(unobserved_files_by_profile.get(pid, [])),
        })
        if examined:
            for t in base_targets:
                tid = t["target_id"]
                ann = "pending" if (pid, tid) in pending_targets else "ready"
                cov_functions.append({
                    "profile_id": pid,
                    "target_id": tid,
                    "name": t["qualified_name"],
                    "source": t["source"],
                    "classification": "definition",
                    "annotation_status": ann,
                    "completion": "required" if ann == "pending" else "complete",
                    "proof_status": "unproved",
                    "source_fingerprint": _hex64(f"src:{pid}:{tid}"),
                    "dependency_fingerprint": _hex64(f"dep:{pid}:{tid}"),
                    "is_helper": t["is_helper"],
                })
    pending_count = sum(1 for f in cov_functions if f["annotation_status"] == "pending")
    ready_count = len(cov_functions) - pending_count
    coverage_manifest = {
        "schema_version": 1,
        "kind": "annotation-coverage",
        "status": "failed" if pending_count > 0 else "passed",
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "declared_profiles": list(SEASTAR_PROFILES),
        "examined_profiles": [p["id"] for p in cov_profiles if p["status"] == "inventoried"],
        "unexamined_profiles": [p["id"] for p in cov_profiles if p["status"] != "inventoried"],
        "profiles": cov_profiles,
        "annotation_completeness": "incomplete" if pending_count > 0 else "complete-in-inventoried-inputs",
        "counts": {"backlog": 0, "complete": ready_count, "required": pending_count},
        "whole_library_status": "complete-in-declared-profiles",
        "proof_status": "unproved",
        "functions": cov_functions,
        "diagnostics": [],
    }

    # Build verification report + replay bundle covering `profiles`
    rep_profiles = []
    dep_profiles = {}
    all_ext_assumptions = set()
    all_prog_premises = set()
    any_cond = False
    any_non_pass = False

    for pid in SEASTAR_PROFILES:
        if pid not in profiles:
            rep_profiles.append({
                "id": pid,
                "status": "unexamined",
                "configuration": cfg_by_pid[pid],
                "functions": [],
            })
            dep_profiles[pid] = {
                "status": "unexamined",
                "forward": {},
                "reverse": {},
                "graph_complete": True,
                "unknown_callees": [],
                "missing_dependency_edges": [],
                "incomplete_units": [],
            }
            continue

        fns = []
        fwd = {}
        rev = {}
        for t in base_targets:
            tid = t["target_id"]
            if drop_helper_from_proof and tid == helper_id:
                continue
            ann = "pending" if (pid, tid) in pending_targets else "ready"
            outcome = override_outcomes.get((pid, tid), t["default_outcome"])
            if ann == "pending" and outcome in {"proved", "conditional"}:
                outcome = "unproved"
            if outcome == "conditional":
                any_cond = True
            if outcome not in {"proved", "conditional"}:
                any_non_pass = True
            assumptions = list(t["assumptions"])
            premises = list(t["progress_premises"])
            all_ext_assumptions.update(assumptions)
            all_prog_premises.update(premises)

            src_fp = _hex64(f"src:{pid}:{tid}")
            dep_fp = _hex64(f"dep:{pid}:{tid}")
            ir_fp = _hex64(f"ir:{pid}:{tid}")
            ct_fp = _hex64(f"ct:{pid}:{tid}")
            pik = "pik:v1:" + _hex64(f"pik:{pid}:{tid}:{outcome}:{reused}")
            td = compute_theorem_digest(
                target_id=tid,
                profile_id=pid,
                strategy="shared",
                ir_fingerprint=ir_fp,
                contract_fingerprint=ct_fp,
                semantics="cpp-contracts.shared.v1",
                proof_scope=proof_scope,
                assumptions=assumptions,
                progress_premises=premises,
                model_fingerprint=_hex64(f"model:{pid}:{tid}"),
            )
            checks = _make_checked_checks(outcome, seed=f"{pid}:{tid}")
            binding = {
                "profile_id": pid,
                "profile_configuration": cfg_by_pid[pid],
                "source_revision": source_revision,
                "source_dirty": source_dirty,
                "source_fingerprint": src_fp,
                "contract_fingerprint": ct_fp,
                "ir_fingerprint": ir_fp,
                "dependency_fingerprint": dep_fp,
                "proof_input_key": pik,
                "external_assumptions": assumptions,
                "progress_premises": premises,
                "fingerprint": _hex64(f"bind:{pid}:{tid}"),
            }
            fn_item = {
                "target_id": tid,
                "qualified_name": t["qualified_name"],
                "language": "cpp",
                "source": t["source"],
                "annotation_status": ann,
                "outcome": outcome,
                "reason": None if outcome in {"proved", "conditional"} else f"synthetic-{outcome}",
                "reused": reused and outcome in {"proved", "conditional"},
                "cache_status": "hit" if (reused and outcome in {"proved", "conditional"}) else "fresh",
                "proof_input_key": pik,
                "binding": binding,
                "checks": checks,
                "evidence_stages": (
                    {
                        "source_to_model": {
                            "status": "checked",
                            "receipt": {"file": t["source"]["file"], "line": t["source"]["line"]},
                        },
                        "source_contract": {
                            "status": "checked",
                            "kernel_log_sha256": checks["source_contract_kernel"]["log_sha256"],
                        },
                        "ir_to_rattle_mir": {
                            "status": "checked",
                            "selected_verdict": checks["backend_action_graph"]["selected_verdict"],
                            "retained_artifacts": checks["ir_to_rattle_mir"]["retained_artifacts"],
                        },
                    }
                    if outcome in {"proved", "conditional"}
                    else {}
                ),
                "obligations": {"source_contract": f"proofs/{pid}/{tid}.antt"},
                "generated_inputs": {"ir": f"proofs/{pid}/{tid}.ir"},
            }
            if outcome == "violated":
                fn_item["counterevidence"] = _make_counterevidence(f"{pid}:{tid}")
            fns.append(fn_item)

            if evidence_store is not None and outcome in {"proved", "conditional"} and proof_scope == "full":
                store_checked_evidence(
                    evidence_store,
                    {"key": pik, "theorem_digest": td, "strategy": "shared", "assumptions": assumptions, "progress_premises": premises},
                    fn_item,
                    proof_scope=proof_scope,
                    strategy="shared",
                    profile_id=pid,
                    profile_configuration_fingerprint=canonical_digest(cfg_by_pid[pid]),
                    assumptions=assumptions,
                    progress_premises=premises,
                )

            fwd[tid] = list(t["dependencies"])
            for dep in t["dependencies"]:
                rev.setdefault(dep["target_id"], []).append(tid)

        rep_profiles.append({
            "id": pid,
            "status": "checked",
            "configuration": cfg_by_pid[pid],
            "functions": fns,
        })
        dep_profiles[pid] = {
            "status": "extracted",
            "forward": fwd,
            "reverse": rev,
            "graph_complete": pid != incomplete_closure_profile,
            "unknown_callees": ["clang:" + _hex64("unknown_helper")] if pid == incomplete_closure_profile else [],
            "missing_dependency_edges": [],
            "incomplete_units": [],
        }

    # Build selection keys map so theorem_digest is embedded in replay bundle
    sel_profiles = {}
    for p_rep in rep_profiles:
        pid = p_rep["id"]
        pkeys = {}
        for fn in p_rep["functions"]:
            tid = fn["target_id"]
            b = fn["binding"]
            td = compute_theorem_digest(
                target_id=tid,
                profile_id=pid,
                strategy="shared",
                ir_fingerprint=b["ir_fingerprint"],
                contract_fingerprint=b["contract_fingerprint"],
                semantics="cpp-contracts.shared.v1",
                proof_scope=proof_scope,
                assumptions=b["external_assumptions"],
                progress_premises=b["progress_premises"],
                model_fingerprint=_hex64(f"model:{pid}:{tid}"),
            )
            pkeys[tid] = {
                "key": fn["proof_input_key"],
                "theorem_digest": td,
                "progress_premises": b["progress_premises"],
            }
        sel_profiles[pid] = {"proof_input_keys": pkeys}

    if report_status_override is not None:
        r_status = report_status_override
    elif proof_scope != "full" or set(profiles) != set(SEASTAR_PROFILES) or any_non_pass or pending_count > 0 or incomplete_closure_profile:
        r_status = "incomplete"
    elif any_cond or all_ext_assumptions:
        r_status = "conditional"
    else:
        r_status = "proved"

    total_fns = sum(len(p["functions"]) for p in rep_profiles)
    hits = sum(1 for p in rep_profiles for f in p["functions"] if f.get("reused"))
    misses = total_fns - hits

    verif_report = {
        "schema_version": 1,
        "kind": "shared-verification-report",
        "language": "cpp",
        "status": r_status,
        "proof_scope": proof_scope,
        "source_revision": source_revision,
        "source_dirty": source_dirty,
        "inputs_fingerprint": _hex64("seastar-inputs-v1"),
        "trusted_components": ["pinned-clang-22.1.8", "rattle-kernel"],
        "external_assumptions": sorted(all_ext_assumptions),
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": [],
        },
        "profiles": rep_profiles,
        "incremental": {
            "strategy": "shared",
            "run_mode": "incremental" if reused else "cold",
            "max_workers": 2,
            "cache": {"hits": hits, "misses": misses, "stored": misses},
            "selection_coverage": {
                "selected_obligations": misses,
                "reused_obligations": hits,
                "all_widened_reasons": [],
            },
            "metrics": {
                "extraction_wall_seconds": 1.25,
                "selection_wall_seconds": 0.15,
                "proof_wall_seconds": 0.40 if reused else 2.80,
                "total_wall_seconds": 1.80 if reused else 4.20,
                "peak_rss_kib": 131072,
                "peak_rss_mb": 128.0,
                "worker_concurrency": 2,
                "selected_obligations": misses,
                "reused_obligations": hits,
                "evidence_hits": hits,
                "evidence_misses": misses,
            },
        },
    }

    dep_graph = {"schema_version": 1, "language": "cpp", "profiles": dep_profiles}
    bundle = build_replay_bundle(
        verif_report,
        strategy="shared",
        dependency_graph=dep_graph,
        selection={"profiles": sel_profiles},
    )

    registry = _make_seastar_boundary_registry() if with_boundaries else None
    boundary_report = _make_compliant_boundary_report(registry) if with_boundaries else None

    return {
        "coverage_manifest": coverage_manifest,
        "profile_matrix": profile_matrix,
        "replay_bundle": bundle,
        "verification_report": verif_report,
        "boundary_registry": registry,
        "boundary_report": boundary_report,
    }


def _build_rust_workspace_fixture(
    *,
    conditional: bool = False,
    reused: bool = False,
    checked_profiles: tuple[str, ...] = RUST_PROFILES,
    drop_helper_from_proof: bool = False,
    pending_helper: bool = False,
    source_revision: str = "b" * 40,
):
    """Build a valid rust-workspace-coverage (dev + release) + per-profile replay bundles."""
    root_hash = "def:root_api_exec"
    helper_hash = "def:priv_helper_calc"
    root_tid = "rustc:" + _hex64("driver::api::exec")
    helper_tid = "rustc:" + _hex64("driver::api::helper_calc")

    def _make_cov_profile(short_pid: str):
        defs = {
            root_hash: {
                "name": "driver::api::exec",
                "kind": "Fn",
                "stage": "body",
                "visibility": True,
                "unit": "driver",
                "annotation": _hex64("ct:root"),
                "lowering_error": None,
                "outcome": "unproved",
                "implements": None,
                "uses": [{"target": helper_hash, "kind": "call", "detail": "helper_calc"}],
                "expansion": [],
            },
            helper_hash: {
                "name": "driver::api::helper_calc",
                "kind": "Fn",
                "stage": "body",
                "visibility": False,
                "unit": "driver",
                "annotation": None if pending_helper else _hex64("ct:helper"),
                "lowering_error": None,
                "outcome": "unproved",
                "implements": None,
                "uses": [],
                "expansion": [],
            },
        }
        profile = {
            "id": short_pid,
            "status": "inventoried",
            "command": ["cargo", "build", "--profile", short_pid],
            "invocations": {
                "driver": {
                    "crate_name": "driver",
                    "features": [],
                    "rustc_args": [],
                    "inputs": {"src/lib.rs": _hex64("lib.rs")},
                    "imports": {},
                }
            },
            "artifacts": [
                {
                    "selected": True,
                    "package_id": "driver 0.1.0",
                    "crate": "driver",
                    "kind": ["lib"],
                    "features": [],
                    "profile": short_pid,
                }
            ],
            "definitions": defs,
            "instances": {},
            "reexports": [],
        }
        from cpp_contracts.rust_frontend.coverage import _summary
        profile.update(_summary(profile))
        return profile

    cov_body = {
        "kind": "rust-workspace-coverage",
        "schema_version": 1,
        "source_revision": source_revision,
        "source_dirty": False,
        "cargo_inputs": {"Cargo.toml": _hex64("Cargo.toml")},
        "compiler": "rustc 1.98.0-nightly",
        "frontend": {"fingerprint": _hex64("rust-frontend")},
        "packages": {"driver": {"package": "driver", "version": "0.1.0", "kind": ["lib"], "feature_map": {}, "manifest": "Cargo.toml"}},
        "profiles": [_make_cov_profile("dev"), _make_cov_profile("release")],
        "whole_driver": "unproved",
        "unexamined": {"features": {}, "targets": "all other targets", "profiles": "all other profiles", "counts": None},
    }
    coverage_manifest = {**cov_body, "fingerprint": canonical_digest(cov_body)}

    matrix_profiles = []
    for pid in RUST_PROFILES:
        cfg = {"profile_id": pid, "opt_level": "0" if pid == "rust-dev" else "3"}
        matrix_profiles.append({
            "id": pid,
            "required": True,
            "configuration": cfg,
            "configuration_fingerprint": canonical_digest(cfg),
            "replay_command": f"python3 -m cpp_contracts replay --bundle build/rust/{pid}/replay-bundle.json",
        })
    profile_matrix = {
        "schema_version": 1,
        "kind": "profile-matrix",
        "language": "rust",
        "source_revision": source_revision,
        "profiles": matrix_profiles,
    }
    cfg_by_pid = {p["id"]: p["configuration"] for p in matrix_profiles}

    # Produce one replay bundle per checked Rust profile (matching real `verify-rust` CI jobs!)
    bundles = []
    for checked_pid in checked_profiles:
        rep_profiles = []
        dep_profiles = {}
        sel_profiles = {}
        all_assump = ["tcp-transport-liveness"] if conditional else []
        all_prem = ["tokio-fair-runtime"] if conditional else []

        for pid in RUST_PROFILES:
            if pid != checked_pid:
                rep_profiles.append({"id": pid, "status": "unexamined", "configuration": cfg_by_pid[pid], "functions": []})
                dep_profiles[pid] = {"status": "unexamined", "forward": {}, "reverse": {}, "graph_complete": True, "unknown_callees": [], "missing_dependency_edges": [], "incomplete_units": []}
                sel_profiles[pid] = {"proof_input_keys": {}}
                continue

            targets_spec = [
                (root_tid, root_hash, "driver::api::exec", "conditional" if conditional else "proved", all_assump, all_prem,
                 [{"target_id": helper_tid, "qualified_name": "driver::api::helper_calc", "kind": "internal", "status": "extracted", "used_as_axiom": False}]),
            ]
            if not drop_helper_from_proof:
                targets_spec.append(
                    (helper_tid, helper_hash, "driver::api::helper_calc", "proved", [], [], [])
                )

            fns = []
            fwd = {}
            rev = {}
            pkeys = {}
            for tid, dhash, qname, outcome, assump, prem, deps in targets_spec:
                src_fp = _hex64(f"rsrc:{pid}:{tid}")
                ct_fp = _hex64(f"rct:{pid}:{tid}")
                ir_fp = _hex64(f"rir:{pid}:{tid}")
                dep_fp = _hex64(f"rdep:{pid}:{tid}")
                pik = "pik:v1:" + _hex64(f"rpik:{pid}:{tid}:{reused}")
                td = compute_theorem_digest(
                    target_id=tid,
                    profile_id=pid,
                    strategy="shared",
                    ir_fingerprint=ir_fp,
                    contract_fingerprint=ct_fp,
                    semantics="cpp-contracts.shared.v1",
                    proof_scope="full",
                    assumptions=assump,
                    progress_premises=prem,
                    model_fingerprint=_hex64(f"rmodel:{pid}:{tid}"),
                )
                fns.append({
                    "target_id": tid,
                    "qualified_name": qname,
                    "language": "rust",
                    "source": {"file": "src/lib.rs", "line": 10},
                    "annotation_status": "ready",
                    "outcome": outcome,
                    "reason": None,
                    "reused": reused,
                    "cache_status": "hit" if reused else "fresh",
                    "proof_input_key": pik,
                    "binding": {
                        "profile_id": pid,
                        "source_revision": source_revision,
                        "source_dirty": False,
                        "source_fingerprint": src_fp,
                        "contract_fingerprint": ct_fp,
                        "ir_fingerprint": ir_fp,
                        "dependency_fingerprint": dep_fp,
                        "source_receipt": {"def_hash": dhash},
                        "proof_input_key": pik,
                        "external_assumptions": assump,
                        "progress_premises": prem,
                        "fingerprint": _hex64(f"rbind:{pid}:{tid}"),
                    },
                    "checks": _make_checked_checks(outcome, seed=f"rust:{pid}:{tid}"),
                    "obligations": {"source_contract": f"proofs/{pid}/{tid}.antt"},
                    "generated_inputs": {},
                })
                pkeys[tid] = {"key": pik, "theorem_digest": td, "progress_premises": prem}
                fwd[tid] = deps
                for d in deps:
                    rev.setdefault(d["target_id"], []).append(tid)

            rep_profiles.append({"id": pid, "status": "checked", "configuration": cfg_by_pid[pid], "functions": fns})
            dep_profiles[pid] = {"status": "extracted", "forward": fwd, "reverse": rev, "graph_complete": True, "unknown_callees": [], "missing_dependency_edges": [], "incomplete_units": []}
            sel_profiles[pid] = {"proof_input_keys": pkeys}

        # Single-profile bundle honestly reports status='incomplete' because the other profile is unexamined in this run
        verif_rep = {
            "schema_version": 1,
            "kind": "shared-verification-report",
            "language": "rust",
            "status": "incomplete",
            "proof_scope": "full",
            "source_revision": source_revision,
            "source_dirty": False,
            "inputs_fingerprint": _hex64(f"rust-inputs:{checked_pid}"),
            "trusted_components": ["pinned-rustc-nightly-2026-08-20", "rattle-kernel"],
            "external_assumptions": all_assump,
            "progress": {"status": "unproved", "discharged_by_safety": False, "premises": all_prem},
            "profiles": rep_profiles,
            "incremental": {
                "strategy": "shared",
                "run_mode": "incremental" if reused else "cold",
                "max_workers": 2,
                "cache": {"hits": len(fns) if reused else 0, "misses": 0 if reused else len(fns), "stored": 0 if reused else len(fns)},
                "selection_coverage": {
                    "selected_obligations": 0 if reused else len(fns),
                    "reused_obligations": len(fns) if reused else 0,
                    "all_widened_reasons": [],
                },
                "metrics": {
                    "extraction_wall_seconds": 0.45,
                    "selection_wall_seconds": 0.05,
                    "proof_wall_seconds": 0.20 if reused else 1.50,
                    "total_wall_seconds": 0.70 if reused else 2.00,
                    "peak_rss_kib": 98304,
                    "peak_rss_mb": 96.0,
                    "worker_concurrency": 2,
                    "selected_obligations": 0 if reused else len(fns),
                    "reused_obligations": len(fns) if reused else 0,
                    "evidence_hits": len(fns) if reused else 0,
                    "evidence_misses": 0 if reused else len(fns),
                },
            },
        }
        bundles.append(build_replay_bundle(
            verif_rep,
            strategy="shared",
            dependency_graph={"schema_version": 1, "language": "rust", "profiles": dep_profiles},
            selection={"profiles": sel_profiles},
        ))

    return {
        "coverage_manifest": coverage_manifest,
        "profile_matrix": profile_matrix,
        "replay_bundles": bundles,
    }


class PositiveCompleteCoverageGateTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_cpp_seastar_6profile_complete_conditional_with_boundaries_and_equivalence(self):
        store = self.root / "evidence-store"
        clean_fx = _build_cpp_6profile_fixture(with_boundaries=True, reused=False, evidence_store=store)
        inc_fx = _build_cpp_6profile_fixture(with_boundaries=True, reused=True, evidence_store=store)
        # Ensure clean and incremental have identical proof_input_key for equivalence check
        # Build incremental with same keys by reusing clean's verdicts with reused=True
        inc_report = copy.deepcopy(clean_fx["verification_report"])
        inc_report["incremental"]["run_mode"] = "incremental"
        for p in inc_report["profiles"]:
            for fn in p["functions"]:
                if fn["outcome"] in {"proved", "conditional"}:
                    fn["reused"] = True
                    fn["cache_status"] = "hit"
        sel_profiles = {
            pid: {
                "proof_input_keys": {
                    tid: {
                        "key": clean_fx["replay_bundle"]["proof_inputs"]["targets"][f"{pid}={tid}"]["proof_input_key"],
                        "theorem_digest": clean_fx["replay_bundle"]["proof_inputs"]["targets"][f"{pid}={tid}"]["theorem_digest"],
                        "progress_premises": clean_fx["replay_bundle"]["verdicts"][f"{pid}={tid}"]["progress_premises"],
                    }
                    for tid in p["targets"]
                }
            }
            for pid, p in clean_fx["replay_bundle"]["source_mappings"]["profiles"].items()
        }
        inc_bundle = build_replay_bundle(
            inc_report,
            strategy="shared",
            dependency_graph=clean_fx["replay_bundle"]["dependency_edges"],
            selection={"profiles": sel_profiles},
        )

        report = evaluate_coverage_gate(
            coverage_manifest=clean_fx["coverage_manifest"],
            replay_bundles=[inc_bundle],
            clean_replay_bundles=[clean_fx["replay_bundle"]],
            profile_matrix=clean_fx["profile_matrix"],
            boundary_registry=clean_fx["boundary_registry"],
            boundary_report=clean_fx["boundary_report"],
            evidence_store=store,
            expected_strategy="shared",
            require_clean_equivalence=True,
            require_boundary_registry=True,
        )

        self.assertEqual(report["kind"], GATE_REPORT_KIND)
        self.assertEqual(report["status"], "passed", report["blockers"])
        self.assertEqual(report["overall_verdict"], "conditional")
        self.assertIs(report["unconditional_proved"], False)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["scope"]["unexamined_profiles"], [])
        self.assertEqual(len(report["scope"]["examined_profiles"]), 6)
        self.assertEqual(report["coverage"]["annotations"]["pending"], 0)
        self.assertEqual(report["coverage"]["unobserved_source_file_count"], 0)
        self.assertEqual(report["coverage"]["reachable_helpers"]["unchecked"], 0)
        self.assertIs(report["progress"]["discharged_by_safety"], False)
        self.assertIn("os_and_shard_scheduler_fairness", report["active_assumptions"]["ids"])
        self.assertIn("resource_and_permit_release_liveness", report["active_assumptions"]["ids"])
        self.assertIn("c_ares_ffi_abi_and_callback_contract", report["active_assumptions"]["ids"])
        self.assertIn("fair-shard-scheduler", report["progress"]["premises"])
        self.assertTrue(report["clean_incremental_equivalence"]["all_equivalent"])
        self.assertEqual(report["boundaries"]["status"], "passed")
        self.assertEqual(report["boundaries"]["accounted_count"], 4)
        self.assertEqual(report["blockers"], [])

        # Validate integrity & overview integration & Markdown/text rendering
        validate_gate_report(report)
        ov = overview(report)
        self.assertEqual(ov["kind"], GATE_REPORT_KIND)
        self.assertEqual(ov["overall_verdict"], "conditional")
        self.assertIs(ov["unconditional_proved"], False)

        md = render_gate_markdown(report)
        self.assertIn("# Complete-Coverage Verification Gate Report", md)
        self.assertIn("`conditional`", md)
        self.assertIn("os_and_shard_scheduler_fairness", md)
        self.assertIn("`c++26-release`", md)
        self.assertIn("Exact Replay Commands", md)

        txt = render_gate_text(report)
        self.assertIn("Complete-coverage CI gate: passed (verdict=conditional", txt)

    def test_cpp_6profile_unconditional_proved_when_zero_assumptions_and_complete(self):
        fx = _build_cpp_6profile_fixture(with_boundaries=False, reused=False)
        report = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            require_unconditional_proved=True,
        )
        self.assertEqual(report["status"], "passed", report["blockers"])
        self.assertEqual(report["overall_verdict"], "proved")
        self.assertIs(report["unconditional_proved"], True)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["coverage"]["proof_outcomes"]["proved"], 12)
        self.assertEqual(report["active_assumptions"]["ids"], [])
        self.assertIs(report["progress"]["discharged_by_safety"], False)
        validate_gate_report(report)

    def test_rust_dev_and_release_complete_proved_and_conditional(self):
        # 1. Pure proved across dev + release
        fx_proved = _build_rust_workspace_fixture(conditional=False, reused=False)
        report = evaluate_coverage_gate(
            coverage_manifest=fx_proved["coverage_manifest"],
            replay_bundles=fx_proved["replay_bundles"],
            profile_matrix=fx_proved["profile_matrix"],
            require_unconditional_proved=True,
        )
        self.assertEqual(report["status"], "passed", report["blockers"])
        self.assertEqual(report["overall_verdict"], "proved")
        self.assertIs(report["unconditional_proved"], True)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["scope"]["examined_profiles"], ["rust-dev", "rust-release"])
        self.assertEqual(report["scope"]["unexamined_profiles"], [])
        self.assertEqual(report["coverage"]["reachable_helpers"], {"total": 2, "checked": 2, "unchecked": 0})
        self.assertEqual(report["telemetry"]["total_wall_seconds"], 4.0)

        # 2. Conditional across dev + release with explicit assumptions preserved
        fx_cond = _build_rust_workspace_fixture(conditional=True, reused=False)
        report_c = evaluate_coverage_gate(
            coverage_manifest=fx_cond["coverage_manifest"],
            replay_bundles=fx_cond["replay_bundles"],
            profile_matrix=fx_cond["profile_matrix"],
        )
        self.assertEqual(report_c["status"], "passed", report_c["blockers"])
        self.assertEqual(report_c["overall_verdict"], "conditional")
        self.assertIs(report_c["unconditional_proved"], False)
        self.assertEqual(report_c["exit_code"], 0)
        self.assertIn("tcp-transport-liveness", report_c["active_assumptions"]["ids"])
        self.assertIn("tokio-fair-runtime", report_c["progress"]["premises"])
        self.assertIs(report_c["progress"]["discharged_by_safety"], False)

    def test_cli_coverage_gate_and_gate_alias_write_json_and_markdown(self):
        fx = _build_cpp_6profile_fixture(with_boundaries=True, reused=False)
        cov_path = self.root / "coverage.json"
        mat_path = self.root / "matrix.json"
        bun_path = self.root / "replay-bundle.json"
        reg_path = self.root / "boundaries-registry.json"
        brep_path = self.root / "boundaries-report.json"
        out_json = self.root / "out" / "gate-report.json"
        out_md = self.root / "out" / "gate-report.md"

        cov_path.write_text(json.dumps(fx["coverage_manifest"]))
        mat_path.write_text(json.dumps(fx["profile_matrix"]))
        bun_path.write_text(json.dumps(fx["replay_bundle"]))
        reg_path.write_text(json.dumps(fx["boundary_registry"]))
        brep_path.write_text(json.dumps(fx["boundary_report"]))

        code, stdout, stderr = _invoke_cli([
            "gate",
            "--coverage-manifest", str(cov_path),
            "--replay-bundle", str(bun_path),
            "--profile-matrix", str(mat_path),
            "--boundary-registry", str(reg_path),
            "--boundary-report", str(brep_path),
            "--require-boundary-registry",
            "--write-json", str(out_json),
            "--write-markdown", str(out_md),
            "--format", "markdown",
        ])
        self.assertEqual(code, 0, stderr)
        self.assertIn("# Complete-Coverage Verification Gate Report", stdout)
        self.assertTrue(out_json.is_file())
        self.assertTrue(out_md.is_file())
        loaded = json.loads(out_json.read_text())
        self.assertEqual(loaded["status"], "passed")
        self.assertEqual(loaded["overall_verdict"], "conditional")
        validate_gate_report(loaded)
        self.assertEqual(out_md.read_text(), stdout)


class NegativeControlCompleteCoverageGateTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_every_non_passing_outcome_fails_closed_with_distinct_exit_codes(self):
        entry_id = "clang:" + _hex64("seastar::gate::try_enter")
        cases = (
            ("violated", "failed", "violated", 1, "target-violated"),
            ("unproved", "incomplete", "unproved", 1, "target-unproved"),
            ("unsupported", "incomplete", "unsupported", 1, "target-unsupported-outside-boundary"),
            ("tool-error", "failed", "tool-error", 2, "target-tool-error"),
        )
        for outcome, exp_status, exp_verdict, exp_exit, exp_code in cases:
            with self.subTest(outcome=outcome):
                fx = _build_cpp_6profile_fixture(
                    with_boundaries=False,
                    override_outcomes={("c++23-dev", entry_id): outcome},
                )
                report = evaluate_coverage_gate(
                    coverage_manifest=fx["coverage_manifest"],
                    replay_bundles=[fx["replay_bundle"]],
                    profile_matrix=fx["profile_matrix"],
                )
                self.assertEqual(report["status"], exp_status)
                self.assertEqual(report["overall_verdict"], exp_verdict)
                self.assertIs(report["unconditional_proved"], False)
                self.assertEqual(report["exit_code"], exp_exit)
                self.assertIn(exp_code, {b["code"] for b in report["blockers"]})
                self.assertEqual(report["coverage"]["proof_outcomes"][outcome], 1)

    def test_missing_configuration_or_unexamined_profile_blocks_completeness(self):
        # 1. C++ missing c++26-release
        fx = _build_cpp_6profile_fixture(
            with_boundaries=False,
            profiles=SEASTAR_PROFILES[:-1],
        )
        report = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["overall_verdict"], "unproved")
        self.assertEqual(report["exit_code"], 1)
        self.assertEqual(report["scope"]["unexamined_profiles"], ["c++26-release"])
        self.assertIs(report["scope"]["whole_project_complete"], False)

        # 2. Rust missing rust-release replay bundle
        rfx = _build_rust_workspace_fixture(checked_profiles=("rust-dev",))
        rrep = evaluate_coverage_gate(
            coverage_manifest=rfx["coverage_manifest"],
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
        )
        self.assertEqual(rrep["status"], "incomplete")
        self.assertEqual(rrep["exit_code"], 1)
        self.assertEqual(rrep["scope"]["unexamined_profiles"], ["rust-release"])

    def test_nonzero_pending_and_unobserved_source_files_block_completeness(self):
        entry_id = "clang:" + _hex64("seastar::gate::try_enter")
        # 1. Non-zero pending in C++
        fx_pend = _build_cpp_6profile_fixture(
            with_boundaries=False,
            pending_targets={("c++23-release", entry_id)},
        )
        rep_p = evaluate_coverage_gate(
            coverage_manifest=fx_pend["coverage_manifest"],
            replay_bundles=[fx_pend["replay_bundle"]],
            profile_matrix=fx_pend["profile_matrix"],
        )
        self.assertEqual(rep_p["status"], "incomplete")
        self.assertEqual(rep_p["exit_code"], 1)
        self.assertGreater(rep_p["coverage"]["annotations"]["pending"], 0)
        self.assertIn("pending-annotations", {b["code"] for b in rep_p["blockers"]})

        # 2. Non-empty unobserved_source_files
        fx_unobs = _build_cpp_6profile_fixture(
            with_boundaries=False,
            unobserved_files_by_profile={"c++26-debug": ["src/core/unobserved.cc"]},
        )
        rep_u = evaluate_coverage_gate(
            coverage_manifest=fx_unobs["coverage_manifest"],
            replay_bundles=[fx_unobs["replay_bundle"]],
            profile_matrix=fx_unobs["profile_matrix"],
        )
        self.assertEqual(rep_u["status"], "incomplete")
        self.assertEqual(rep_u["exit_code"], 1)
        self.assertEqual(rep_u["coverage"]["unobserved_source_file_count"], 1)
        self.assertIn("unobserved-source-file", {b["code"] for b in rep_u["blockers"]})

        # 3. Non-zero pending helper in Rust workspace coverage
        rfx_pend = _build_rust_workspace_fixture(pending_helper=True)
        rrep = evaluate_coverage_gate(
            coverage_manifest=rfx_pend["coverage_manifest"],
            replay_bundles=rfx_pend["replay_bundles"],
            profile_matrix=rfx_pend["profile_matrix"],
        )
        self.assertEqual(rrep["status"], "incomplete")
        self.assertEqual(rrep["exit_code"], 1)
        self.assertIn("pending-annotations", {b["code"] for b in rrep["blockers"]})

    def test_unchecked_reachable_helper_and_internal_axiom_blocked(self):
        # 1. C++ reachable helper dropped from proof verdicts
        fx_drop = _build_cpp_6profile_fixture(with_boundaries=False, drop_helper_from_proof=True)
        rep_d = evaluate_coverage_gate(
            coverage_manifest=fx_drop["coverage_manifest"],
            replay_bundles=[fx_drop["replay_bundle"]],
            profile_matrix=fx_drop["profile_matrix"],
        )
        self.assertEqual(rep_d["status"], "incomplete")
        self.assertEqual(rep_d["exit_code"], 1)
        self.assertGreater(rep_d["coverage"]["reachable_helpers"]["unchecked"], 0)
        self.assertIn("unchecked-reachable-helper", {b["code"] for b in rep_d["blockers"]})

        # 2. C++ internal callee illegally treated as axiom
        fx_ax = _build_cpp_6profile_fixture(with_boundaries=False, helper_used_as_axiom=True)
        rep_ax = evaluate_coverage_gate(
            coverage_manifest=fx_ax["coverage_manifest"],
            replay_bundles=[fx_ax["replay_bundle"]],
            profile_matrix=fx_ax["profile_matrix"],
        )
        self.assertEqual(rep_ax["status"], "failed")
        self.assertEqual(rep_ax["exit_code"], 1)
        self.assertIn("internal-callee-used-as-axiom", {b["code"] for b in rep_ax["blockers"]})

        # 3. C++ incomplete dependency closure / unknown callee
        fx_inc = _build_cpp_6profile_fixture(with_boundaries=False, incomplete_closure_profile="c++23-dev")
        rep_inc = evaluate_coverage_gate(
            coverage_manifest=fx_inc["coverage_manifest"],
            replay_bundles=[fx_inc["replay_bundle"]],
            profile_matrix=fx_inc["profile_matrix"],
        )
        self.assertEqual(rep_inc["status"], "incomplete")
        self.assertEqual(rep_inc["exit_code"], 1)
        self.assertIn("unchecked-reachable-helper", {b["code"] for b in rep_inc["blockers"]})

        # 4. Rust reachable private helper dropped from proof verdicts
        rfx = _build_rust_workspace_fixture(drop_helper_from_proof=True)
        rrep = evaluate_coverage_gate(
            coverage_manifest=rfx["coverage_manifest"],
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
        )
        self.assertEqual(rrep["status"], "incomplete")
        self.assertEqual(rrep["exit_code"], 1)
        self.assertIn("unchecked-reachable-helper", {b["code"] for b in rrep["blockers"]})

    def test_stale_tampered_unreplayed_cross_profile_and_clean_incremental_disagreement(self):
        # 1. Stale proof (coverage fingerprint moved forward)
        fx = _build_cpp_6profile_fixture(with_boundaries=False)
        stale_cov = copy.deepcopy(fx["coverage_manifest"])
        stale_cov["functions"][0]["source_fingerprint"] = _hex64("edited-source")
        rep_stale = evaluate_coverage_gate(
            coverage_manifest=stale_cov,
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(rep_stale["status"], "failed")
        self.assertEqual(rep_stale["exit_code"], 1)
        self.assertIn("stale-proof-evidence", {b["code"] for b in rep_stale["blockers"]})

        # 2. Tampered replay bundle digest -> exit 2 (tool/integrity error)
        tampered = copy.deepcopy(fx["replay_bundle"])
        tampered["report_status"] = "conditional"
        rep_tampered = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[tampered],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(rep_tampered["status"], "failed")
        self.assertEqual(rep_tampered["overall_verdict"], "tool-error")
        self.assertEqual(rep_tampered["exit_code"], 2)
        self.assertIn("tampered-replay-bundle", {b["code"] for b in rep_tampered["blockers"]})

        # 3. Tampered evidence store record -> exit 2
        store = self.root / "tampered-store"
        fx_store = _build_cpp_6profile_fixture(with_boundaries=False, evidence_store=store)
        record_file = next(store.rglob("*.json"))
        rec_data = json.loads(record_file.read_text())
        rec_data["outcome"] = "conditional"
        record_file.write_text(json.dumps(rec_data))
        rep_tstore = evaluate_coverage_gate(
            coverage_manifest=fx_store["coverage_manifest"],
            replay_bundles=[fx_store["replay_bundle"]],
            profile_matrix=fx_store["profile_matrix"],
            evidence_store=store,
        )
        self.assertEqual(rep_tstore["status"], "failed")
        self.assertEqual(rep_tstore["overall_verdict"], "tool-error")
        self.assertEqual(rep_tstore["exit_code"], 2)
        self.assertIn("tampered-evidence-store", {b["code"] for b in rep_tstore["blockers"]})

        # 4. Cross-profile configuration mismatch against profile_matrix -> exit 1
        wrong_matrix = copy.deepcopy(fx["profile_matrix"])
        wrong_matrix["profiles"][0]["configuration"] = {"profile_id": "c++23-dev", "arch": "aarch64"}
        wrong_matrix["profiles"][0]["configuration_fingerprint"] = canonical_digest(
            wrong_matrix["profiles"][0]["configuration"]
        )
        rep_xprof = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=wrong_matrix,
        )
        self.assertEqual(rep_xprof["status"], "failed")
        self.assertEqual(rep_xprof["exit_code"], 1)
        self.assertIn("cross-profile-configuration-mismatch", {b["code"] for b in rep_xprof["blockers"]})

        # 5. Unreplayed proof (verification report supplied without replay bundle)
        rep_unrep = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[],
            verification_reports=[fx["verification_report"]],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(rep_unrep["status"], "incomplete")
        self.assertEqual(rep_unrep["exit_code"], 1)
        self.assertIn("unreplayed-proof", {b["code"] for b in rep_unrep["blockers"]})

        # 6. Incremental reuse without clean equivalence comparison -> blocked
        fx_inc = _build_cpp_6profile_fixture(with_boundaries=False, reused=True)
        rep_no_eq = evaluate_coverage_gate(
            coverage_manifest=fx_inc["coverage_manifest"],
            replay_bundles=[fx_inc["replay_bundle"]],
            profile_matrix=fx_inc["profile_matrix"],
        )
        self.assertEqual(rep_no_eq["status"], "incomplete")
        self.assertEqual(rep_no_eq["exit_code"], 1)
        self.assertIn("unverified-clean-incremental-equivalence", {b["code"] for b in rep_no_eq["blockers"]})

        # 7. Clean-vs-incremental disagreement -> failed exit 1
        fx_clean = _build_cpp_6profile_fixture(with_boundaries=False, reused=False)
        rep_disagree = evaluate_coverage_gate(
            coverage_manifest=fx_inc["coverage_manifest"],
            replay_bundles=[fx_inc["replay_bundle"]],
            clean_replay_bundles=[fx_clean["replay_bundle"]],
            profile_matrix=fx_inc["profile_matrix"],
        )
        self.assertEqual(rep_disagree["status"], "failed")
        self.assertEqual(rep_disagree["exit_code"], 1)
        self.assertIn("clean-incremental-disagreement", {b["code"] for b in rep_disagree["blockers"]})

        # 8. Dirty source tree blocks completeness
        fx_dirty = _build_cpp_6profile_fixture(with_boundaries=False, source_dirty=True)
        rep_dirty = evaluate_coverage_gate(
            coverage_manifest=fx_dirty["coverage_manifest"],
            replay_bundles=[fx_dirty["replay_bundle"]],
            profile_matrix=fx_dirty["profile_matrix"],
        )
        self.assertEqual(rep_dirty["status"], "incomplete")
        self.assertEqual(rep_dirty["exit_code"], 1)
        self.assertIn("dirty-source-tree", {b["code"] for b in rep_dirty["blockers"]})

    def test_dropped_weakened_and_unconditionally_promoted_boundary_entries_fail_closed(self):
        fx = _build_cpp_6profile_fixture(with_boundaries=True)

        # 1. Dropped boundary entry from boundary_report
        dropped_brep = copy.deepcopy(fx["boundary_report"])
        dropped_brep["boundaries"] = [b for b in dropped_brep["boundaries"] if b["id"] != "ffi/c-ares"]
        rep_drop = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=dropped_brep,
        )
        self.assertEqual(rep_drop["status"], "failed")
        self.assertEqual(rep_drop["exit_code"], 1)
        self.assertIn("dropped-boundary", {b["code"] for b in rep_drop["blockers"]})

        # 2. Missing boundary_report altogether when registry provided
        rep_no_brep = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=None,
        )
        self.assertEqual(rep_no_brep["status"], "failed")
        self.assertEqual(rep_no_brep["exit_code"], 1)
        self.assertIn("dropped-boundary", {b["code"] for b in rep_no_brep["blockers"]})

        # 3. Weakened boundary assumption (missing assumption, waived=True, strength=advisory)
        for label, mutate in (
            ("missing-assumption", lambda br: br["boundaries"][1]["assumptions"].pop()),
            ("waived-flag", lambda br: br["boundaries"][1]["assumptions"][0].update({"waived": True})),
            ("advisory-strength", lambda br: br["boundaries"][1]["assumptions"][0].update({"strength": "advisory"})),
            ("required-false", lambda br: br["boundaries"][1]["assumptions"][0].update({"required": False})),
        ):
            with self.subTest(weakening=label):
                weak_brep = copy.deepcopy(fx["boundary_report"])
                mutate(weak_brep)
                rep_w = evaluate_coverage_gate(
                    coverage_manifest=fx["coverage_manifest"],
                    replay_bundles=[fx["replay_bundle"]],
                    profile_matrix=fx["profile_matrix"],
                    boundary_registry=fx["boundary_registry"],
                    boundary_report=weak_brep,
                )
                self.assertEqual(rep_w["status"], "failed")
                self.assertEqual(rep_w["exit_code"], 1)
                self.assertIn("weakened-boundary", {b["code"] for b in rep_w["blockers"]})

        # 4. Unconditionally promoted boundary entry in boundary_report (proved)
        promo_brep = copy.deepcopy(fx["boundary_report"])
        promo_brep["boundaries"][2]["verdict"] = "proved"
        rep_promo = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=promo_brep,
        )
        self.assertEqual(rep_promo["status"], "failed")
        self.assertEqual(rep_promo["exit_code"], 1)
        self.assertIn("promoted-boundary-verdict", {b["code"] for b in rep_promo["blockers"]})

        # 5. Unconditionally promoted boundary target (seastar::gate::close claimed 'proved' in replay bundle)
        gate_close_id = "clang:" + _hex64("seastar::gate::close")
        fx_promo_op = _build_cpp_6profile_fixture(
            with_boundaries=True,
            override_outcomes={("c++23-dev", gate_close_id): "proved"},
        )
        rep_promo_op = evaluate_coverage_gate(
            coverage_manifest=fx_promo_op["coverage_manifest"],
            replay_bundles=[fx_promo_op["replay_bundle"]],
            profile_matrix=fx_promo_op["profile_matrix"],
            boundary_registry=fx_promo_op["boundary_registry"],
            boundary_report=fx_promo_op["boundary_report"],
        )
        self.assertEqual(rep_promo_op["status"], "failed")
        self.assertEqual(rep_promo_op["exit_code"], 1)
        self.assertIn("promoted-boundary-verdict", {b["code"] for b in rep_promo_op["blockers"]})

        # 6. Conflating annotation readiness ('ready') as boundary verdict
        ready_brep = copy.deepcopy(fx["boundary_report"])
        ready_brep["boundaries"][2]["verdict"] = "ready"
        rep_ready = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=ready_brep,
        )
        self.assertEqual(rep_ready["status"], "failed")
        self.assertEqual(rep_ready["exit_code"], 1)
        self.assertIn("annotation-conflated-with-verdict", {b["code"] for b in rep_ready["blockers"]})

    def test_progress_discharged_by_safety_leakage_fails_closed(self):
        fx = _build_cpp_6profile_fixture(with_boundaries=True)

        # 1. Leakage in replay bundle (re-signed with valid digest!)
        bad_bundle = copy.deepcopy(fx["replay_bundle"])
        bad_bundle.pop("bundle_sha256", None)
        bad_bundle["progress"]["discharged_by_safety"] = True
        bad_bundle["bundle_sha256"] = canonical_digest(bad_bundle)
        rep_b = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[bad_bundle],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=fx["boundary_report"],
        )
        self.assertEqual(rep_b["status"], "failed")
        self.assertEqual(rep_b["exit_code"], 1)
        self.assertIn("progress-discharged-by-safety", {b["code"] for b in rep_b["blockers"]})

        # 2. Leakage in boundary_report
        bad_brep = copy.deepcopy(fx["boundary_report"])
        bad_brep["progress"]["discharged_by_safety"] = True
        rep_br = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=bad_brep,
        )
        self.assertEqual(rep_br["status"], "failed")
        self.assertEqual(rep_br["exit_code"], 1)
        self.assertIn("progress-discharged-by-safety", {b["code"] for b in rep_br["blockers"]})

        # 3. Leakage in verification_report
        bad_vr = copy.deepcopy(fx["verification_report"])
        bad_vr["progress"]["discharged_by_safety"] = True
        rep_vr = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            verification_reports=[bad_vr],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=fx["boundary_report"],
        )
        self.assertEqual(rep_vr["status"], "failed")
        self.assertEqual(rep_vr["exit_code"], 1)
        self.assertIn("progress-discharged-by-safety", {b["code"] for b in rep_vr["blockers"]})

    def test_conditional_target_cannot_claim_whole_project_unconditional_proved(self):
        # 1. Rust conditional fixture requesting require_unconditional_proved=True
        rfx = _build_rust_workspace_fixture(conditional=True)
        rep_r = evaluate_coverage_gate(
            coverage_manifest=rfx["coverage_manifest"],
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
            require_unconditional_proved=True,
        )
        self.assertEqual(rep_r["status"], "failed")
        self.assertEqual(rep_r["overall_verdict"], "unproved")
        self.assertIs(rep_r["unconditional_proved"], False)
        self.assertEqual(rep_r["exit_code"], 1)
        self.assertIn("illegal-unconditional-proved-claim", {b["code"] for b in rep_r["blockers"]})

        # 2. C++ fixture with conditional target attempting report_status='proved'
        fx_bad = _build_cpp_6profile_fixture(with_boundaries=True, report_status_override="proved")
        rep_c = evaluate_coverage_gate(
            coverage_manifest=fx_bad["coverage_manifest"],
            replay_bundles=[fx_bad["replay_bundle"]],
            profile_matrix=fx_bad["profile_matrix"],
            boundary_registry=fx_bad["boundary_registry"],
            boundary_report=fx_bad["boundary_report"],
        )
        self.assertEqual(rep_c["status"], "failed")
        self.assertIs(rep_c["unconditional_proved"], False)
        self.assertEqual(rep_c["exit_code"], 1)
        self.assertIn("illegal-unconditional-proved-claim", {b["code"] for b in rep_c["blockers"]})

        # 3. boundary_report attempting overall_verdict='proved'
        fx = _build_cpp_6profile_fixture(with_boundaries=True)
        brep_proved = copy.deepcopy(fx["boundary_report"])
        brep_proved["overall_verdict"] = "proved"
        rep_bp = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
            boundary_registry=fx["boundary_registry"],
            boundary_report=brep_proved,
        )
        self.assertEqual(rep_bp["status"], "failed")
        self.assertIs(rep_bp["unconditional_proved"], False)
        self.assertEqual(rep_bp["exit_code"], 1)
        self.assertIn("promoted-boundary-verdict", {b["code"] for b in rep_bp["blockers"]})

    def test_boundary_report_without_registry_and_symlink_inputs_raise_gate_error(self):
        fx = _build_cpp_6profile_fixture(with_boundaries=True)
        with self.assertRaisesRegex(CoverageGateError, "requires boundary_registry"):
            evaluate_coverage_gate(
                coverage_manifest=fx["coverage_manifest"],
                replay_bundles=[fx["replay_bundle"]],
                boundary_report=fx["boundary_report"],
            )

        real_cov = self.root / "real-cov.json"
        real_cov.write_text(json.dumps(fx["coverage_manifest"]))
        sym_cov = self.root / "sym-cov.json"
        sym_cov.symlink_to(real_cov)
        code, stdout, stderr = _invoke_cli(["coverage-gate", "--coverage-manifest", str(sym_cov)])
        self.assertEqual(code, 2)
        self.assertEqual(stdout, "")
        self.assertIn("tool-error", stderr)

    def test_template_stripped_symbol_and_whole_file_boundary_matching_and_profiles_json(self):
        """Verify template-argument stripping, whole-file boundary matching, and environment/profiles.json."""
        dns_tid = "clang:" + _hex64("seastar::net::dns_helper")
        fx = _build_cpp_6profile_fixture(
            with_boundaries=True,
            extra_targets=[{
                "target_id": dns_tid,
                "qualified_name": "seastar::net::custom_lookup<std::vector<int>>",
                "source": {"file": "src/net/dns.cc", "line": 88},
                "default_outcome": "proved",  # Illegally claims proved on whole-file ffi/c-ares!
                "assumptions": [],
                "progress_premises": [],
                "is_helper": False,
                "dependencies": [],
            }],
        )
        env_profiles = Path(__file__).resolve().parents[1] / "environment/profiles.json"
        report = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=env_profiles,
            boundary_registry=fx["boundary_registry"],
            boundary_report=fx["boundary_report"],
        )
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["exit_code"], 1)
        self.assertIn("promoted-boundary-verdict", {b["code"] for b in report["blockers"]})
        dns_ops = [op for op in report["operations"] if op["target_id"] == dns_tid]
        self.assertEqual(len(dns_ops), 6)
        self.assertTrue(all("ffi/c-ares" in op["matched_boundaries"] for op in dns_ops))

    def test_clean_reference_bundle_must_be_genuinely_clean_and_valid(self):
        """Finding 1: reject incremental or forged clean reference bundles."""
        fx_inc = _build_cpp_6profile_fixture(with_boundaries=False, reused=True)

        # (a) Passing an incremental bundle as both incremental AND clean reference fails closed
        rep_same = evaluate_coverage_gate(
            coverage_manifest=fx_inc["coverage_manifest"],
            replay_bundles=[fx_inc["replay_bundle"]],
            clean_replay_bundles=[fx_inc["replay_bundle"]],
            profile_matrix=fx_inc["profile_matrix"],
            require_clean_equivalence=True,
        )
        self.assertEqual(rep_same["status"], "failed")
        self.assertEqual(rep_same["exit_code"], 1)
        self.assertIs(rep_same["clean_incremental_equivalence"]["all_equivalent"], False)
        self.assertIn("non-clean-reference-bundle", {b["code"] for b in rep_same["blockers"]})

        # Build a valid clean bundle matching fx_clean's keys
        fx_clean = _build_cpp_6profile_fixture(with_boundaries=False, reused=False)

        # (b) Forged clean bundle with progress.discharged_by_safety=True (validly re-signed)
        forged_prog = copy.deepcopy(fx_clean["replay_bundle"])
        forged_prog.pop("bundle_sha256", None)
        forged_prog["progress"]["discharged_by_safety"] = True
        forged_prog["bundle_sha256"] = canonical_digest(forged_prog)
        rep_prog = evaluate_coverage_gate(
            coverage_manifest=fx_clean["coverage_manifest"],
            replay_bundles=[fx_clean["replay_bundle"]],
            clean_replay_bundles=[forged_prog],
            profile_matrix=fx_clean["profile_matrix"],
        )
        self.assertEqual(rep_prog["status"], "failed")
        self.assertEqual(rep_prog["exit_code"], 1)
        self.assertIs(rep_prog["clean_incremental_equivalence"]["all_equivalent"], False)
        self.assertIn("progress-discharged-by-safety", {b["code"] for b in rep_prog["blockers"]})

        # (c) Forged clean bundle with empty kernel_logs (validly re-signed)
        forged_logs = copy.deepcopy(fx_clean["replay_bundle"])
        forged_logs.pop("bundle_sha256", None)
        forged_logs["kernel_logs"] = {k: {} for k in forged_logs["kernel_logs"]}
        forged_logs["bundle_sha256"] = canonical_digest(forged_logs)
        rep_logs = evaluate_coverage_gate(
            coverage_manifest=fx_clean["coverage_manifest"],
            replay_bundles=[fx_clean["replay_bundle"]],
            clean_replay_bundles=[forged_logs],
            profile_matrix=fx_clean["profile_matrix"],
        )
        self.assertEqual(rep_logs["status"], "failed")
        self.assertEqual(rep_logs["exit_code"], 1)
        self.assertIs(rep_logs["clean_incremental_equivalence"]["all_equivalent"], False)
        self.assertIn("invalid-clean-replay-bundle", {b["code"] for b in rep_logs["blockers"]})

        # (d) Forged clean bundle with source_dirty=True (validly re-signed)
        forged_dirty = copy.deepcopy(fx_clean["replay_bundle"])
        forged_dirty.pop("bundle_sha256", None)
        forged_dirty["source_mappings"]["source_dirty"] = True
        forged_dirty["bundle_sha256"] = canonical_digest(forged_dirty)
        rep_dirty = evaluate_coverage_gate(
            coverage_manifest=fx_clean["coverage_manifest"],
            replay_bundles=[fx_clean["replay_bundle"]],
            clean_replay_bundles=[forged_dirty],
            profile_matrix=fx_clean["profile_matrix"],
        )
        self.assertEqual(rep_dirty["status"], "failed")
        self.assertEqual(rep_dirty["exit_code"], 1)
        self.assertIs(rep_dirty["clean_incremental_equivalence"]["all_equivalent"], False)
        self.assertIn("dirty-clean-replay-bundle", {b["code"] for b in rep_dirty["blockers"]})

    def test_boundary_path_alias_and_signature_evasion_blocked(self):
        """Finding 2: close <repo>/<workspace> path, alias shadowing, and C++ signature evasion."""
        # (a1) <repo>/ and <workspace>/ prefixes match whole-file ffi/c-ares boundary
        for prefix in ("<repo>/", "<workspace>/"):
            with self.subTest(prefix=prefix):
                dns_tid = "clang:" + _hex64(f"dns_prefixed:{prefix}")
                fx = _build_cpp_6profile_fixture(
                    with_boundaries=True,
                    extra_targets=[{
                        "target_id": dns_tid,
                        "qualified_name": "seastar::net::internal_resolve",
                        "source": {"file": f"{prefix}src/net/dns.cc", "line": 12},
                        "default_outcome": "proved",
                        "assumptions": [],
                        "progress_premises": [],
                        "is_helper": False,
                        "dependencies": [],
                    }],
                )
                rep = evaluate_coverage_gate(
                    coverage_manifest=fx["coverage_manifest"],
                    replay_bundles=[fx["replay_bundle"]],
                    profile_matrix=fx["profile_matrix"],
                    boundary_registry=fx["boundary_registry"],
                    boundary_report=fx["boundary_report"],
                )
                self.assertEqual(rep["status"], "failed")
                self.assertEqual(rep["exit_code"], 1)
                self.assertIn("promoted-boundary-verdict", {b["code"] for b in rep["blockers"]})

        # (a2) Escaping operation source.file fails closed instead of silently skipping boundary match
        esc_tid = "clang:" + _hex64("escaping_source_path")
        fx_esc = _build_cpp_6profile_fixture(
            with_boundaries=True,
            extra_targets=[{
                "target_id": esc_tid,
                "qualified_name": "demo::escaped",
                "source": {"file": "../../src/net/dns.cc", "line": 5},
                "default_outcome": "proved",
                "assumptions": [],
                "progress_premises": [],
                "is_helper": False,
                "dependencies": [],
            }],
        )
        rep_esc = evaluate_coverage_gate(
            coverage_manifest=fx_esc["coverage_manifest"],
            replay_bundles=[fx_esc["replay_bundle"]],
            profile_matrix=fx_esc["profile_matrix"],
            boundary_registry=fx_esc["boundary_registry"],
            boundary_report=fx_esc["boundary_report"],
        )
        self.assertEqual(rep_esc["status"], "failed")
        self.assertEqual(rep_esc["exit_code"], 1)
        self.assertIn("invalid-boundary-source-path", {b["code"] for b in rep_esc["blockers"]})

        # (b) boundary_report.targets alias shadowing (file vs source_file, target vs name) & unmatched verdict check
        fx_base = _build_cpp_6profile_fixture(with_boundaries=True)
        for label, target_entry, expected_codes in (
            (
                "file-source_file-shadow",
                {"target": "demo::fn", "file": "src/safe.cc", "source_file": "src/net/dns.cc", "verdict": "proved"},
                {"conflicting-boundary-aliases", "promoted-boundary-verdict"},
            ),
            (
                "target-name-shadow",
                {"target": "demo::safe", "name": "seastar::gate::close", "verdict": "proved"},
                {"conflicting-boundary-aliases", "promoted-boundary-verdict"},
            ),
            (
                "unmatched-ready-conflation",
                {"target": "demo::ordinary", "verdict": "ready"},
                {"annotation-conflated-with-verdict"},
            ),
        ):
            with self.subTest(alias_case=label):
                brep = copy.deepcopy(fx_base["boundary_report"])
                brep["targets"] = [target_entry]
                rep = evaluate_coverage_gate(
                    coverage_manifest=fx_base["coverage_manifest"],
                    replay_bundles=[fx_base["replay_bundle"]],
                    profile_matrix=fx_base["profile_matrix"],
                    boundary_registry=fx_base["boundary_registry"],
                    boundary_report=brep,
                )
                self.assertEqual(rep["status"], "failed")
                self.assertEqual(rep["exit_code"], 1)
                codes = {b["code"] for b in rep["blockers"]}
                self.assertTrue(expected_codes <= codes, f"expected {expected_codes} <= {codes}")

        # (c) Parameter-list & qualifier stripping matches Seastar exact patterns
        reg_with_smp = copy.deepcopy(fx_base["boundary_registry"])
        reg_with_smp["entries"][1]["target_patterns"].append("seastar::smp::submit_to")
        for sig in (
            "seastar::gate::close()",
            "seastar::gate::close() noexcept",
            "seastar::smp::submit_to(unsigned int, Foo&&)",
            "seastar::smp::submit_to<Func>(unsigned int, Func&&) const noexcept",
        ):
            with self.subTest(signature=sig):
                sig_tid = "clang:" + _hex64(f"sig:{sig}")
                fx_sig = _build_cpp_6profile_fixture(
                    with_boundaries=True,
                    extra_targets=[{
                        "target_id": sig_tid,
                        "qualified_name": sig,
                        "source": {"file": "src/core/smp.cc", "line": 30},
                        "default_outcome": "proved",
                        "assumptions": [],
                        "progress_premises": [],
                        "is_helper": False,
                        "dependencies": [],
                    }],
                )
                rep_sig = evaluate_coverage_gate(
                    coverage_manifest=fx_sig["coverage_manifest"],
                    replay_bundles=[fx_sig["replay_bundle"]],
                    profile_matrix=fx_sig["profile_matrix"],
                    boundary_registry=reg_with_smp,
                    boundary_report=fx_sig["boundary_report"],
                )
                self.assertEqual(rep_sig["status"], "failed")
                self.assertEqual(rep_sig["exit_code"], 1)
                self.assertIn("promoted-boundary-verdict", {b["code"] for b in rep_sig["blockers"]})

    def test_rust_workspace_unexamined_features_reachable_boundaries_and_lowering_error(self):
        """Finding 4: surface Rust unexamined Cargo feature axes, reachable boundaries, and lowering_error."""
        from cpp_contracts.rust_frontend.coverage import _summary

        # (a) Non-empty Cargo feature axes block unconditional proved & require dimension accounting
        rfx = _build_rust_workspace_fixture(conditional=False)
        cov_axes = copy.deepcopy(rfx["coverage_manifest"])
        cov_axes.pop("fingerprint", None)
        cov_axes["unexamined"]["features"] = {"domain": "powerset", "axes": ["driver/tls", "driver/ssl"]}
        cov_axes["fingerprint"] = canonical_digest(cov_axes)

        rep_axes = evaluate_coverage_gate(
            coverage_manifest=cov_axes,
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
        )
        self.assertEqual(rep_axes["status"], "incomplete")
        self.assertIs(rep_axes["unconditional_proved"], False)
        self.assertEqual(rep_axes["exit_code"], 1)
        self.assertEqual(rep_axes["scope"]["unexamined_dimensions"], ["driver/tls", "driver/ssl"])
        self.assertIn("unexamined-configuration-dimensions", {b["code"] for b in rep_axes["blockers"]})

        # (b) Reachable external boundary (graph.boundaries / reachable_boundaries > 0) fails closed unless accounted
        cov_ext = copy.deepcopy(rfx["coverage_manifest"])
        cov_ext.pop("fingerprint", None)
        for p in cov_ext["profiles"]:
            p["definitions"]["def:root_api_exec"]["uses"].append({
                "target": "external::openssl_handshake",
                "kind": "ffi-call",
                "detail": "openssl::tls_handshake",
            })
            p.update(_summary(p))
        cov_ext["fingerprint"] = canonical_digest(cov_ext)

        rep_ext = evaluate_coverage_gate(
            coverage_manifest=cov_ext,
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
        )
        self.assertEqual(rep_ext["status"], "incomplete")
        self.assertIs(rep_ext["unconditional_proved"], False)
        self.assertEqual(rep_ext["exit_code"], 1)
        self.assertIn("unaccounted-reachable-boundary", {b["code"] for b in rep_ext["blockers"]})

        # (c) lowering_error on a reachable definition always fails closed
        cov_low = copy.deepcopy(rfx["coverage_manifest"])
        cov_low.pop("fingerprint", None)
        for p in cov_low["profiles"]:
            p["definitions"]["def:priv_helper_calc"]["lowering_error"] = "unsupported async trait dispatch"
            p["definitions"]["def:priv_helper_calc"]["outcome"] = "unsupported"
            p.update(_summary(p))
        cov_low["fingerprint"] = canonical_digest(cov_low)

        rep_low = evaluate_coverage_gate(
            coverage_manifest=cov_low,
            replay_bundles=rfx["replay_bundles"],
            profile_matrix=rfx["profile_matrix"],
        )
        self.assertEqual(rep_low["status"], "incomplete")
        self.assertIs(rep_low["unconditional_proved"], False)
        self.assertEqual(rep_low["exit_code"], 1)
        self.assertIn("reachable-definition-lowering-error", {b["code"] for b in rep_low["blockers"]})

    def test_unexamined_dimensions_must_each_be_accounted_in_registry_and_report(self):
        """Finding 5: unexamined_dimensions cannot be bypassed by an unrelated boundary registry."""
        fx = _build_cpp_6profile_fixture(with_boundaries=True)
        bad_matrix = copy.deepcopy(fx["profile_matrix"])
        bad_matrix["unexamined_dimensions"] = ["windows-msvc", "riscv64"]

        rep = evaluate_coverage_gate(
            coverage_manifest=fx["coverage_manifest"],
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=bad_matrix,
            boundary_registry=fx["boundary_registry"],
            boundary_report=fx["boundary_report"],
        )
        self.assertEqual(rep["status"], "incomplete")
        self.assertEqual(rep["exit_code"], 1)
        dim_blockers = [b for b in rep["blockers"] if b["code"] == "unexamined-configuration-dimensions"]
        self.assertEqual(len(dim_blockers), 2)
        msgs = " ".join(b["message"] for b in dim_blockers)
        self.assertIn("windows-msvc", msgs)
        self.assertIn("riscv64", msgs)

    def test_annotation_coverage_internal_consistency_checks(self):
        """Finding 6: annotation_completeness, whole_library_status, duplicate rows, and function_count."""
        fx = _build_cpp_6profile_fixture(with_boundaries=False)

        # (a) Non-complete annotation_completeness
        cov_ac = copy.deepcopy(fx["coverage_manifest"])
        cov_ac["annotation_completeness"] = "backlog"
        rep_ac = evaluate_coverage_gate(
            coverage_manifest=cov_ac,
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(rep_ac["status"], "incomplete")
        self.assertEqual(rep_ac["exit_code"], 1)
        self.assertIn("incomplete-annotation-completeness", {b["code"] for b in rep_ac["blockers"]})

        # (b) Non-complete whole_library_status
        cov_wls = copy.deepcopy(fx["coverage_manifest"])
        cov_wls["whole_library_status"] = "unexamined; only supplied translation units are inventoried"
        rep_wls = evaluate_coverage_gate(
            coverage_manifest=cov_wls,
            replay_bundles=[fx["replay_bundle"]],
            profile_matrix=fx["profile_matrix"],
        )
        self.assertEqual(rep_wls["status"], "incomplete")
        self.assertEqual(rep_wls["exit_code"], 1)
        self.assertIn("incomplete-whole-library-status", {b["code"] for b in rep_wls["blockers"]})

        # (c) Duplicate (profile_id, target_id) function row -> CoverageGateError
        cov_dup = copy.deepcopy(fx["coverage_manifest"])
        cov_dup["functions"].append(copy.deepcopy(cov_dup["functions"][0]))
        with self.assertRaisesRegex(CoverageGateError, "duplicate function entry"):
            evaluate_coverage_gate(
                coverage_manifest=cov_dup,
                replay_bundles=[fx["replay_bundle"]],
                profile_matrix=fx["profile_matrix"],
            )

        # (d) Mismatched profile function_count -> CoverageGateError
        cov_cnt = copy.deepcopy(fx["coverage_manifest"])
        cov_cnt["profiles"][0]["function_count"] = 99
        with self.assertRaisesRegex(CoverageGateError, "function_count"):
            evaluate_coverage_gate(
                coverage_manifest=cov_cnt,
                replay_bundles=[fx["replay_bundle"]],
                profile_matrix=fx["profile_matrix"],
            )

    def test_validate_boundary_registry_rejects_intermediate_symlink_directory(self):
        """Finding 7: intermediate symlink directory traversal rejected when validate_paths=True."""
        from cpp_contracts.coverage_gate import validate_boundary_registry

        outside = self.root / "outside"
        (outside / "core").mkdir(parents=True)
        (outside / "core" / "gate.hh").write_text("// outside\n")

        repo = self.root / "repo"
        (repo / "include").mkdir(parents=True)
        (repo / "include" / "seastar").symlink_to(outside, target_is_directory=True)
        (repo / "CMakeLists.txt").write_text("# cmake\n")
        (repo / "configure.py").write_text("# cfg\n")
        (repo / "src" / "net").mkdir(parents=True)
        (repo / "src" / "net" / "dns.cc").write_text("// dns\n")

        reg = _make_seastar_boundary_registry()
        with self.assertRaisesRegex(CoverageGateError, "symlink"):
            validate_boundary_registry(reg, repo_root=repo, validate_paths=True)


if __name__ == "__main__":
    unittest.main()
