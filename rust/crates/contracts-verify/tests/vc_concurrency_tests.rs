//! End-to-end real-Clang + real-AnTT tests for Issue #638 (VC-8):
//! Cross-shard / thread-affinity data-race, teardown-barrier, blocking-syscall,
//! and cancellation / throttle-release / close-queue liveness VCs.
//!
//! All C++20 fixtures are strictly generic and repository-agnostic, compiled with
//! real `clang++` -> VC-3 `CfgFunction` -> VC-8 safety/liveness engines -> VC-4
//! solver + `Temporal.antt` dual-kernel AnTT (`0/0` axioms/holes,
//! `progress.discharged_by_safety == false`).

use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_cpp::{lower_cpp_file_to_cfg, CfgLowerOptions, CfgLoweredFunction};
use contracts_ir::{CfgFunction, ExecutionDomain};
use contracts_schema::{sha256_bytes, ProofStatus, TheoremStrength};
use contracts_sidecar::parse_sidecar_str;
use contracts_verify::vc::{
    attach_sidecar_domains_to_cfg, eval_vc_under_model, verify_concurrency_liveness,
    verify_concurrency_liveness_with_antt, verify_concurrency_safety,
    verify_concurrency_safety_with_antt, AnTTDischargeTier, ConcurrencyLivenessKind,
    ConcurrencyLivenessReport, ConcurrencySafetyReport, ConcurrencyVcKind, ConcurrencyVcOptions,
    ConcreteModel, ModelEvalOutcome,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use tempfile::TempDir;

fn find_clang_driver() -> PathBuf {
    for cand in ["/usr/local/bin/clang++", "/usr/bin/clang++", "clang++"] {
        if Path::new(cand).exists() || cand == "clang++" {
            if let Ok(out) = Command::new(cand).arg("--version").output() {
                if out.status.success() {
                    return PathBuf::from(cand);
                }
            }
        }
    }
    panic!("clang++ is required for VC-8 end-to-end tests");
}

fn lower_cpp_snippet(cpp_source: &str) -> Vec<CfgLoweredFunction> {
    let tmp = TempDir::new().expect("tempdir");
    let src_path = tmp.path().join("src/concurrency_sample.cpp");
    fs::create_dir_all(src_path.parent().unwrap()).expect("mkdir");
    fs::write(&src_path, cpp_source).expect("write cpp");

    let sha = sha256_bytes(cpp_source.as_bytes());
    let opts = CfgLowerOptions::new()
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("vc8-test-cpp20")
        .with_emit_overflow_checks(false);

    let clang = find_clang_driver();
    lower_cpp_file_to_cfg(
        &clang,
        tmp.path(),
        &src_path,
        &["-std=c++20".to_string()],
        None,
        &opts,
        Duration::from_secs(30),
    )
    .expect("lower_cpp_file_to_cfg succeeded")
}

fn find_cfg(lowered: &[CfgLoweredFunction], symbol: &str) -> CfgFunction {
    lowered
        .iter()
        .find(|f| f.cfg.symbol == symbol)
        .unwrap_or_else(|| {
            let avail: Vec<&str> = lowered.iter().map(|f| f.cfg.symbol.as_str()).collect();
            panic!("function `{symbol}` not found; available: {avail:?}")
        })
        .cfg
        .clone()
}

fn verify_safety_with_real_antt(
    cfg: &CfgFunction,
    project_name: &str,
) -> ConcurrencySafetyReport {
    let opts = ConcurrencyVcOptions {
        antt_project_name: project_name.to_string(),
        ..Default::default()
    };
    if let Ok(runner) = AnTTRunner::discover() {
        let rep = verify_concurrency_safety_with_antt(cfg, &opts, &runner)
            .expect("verify_concurrency_safety_with_antt");
        if rep.overall_status == ProofStatus::Proved {
            let receipt = rep
                .antt_receipt
                .as_ref()
                .expect("dual-kernel AnTT receipt must exist when Proved");
            receipt.verify_integrity().expect("AnTT receipt integrity");
            assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
            assert!(!receipt.allow_axioms_used);
            assert!(!receipt.allow_holes_used);
            assert_eq!(
                receipt.dual_kernel.axioms_none_count,
                rep.antt_project.as_ref().unwrap().shown_theorems.len()
            );
            assert!(
                rep.antt_theorem_tiers
                    .values()
                    .all(|t| *t == AnTTDischargeTier::KernelOmegaLinear),
                "VC-8 safety theorems should discharge via Tier 1 kernel `omega linear`: {:?}",
                rep.antt_theorem_tiers
            );
        }
        rep
    } else {
        verify_concurrency_safety(cfg, &opts).expect("verify_concurrency_safety")
    }
}

fn verify_liveness_with_real_antt(
    cfg: &CfgFunction,
    kind: ConcurrencyLivenessKind,
    project_name: &str,
) -> ConcurrencyLivenessReport {
    let opts = ConcurrencyVcOptions {
        antt_project_name: project_name.to_string(),
        ..Default::default()
    };
    let rep = if let Ok(runner) = AnTTRunner::discover() {
        let rep = verify_concurrency_liveness_with_antt(cfg, kind, &opts, &runner)
            .expect("verify_concurrency_liveness_with_antt");
        if rep.status == ProofStatus::Conditional {
            let receipt = rep
                .antt_receipt
                .as_ref()
                .expect("dual-kernel Temporal.antt receipt must exist when verified");
            receipt.verify_integrity().expect("AnTT receipt integrity");
            assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
            assert!(!receipt.allow_axioms_used);
            assert!(!receipt.allow_holes_used);
            assert_eq!(
                receipt.dual_kernel.axioms_none_count,
                rep.antt_project.as_ref().unwrap().shown_theorems.len()
            );
            let transition_names = receipt.dual_kernel.shown_theorems.iter()
                .filter(|name| name.contains(".Transitions.vc_"))
                .count();
            assert!(!rep.transition_vc_results.is_empty());
            assert_eq!(transition_names, rep.transition_vc_results.len());
            assert!(receipt.input_digests.contains_key("src/Transitions.antt"));
            let lib = &rep.antt_project.as_ref().unwrap().files["src/Lib.antt"];
            assert!(
                lib.contains("Temporal") && lib.contains("compose") && lib.contains("propagate"),
                "liveness AnTT module must discharge via Temporal.antt compose + propagate:\n{lib}"
            );
        }
        rep
    } else {
        verify_concurrency_liveness(cfg, kind, &opts).expect("verify_concurrency_liveness")
    };
    // Ironclad invariant: safety NEVER discharges liveness/progress!
    assert!(
        !rep.progress.discharged_by_safety,
        "VC-8 liveness MUST enforce progress.discharged_by_safety == false"
    );
    assert_ne!(
        rep.status,
        ProofStatus::Proved,
        "fair liveness MUST NOT promote to unconditional Proved (max Conditional)"
    );
    rep
}

fn assert_cex_verifies_against_vc(
    rep: &ConcurrencySafetyReport,
    expected_kind: ConcurrencyVcKind,
) {
    assert_eq!(rep.overall_status, ProofStatus::Violated);
    assert!(
        !rep.counterexamples.is_empty(),
        "expected concrete counterexample, diag={:?}",
        rep.diagnostic
    );
    let refuted_entry = rep
        .entries
        .iter()
        .find(|e| e.concurrency_kind == expected_kind && e.result.outcome.is_refuted())
        .unwrap_or_else(|| {
            panic!(
                "expected refuted entry of kind {:?}, got {:?}",
                expected_kind,
                rep.entries
                    .iter()
                    .map(|e| (e.concurrency_kind, &e.result.outcome))
                    .collect::<Vec<_>>()
            )
        });
    let cex = &rep.counterexamples[0];
    assert!(
        !cex.cfg_path.is_empty(),
        "counterexample must carry exact CFG path"
    );
    let mut model = ConcreteModel::default();
    for (k, v) in &cex.inputs {
        model.values.insert(k.clone(), v.clone());
    }
    for (k, v) in &cex.field_inputs {
        if let Some((base, field)) = k.split_once('.') {
            model
                .values
                .insert(format!("field::{base}::{field}"), v.clone());
        }
    }
    let vc = &refuted_entry.result.vc;
    let eval = eval_vc_under_model(&vc.premises, &vc.goal, &vc.free_vars, &model);
    assert_eq!(
        eval,
        ModelEvalOutcome::ViolatesGoal,
        "counterexample must concretely falsify the unsimplified VC"
    );
}

// ============================================================================
// 0. Execution / Ownership Domain Sidecar Parsing & Fail-Closed Rejection
// ============================================================================

#[test]
fn vc8_sidecar_domain_annotations_parse_attach_and_fail_closed_on_unknown() {
    let valid_sidecar = r#"// Adjacent source contract declarations.
#pragma once
namespace cpp_contract_sidecars {

//@ type {"id":"type:shared_metrics","cpp":"SharedMetrics","location":{"file":"src/concurrency_sample.cpp","line":3}}
//@ domain cross_shard_atomic
struct record_shared_metrics;

//@ target SharedMetrics::update(int)
//@ status ready
//@ bind {"id":"fn:update","owner":{"file":"src/concurrency_sample.cpp","line":6}}
//@ domain non_blocking_reactor
//@ domain self: cross_shard_atomic
void contract_update(SharedMetrics& self, int val);

//@ target local_worker(int)
//@ status ready
//@ bind {"id":"fn:local","owner":{"file":"src/concurrency_sample.cpp","line":12}}
//@ domain shard_local, immutable_after_publish
void contract_local(int x);
}
"#;

    let parsed = parse_sidecar_str(
        "src/concurrency_sample.cpp.contracts.hpp",
        valid_sidecar,
        Some("src/concurrency_sample.cpp"),
    )
    .expect("valid //@ domain annotations must parse");

    assert_eq!(parsed.type_blocks.len(), 1);
    assert_eq!(
        parsed.type_blocks[0].domains,
        vec![ExecutionDomain::CrossShardAtomic]
    );
    assert_eq!(parsed.target_blocks.len(), 2);
    assert_eq!(
        parsed.target_blocks[0].domains,
        vec![ExecutionDomain::NonBlockingReactor]
    );
    assert_eq!(
        parsed.target_blocks[0].object_domains.get("self"),
        Some(&ExecutionDomain::CrossShardAtomic)
    );
    assert_eq!(
        parsed.target_blocks[1].domains,
        vec![
            ExecutionDomain::ShardLocal,
            ExecutionDomain::ImmutableAfterPublish
        ]
    );

    // Fail-closed on unknown domain, empty domain, duplicate domain, and object-scoped domain on //@ type!
    let invalid_cases = [
        "//@ domain unknown_domain_xyz",
        "//@ domain lock_free",
        "//@ domain",
        "//@ domain self: bogus_domain",
        "//@ domain shard_local\n//@ domain shard_local",
    ];
    for bad in invalid_cases {
        let content = format!(
            r#"#pragma once
namespace cpp_contract_sidecars {{
//@ target f(int)
//@ status ready
//@ bind {{"id":"fn:bad","owner":{{"file":"src/a.cpp","line":1}}}}
{bad}
void contract_f(int x);
}}
"#
        );
        assert!(
            parse_sidecar_str("src/a.cpp.contracts.hpp", &content, Some("src/a.cpp")).is_err(),
            "invalid domain directive `{bad}` MUST fail closed"
        );
    }

    let bad_type_scoped = r#"#pragma once
namespace cpp_contract_sidecars {
//@ type {"id":"type:t","cpp":"T","location":{"file":"src/a.cpp","line":1}}
//@ domain self: shard_local
struct record_t;
}
"#;
    assert!(
        parse_sidecar_str("src/a.cpp.contracts.hpp", bad_type_scoped, Some("src/a.cpp")).is_err(),
        "object-scoped //@ domain on //@ type MUST fail closed"
    );

    // Verify attach_sidecar_domains_to_cfg propagates both target and type domains and seals fingerprint.
    let cpp = r#"
struct SharedMetrics {
    int total;
    void update(int v) { total = v; }
};
"#;
    let lowered = lower_cpp_snippet(cpp);
    let mut cfg = find_cfg(&lowered, "SharedMetrics::update");
    let fp_before = cfg.fingerprint.clone();
    attach_sidecar_domains_to_cfg(&mut cfg, &parsed.target_blocks[0], &parsed.type_blocks)
        .expect("attach_sidecar_domains_to_cfg");
    assert!(cfg.has_execution_domain(ExecutionDomain::NonBlockingReactor));
    assert_eq!(
        cfg.metadata.object_domains.get("self"),
        Some(&ExecutionDomain::CrossShardAtomic)
    );
    assert_ne!(
        cfg.fingerprint, fp_before,
        "attaching execution domains must cryptographically update CfgFunction fingerprint"
    );
}

// ============================================================================
// 1. Paired (buggy, fixed): Cross-Shard / Thread-Affinity Data-Race VC
// ============================================================================

#[test]
fn vc8_pair1_cross_shard_data_race_refutes_buggy_and_proves_atomic_and_submit_to() {
    let cpp = r#"
#include <atomic>
#include <cstdint>
#include <mutex>

void submit_to(uint32_t target_shard, int64_t val);

struct SharedAggregate {
    int64_t plain_total;
    std::atomic<int64_t> atomic_total;
    std::mutex mtx;
    uint32_t owner_shard;
    bool published;

    // BUGGY: direct non-atomic mutation on cross_shard_atomic object!
    void update_buggy(int64_t v) {
        plain_total = v;
    }

    // FIXED A: synchronized via std::atomic::store (release ordering)!
    void update_fixed_atomic(int64_t v) {
        atomic_total.store(v, std::memory_order_release);
    }

    // FIXED B: synchronized via explicit cross-shard message passing (`submit_to`)!
    void update_fixed_submit_to(int64_t v) {
        submit_to(owner_shard, v);
    }

    // FIXED C: synchronized via mutex lock/unlock!
    void update_fixed_locked(int64_t v) {
        mtx.lock();
        plain_total = v;
        mtx.unlock();
    }

    // BUGGY (immutable_after_publish): mutates field after publishing!
    void publish_and_mutate_buggy(int64_t v) {
        published = true;
        plain_total = v;
    }

    // FIXED (immutable_after_publish): guards mutation with `!published`!
    void mutate_before_publish_fixed(int64_t v) {
        if (!published) {
            plain_total = v;
        }
    }

    // BUGGY (shard_local): mutates directly without verifying `current_shard == owner_shard`!
    void write_shard_local_buggy(uint32_t current_shard, int64_t v) {
        plain_total = v;
    }

    // FIXED (shard_local): checks `current_shard == owner_shard` before mutating!
    void write_shard_local_fixed(uint32_t current_shard, int64_t v) {
        if (current_shard == owner_shard) {
            plain_total = v;
        }
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp);

    // 1a. CrossShardAtomic: BUGGY -> Violated with concrete counterexample!
    let mut buggy_atomic = find_cfg(&lowered, "SharedAggregate::update_buggy");
    buggy_atomic.add_object_domain("self", ExecutionDomain::CrossShardAtomic);
    buggy_atomic = buggy_atomic.seal().unwrap();
    let rep_buggy = verify_safety_with_real_antt(&buggy_atomic, "vc8_race_buggy");
    assert_cex_verifies_against_vc(&rep_buggy, ConcurrencyVcKind::CrossShardDataRace);

    // 1b. CrossShardAtomic: FIXED (std::atomic::store) -> Proved + 0/0 AnTT!
    let mut fixed_atomic = find_cfg(&lowered, "SharedAggregate::update_fixed_atomic");
    fixed_atomic.add_object_domain("self", ExecutionDomain::CrossShardAtomic);
    fixed_atomic = fixed_atomic.seal().unwrap();
    let rep_fixed_atomic = verify_safety_with_real_antt(&fixed_atomic, "vc8_race_fixed_atomic");
    assert_eq!(
        rep_fixed_atomic.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_fixed_atomic.diagnostic
    );
    assert_eq!(
        rep_fixed_atomic.theorem_strength,
        rep_fixed_atomic
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );

    // 1c. CrossShardAtomic: FIXED (submit_to) -> Proved + 0/0 AnTT!
    let mut fixed_submit = find_cfg(&lowered, "SharedAggregate::update_fixed_submit_to");
    fixed_submit.add_object_domain("self", ExecutionDomain::CrossShardAtomic);
    fixed_submit = fixed_submit.seal().unwrap();
    let rep_fixed_submit = verify_safety_with_real_antt(&fixed_submit, "vc8_race_fixed_submit");
    assert_eq!(
        rep_fixed_submit.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_fixed_submit.diagnostic
    );

    // 1c-bis. CrossShardAtomic: FIXED (mutex lock/unlock) -> Proved + 0/0 AnTT!
    let mut fixed_locked = find_cfg(&lowered, "SharedAggregate::update_fixed_locked");
    fixed_locked.add_object_domain("self", ExecutionDomain::CrossShardAtomic);
    fixed_locked = fixed_locked.seal().unwrap();
    let rep_fixed_locked = verify_safety_with_real_antt(&fixed_locked, "vc8_race_fixed_locked");
    assert_eq!(
        rep_fixed_locked.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_fixed_locked.diagnostic
    );

    // 1d. ImmutableAfterPublish: BUGGY -> Violated; FIXED -> Proved + 0/0 AnTT!
    let mut buggy_imm = find_cfg(&lowered, "SharedAggregate::publish_and_mutate_buggy");
    buggy_imm.add_object_domain("self", ExecutionDomain::ImmutableAfterPublish);
    buggy_imm = buggy_imm.seal().unwrap();
    let rep_imm_buggy = verify_safety_with_real_antt(&buggy_imm, "vc8_imm_buggy");
    assert_cex_verifies_against_vc(&rep_imm_buggy, ConcurrencyVcKind::CrossShardDataRace);

    let mut fixed_imm = find_cfg(&lowered, "SharedAggregate::mutate_before_publish_fixed");
    fixed_imm.add_object_domain("self", ExecutionDomain::ImmutableAfterPublish);
    fixed_imm = fixed_imm.seal().unwrap();
    let rep_imm_fixed = verify_safety_with_real_antt(&fixed_imm, "vc8_imm_fixed");
    assert_eq!(
        rep_imm_fixed.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_imm_fixed.diagnostic
    );

    // 1e. ShardLocal: BUGGY -> Violated (current_shard != owner_shard); FIXED -> Proved + 0/0 AnTT!
    let mut buggy_local = find_cfg(&lowered, "SharedAggregate::write_shard_local_buggy");
    buggy_local.add_object_domain("self", ExecutionDomain::ShardLocal);
    buggy_local = buggy_local.seal().unwrap();
    let rep_local_buggy = verify_safety_with_real_antt(&buggy_local, "vc8_local_buggy");
    assert_cex_verifies_against_vc(&rep_local_buggy, ConcurrencyVcKind::CrossShardDataRace);

    let mut fixed_local = find_cfg(&lowered, "SharedAggregate::write_shard_local_fixed");
    fixed_local.add_object_domain("self", ExecutionDomain::ShardLocal);
    fixed_local = fixed_local.seal().unwrap();
    let rep_local_fixed = verify_safety_with_real_antt(&fixed_local, "vc8_local_fixed");
    assert_eq!(
        rep_local_fixed.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_local_fixed.diagnostic
    );
}

// ============================================================================
// 2. Paired (buggy, fixed): Premature Shared-ID Reuse Before Teardown Barrier
// ============================================================================

#[test]
fn vc8_pair2_teardown_barrier_refutes_premature_id_reuse_and_proves_dominating_barrier() {
    let cpp = r#"
#include <cstdint>

void invoke_on_all_destroy(uint32_t id);

struct GroupIdRegistry {
    void mark_destroying(uint32_t id);
    void release_id(uint32_t id);

    // BUGGY: reclaims shared ID BEFORE cross-shard `invoke_on_all_destroy` barrier!
    void destroy_group_buggy(uint32_t id) {
        mark_destroying(id);
        release_id(id);
        invoke_on_all_destroy(id);
    }

    // BUGGY (branch skips barrier): fast-path reclaims ID without cross-shard barrier!
    void destroy_group_branch_buggy(uint32_t id, bool fast_path) {
        mark_destroying(id);
        if (!fast_path) {
            invoke_on_all_destroy(id);
        }
        release_id(id);
    }

    // FIXED A: dominating `invoke_on_all_destroy` barrier BEFORE `release_id`!
    void destroy_group_fixed(uint32_t id) {
        mark_destroying(id);
        invoke_on_all_destroy(id);
        release_id(id);
    }

    // FIXED B: explicit `all_shards_destroyed` guard before `release_id`!
    void destroy_group_guarded_fixed(uint32_t id, bool all_shards_destroyed) {
        if (all_shards_destroyed) {
            release_id(id);
        }
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp);

    // 2a. Premature ID reuse before barrier -> Violated with concrete counterexample!
    let buggy = find_cfg(&lowered, "GroupIdRegistry::destroy_group_buggy");
    let rep_buggy = verify_safety_with_real_antt(&buggy, "vc8_teardown_buggy");
    assert_cex_verifies_against_vc(&rep_buggy, ConcurrencyVcKind::TeardownBarrier);

    // 2b. Branch skipping barrier -> Violated with concrete counterexample (`fast_path = true`)!
    let buggy_branch = find_cfg(&lowered, "GroupIdRegistry::destroy_group_branch_buggy");
    let rep_branch = verify_safety_with_real_antt(&buggy_branch, "vc8_teardown_branch_buggy");
    assert_cex_verifies_against_vc(&rep_branch, ConcurrencyVcKind::TeardownBarrier);

    // 2c. Dominating `invoke_on_all_destroy` barrier -> Proved + 0/0 AnTT!
    let fixed = find_cfg(&lowered, "GroupIdRegistry::destroy_group_fixed");
    let rep_fixed = verify_safety_with_real_antt(&fixed, "vc8_teardown_fixed");
    assert_eq!(
        rep_fixed.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_fixed.diagnostic
    );
    assert_eq!(
        rep_fixed.theorem_strength,
        rep_fixed
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );

    // 2d. Guarded by `all_shards_destroyed` -> Proved + 0/0 AnTT!
    let fixed_guard = find_cfg(&lowered, "GroupIdRegistry::destroy_group_guarded_fixed");
    let rep_guard = verify_safety_with_real_antt(&fixed_guard, "vc8_teardown_guard_fixed");
    assert_eq!(
        rep_guard.overall_status,
        ProofStatus::Proved,
        "diag={:?}",
        rep_guard.diagnostic
    );
}

// ============================================================================
// 3. Paired (buggy, fixed): Blocking Syscall / Lock / Blocking FD in Reactor
// ============================================================================

#[test]
fn vc8_pair3_non_blocking_reactor_refutes_blocking_calls_and_proves_offloaded_and_nonblock_fd() {
    let cpp = r#"
#include <cstdint>
#include <mutex>

extern "C" {
    int open(const char* path, int flags);
    int fsync(int fd);
    int fcntl(int fd, int cmd, int arg);
    unsigned int sleep(unsigned int seconds);
}

int reactor_read(int fd, void* buf, uint32_t len);
int offload_to_io_pool(int fd, void* buf, uint32_t len);

// BUGGY A: calls blocking `fsync` directly inside non_blocking_reactor!
int flush_reactor_buggy(int fd) {
    return fsync(fd);
}

// BUGGY B: acquires blocking `std::mutex::lock` inside non_blocking_reactor!
void lock_reactor_buggy(std::mutex* mtx) {
    mtx->lock();
}

// BUGGY C: calls `fcntl(fd, F_SETLKW=7, 0)` blocking file lock inside non_blocking_reactor!
int lock_file_reactor_buggy(int fd) {
    return fcntl(fd, 7, 0);
}

// BUGGY D: opens descriptor WITHOUT `O_NONBLOCK` (0x800) and performs reactor I/O!
int open_and_read_buggy(const char* path, void* buf, uint32_t len) {
    int fd = open(path, 0);
    return reactor_read(fd, buf, len);
}

// FIXED A: offloads blocking I/O to background I/O pool!
int flush_reactor_fixed_offload(int fd, void* buf, uint32_t len) {
    return offload_to_io_pool(fd, buf, len);
}

// FIXED B: opens descriptor WITH `O_NONBLOCK` (0x800) before reactor I/O!
int open_and_read_fixed_nonblock(const char* path, void* buf, uint32_t len) {
    int fd = open(path, 0 | 0x800);
    return reactor_read(fd, buf, len);
}

// FIXED C: dead/unreachable blocking branch does NOT produce false positive!
int unreachable_blocking_branch_fixed(int fd) {
    if (0) {
        return fsync(fd);
    }
    return 0;
}
"#;

    let lowered = lower_cpp_snippet(cpp);

    let mark_reactor = |name: &str| -> CfgFunction {
        let mut cfg = find_cfg(&lowered, name);
        cfg.add_execution_domain(ExecutionDomain::NonBlockingReactor);
        cfg.seal().unwrap()
    };

    // 3a-3d. All 4 buggy variants refuted with concrete counterexamples!
    for (fn_name, proj) in [
        ("flush_reactor_buggy", "vc8_nb_fsync_buggy"),
        ("lock_reactor_buggy", "vc8_nb_mutex_buggy"),
        ("lock_file_reactor_buggy", "vc8_nb_fcntl_buggy"),
        ("open_and_read_buggy", "vc8_nb_fd_buggy"),
    ] {
        let cfg = mark_reactor(fn_name);
        let rep = verify_safety_with_real_antt(&cfg, proj);
        assert_cex_verifies_against_vc(&rep, ConcurrencyVcKind::NonBlockingDomain);
    }

    // 3e-3g. All 3 fixed variants proved green with 0/0 dual-kernel AnTT!
    for (fn_name, proj) in [
        ("flush_reactor_fixed_offload", "vc8_nb_offload_fixed"),
        ("open_and_read_fixed_nonblock", "vc8_nb_nonblock_fd_fixed"),
        (
            "unreachable_blocking_branch_fixed",
            "vc8_nb_unreachable_fixed",
        ),
    ] {
        let cfg = mark_reactor(fn_name);
        let rep = verify_safety_with_real_antt(&cfg, proj);
        assert_eq!(
            rep.overall_status,
            ProofStatus::Proved,
            "{fn_name} failed: {:?}",
            rep.diagnostic
        );
        assert_eq!(
            rep.theorem_strength,
            rep.antt_receipt
                .as_ref()
                .map(|_| TheoremStrength::SemanticVcProved)
        );
    }
}

// ============================================================================
// 4. Paired (buggy, fixed): Abort-While-Backpressured Waiter Deadlock Liveness
// ============================================================================

#[test]
fn vc8_pair4_abort_while_backpressured_refutes_deadlock_and_proves_temporal_liveness() {
    let cpp = r#"
#include <cstdint>

void wake_all_waiters();

struct BackpressuredStream {
    bool aborted;
    bool has_blocked_waiter;
    bool waiter_woken;
    int32_t pending_items;
    int32_t capacity;

    // BUGGY: when backpressured (`pending_items == capacity`), abort skips waking the waiter!
    void abort_stream_buggy() {
        aborted = true;
        if (pending_items < capacity) {
            waiter_woken = true;
            has_blocked_waiter = false;
            wake_all_waiters();
        }
    }

    // FIXED: abort unconditionally wakes/fails every blocked waiter even when backpressured!
    void abort_stream_fixed() {
        aborted = true;
        if (has_blocked_waiter) {
            waiter_woken = true;
            has_blocked_waiter = false;
            wake_all_waiters();
        }
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp);

    // 4a. BUGGY: refuted with deadlock fair-cycle lasso witness + VC-4 counterexample!
    let buggy = find_cfg(&lowered, "BackpressuredStream::abort_stream_buggy");
    let rep_buggy = verify_liveness_with_real_antt(
        &buggy,
        ConcurrencyLivenessKind::AbortWakesWaiters,
        "vc8_abort_buggy",
    );
    assert_eq!(rep_buggy.status, ProofStatus::Violated);
    assert!(!rep_buggy.progress.discharged_by_safety);
    let lasso = rep_buggy
        .lasso_witness
        .as_ref()
        .expect("buggy abort must yield explicit fair-cycle / deadlock lasso witness");
    assert!(!lasso.cycle.is_empty());
    assert!(
        !rep_buggy.counterexamples.is_empty(),
        "buggy abort must yield concrete CFG state counterexample"
    );

    // 4b. FIXED: proved Conditional via Temporal.antt + omission witness + 0/0 AnTT!
    let fixed = find_cfg(&lowered, "BackpressuredStream::abort_stream_fixed");
    let rep_fixed = verify_liveness_with_real_antt(
        &fixed,
        ConcurrencyLivenessKind::AbortWakesWaiters,
        "vc8_abort_fixed",
    );
    assert_eq!(
        rep_fixed.status,
        ProofStatus::Conditional,
        "diag={:?}",
        rep_fixed.diagnostic
    );
    assert!(!rep_fixed.progress.discharged_by_safety);
    assert!(rep_fixed.lasso_witness.is_none());
    let pv = rep_fixed
        .protocol_verification
        .as_ref()
        .expect("fixed abort must carry ProtocolProgressVerification");
    assert!(
        pv.omission_counterexamples
            .contains_key("wake_eventually_delivered"),
        "omitting wake_eventually_delivered must yield a load-bearing omission lasso"
    );
}

// ============================================================================
// 5. Paired (buggy, fixed): Destroy Leaves Supergroup Permanently Throttled
// ============================================================================

#[test]
fn vc8_pair5_destroy_releases_throttles_refutes_permanent_throttle_and_proves_liveness() {
    let cpp = r#"
#include <cstdint>

struct ThrottledClassGroup {
    int32_t held_permits;
    int32_t supergroup_throttled;
    bool destroyed;

    // BUGGY: marks group destroyed without releasing held permits from parent supergroup!
    void destroy_class_buggy() {
        destroyed = true;
    }

    // FIXED: releases all held throttle permits back to parent supergroup on destroy!
    void destroy_class_fixed() {
        destroyed = true;
        if (held_permits > 0) {
            supergroup_throttled = supergroup_throttled - held_permits;
            held_permits = 0;
        }
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp);

    // 5a. BUGGY: refuted with starvation lasso witness + VC-4 counterexample!
    let buggy = find_cfg(&lowered, "ThrottledClassGroup::destroy_class_buggy");
    let rep_buggy = verify_liveness_with_real_antt(
        &buggy,
        ConcurrencyLivenessKind::DestroyReleasesThrottles,
        "vc8_throttle_buggy",
    );
    assert_eq!(rep_buggy.status, ProofStatus::Violated);
    assert!(!rep_buggy.progress.discharged_by_safety);
    assert!(
        rep_buggy.lasso_witness.is_some(),
        "buggy destroy must produce permanent-throttle fair-cycle witness"
    );
    assert!(!rep_buggy.counterexamples.is_empty());

    // 5b. FIXED: verified Conditional via Temporal.antt + omission witness + 0/0 AnTT!
    let fixed = find_cfg(&lowered, "ThrottledClassGroup::destroy_class_fixed");
    let rep_fixed = verify_liveness_with_real_antt(
        &fixed,
        ConcurrencyLivenessKind::DestroyReleasesThrottles,
        "vc8_throttle_fixed",
    );
    assert_eq!(
        rep_fixed.status,
        ProofStatus::Conditional,
        "diag={:?}",
        rep_fixed.diagnostic
    );
    assert!(!rep_fixed.progress.discharged_by_safety);
    assert!(rep_fixed.lasso_witness.is_none());
    let pv = rep_fixed
        .protocol_verification
        .as_ref()
        .expect("fixed destroy must carry ProtocolProgressVerification");
    assert!(
        pv.omission_counterexamples
            .contains_key("runnable_eventually_polled"),
        "omitting runnable_eventually_polled must produce omission lasso"
    );
}

// ============================================================================
// 6. Paired (buggy, fixed): Closing Full Bounded Queue Dropping EOF
// ============================================================================

#[test]
fn vc8_pair6_full_queue_close_preserves_eof_refutes_drop_and_proves_sticky_eof_liveness() {
    let cpp = r#"
#include <cstdint>

struct BoundedInputQueue {
    int32_t len;
    int32_t capacity;
    bool eof_enqueued;
    bool closed;

    // BUGGY: pushes EOF into bounded data buffer; silently drops EOF when `len == capacity`!
    void close_queue_buggy() {
        closed = true;
        if (len < capacity) {
            len = len + 1;
            eof_enqueued = true;
        }
    }

    // FIXED: stores sticky out-of-band EOF marker unconditionally even when `len == capacity`!
    void close_queue_fixed() {
        closed = true;
        eof_enqueued = true;
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp);

    // 6a. BUGGY: refuted on the full-queue (`len == capacity`) branch with BOTH a concrete
    //     VC-4 counterexample AND a fair Büchi deadlock lasso!
    let buggy = find_cfg(&lowered, "BoundedInputQueue::close_queue_buggy");
    let rep_buggy = verify_liveness_with_real_antt(
        &buggy,
        ConcurrencyLivenessKind::ClosePreservesEof,
        "vc8_eof_buggy",
    );
    assert_eq!(rep_buggy.status, ProofStatus::Violated);
    assert!(!rep_buggy.progress.discharged_by_safety);
    assert!(
        rep_buggy.lasso_witness.is_some(),
        "buggy full-queue close must yield fair-cycle deadlock witness"
    );
    assert!(
        !rep_buggy.counterexamples.is_empty(),
        "buggy full-queue close must yield concrete len == capacity counterexample"
    );

    // 6b. FIXED: proved Conditional via Temporal.antt + omission witness + 0/0 AnTT!
    let fixed = find_cfg(&lowered, "BoundedInputQueue::close_queue_fixed");
    let rep_fixed = verify_liveness_with_real_antt(
        &fixed,
        ConcurrencyLivenessKind::ClosePreservesEof,
        "vc8_eof_fixed",
    );
    assert_eq!(
        rep_fixed.status,
        ProofStatus::Conditional,
        "diag={:?}",
        rep_fixed.diagnostic
    );
    assert!(!rep_fixed.progress.discharged_by_safety);
    assert!(rep_fixed.lasso_witness.is_none());
    let pv = rep_fixed
        .protocol_verification
        .as_ref()
        .expect("fixed full-queue close must carry ProtocolProgressVerification");
    assert!(
        pv.omission_counterexamples
            .contains_key("runnable_eventually_polled"),
        "omitting runnable_eventually_polled must produce omission lasso"
    );
}

// ============================================================================
// 7. Additional Edge Cases: fcntl(F_SETFL, O_NONBLOCK) upgrade, flock/sleep/
//    pthread_mutex_lock/condition_variable::wait, and fail-closed Unsupported IR
// ============================================================================

#[test]
fn vc8_extra_blocking_primitives_fcntl_upgrade_and_fail_closed_unsupported() {
    let cpp = r#"
#include <cstdint>

namespace std {
struct mutex {
    void lock();
    void unlock();
};
template <typename M>
struct unique_lock {};
struct condition_variable {
    void wait(unique_lock<mutex>& lk);
};
} // namespace std

extern "C" {
    int open(const char* path, int flags);
    int fcntl(int fd, int cmd, int arg);
    int flock(int fd, int op);
    unsigned int sleep(unsigned int seconds);
    int pthread_mutex_lock(void* mtx);
}

int reactor_read(int fd, void* buf, uint32_t len);

int reactor_flock_buggy(int fd) {
    return flock(fd, 2);
}

unsigned int reactor_sleep_buggy() {
    return sleep(1);
}

int reactor_pthread_lock_buggy(void* mtx) {
    return pthread_mutex_lock(mtx);
}

void reactor_cv_wait_buggy(std::condition_variable* cv, std::unique_lock<std::mutex>* lk) {
    cv->wait(*lk);
}

// FIXED: opens without O_NONBLOCK, then upgrades fd via `fcntl(fd, F_SETFL=4, O_NONBLOCK=0x800)`
// BEFORE calling `reactor_read(fd, ...)`!
int reactor_fcntl_upgrade_fixed(const char* path, void* buf, uint32_t len) {
    int fd = open(path, 0);
    fcntl(fd, 4, 0x800);
    return reactor_read(fd, buf, len);
}

// Fail-closed unsupported construct (inline asm / computed goto)
int reactor_unsupported_asm(int x) {
    asm volatile("" : "+r"(x));
    return x;
}
"#;

    let lowered = lower_cpp_snippet(cpp);
    let mark_reactor = |name: &str| -> CfgFunction {
        let mut cfg = find_cfg(&lowered, name);
        cfg.add_execution_domain(ExecutionDomain::NonBlockingReactor);
        cfg.seal().unwrap()
    };

    for (fn_name, proj) in [
        ("reactor_flock_buggy", "vc8_flock_buggy"),
        ("reactor_sleep_buggy", "vc8_sleep_buggy"),
        ("reactor_pthread_lock_buggy", "vc8_pthread_buggy"),
        ("reactor_cv_wait_buggy", "vc8_cv_wait_buggy"),
    ] {
        let cfg = mark_reactor(fn_name);
        let rep = verify_safety_with_real_antt(&cfg, proj);
        assert_cex_verifies_against_vc(&rep, ConcurrencyVcKind::NonBlockingDomain);
    }

    let upgraded = mark_reactor("reactor_fcntl_upgrade_fixed");
    let rep_up = verify_safety_with_real_antt(&upgraded, "vc8_fcntl_upgrade_fixed");
    assert_eq!(
        rep_up.overall_status,
        ProofStatus::Proved,
        "fcntl(F_SETFL, O_NONBLOCK) upgrade must prove green: {:?}",
        rep_up.diagnostic
    );

    // Unsupported IR construct must fail closed (`Unsupported`) for both safety and liveness!
    let unsup = mark_reactor("reactor_unsupported_asm");
    assert!(unsup.has_unsupported_constructs());
    let rep_unsup_safety = verify_safety_with_real_antt(&unsup, "vc8_unsup_safety");
    assert_eq!(rep_unsup_safety.overall_status, ProofStatus::Unsupported);
    assert!(!rep_unsup_safety.unsupported_constructs.is_empty());

    let rep_unsup_live = verify_liveness_with_real_antt(
        &unsup,
        ConcurrencyLivenessKind::AbortWakesWaiters,
        "vc8_unsup_live",
    );
    assert_eq!(rep_unsup_live.status, ProofStatus::Unsupported);
    assert!(!rep_unsup_live.progress.discharged_by_safety);
    assert!(!rep_unsup_live.unsupported_constructs.is_empty());
}
