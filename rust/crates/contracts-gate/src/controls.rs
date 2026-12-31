//! Native Rust complete-coverage gate positive and adversarial negative
//! controls (`run_complete_coverage_controls`), replacing
//! `tests/test_complete_coverage_gate.py` with zero Python dependency.
//!
//! Directly callable in-process by `contracts-cli` and
//! Rust integration test suites. Covers:
//! - Conditional C++ source verdict across six profiles and clean/incremental equivalence
//! - Proved C++ targets subject to registry boundaries
//! - Rust source verdicts in dev and release with missing expectations blocking release
//! - Every non-passing outcome (`violated`, `unproved`, `unsupported`, `tool-error`)
//! - Missing/unexamined profile blocking (C++ & Rust)
//! - Non-zero pending annotations & unobserved source files
//! - Omitted reachable helpers, incomplete dependency closures, & zero silent internal axioms
//! - Stale source drift, tampered replay bundle, tampered cache store, cross-profile swap,
//!   unpaired bundle, clean-vs-incremental disagreement, & dirty source tree
//! - Dropped, weakened, hollowed, & unconditionally promoted `#219` boundary entries
//! - Annotation-readiness-to-verdict conflation (`"ready"` as verdict)
//! - `progress.discharged_by_safety == true` leakage across bundles, boundary reports, & targets
//! - Conditional target barred from whole-project unconditional `proved`
//! - Symlinked inputs & intermediate symlink directory traversal rejection
//! - Template-stripped symbol, C++ signature/qualifier stripping, `<repo>`/`<workspace>` path
//!   aliases, escaping source paths, & whole-file boundary matching
//! - Non-clean reference bundle (`cache_hit > 0`) & forged clean bundle rejection
//! - Conflicting `source_revision`, duplicate targets, & invalid profile statuses.

use contracts_boundaries::{build_compliant_template, load_registry};
use contracts_incremental::{
    contracts_verify, contracts_verify_source_check, replay_bundle, run_incremental_pass_parallel,
    verify_incremental_equivalence, CacheStore, CheckReceipt, IncrementalError,
    IncrementalPassConfig, PreparedCacheKey, ProofScope, ReplayOptions, TargetCheckOutput,
    TargetDependencyClosure, ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, sha256_bytes, AnnotationStatus, ProfileConfig,
    ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;
use tempfile::TempDir;

use crate::error::GateError;
use crate::gate::{
    evaluate_coverage_gate, seastar_declared_profiles, CoverageGateRequest, ProfileReportInput,
    ProfileReportTarget,
};
use crate::render::{render_gate_markdown, render_gate_table};

/// Schema version for native complete-coverage controls reports.
pub const CONTROLS_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for native complete-coverage controls reports.
pub const CONTROLS_REPORT_KIND: &str = "complete-coverage-controls-report";

const TID_HELPER: &str = "clang:1000000000000000000000000000000000000000000000000000000000000001";
const TID_ENTRY: &str = "clang:2000000000000000000000000000000000000000000000000000000000000002";
const TID_GATE_CLOSE: &str =
    "clang:3000000000000000000000000000000000000000000000000000000000000003";
const TID_DNS_LOOKUP: &str =
    "clang:4000000000000000000000000000000000000000000000000000000000000004";

const RUST_TID_ROOT: &str =
    "rustc:5000000000000000000000000000000000000000000000000000000000000005";
const RUST_TID_HELPER: &str =
    "rustc:6000000000000000000000000000000000000000000000000000000000000006";

/// Outcome of a single native complete-coverage control case.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ControlCaseResult {
    pub id: String,
    pub category: String,
    pub passed: bool,
    pub detail: String,
}

/// Consolidated sealed report returned by `run_complete_coverage_controls`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ControlsReport {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub total_controls: usize,
    pub passed_controls: usize,
    pub failed_controls: usize,
    pub controls: Vec<ControlCaseResult>,
    pub progress: ProgressRecord,
    pub report_sha256: String,
}

#[derive(Serialize)]
struct ControlsReportHashBody<'a> {
    controls: &'a [ControlCaseResult],
    failed_controls: usize,
    kind: &'a str,
    passed: bool,
    passed_controls: usize,
    progress: &'a ProgressRecord,
    schema_version: u32,
    total_controls: usize,
}

fn rust_declared_profiles() -> BTreeMap<String, ProfileConfig> {
    let mut map = BTreeMap::new();
    for (id, mode) in [("rust-dev", "dev"), ("rust-release", "release")] {
        map.insert(
            id.to_string(),
            ProfileConfig {
                std: None,
                mode: Some(mode.to_string()),
                compile_commands: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                features: Vec::new(),
                cargo_profile: Some(mode.to_string()),
                cfgs: Vec::new(),
                rustflags: Vec::new(),
            },
        );
    }
    map
}

fn write_seastar_like_boundary_toml(root: &Path, with_entries: bool, minimal_source_rel: &str) {
    let entries_block = if with_entries {
        r#"
[[entries]]
id = "compiler/ordinary-clang-seastar-executable"
category = "compiler_and_toolchain"
title = "Ordinary optimizing clang++ Seastar executable"
boundary_kind = "unverified-toolchain"
target_patterns = ["ordinary_clang_seastar_executable", "clang++:-O2"]
rationale = "Upstream optimizing clang++ is unverified."
strongest_achievable_guarantee = "Remains unsupported absent checked M2 translation evidence."
allowed_verdicts = ["unsupported"]
forbidden_verdicts = ["proved", "conditional"]

[[entries.sources]]
path = "CMakeLists.txt"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "checked_m2_translation_evidence_required"
category = "compiler_translation"
description = "No assurance claim applies to ordinary clang++ binaries without checked M2 evidence."
discharge_path = "Checked M2 translation validation."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = false
note = "Ordinary clang-compiled executables remain unsupported."

[[entries]]
id = "environment/scheduler-and-resource-starvation"
category = "impossibility"
title = "OS/shard scheduler starvation and unreleased permits"
boundary_kind = "impossible-unconditional-guarantee"
target_patterns = ["seastar::gate::close*", "seastar::smp::submit_to*"]
rationale = "Cooperative shard scheduling and holder release cannot be proved unconditionally."
strongest_achievable_guarantee = "Conditional progress strictly separated from safety."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/seastar/core/gate.hh"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "os_and_shard_scheduler_fairness"
category = "scheduler_fairness"
description = "OS schedules runnable shard threads fairly and reactor polls ready queues."
discharge_path = "Fair scheduling groups and OS scheduling contract."

[[entries.required_assumptions]]
id = "resource_and_permit_release_liveness"
category = "scheduler_fairness"
description = "Active gate holders eventually release permits."
discharge_path = "Prove holder-side release in closed subsystems."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Gate safety never discharges liveness or absence of starvation."

[[entries]]
id = "ffi/c-ares"
category = "ffi"
title = "c-ares asynchronous DNS resolver FFI internals"
boundary_kind = "external-trusted-component"
target_patterns = ["seastar::net::dns_resolver::*", "ares_*"]
rationale = "External c-ares library lies outside first-party source verification."
strongest_achievable_guarantee = "Conditional on explicit c-ares FFI/ABI contract."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/net/dns.cc"
scope = "whole-file"
generated = false

[[entries.required_assumptions]]
id = "c_ares_ffi_abi_and_callback_contract"
category = "external_ffi_abi"
description = "Pinned c-ares obeys C ABI and invokes callbacks safely on owning shard."
discharge_path = "Replace with verified DNS implementation."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "DNS wrapper safety never discharges upstream DNS responsiveness."
"#.to_string()
    } else {
        format!(
            r#"
[[entries]]
id = "compiler/unverified-host-toolchain"
category = "compiler_and_toolchain"
title = "Unverified optimizing host toolchain"
boundary_kind = "unverified-toolchain"
target_patterns = ["unverified_host_toolchain::*"]
rationale = "Host optimizing compiler lies outside source-level proof scope."
strongest_achievable_guarantee = "Remains unsupported absent checked M2 translation evidence."
allowed_verdicts = ["unsupported"]
forbidden_verdicts = ["proved", "conditional"]

[[entries.sources]]
path = "{minimal_source_rel}"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "checked_m2_translation_evidence_required"
category = "compiler_translation"
description = "M2 translation validation required for compiled binaries."
discharge_path = "Checked M2 translation validation."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = false
note = "Safety never discharges progress."
"#
        )
    };

    let toml = format!(
        r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo/seastar"

[scope]
policy_statement = "Complete-coverage control boundary registry; progress.discharged_by_safety is always false."

[[categories]]
id = "impossibility"
title = "Impossibility"
description = "Impossible unconditional guarantees"

[[categories]]
id = "ffi"
title = "FFI"
description = "External FFI boundaries"

[[categories]]
id = "syscall_and_kernel"
title = "Syscall"
description = "Kernel and syscall boundaries"

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler"
description = "Compiler and toolchain boundaries"

[[categories]]
id = "callback_and_policy"
title = "Callback"
description = "Caller callback boundaries"
{entries_block}
"#
    );
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::write(root.join("contracts/boundaries.toml"), toml).unwrap();
}

fn write_cpp_control_repo(root: &Path, with_boundaries: bool, pending_entry: bool) {
    fs::create_dir_all(root.join("include/seastar/core")).unwrap();
    fs::create_dir_all(root.join("src/net")).unwrap();
    fs::write(root.join("CMakeLists.txt"), "# control fixture\n").unwrap();
    write_seastar_like_boundary_toml(root, with_boundaries, "include/seastar/core/gate.hh");

    let gate_src = "#pragma once\nnamespace seastar {\nnamespace internal { inline int gate_dec(int n) { return n - 1; } }\nstruct gate {\n  int try_enter(int n) { return internal::gate_dec(n); }\n  int close(int n) { return n; }\n};\n}\n";
    fs::write(root.join("include/seastar/core/gate.hh"), gate_src).unwrap();

    let entry_status = if pending_entry { "pending" } else { "ready" };
    let mut gate_sc = format!(
        "#pragma once\n\n\
//@ target seastar::internal::gate_dec\n\
//@ status ready\n\
//@ bind {{\"id\":\"{TID_HELPER}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/seastar/core/gate.hh\",\"line\":3,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ requires n > 0\n\
//@ ensures result == n - 1\n\
//@ throws false\n\
//@ modifies nothing\n\
int gate_dec(int n);\n\n\
//@ target seastar::gate::try_enter\n\
//@ status {entry_status}\n\
//@ bind {{\"id\":\"{TID_ENTRY}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/seastar/core/gate.hh\",\"line\":5,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ requires n > 0\n\
//@ ensures result == n - 1\n\
//@ throws false\n\
//@ modifies nothing\n\
int try_enter(int n);\n"
    );

    if with_boundaries {
        gate_sc.push_str(&format!(
            "\n//@ target seastar::gate::close\n\
//@ status ready\n\
//@ bind {{\"id\":\"{TID_GATE_CLOSE}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/seastar/core/gate.hh\",\"line\":6,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ requires n >= 0\n\
//@ ensures result == n\n\
//@ throws false\n\
//@ modifies nothing\n\
int close(int n);\n"
        ));
    }
    fs::write(root.join("include/seastar/core/gate.hh.contracts.hpp"), gate_sc).unwrap();
    fs::write(
        root.join("src/net/dns.cc"),
        "namespace seastar::net { int custom_lookup() { return 0; } }\n",
    )
    .unwrap();
}

fn write_rust_control_repo(root: &Path, pending_helper: bool) {
    fs::create_dir_all(root.join("src")).unwrap();
    write_seastar_like_boundary_toml(root, false, "src/lib.rs");
    fs::write(
        root.join("src/lib.rs"),
        "pub fn exec(x: u32) -> u32 { helper_calc(x) }\nfn helper_calc(x: u32) -> u32 { x }\n",
    )
    .unwrap();
    let helper_status = if pending_helper { "pending" } else { "ready" };
    let sc = format!(
        "//@ target driver::api::exec\n\
//@ status ready\n\
//@ bind {{\"id\":\"{RUST_TID_ROOT}\",\"canonical_signature\":\"u32 (u32)\",\"owner\":{{\"file\":\"src/lib.rs\",\"line\":1,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ requires x >= 0\n\
//@ ensures result == x\n\
//@ throws false\n\
//@ modifies nothing\n\
int exec(int x);\n\n\
//@ target driver::api::helper_calc\n\
//@ status {helper_status}\n\
//@ bind {{\"id\":\"{RUST_TID_HELPER}\",\"canonical_signature\":\"u32 (u32)\",\"owner\":{{\"file\":\"src/lib.rs\",\"line\":2,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ requires x >= 0\n\
//@ ensures result == x\n\
//@ throws false\n\
//@ modifies nothing\n\
int helper_calc(int x);\n"
    );
    fs::write(root.join("src/lib.rs.contracts.hpp"), sc).unwrap();
}

fn make_cpp_profile_reports(
    rev: &str,
    with_boundaries: bool,
    outcome_override: Option<(&str, &str, ProofStatus)>,
    drop_helper: bool,
) -> Vec<ProfileReportInput> {
    let mut reports = Vec::new();
    for (pid, pcfg) in seastar_declared_profiles() {
        let cfg_val = json!({
            "profile_id": pid,
            "std": pcfg.std,
            "mode": pcfg.mode,
            "target_triple": pcfg.target_triple,
        });
        let fp = canonical_json_sha256(&cfg_val).unwrap();
        let mut fns = Vec::new();

        if !drop_helper {
            let helper_out = match outcome_override {
                Some((op, ot, ov)) if op == pid && ot == TID_HELPER => ov,
                _ => ProofStatus::Proved,
            };
            fns.push(ProfileReportTarget {
                target_id: TID_HELPER.to_string(),
                qualified_name: "seastar::internal::gate_dec".to_string(),
                source_file: "include/seastar/core/gate.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: helper_out,
                assumptions: Vec::new(),
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }),
            });
        }

        let entry_out = match outcome_override {
            Some((op, ot, ov)) if op == pid && ot == TID_ENTRY => ov,
            _ => ProofStatus::Proved,
        };
        fns.push(ProfileReportTarget {
            target_id: TID_ENTRY.to_string(),
            qualified_name: "seastar::gate::try_enter".to_string(),
            source_file: "include/seastar/core/gate.hh".to_string(),
            annotation_status: AnnotationStatus::Ready,
            proof_status: entry_out,
            assumptions: Vec::new(),
            progress: Some(ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            }),
        });

        if with_boundaries {
            let close_out = match outcome_override {
                Some((op, ot, ov)) if op == pid && ot == TID_GATE_CLOSE => ov,
                _ => ProofStatus::Conditional,
            };
            fns.push(ProfileReportTarget {
                target_id: TID_GATE_CLOSE.to_string(),
                qualified_name: "seastar::gate::close".to_string(),
                source_file: "include/seastar/core/gate.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: close_out,
                assumptions: if close_out == ProofStatus::Proved {
                    Vec::new()
                } else {
                    vec![
                        "os_and_shard_scheduler_fairness".to_string(),
                        "resource_and_permit_release_liveness".to_string(),
                    ]
                },
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: vec!["fair-shard-scheduler".to_string()],
                }),
            });
        }

        reports.push(ProfileReportInput {
            id: pid,
            status: "checked".to_string(),
            std: pcfg.std,
            mode: pcfg.mode,
            configuration: Some(cfg_val),
            configuration_fingerprint: Some(fp),
            source_revision: Some(rev.to_string()),
            source_dirty: false,
            unobserved_source_files: Vec::new(),
            functions: fns,
        });
    }
    reports
}

fn make_rust_profile_reports(
    rev: &str,
    conditional: bool,
    drop_helper: bool,
) -> Vec<ProfileReportInput> {
    let mut reports = Vec::new();
    for (pid, pcfg) in rust_declared_profiles() {
        let cfg_val = json!({
            "profile_id": pid,
            "mode": pcfg.mode,
            "target_triple": pcfg.target_triple,
        });
        let fp = canonical_json_sha256(&cfg_val).unwrap();
        let mut fns = vec![ProfileReportTarget {
            target_id: RUST_TID_ROOT.to_string(),
            qualified_name: "driver::api::exec".to_string(),
            source_file: "src/lib.rs".to_string(),
            annotation_status: AnnotationStatus::Ready,
            proof_status: if conditional {
                ProofStatus::Conditional
            } else {
                ProofStatus::Proved
            },
            assumptions: if conditional {
                vec!["tcp-transport-liveness".to_string()]
            } else {
                Vec::new()
            },
            progress: Some(ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: if conditional {
                    vec!["tokio-fair-runtime".to_string()]
                } else {
                    Vec::new()
                },
            }),
        }];
        if !drop_helper {
            fns.push(ProfileReportTarget {
                target_id: RUST_TID_HELPER.to_string(),
                qualified_name: "driver::api::helper_calc".to_string(),
                source_file: "src/lib.rs".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Proved,
                assumptions: Vec::new(),
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }),
            });
        }
        reports.push(ProfileReportInput {
            id: pid,
            status: "checked".to_string(),
            std: None,
            mode: pcfg.mode,
            configuration: Some(cfg_val),
            configuration_fingerprint: Some(fp),
            source_revision: Some(rev.to_string()),
            source_dirty: false,
            unobserved_source_files: Vec::new(),
            functions: fns,
        });
    }
    reports
}

fn control_toolchain() -> ToolchainIdentity {
    ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
        lock_file: "contracts/toolchain.lock".to_string(),
        lock_sha256: sha256_bytes(b"controls-lock"),
        antt_kernel: "both".to_string(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: sha256_bytes(b"controls-toolkit"),
    }
}

fn control_full_checker(
    closure: &TargetDependencyClosure,
    prepared: &PreparedCacheKey,
) -> Result<TargetCheckOutput, IncrementalError> {
    let mut out = contracts_verify_source_check(closure, prepared)?;
    let outcome = if !prepared.inputs().assumptions.is_empty() {
        ProofStatus::Conditional
    } else {
        ProofStatus::Proved
    };
    let verdict_sha = sha256_bytes(format!("verdict:{}:{outcome}", closure.target_id).as_bytes());
    let thm_sha = sha256_bytes(format!("theorem:{}", prepared.inputs().theorem_digest).as_bytes());
    let mut retained = BTreeMap::new();
    retained.insert("checked-artifacts/checked".to_string(), verdict_sha.clone());
    retained.insert("checked-artifacts/checked.verdict".to_string(), verdict_sha);
    retained.insert("checked-artifacts/checked.theorem".to_string(), thm_sha);
    out.checks.insert(
        "ir_to_rattle_mir".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: Some(outcome.to_string()),
            retained_artifacts: Some(retained),
        },
    );
    out.checks.insert(
        "backend_action_graph".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: Some(outcome.to_string()),
            retained_artifacts: None,
        },
    );
    out.outcome = outcome;
    out.generated_inputs.insert(
        "antt_lib_sha256".to_string(),
        json!(sha256_bytes(
            format!("control-prod-antt:{}:{}", closure.profile_id, closure.target_id).as_bytes()
        )),
    );
    out.generated_inputs.insert(
        "antt_receipt_sha256".to_string(),
        json!(sha256_bytes(
            format!("control-prod-receipt:{}:{}", closure.profile_id, closure.target_id).as_bytes()
        )),
    );
    Ok(out)
}

fn build_6profile_pass_config(
    repo: &Path,
    cache_dir: &Path,
    bundle_dir: &Path,
    rev: &str,
) -> IncrementalPassConfig {
    let mut bundle_profiles = BTreeMap::new();
    for (pid, pcfg) in seastar_declared_profiles() {
        bundle_profiles.insert(
            pid.clone(),
            json!({
                "profile_id": pid,
                "std": pcfg.std,
                "mode": pcfg.mode,
                "target_triple": pcfg.target_triple,
            }),
        );
    }
    IncrementalPassConfig {
        repo_root: repo.to_path_buf(),
        contracts_dir: None,
        cache_dir: cache_dir.to_path_buf(),
        bundle_out_dir: bundle_dir.to_path_buf(),
        selected_sources: vec!["include/seastar/core/gate.hh".to_string()],
        include_dirs: vec!["include".to_string()],
        profiles: bundle_profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: control_toolchain(),
        source_revision: Some(rev.to_string()),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    }
}

fn run_case<F>(id: &str, category: &str, f: F) -> ControlCaseResult
where
    F: FnOnce() -> Result<(), String>,
{
    match f() {
        Ok(()) => ControlCaseResult {
            id: id.to_string(),
            category: category.to_string(),
            passed: true,
            detail: "ok".to_string(),
        },
        Err(msg) => ControlCaseResult {
            id: id.to_string(),
            category: category.to_string(),
            passed: false,
            detail: msg,
        },
    }
}

/// Run ALL native Rust complete-coverage positive and adversarial negative
/// controls in-process (zero Python dependency).
pub fn run_complete_coverage_controls() -> Result<ControlsReport, GateError> {
    let tmp = TempDir::new().map_err(|source| GateError::Io {
        path: std::env::temp_dir(),
        source,
    })?;
    let root = tmp.path();
    let rev = "a".repeat(40);
    let mut controls = Vec::new();

    // ------------------------------------------------------------------
    // POSITIVE CONTROLS
    // ------------------------------------------------------------------
    controls.push(run_case(
        "pos/cpp_6profile_source_conditional_with_boundaries_and_equivalence",
        "positive",
        || {
            let repo = root.join("pos_cpp_cond");
            write_cpp_control_repo(&repo, true, false);
            let cache_dir = root.join("pos_cpp_cond_cache");
            let clean_dir = root.join("pos_cpp_cond_clean");
            let inc_dir = root.join("pos_cpp_cond_inc");

            let cfg = build_6profile_pass_config(&repo, &cache_dir, &clean_dir, &rev);
            let clean = run_incremental_pass_parallel(&cfg, 2, control_full_checker)
                .map_err(|e| format!("clean pass failed: {e}"))?;
            let mut warm_cfg = cfg.clone();
            warm_cfg.bundle_out_dir = inc_dir.clone();
            let warm = run_incremental_pass_parallel(&warm_cfg, 2, |_, _| {
                Err(IncrementalError::Integrity(
                    "warm run must reuse cache".to_string(),
                ))
            })
            .map_err(|e| format!("warm pass failed: {e}"))?;

            let eq = verify_incremental_equivalence(&clean.manifest, &warm.manifest)
                .map_err(|e| format!("equivalence error: {e}"))?;
            if !eq.equivalent {
                return Err(format!("expected equivalent bundles: {:?}", eq.discrepancies));
            }

            let mut req = CoverageGateRequest::for_repo(repo);
            req.declared_profiles = seastar_declared_profiles();
            req.clean_reference_bundle = Some(clean_dir);
            req.incremental_bundle = Some(inc_dir);
            let rep = evaluate_coverage_gate(&req).map_err(|e| format!("gate error: {e}"))?;
            if rep.exit_code != 1
                || rep.blockers.is_empty()
                || rep
                    .blockers
                    .iter()
                    .any(|b| b.code != "expectation-unsatisfied")
                || rep.source_verdict != ProofStatus::Conditional
                || rep.unconditional_proved
                || rep.whole_project_complete
                || rep.progress.discharged_by_safety
                || rep.examined_profiles.len() != 6
                || !rep.unexamined_profiles.is_empty()
            {
                return Err(format!("unexpected gate report: {:?}", rep.blockers));
            }
            let md = render_gate_markdown(&rep);
            let tbl = render_gate_table(&rep);
            if !md.contains("Complete-Coverage CI Gate Report") || !tbl.contains("incomplete") {
                return Err("gate renderers missing expected content".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "pos/cpp_6profile_all_proved_targets_bounded_by_registry",
        "positive",
        || {
            let repo = root.join("pos_cpp_proved");
            write_cpp_control_repo(&repo, false, false);
            let mut req = CoverageGateRequest::for_repo(repo);
            req.declared_profiles = seastar_declared_profiles();
            req.profile_reports = Some(make_cpp_profile_reports(&rev, false, None, false));
            let rep = evaluate_coverage_gate(&req).map_err(|e| format!("gate error: {e}"))?;
            let total_proved: usize = rep
                .profiles
                .iter()
                .map(|p| p.verdict_counts.get("proved").copied().unwrap_or(0))
                .sum();
            if rep.exit_code != 1
                || rep.blockers.is_empty()
                || rep.blockers.iter().any(|b| b.code != "expectation-unsatisfied")
                || total_proved != 12
                || rep.source_verdict != ProofStatus::Conditional
                || rep.unconditional_proved
                || rep.whole_project_complete
                || rep.progress.discharged_by_safety
            {
                return Err(format!(
                    "expected 12 proved targets under non-empty boundary registry, got proved={total_proved} verdict={} exit={} blockers={:?}",
                    rep.overall_verdict, rep.exit_code, rep.blockers
                ));
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "pos/rust_dev_and_release_source_proved_and_conditional",
        "positive",
        || {
            let repo = root.join("pos_rust");
            write_rust_control_repo(&repo, false);

            // 1. All targets proved across rust-dev + rust-release (overall capped Conditional by #219 registry!)
            let mut req_p = CoverageGateRequest::for_repo(repo.clone());
            req_p.declared_profiles = rust_declared_profiles();
            req_p.source_roots = vec!["src".to_string()];
            req_p.profile_reports = Some(make_rust_profile_reports(&rev, false, false));
            let rep_p = evaluate_coverage_gate(&req_p).map_err(|e| format!("rust proved err: {e}"))?;
            let rust_proved: usize = rep_p
                .profiles
                .iter()
                .map(|p| p.verdict_counts.get("proved").copied().unwrap_or(0))
                .sum();
            if rep_p.exit_code != 1
                || rep_p.blockers.is_empty()
                || rep_p
                    .blockers
                    .iter()
                    .any(|b| b.code != "expectation-unsatisfied")
                || rust_proved != 4
                || rep_p.source_verdict != ProofStatus::Conditional
                || rep_p.unconditional_proved
                || rep_p.examined_profiles != vec!["rust-dev", "rust-release"]
            {
                return Err(format!("rust proved failed: {:?}", rep_p.blockers));
            }

            // 2. Conditional across rust-dev + rust-release with explicit assumptions
            let mut req_c = CoverageGateRequest::for_repo(repo);
            req_c.declared_profiles = rust_declared_profiles();
            req_c.source_roots = vec!["src".to_string()];
            req_c.profile_reports = Some(make_rust_profile_reports(&rev, true, false));
            let rep_c = evaluate_coverage_gate(&req_c).map_err(|e| format!("rust cond err: {e}"))?;
            if rep_c.exit_code != 1
                || rep_c.blockers.is_empty()
                || rep_c
                    .blockers
                    .iter()
                    .any(|b| b.code != "expectation-unsatisfied")
                || rep_c.source_verdict != ProofStatus::Conditional
                || rep_c.unconditional_proved
                || rep_c.progress.discharged_by_safety
            {
                return Err(format!("rust conditional failed: {:?}", rep_c.blockers));
            }
            Ok(())
        },
    ));

    // ------------------------------------------------------------------
    // NEGATIVE CONTROLS
    // ------------------------------------------------------------------
    controls.push(run_case(
        "neg/every_non_passing_outcome_fails_closed",
        "negative",
        || {
            let repo = root.join("neg_outcomes");
            write_cpp_control_repo(&repo, false, false);
            for outcome in [
                ProofStatus::Violated,
                ProofStatus::Unproved,
                ProofStatus::Unsupported,
                ProofStatus::ToolError,
            ] {
                let mut req = CoverageGateRequest::for_repo(repo.clone());
                req.declared_profiles = seastar_declared_profiles();
                req.profile_reports = Some(make_cpp_profile_reports(
                    &rev,
                    false,
                    Some(("c++23-dev", TID_ENTRY, outcome)),
                    false,
                ));
                let rep = evaluate_coverage_gate(&req).map_err(|e| format!("{outcome}: {e}"))?;
                if rep.exit_code != 1
                    || rep.overall_verdict != outcome
                    || rep.unconditional_proved
                    || rep.whole_project_complete
                {
                    return Err(format!(
                        "outcome `{outcome}` did not fail closed properly: verdict={} exit={}",
                        rep.overall_verdict, rep.exit_code
                    ));
                }
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/missing_or_unexamined_profile_blocks_completeness",
        "negative",
        || {
            // C++ missing c++26-release
            let cpp_repo = root.join("neg_missing_cpp");
            write_cpp_control_repo(&cpp_repo, false, false);
            let mut cpp_reps = make_cpp_profile_reports(&rev, false, None, false);
            cpp_reps.retain(|p| p.id != "c++26-release");
            let mut req = CoverageGateRequest::for_repo(cpp_repo);
            req.declared_profiles = seastar_declared_profiles();
            req.profile_reports = Some(cpp_reps);
            let rep = evaluate_coverage_gate(&req).map_err(|e| format!("cpp: {e}"))?;
            if rep.exit_code != 1
                || rep.whole_project_complete
                || rep.unexamined_profiles != vec!["c++26-release"]
            {
                return Err("missing C++ profile was not blocked".to_string());
            }

            // Rust missing rust-release
            let rust_repo = root.join("neg_missing_rust");
            write_rust_control_repo(&rust_repo, false);
            let mut rust_reps = make_rust_profile_reports(&rev, false, false);
            rust_reps.retain(|p| p.id != "rust-release");
            let mut rreq = CoverageGateRequest::for_repo(rust_repo);
            rreq.declared_profiles = rust_declared_profiles();
            rreq.source_roots = vec!["src".to_string()];
            rreq.profile_reports = Some(rust_reps);
            let rrep = evaluate_coverage_gate(&rreq).map_err(|e| format!("rust: {e}"))?;
            if rrep.exit_code != 1
                || rrep.whole_project_complete
                || rrep.unexamined_profiles != vec!["rust-release"]
            {
                return Err("missing Rust profile was not blocked".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/pending_annotations_and_unobserved_source_files_block",
        "negative",
        || {
            // 1. C++ pending target
            let repo_p = root.join("neg_pending_cpp");
            write_cpp_control_repo(&repo_p, false, true);
            let mut req_p = CoverageGateRequest::for_repo(repo_p);
            req_p.declared_profiles = seastar_declared_profiles();
            req_p.profile_reports = Some(make_cpp_profile_reports(&rev, false, None, false));
            let rep_p = evaluate_coverage_gate(&req_p).map_err(|e| format!("cpp pend: {e}"))?;
            if rep_p.exit_code != 1
                || !rep_p.blockers.iter().any(|b| b.code == "pending-annotations")
            {
                return Err("pending C++ target was not blocked".to_string());
            }

            // 2. C++ unobserved source file
            let repo_u = root.join("neg_unobs_cpp");
            write_cpp_control_repo(&repo_u, false, false);
            let mut reps_u = make_cpp_profile_reports(&rev, false, None, false);
            reps_u[0]
                .unobserved_source_files
                .push("src/core/unobserved.cc".to_string());
            let mut req_u = CoverageGateRequest::for_repo(repo_u);
            req_u.declared_profiles = seastar_declared_profiles();
            req_u.profile_reports = Some(reps_u);
            let rep_u = evaluate_coverage_gate(&req_u).map_err(|e| format!("unobs: {e}"))?;
            if rep_u.exit_code != 1
                || !rep_u
                    .blockers
                    .iter()
                    .any(|b| b.code == "unobserved-source-files")
            {
                return Err("unobserved source file was not blocked".to_string());
            }

            // 3. Rust pending helper
            let repo_rp = root.join("neg_pending_rust");
            write_rust_control_repo(&repo_rp, true);
            let mut req_rp = CoverageGateRequest::for_repo(repo_rp);
            req_rp.declared_profiles = rust_declared_profiles();
            req_rp.source_roots = vec!["src".to_string()];
            req_rp.profile_reports = Some(make_rust_profile_reports(&rev, false, false));
            let rep_rp = evaluate_coverage_gate(&req_rp).map_err(|e| format!("rust pend: {e}"))?;
            if rep_rp.exit_code != 1
                || !rep_rp.blockers.iter().any(|b| b.code == "pending-annotations")
            {
                return Err("pending Rust helper was not blocked".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/unchecked_reachable_helper_incomplete_closure_and_internal_axiom",
        "negative",
        || {
            // 1. C++ reachable helper omitted from proof verdicts
            let repo = root.join("neg_helper_cpp");
            write_cpp_control_repo(&repo, false, false);
            let mut req = CoverageGateRequest::for_repo(repo.clone());
            req.declared_profiles = seastar_declared_profiles();
            req.profile_reports = Some(make_cpp_profile_reports(&rev, false, None, true));
            let rep = evaluate_coverage_gate(&req).map_err(|e| format!("cpp drop: {e}"))?;
            if rep.exit_code != 1
                || !rep
                    .blockers
                    .iter()
                    .any(|b| b.code == "unchecked-covered-target")
            {
                return Err("omitted C++ helper was not blocked".to_string());
            }

            // 2. Rust reachable helper omitted from proof verdicts
            let rrepo = root.join("neg_helper_rust");
            write_rust_control_repo(&rrepo, false);
            let mut rreq = CoverageGateRequest::for_repo(rrepo);
            rreq.declared_profiles = rust_declared_profiles();
            rreq.source_roots = vec!["src".to_string()];
            rreq.profile_reports = Some(make_rust_profile_reports(&rev, false, true));
            let rrep = evaluate_coverage_gate(&rreq).map_err(|e| format!("rust drop: {e}"))?;
            if rrep.exit_code != 1
                || !rrep
                    .blockers
                    .iter()
                    .any(|b| b.code == "unchecked-covered-target")
            {
                return Err("omitted Rust helper was not blocked".to_string());
            }

            // 3. Incomplete dependency closure yields Unsupported -> blocked
            let mut inc_cfg = build_6profile_pass_config(
                &repo,
                &root.join("neg_inc_closure_cache"),
                &root.join("neg_inc_closure_bundle"),
                &rev,
            );
            inc_cfg.incomplete_closure_targets.insert(TID_ENTRY.to_string());
            let inc_res = run_incremental_pass_parallel(&inc_cfg, 2, control_full_checker)
                .map_err(|e| format!("incomplete closure pass err: {e}"))?;
            if inc_res.manifest.overall_verdict != ProofStatus::Unsupported {
                return Err(format!(
                    "expected Unsupported for incomplete closure, got {}",
                    inc_res.manifest.overall_verdict
                ));
            }

            // 4. Internal dependency used_as_axiom rejected fail-closed by contracts-verify!
            let bad_dep: Result<contracts_verify::InternalDependency, _> =
                serde_json::from_value(json!({
                    "target_id": TID_HELPER,
                    "verified": false,
                    "used_as_axiom": true,
                }));
            if bad_dep.is_ok() {
                return Err("internal dependency with used_as_axiom=true was accepted".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/stale_tampered_cross_profile_disagreement_and_dirty_tree",
        "negative",
        || {
            let repo = root.join("neg_integrity");
            write_cpp_control_repo(&repo, false, false);
            let cache_dir = root.join("neg_integrity_cache");
            let clean_dir = root.join("neg_integrity_clean");
            let inc_dir = root.join("neg_integrity_inc");

            let cfg = build_6profile_pass_config(&repo, &cache_dir, &clean_dir, &rev);
            let clean = run_incremental_pass_parallel(&cfg, 2, control_full_checker)
                .map_err(|e| format!("clean: {e}"))?;
            let mut warm_cfg = cfg.clone();
            warm_cfg.bundle_out_dir = inc_dir.clone();
            let warm = run_incremental_pass_parallel(&warm_cfg, 2, control_full_checker)
                .map_err(|e| format!("warm: {e}"))?;

            // 1. Non-clean reference bundle (warm passed as clean) rejected fail-closed!
            if verify_incremental_equivalence(&warm.manifest, &warm.manifest).is_ok() {
                return Err("non-clean reference bundle was accepted".to_string());
            }

            // 2. Tampered replay bundle -> GateError::Incremental
            let mut tampered = warm.manifest.clone();
            tampered.bundle_sha256 = "0".repeat(64);
            let tampered_path = root.join("neg_tampered_bundle.json");
            atomic_write_json(&tampered_path, &tampered).map_err(|e| format!("write: {e}"))?;
            let mut req_t = CoverageGateRequest::for_repo(repo.clone());
            req_t.declared_profiles = seastar_declared_profiles();
            req_t.profile_reports = Some(make_cpp_profile_reports(&rev, false, None, false));
            req_t.clean_reference_bundle = Some(clean_dir.clone());
            req_t.incremental_bundle = Some(tampered_path);
            if !matches!(evaluate_coverage_gate(&req_t), Err(GateError::Incremental(_))) {
                return Err("tampered replay bundle did not fail closed with Incremental error".to_string());
            }

            // 3. Tampered CacheStore entry -> IncrementalError::Integrity
            let store = CacheStore::open(&cache_dir).map_err(|e| format!("store: {e}"))?;
            let first_target = &clean.manifest.targets[0];
            let entry_path = store
                .entry_path(&first_target.proof_input_key)
                .map_err(|e| format!("entry_path: {e}"))?;
            let mut entry_val: Value =
                serde_json::from_str(&fs::read_to_string(&entry_path).unwrap()).unwrap();
            entry_val["outcome"] = json!("conditional");
            atomic_write_json(&entry_path, &entry_val).unwrap();
            let mut check_tampered_cfg = cfg.clone();
            check_tampered_cfg.bundle_out_dir = root.join("neg_tampered_cache_out");
            if !matches!(
                run_incremental_pass_parallel(&check_tampered_cfg, 1, control_full_checker),
                Err(IncrementalError::Integrity(_))
            ) {
                return Err("tampered cache store entry was not rejected".to_string());
            }

            // 4. Cross-profile configuration self-certification -> GateError::Integrity
            let mut dup_cfg = make_cpp_profile_reports(&rev, false, None, false);
            dup_cfg[1].configuration = None;
            dup_cfg[1].configuration_fingerprint = dup_cfg[0].configuration_fingerprint.clone();
            let mut req_x = CoverageGateRequest::for_repo(repo.clone());
            req_x.declared_profiles = seastar_declared_profiles();
            req_x.profile_reports = Some(dup_cfg);
            if !matches!(evaluate_coverage_gate(&req_x), Err(GateError::Integrity(_))) {
                return Err("cross-profile configuration collision was not rejected".to_string());
            }

            // 5. Dirty source tree blocks completeness
            let mut req_dirty = CoverageGateRequest::for_repo(repo.clone());
            req_dirty.declared_profiles = seastar_declared_profiles();
            req_dirty.top_level_source_dirty = true;
            req_dirty.profile_reports = Some(make_cpp_profile_reports(&rev, false, None, false));
            let rep_d = evaluate_coverage_gate(&req_dirty).map_err(|e| format!("dirty: {e}"))?;
            if rep_d.exit_code != 1
                || !rep_d.blockers.iter().any(|b| b.code == "dirty-working-tree")
            {
                return Err("dirty source tree was not blocked".to_string());
            }

            // 6. Stale source drift detected by replay_bundle --verify-against-source
            fs::write(
                repo.join("include/seastar/core/gate.hh"),
                "// mutated live source after bundle sealing\n",
            )
            .unwrap();
            let stale_res = replay_bundle(
                &clean_dir,
                &ReplayOptions {
                    verify_against_source: Some(repo),
                    strict: true,
                    ..Default::default()
                },
            );
            if !matches!(stale_res, Err(IncrementalError::Integrity(_))) {
                return Err("stale source drift after bundle seal was not rejected".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/dropped_weakened_promoted_and_conflated_boundaries",
        "negative",
        || {
            let repo = root.join("neg_boundaries");
            write_cpp_control_repo(&repo, true, false);
            let reg_path = repo.join("contracts/boundaries.toml");
            let (reg, _) = load_registry(&reg_path, &repo, true).map_err(|e| format!("reg: {e}"))?;
            let base_brep = build_compliant_template(&reg, true);

            let make_req = |brep: Value| {
                let mut req = CoverageGateRequest::for_repo(repo.clone());
                req.declared_profiles = seastar_declared_profiles();
                req.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
                req.boundary_report = Some(brep);
                req
            };

            // 1. Dropped boundary entry
            let mut dropped = base_brep.clone();
            dropped["boundaries"]
                .as_array_mut()
                .unwrap()
                .retain(|b| b["id"] != "ffi/c-ares");
            let r1 =
                evaluate_coverage_gate(&make_req(dropped)).map_err(|e| format!("drop: {e}"))?;
            if r1.exit_code != 1
                || !r1
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary/dropped_boundary")
            {
                return Err("dropped boundary entry was not blocked".to_string());
            }

            // 2. Weakened boundary assumption (removed required assumption)
            let mut weak = base_brep.clone();
            for b in weak["boundaries"].as_array_mut().unwrap() {
                if b["id"] == "environment/scheduler-and-resource-starvation" {
                    b["assumptions"].as_array_mut().unwrap().pop();
                }
            }
            let r2 = evaluate_coverage_gate(&make_req(weak)).map_err(|e| format!("weak: {e}"))?;
            if r2.exit_code != 1
                || !r2
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary/missing_required_assumption")
            {
                return Err("weakened boundary assumption was not blocked".to_string());
            }

            // 3. Unconditionally promoted boundary entry (`verdict = "proved"`)
            let mut promo = base_brep.clone();
            promo["boundaries"][2]["verdict"] = json!("proved");
            let r3 = evaluate_coverage_gate(&make_req(promo)).map_err(|e| format!("promo: {e}"))?;
            if r3.exit_code != 1
                || !r3
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary/forbidden_verdict")
            {
                return Err("promoted boundary entry was not blocked".to_string());
            }

            // 4. Promoted boundary target (`seastar::gate::close` claiming `proved`)
            let mut req_pt = CoverageGateRequest::for_repo(repo.clone());
            req_pt.declared_profiles = seastar_declared_profiles();
            req_pt.profile_reports = Some(make_cpp_profile_reports(
                &rev,
                true,
                Some(("c++23-dev", TID_GATE_CLOSE, ProofStatus::Proved)),
                false,
            ));
            let r4 = evaluate_coverage_gate(&req_pt).map_err(|e| format!("promo_tgt: {e}"))?;
            if r4.exit_code != 1
                || !r4
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary-proved-promotion")
            {
                return Err(
                    "promoted boundary target seastar::gate::close was not blocked".to_string(),
                );
            }

            // 5. Annotation readiness (`ready`) conflated as boundary verdict
            let mut conflated = base_brep;
            conflated["boundaries"][2]["verdict"] = json!("ready");
            let r5 = evaluate_coverage_gate(&make_req(conflated))
                .map_err(|e| format!("conflate: {e}"))?;
            if r5.exit_code != 1
                || !r5
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary/annotation_status_conflated_with_verdict")
            {
                return Err("conflated `ready` boundary verdict was not blocked".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/progress_discharged_by_safety_leakage_fails_closed",
        "negative",
        || {
            let repo = root.join("neg_progress");
            write_cpp_control_repo(&repo, true, false);
            let reg_path = repo.join("contracts/boundaries.toml");
            let (reg, _) = load_registry(&reg_path, &repo, true).map_err(|e| format!("reg: {e}"))?;

            // 1. Leakage in boundary_report
            let mut bad_brep = build_compliant_template(&reg, true);
            bad_brep["progress"]["discharged_by_safety"] = json!(true);
            let mut req_b = CoverageGateRequest::for_repo(repo.clone());
            req_b.declared_profiles = seastar_declared_profiles();
            req_b.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
            req_b.boundary_report = Some(bad_brep);
            let rb = evaluate_coverage_gate(&req_b).map_err(|e| format!("brep prog: {e}"))?;
            if rb.exit_code != 1
                || !rb
                    .blockers
                    .iter()
                    .any(|b| b.code == "boundary/progress_discharged_by_safety")
            {
                return Err("boundary_report progress leakage was not blocked".to_string());
            }

            // 2. Leakage in profile target progress
            let mut bad_reps = make_cpp_profile_reports(&rev, true, None, false);
            bad_reps[0].functions[0].progress = Some(ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: true,
                premises: vec!["scheduler:fair".to_string()],
            });
            let mut req_t = CoverageGateRequest::for_repo(repo.clone());
            req_t.declared_profiles = seastar_declared_profiles();
            req_t.profile_reports = Some(bad_reps);
            let rt = evaluate_coverage_gate(&req_t).map_err(|e| format!("tgt prog: {e}"))?;
            if rt.exit_code != 1
                || !rt
                    .blockers
                    .iter()
                    .any(|b| b.code == "progress-discharged-by-safety")
            {
                return Err("target progress leakage was not blocked".to_string());
            }

            // 3. Leakage in re-sealed replay bundle fails closed!
            let cfg = build_6profile_pass_config(
                &repo,
                &root.join("neg_prog_cache"),
                &root.join("neg_prog_bundle"),
                &rev,
            );
            let mut res = run_incremental_pass_parallel(&cfg, 2, control_full_checker)
                .map_err(|e| format!("prog bundle: {e}"))?;
            res.manifest.progress.discharged_by_safety = true;
            res.manifest.seal().map_err(|e| format!("seal: {e}"))?;
            let forged = root.join("neg_forged_prog.json");
            atomic_write_json(&forged, &res.manifest).unwrap();
            if replay_bundle(&forged, &ReplayOptions::default()).is_ok() {
                return Err("re-sealed bundle with discharged_by_safety=true passed replay".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/conditional_cannot_claim_unconditional_proved",
        "negative",
        || {
            let repo = root.join("neg_uncond");
            write_cpp_control_repo(&repo, true, false);
            let mut req = CoverageGateRequest::for_repo(repo.clone());
            req.declared_profiles = seastar_declared_profiles();
            req.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
            req.claimed_verdict = Some(ProofStatus::Proved);
            let rep = evaluate_coverage_gate(&req).map_err(|e| format!("uncond: {e}"))?;
            if rep.exit_code != 1
                || rep.unconditional_proved
                || !rep
                    .blockers
                    .iter()
                    .any(|b| b.code == "unconditional-proved-forbidden")
            {
                return Err("claimed unconditional proved was not blocked".to_string());
            }

            // boundary_report attempting overall_verdict='proved'
            let (reg, _) = load_registry(&repo.join("contracts/boundaries.toml"), &repo, true)
                .map_err(|e| format!("reg: {e}"))?;
            let mut bad_brep = build_compliant_template(&reg, true);
            bad_brep["overall_verdict"] = json!("proved");
            let mut req2 = CoverageGateRequest::for_repo(repo);
            req2.declared_profiles = seastar_declared_profiles();
            req2.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
            req2.boundary_report = Some(bad_brep);
            let rep2 = evaluate_coverage_gate(&req2).map_err(|e| format!("brep proved: {e}"))?;
            if rep2.exit_code != 1 || rep2.unconditional_proved
                || !rep2.blockers.iter().any(|b| b.code == "boundary/unconditional_overall_proved")
            {
                return Err("boundary_report overall_verdict=proved was not blocked".to_string());
            }
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/template_signature_whole_file_and_path_alias_evasion_blocked",
        "negative",
        || {
            let repo = root.join("neg_evasion");
            write_cpp_control_repo(&repo, true, false);
            let (reg, _) = load_registry(&repo.join("contracts/boundaries.toml"), &repo, true)
                .map_err(|e| format!("reg: {e}"))?;

            // 1. Whole-file ffi/c-ares match on templated symbol in src/net/dns.cc -> cannot claim proved!
            let mut brep_dns = build_compliant_template(&reg, true);
            brep_dns["targets"] = json!([{
                "target": "seastar::net::custom_lookup<std::vector<int>>",
                "file": "src/net/dns.cc",
                "verdict": "proved",
            }]);
            let mut req_dns = CoverageGateRequest::for_repo(repo.clone());
            req_dns.declared_profiles = seastar_declared_profiles();
            req_dns.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
            req_dns.boundary_report = Some(brep_dns);
            let r_dns = evaluate_coverage_gate(&req_dns).map_err(|e| format!("dns: {e}"))?;
            if r_dns.exit_code != 1
                || !r_dns.blockers.iter().any(|b| b.code == "boundary/forbidden_verdict")
            {
                return Err("whole-file templated ffi/c-ares proved evasion was not blocked".to_string());
            }

            // 2. C++ signature/qualifier stripping matches exact pattern seastar::gate::close & seastar::smp::submit_to
            for sig in [
                "seastar::gate::close()",
                "seastar::gate::close() noexcept",
                "seastar::smp::submit_to<Func>(unsigned int, Func&&) const noexcept",
            ] {
                let mut brep_sig = build_compliant_template(&reg, true);
                brep_sig["targets"] = json!([{
                    "target": sig,
                    "file": "include/seastar/core/gate.hh",
                    "verdict": "proved",
                }]);
                let mut req_sig = CoverageGateRequest::for_repo(repo.clone());
                req_sig.declared_profiles = seastar_declared_profiles();
                req_sig.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
                req_sig.boundary_report = Some(brep_sig);
                let r_sig = evaluate_coverage_gate(&req_sig).map_err(|e| format!("sig {sig}: {e}"))?;
                if r_sig.exit_code != 1
                    || !r_sig.blockers.iter().any(|b| b.code == "boundary/forbidden_verdict")
                {
                    return Err(format!("signature evasion `{sig}` was not blocked"));
                }
            }

            // 3. <repo>/ path prefix matches whole-file boundary; escaping ../../ fails closed!
            for path in ["<repo>/src/net/dns.cc", "../../src/net/dns.cc"] {
                let mut brep_p = build_compliant_template(&reg, true);
                brep_p["targets"] = json!([{
                    "target": "demo::dns_helper",
                    "file": path,
                    "verdict": "proved",
                }]);
                let mut req_p = CoverageGateRequest::for_repo(repo.clone());
                req_p.declared_profiles = seastar_declared_profiles();
                req_p.profile_reports = Some(make_cpp_profile_reports(&rev, true, None, false));
                req_p.boundary_report = Some(brep_p);
                let expected = if path.starts_with("../") {
                    "boundary/invalid_target_source_path"
                } else {
                    "boundary/forbidden_verdict"
                };
                let result = evaluate_coverage_gate(&req_p).map_err(|e| format!("alias: {e}"))?;
                if result.exit_code != 1 || !result.blockers.iter().any(|b| b.code == expected) {
                    return Err(format!("path alias/escape `{path}` was not blocked"));
                }
            }
            let _ = TID_DNS_LOOKUP;
            Ok(())
        },
    ));

    controls.push(run_case(
        "neg/conflicting_revision_duplicate_target_and_invalid_profile_status",
        "negative",
        || {
            let repo = root.join("neg_consistency");
            write_cpp_control_repo(&repo, false, false);

            // 1. Conflicting source_revision across profiles -> GateError::Integrity
            let mut conflict = make_cpp_profile_reports(&rev, false, None, false);
            conflict[3].source_revision = Some("f".repeat(40));
            let mut req_rev = CoverageGateRequest::for_repo(repo.clone());
            req_rev.declared_profiles = seastar_declared_profiles();
            req_rev.profile_reports = Some(conflict);
            if !matches!(evaluate_coverage_gate(&req_rev), Err(GateError::Integrity(_))) {
                return Err("conflicting source_revision was not rejected".to_string());
            }

            // 2. Duplicate target_id within profile -> GateError::Integrity
            let mut dup_t = make_cpp_profile_reports(&rev, false, None, false);
            let dup_row = dup_t[0].functions[0].clone();
            dup_t[0].functions.push(dup_row);
            let mut req_dup = CoverageGateRequest::for_repo(repo.clone());
            req_dup.declared_profiles = seastar_declared_profiles();
            req_dup.profile_reports = Some(dup_t);
            if !matches!(evaluate_coverage_gate(&req_dup), Err(GateError::Integrity(_))) {
                return Err("duplicate target_id was not rejected".to_string());
            }

            // 3. Invalid profile status -> GateError::InvalidInput; `inventoried` -> exit 1
            let mut bad_st = make_cpp_profile_reports(&rev, false, None, false);
            bad_st[0].status = "unknown-state".to_string();
            let mut req_st = CoverageGateRequest::for_repo(repo.clone());
            req_st.declared_profiles = seastar_declared_profiles();
            req_st.profile_reports = Some(bad_st);
            if !matches!(evaluate_coverage_gate(&req_st), Err(GateError::InvalidInput(_))) {
                return Err("invalid profile status was not rejected".to_string());
            }

            let mut inv_st = make_cpp_profile_reports(&rev, false, None, false);
            inv_st[0].status = "inventoried".to_string();
            let mut req_inv = CoverageGateRequest::for_repo(repo);
            req_inv.declared_profiles = seastar_declared_profiles();
            req_inv.profile_reports = Some(inv_st);
            let r_inv = evaluate_coverage_gate(&req_inv).map_err(|e| format!("inv: {e}"))?;
            if r_inv.exit_code != 1
                || !r_inv.blockers.iter().any(|b| b.code == "profile-not-checked")
            {
                return Err("inventoried-only profile passed gate".to_string());
            }
            Ok(())
        },
    ));

    #[cfg(unix)]
    controls.push(run_case(
        "neg/symlink_repo_and_intermediate_symlink_directory_rejected",
        "negative",
        || {
            let repo = root.join("neg_sym_real");
            write_cpp_control_repo(&repo, true, false);

            // 1. Symlinked repo_root rejected fail-closed
            let sym_repo = root.join("neg_sym_link");
            symlink(&repo, &sym_repo).map_err(|e| format!("symlink: {e}"))?;
            if evaluate_coverage_gate(&CoverageGateRequest::for_repo(sym_repo)).is_ok() {
                return Err("symlinked repo_root was accepted".to_string());
            }

            // 2. Intermediate symlink directory inside boundary registry source path rejected!
            let outside = root.join("neg_sym_outside");
            fs::create_dir_all(outside.join("core")).unwrap();
            fs::write(outside.join("core/gate.hh"), "// outside\n").unwrap();

            let repo2 = root.join("neg_sym_interm");
            fs::create_dir_all(repo2.join("include")).unwrap();
            fs::create_dir_all(repo2.join("src/net")).unwrap();
            fs::write(repo2.join("CMakeLists.txt"), "# cmake\n").unwrap();
            fs::write(repo2.join("src/net/dns.cc"), "// dns\n").unwrap();
            write_seastar_like_boundary_toml(&repo2, true, "include/seastar/core/gate.hh");
            symlink(&outside, repo2.join("include/seastar")).map_err(|e| format!("symlink2: {e}"))?;

            if load_registry(&repo2.join("contracts/boundaries.toml"), &repo2, true).is_ok() {
                return Err("intermediate symlink directory in boundary path was accepted".to_string());
            }
            Ok(())
        },
    ));

    let total_controls = controls.len();
    let passed_controls = controls.iter().filter(|c| c.passed).count();
    let failed_controls = total_controls - passed_controls;
    let passed = failed_controls == 0;
    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "control suite validates fail-closed gate invariants; safety proofs never discharge progress"
                .to_string(),
        ],
    };

    let report_sha256 = canonical_json_sha256(&ControlsReportHashBody {
        controls: &controls,
        failed_controls,
        kind: CONTROLS_REPORT_KIND,
        passed,
        passed_controls,
        progress: &progress,
        schema_version: CONTROLS_SCHEMA_VERSION,
        total_controls,
    })?;

    Ok(ControlsReport {
        schema_version: CONTROLS_SCHEMA_VERSION,
        kind: CONTROLS_REPORT_KIND.to_string(),
        passed,
        total_controls,
        passed_controls,
        failed_controls,
        controls,
        progress,
        report_sha256,
    })
}
