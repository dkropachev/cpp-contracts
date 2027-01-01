use contracts_gate::{
    evaluate_coverage_gate, render_ci_human, render_ci_json, render_ci_markdown, render_ci_sarif,
    render_gate_json, render_gate_markdown, render_gate_sarif, render_gate_table, run_pr_ci,
    seastar_declared_profiles, CoverageGateRequest, GateError, PrCiRequest, ProfileReportInput,
    ProfileReportTarget,
};
use contracts_incremental::{
    default_source_contract_check, run_incremental_pass, CheckReceipt, IncrementalPassConfig,
    ProofScope, TargetCheckOutput, ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, sha256_bytes, AnnotationStatus, ProgressRecord,
    ProofStatus, SchemaError,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

const TID_A: &str = "clang:1111111111111111111111111111111111111111111111111111111111111111";
const TID_B: &str = "clang:2222222222222222222222222222222222222222222222222222222222222222";

fn write_boundary_toml(root: &Path, path: &str, include_second_source: bool) {
    let extra_src = if include_second_source {
        r#"
[[entries.sources]]
path = "include/demo/consumer.hh"
scope = "symbol-scoped"
generated = false
"#
    } else {
        ""
    };
    let toml = format!(
        r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo"

[scope]
policy_statement = "Synthetic gate boundary policy"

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

[[entries]]
id = "ffi/demo-sys"
category = "ffi"
title = "Demo syscall boundary"
boundary_kind = "external-trusted-component"
target_patterns = ["demo::sys_*"]
rationale = "External syscall"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]
{extra_src}
[[entries.sources]]
path = "include/demo/core.hh"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "ffi_demo_syscall"
category = "external_ffi_abi"
description = "Kernel syscall contract holds"
discharge_path = "Audit kernel ABI"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress"
"#
    );
    let full = root.join(path);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, toml).unwrap();
}

fn write_synthetic_repo(root: &Path, pending_second: bool) {
    fs::create_dir_all(root.join("include/demo")).unwrap();
    write_boundary_toml(root, "contracts/boundaries.toml", true);

    fs::write(
        root.join("include/demo/core.hh"),
        "#pragma once\nnamespace demo { inline int add1(int x) { return x + 1; } }\n",
    )
    .unwrap();
    fs::write(
        root.join("include/demo/core.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n//@ target demo::add1\n//@ status ready\n//@ bind {{\"id\":\"{TID_A}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/core.hh\",\"line\":2,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x + 1\n//@ throws false\n//@ modifies nothing\nint add1(int x);\n"
        ),
    )
    .unwrap();

    fs::write(
        root.join("include/demo/consumer.hh"),
        "#pragma once\n#include \"demo/core.hh\"\nnamespace demo { inline int add2(int x) { return add1(x) + 1; } }\n",
    )
    .unwrap();
    let status_b = if pending_second { "pending" } else { "ready" };
    fs::write(
        root.join("include/demo/consumer.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n//@ target demo::add2\n//@ status {status_b}\n//@ bind {{\"id\":\"{TID_B}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/consumer.hh\",\"line\":3,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x + 2\n//@ throws false\n//@ modifies nothing\nint add2(int x);\n"
        ),
    )
    .unwrap();
}

fn make_full_6_profile_reports(rev: &str) -> Vec<ProfileReportInput> {
    let mut out = Vec::new();
    for (pid, pcfg) in seastar_declared_profiles() {
        let cfg_val = json!({
            "profile_id": pid,
            "std": pcfg.std,
            "mode": pcfg.mode,
            "target_triple": pcfg.target_triple,
        });
        let fp = canonical_json_sha256(&cfg_val).unwrap();
        out.push(ProfileReportInput {
            id: pid,
            status: "checked".to_string(),
            std: pcfg.std,
            mode: pcfg.mode,
            configuration: Some(cfg_val),
            configuration_fingerprint: Some(fp),
            source_revision: Some(rev.to_string()),
            source_dirty: false,
            unobserved_source_files: vec![],
            functions: vec![
                ProfileReportTarget {
                    target_id: TID_A.to_string(),
                    qualified_name: "demo::add1".to_string(),
                    source_file: "include/demo/core.hh".to_string(),
                    annotation_status: AnnotationStatus::Ready,
                    proof_status: ProofStatus::Conditional,
                    assumptions: vec!["ffi_demo_syscall".to_string()],
                    progress: Some(ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: vec!["scheduler:fair".to_string()],
                    }),
                },
                ProfileReportTarget {
                    target_id: TID_B.to_string(),
                    qualified_name: "demo::add2".to_string(),
                    source_file: "include/demo/consumer.hh".to_string(),
                    annotation_status: AnnotationStatus::Ready,
                    proof_status: ProofStatus::Conditional,
                    assumptions: vec!["ffi_demo_syscall".to_string()],
                    progress: Some(ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: vec!["scheduler:fair".to_string()],
                    }),
                },
            ],
        });
    }
    out
}

fn full_passing_checker(
    closure: &contracts_incremental::TargetDependencyClosure,
    key_inputs: &contracts_incremental::PreparedCacheKey,
) -> Result<TargetCheckOutput, contracts_incremental::IncrementalError> {
    let mut out = default_source_contract_check(closure, key_inputs)?;
    let vsha = sha256_bytes(format!("v:{}", closure.target_id).as_bytes());
    let tsha = sha256_bytes(format!("t:{}", closure.target_id).as_bytes());
    let mut retained = BTreeMap::new();
    retained.insert("checked-artifacts/checked".to_string(), vsha.clone());
    retained.insert("checked-artifacts/checked.verdict".to_string(), vsha);
    retained.insert("checked-artifacts/checked.theorem".to_string(), tsha);
    out.checks.insert(
        "ir_to_rattle_mir".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: Some("conditional".to_string()),
            retained_artifacts: Some(retained),
        },
    );
    out.checks.insert(
        "backend_action_graph".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: Some("conditional".to_string()),
            retained_artifacts: None,
        },
    );
    out.outcome = ProofStatus::Conditional;
    out.generated_inputs.insert(
        "antt_lib_sha256".to_string(),
        json!(sha256_bytes(
            format!("gate-test-prod-antt:{}:{}", closure.profile_id, closure.target_id).as_bytes()
        )),
    );
    out.generated_inputs.insert(
        "antt_receipt_sha256".to_string(),
        json!(sha256_bytes(
            format!(
                "gate-test-prod-receipt:{}:{}",
                closure.profile_id, closure.target_id
            )
            .as_bytes()
        )),
    );
    Ok(out)
}

#[test]
fn live_seastar_repo_scan_and_boundary_integrity_when_present() {
    let Some(seastar_root) = std::env::var_os("SEASTAR_ROOT").map(PathBuf::from) else {
        return;
    };
    assert!(seastar_root
        .join("include/seastar/core/gate.hh.contracts.hpp")
        .is_file());

    let mut req = CoverageGateRequest::for_repo(seastar_root.clone());
    let cfg = contracts_schema::load_config(&seastar_root.join("contracts.toml")).unwrap();
    req.declared_profiles = cfg.profiles;
    req.boundary_registry_path = Some(
        contracts_schema::strict_contained_path(&seastar_root, &cfg.boundaries.registry).unwrap(),
    );
    req.validate_boundary_paths = true;

    let report = evaluate_coverage_gate(&req).expect("live Seastar gate evaluation should succeed");

    // The target owns the reviewed counts. Compare them with an independent
    // live scan. The baseline supplies no evidence to the coverage gate.
    let baseline_path =
        contracts_schema::strict_contained_path(&seastar_root, "contracts/ci/scorecard-baseline.json")
            .unwrap();
    let mut baseline: Value = serde_json::from_slice(&fs::read(baseline_path).unwrap()).unwrap();
    assert_eq!(baseline["kind"], "verification-coverage-scorecard");
    let fingerprint = std::mem::replace(&mut baseline["fingerprint"], json!(""));
    assert_eq!(fingerprint, canonical_json_sha256(&baseline).unwrap());
    assert_eq!(
        baseline["breadth"]["examined_profiles"],
        req.declared_profiles.len()
    );
    assert_eq!(report.annotation_readiness.sidecar_files, 323);
    assert_eq!(
        baseline["depth"]["l2_spec_richness"]["total_targets"],
        report.annotation_readiness.ready
    );
    assert_eq!(report.annotation_readiness.pending, 0);
    assert_eq!(report.annotation_readiness.proved, 0);
    assert_eq!(report.annotation_readiness.proof_status, ProofStatus::Unproved);
    assert_eq!(
        baseline["breadth"]["total_targets"],
        report.annotation_readiness.expanded_profile_target_entries
    );
    assert_eq!(report.annotation_readiness.duplicate_entries, 0);

    assert_eq!(
        baseline["trust"]["boundary_entry_count"],
        report.boundary_audit.entry_count
    );
    assert_eq!(
        report.boundary_audit.unverified_tcb_boundaries + report.boundary_audit.specification_premises,
        report.boundary_audit.entry_count
    );
    assert!(
        report.boundary_audit.passed,
        "boundary violations: {:?}",
        report.boundary_audit.violations
    );

    // Without proof reports, gate MUST fail closed (exit 1, not whole_project_complete, not unconditional_proved).
    assert_eq!(report.exit_code, 1);
    assert!(!report.whole_project_complete);
    assert!(!report.unconditional_proved);
    assert!(!report.progress.discharged_by_safety);
    assert_eq!(report.unexamined_profiles.len(), 6);

    req.profile_reports = Some(Vec::new());
    req.declared_profiles.remove("c++26-release");
    let partial = evaluate_coverage_gate(&req).unwrap();
    assert!(!partial.whole_project_complete);
    for code in ["missing-seastar-profile", "missing-replay-pair"] {
        assert!(partial.blockers.iter().any(|b| b.code == code), "{code}");
    }
}

#[test]
fn full_six_profile_pass_and_all_adversarial_negative_controls() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_synthetic_repo(&repo, false);
    let rev = "a".repeat(40);

    // Build matching clean and warm-incremental replay bundles for all 6 profiles!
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
    let clean_dir = tmp.path().join("clean-bundle");
    let inc_dir = tmp.path().join("inc-bundle");
    let cache_dir = tmp.path().join("cache");
    let pass_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: cache_dir.clone(),
        bundle_out_dir: clean_dir.clone(),
        selected_sources: vec![
            "include/demo/core.hh".to_string(),
            "include/demo/consumer.hh".to_string(),
        ],
        include_dirs: vec!["include".to_string()],
        profiles: bundle_profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: ToolchainIdentity {
            image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
            lock_file: "contracts/toolchain.lock".to_string(),
            lock_sha256: sha256_bytes(b"lock"),
            antt_kernel: "both".to_string(),
            allow_axioms: false,
            allow_holes: false,
            toolkit_digest: sha256_bytes(b"toolkit"),
        },
        source_revision: Some(rev.clone()),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    let clean = run_incremental_pass(&pass_cfg, full_passing_checker).unwrap();
    let mut warm_cfg = pass_cfg.clone();
    warm_cfg.bundle_out_dir = inc_dir.clone();
    run_incremental_pass(&warm_cfg, |_, _| panic!("must hit cache")).unwrap();

    // 1. Positive control: full 6-profile pass -> exit 0, conditional, unconditional_proved=false!
    let mut req = CoverageGateRequest::for_repo(repo.clone());
    req.declared_profiles = seastar_declared_profiles();
    let mut reports = make_full_6_profile_reports(&rev);
    for report in &mut reports {
        for row in &mut report.functions {
            let replayed = clean
                .manifest
                .targets
                .iter()
                .find(|t| t.target_id == row.target_id && t.profile_id == report.id)
                .unwrap();
            row.assumptions = replayed.assumptions.clone();
            row.progress = Some(replayed.progress.clone());
        }
    }
    req.profile_reports = Some(reports);
    req.clean_reference_bundle = Some(clean_dir.clone());
    req.incremental_bundle = Some(inc_dir.clone());
    let pass_rep = evaluate_coverage_gate(&req).unwrap();
    assert_eq!(pass_rep.exit_code, 1);
    assert_eq!(pass_rep.overall_verdict, ProofStatus::Unproved);
    assert_eq!(pass_rep.blockers.len(), 2);
    assert!(pass_rep.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert_eq!(pass_rep.status, "incomplete");
    assert_eq!(pass_rep.source_verdict, ProofStatus::Conditional);
    assert!(!pass_rep.unconditional_proved);
    assert!(!pass_rep.whole_project_complete);
    assert!(!pass_rep.progress.discharged_by_safety);
    assert!(pass_rep.equivalence.as_ref().unwrap().equivalent);

    // Generated targets have no ordinary function rows. An explicit report
    // must preserve a recorded violation even without the replay bundles.
    let mut explicit = req.clone();
    explicit.clean_reference_bundle = None;
    explicit.incremental_bundle = None;
    let first = &mut explicit.profile_reports.as_mut().unwrap()[0];
    let configuration = first.configuration.as_mut().unwrap();
    configuration["generated_functional_refutations"] = json!({
        "generated": {
            "vc_id":"post-1", "vc_kind":"postcondition", "inputs":{}, "cfg_path":[],
            "violated_clause":"result > 0", "explanation":"zero was returned"
        }
    });
    first.configuration_fingerprint = Some(canonical_json_sha256(configuration).unwrap());
    let violated = evaluate_coverage_gate(&explicit).unwrap();
    assert_eq!(violated.source_verdict, ProofStatus::Violated);
    assert!(violated.blockers.iter().any(|b| b.code == "generated-functional-refutation"));

    let mut promoted = req.clone();
    promoted.profile_reports.as_mut().unwrap()[0].functions[0].proof_status = ProofStatus::Proved;
    let mismatch = evaluate_coverage_gate(&promoted).unwrap();
    assert!(!mismatch.whole_project_complete);
    assert!(mismatch
        .blockers
        .iter()
        .any(|b| b.code == "profile-replay-mismatch"));

    // The digest covers the canonical report with its digest field still empty.
    let mut payload = serde_json::to_value(&mismatch).unwrap();
    payload["report_sha256"] = json!("");
    assert_eq!(
        mismatch.report_sha256,
        canonical_json_sha256(&payload).unwrap()
    );

    // A valid manifest can interleave profiles. Both supplied and derived reports
    // must still account for every row. Keep a failing input on each path.
    let manifest_path = inc_dir.join(contracts_incremental::BUNDLE_MANIFEST_FILENAME);
    let original = fs::read(&manifest_path).unwrap();
    let mut manifest: contracts_incremental::BundleManifest =
        serde_json::from_slice(&original).unwrap();
    assert_ne!(
        manifest.targets[1].profile_id,
        manifest.targets[2].profile_id
    );
    manifest.targets.swap(1, 2);
    manifest.bundle_sha256 = manifest.compute_bundle_sha256().unwrap();
    atomic_write_json(&manifest_path, &manifest).unwrap();
    let interleaved = evaluate_coverage_gate(&promoted).unwrap();
    assert_eq!(interleaved.blockers, mismatch.blockers);
    let mut single = req.clone();
    single.profile_reports.as_mut().unwrap().truncate(1);
    let partial = evaluate_coverage_gate(&single).unwrap();
    assert!(!partial.whole_project_complete);
    assert!(!partial
        .blockers
        .iter()
        .any(|b| b.code == "profile-replay-mismatch"));

    let mut derived = req.clone();
    derived.profile_reports = None;
    derived.top_level_source_dirty = true;
    let dirty = evaluate_coverage_gate(&derived).unwrap();
    assert_eq!(dirty.profiles, pass_rep.profiles);
    assert!(dirty
        .blockers
        .iter()
        .any(|b| b.code == "dirty-working-tree"));
    fs::write(&manifest_path, original).unwrap();

    let mut substituted = req.clone();
    substituted.require_seastar_registry = true;
    assert!(matches!(
        evaluate_coverage_gate(&substituted),
        Err(GateError::Integrity(_))
    ));

    let mut repeated = req.clone();
    repeated.incremental_bundle = Some(clean_dir.clone());
    assert!(matches!(
        evaluate_coverage_gate(&repeated),
        Err(GateError::Integrity(_))
    ));

    let mut cached = req.clone();
    cached.clean_reference_bundle = Some(inc_dir.clone());
    assert!(matches!(
        evaluate_coverage_gate(&cached),
        Err(GateError::Integrity(_))
    ));

    let header = repo.join("include/demo/core.hh");
    let source = fs::read_to_string(&header).unwrap();
    fs::write(&header, format!("{source}\n// changed after replay\n")).unwrap();
    assert!(matches!(
        evaluate_coverage_gate(&req),
        Err(GateError::Incremental(_))
    ));
    fs::write(&header, source).unwrap();

    // Verify all 4 renderers produce valid output including SARIF v2.1.0!
    assert!(render_gate_table(&pass_rep).contains("incomplete"));
    assert!(render_gate_markdown(&pass_rep).contains("# Complete-Coverage CI Gate Report"));
    let json_val: Value = serde_json::from_str(&render_gate_json(&pass_rep).unwrap()).unwrap();
    assert_eq!(json_val["whole_project_complete"], false);
    let sarif: Value = serde_json::from_str(&render_gate_sarif(&pass_rep).unwrap()).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "contracts-gate");

    // Negative 1: Single pending target -> exit 1 (`pending-annotations`)
    let repo_pending = tmp.path().join("repo-pending");
    fs::create_dir_all(&repo_pending).unwrap();
    write_synthetic_repo(&repo_pending, true);
    let mut req_pend = CoverageGateRequest::for_repo(repo_pending);
    req_pend.declared_profiles = seastar_declared_profiles();
    req_pend.profile_reports = Some(make_full_6_profile_reports(&rev));
    let rep_pend = evaluate_coverage_gate(&req_pend).unwrap();
    assert_eq!(rep_pend.exit_code, 1);
    assert!(!rep_pend.whole_project_complete);
    assert!(rep_pend.blockers.iter().any(|b| b.code == "pending-annotations"));

    // Negative 2: Omitted live sidecar target from profile_reports -> exit 1 (`unchecked-covered-target`)
    let mut reports_missing = make_full_6_profile_reports(&rev);
    reports_missing[0].functions.pop();
    let mut req_omit = req.clone();
    req_omit.profile_reports = Some(reports_missing);
    req_omit.clean_reference_bundle = None;
    req_omit.incremental_bundle = None;
    let rep_omit = evaluate_coverage_gate(&req_omit).unwrap();
    assert_eq!(rep_omit.exit_code, 1);
    assert!(rep_omit
        .blockers
        .iter()
        .any(|b| b.code == "unchecked-covered-target"));

    // Negative 3: Omitted profile / partial profiles (even with require_all_profiles=false) -> NEVER exit 0 or complete!
    let mut partial_reports = make_full_6_profile_reports(&rev);
    partial_reports.pop();
    let mut req_partial = req.clone();
    req_partial.require_all_profiles = false;
    req_partial.profile_reports = Some(partial_reports);
    req_partial.clean_reference_bundle = None;
    req_partial.incremental_bundle = None;
    let rep_partial = evaluate_coverage_gate(&req_partial).unwrap();
    assert_eq!(rep_partial.exit_code, 1);
    assert!(!rep_partial.whole_project_complete);
    assert_eq!(rep_partial.unexamined_profiles.len(), 1);

    // Negative 4: Unobserved source files -> exit 1 (`unobserved-source-files`)
    let mut unobs_reports = make_full_6_profile_reports(&rev);
    unobs_reports[0]
        .unobserved_source_files
        .push("include/demo/unseen.hh".to_string());
    let mut req_unobs = req.clone();
    req_unobs.profile_reports = Some(unobs_reports);
    req_unobs.clean_reference_bundle = None;
    req_unobs.incremental_bundle = None;
    let rep_unobs = evaluate_coverage_gate(&req_unobs).unwrap();
    assert_eq!(rep_unobs.exit_code, 1);
    assert!(rep_unobs
        .blockers
        .iter()
        .any(|b| b.code == "unobserved-source-files"));

    // Negative 5: Cross-profile self-certification (duplicate configuration_fingerprint) -> Exit 2 (`GateError::Integrity`)
    let mut dup_cfg_reports = make_full_6_profile_reports(&rev);
    let cloned_fp = dup_cfg_reports[0].configuration_fingerprint.clone();
    dup_cfg_reports[1].configuration = None;
    dup_cfg_reports[1].configuration_fingerprint = cloned_fp;
    let mut req_dup = req.clone();
    req_dup.profile_reports = Some(dup_cfg_reports);
    req_dup.clean_reference_bundle = None;
    req_dup.incremental_bundle = None;
    assert!(matches!(
        evaluate_coverage_gate(&req_dup),
        Err(GateError::Integrity(_))
    ));

    // Negative 6: Conflicting source_revision across profiles -> Exit 2 (`GateError::Integrity`)
    let mut conflict_rev = make_full_6_profile_reports(&rev);
    conflict_rev[2].source_revision = Some("b".repeat(40));
    let mut req_rev = req.clone();
    req_rev.profile_reports = Some(conflict_rev);
    req_rev.clean_reference_bundle = None;
    req_rev.incremental_bundle = None;
    assert!(matches!(
        evaluate_coverage_gate(&req_rev),
        Err(GateError::Integrity(_))
    ));

    // Negative 7: Hollowed #219 boundary entry vs canonical baseline -> exit 1 (`boundary-regression`)
    let hollowed_path = tmp.path().join("hollowed.toml");
    write_boundary_toml(tmp.path(), "hollowed.toml", false); // dropped include/demo/consumer.hh!
    let mut req_hollow = req.clone();
    req_hollow.canonical_boundary_registry_path = Some(repo.join("contracts/boundaries.toml"));
    req_hollow.boundary_registry_path = Some(hollowed_path);
    req_hollow.clean_reference_bundle = None;
    req_hollow.incremental_bundle = None;
    let rep_hollow = evaluate_coverage_gate(&req_hollow).unwrap();
    assert_eq!(rep_hollow.exit_code, 1);
    assert!(rep_hollow
        .blockers
        .iter()
        .any(|b| b.code == "boundary-regression"));

    // Negative 8: Unconditional `proved` promotion -> exit 1
    let mut req_proved = req.clone();
    req_proved.claimed_verdict = Some(ProofStatus::Proved);
    let rep_proved = evaluate_coverage_gate(&req_proved).unwrap();
    assert_eq!(rep_proved.exit_code, 1);
    assert!(rep_proved
        .blockers
        .iter()
        .any(|b| b.code == "unconditional-proved-forbidden"));

    // Negative 9: progress.discharged_by_safety = true -> exit 1
    let mut bad_prog_reports = make_full_6_profile_reports(&rev);
    bad_prog_reports[0].functions[0].progress = Some(ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: true,
        premises: vec!["scheduler:fair".to_string()],
    });
    let mut req_prog = req.clone();
    req_prog.profile_reports = Some(bad_prog_reports);
    let rep_prog = evaluate_coverage_gate(&req_prog).unwrap();
    assert_eq!(rep_prog.exit_code, 1);
    assert!(rep_prog
        .blockers
        .iter()
        .any(|b| b.code == "progress-discharged-by-safety"));

    // Even a syntactically valid local progress claim needs fresh replay.
    let mut unsigned = make_full_6_profile_reports(&rev);
    unsigned[0].functions[0].progress = Some(ProgressRecord {
        outcome: ProofStatus::Proved,
        discharged_by_safety: false,
        premises: Vec::new(),
    });
    req_prog.profile_reports = Some(unsigned);
    req_prog.clean_reference_bundle = None;
    req_prog.incremental_bundle = None;
    let report = evaluate_coverage_gate(&req_prog).unwrap();
    assert!(report
        .blockers
        .iter()
        .any(|b| b.code == "unconditional-progress-proved"));

    // Negative 10: Clean-vs-incremental replay bundle disagreement -> exit 1!
    // Build a Phase-1-consistent bundle directory whose first target has Unproved (and overall_verdict=Unproved)
    // so Phase 1 strict replay passes while Phase 2 catches clean-incremental-disagreement!
    let diverged_dir = tmp.path().join("diverged-inc-bundle");
    let mut div_cfg = pass_cfg.clone();
    div_cfg.cache_dir = tmp.path().join("cache-div");
    div_cfg.bundle_out_dir = diverged_dir.clone();
    let mut first_unproved = true;
    run_incremental_pass(&div_cfg, |closure, key_inputs| {
        let mut out = full_passing_checker(closure, key_inputs)?;
        if first_unproved {
            first_unproved = false;
            out.outcome = ProofStatus::Unproved;
        }
        Ok(out)
    })
    .unwrap();
    let mut req_div = req.clone();
    req_div.incremental_bundle = Some(diverged_dir);
    let rep_div = evaluate_coverage_gate(&req_div).unwrap();
    assert_eq!(rep_div.exit_code, 1);
    assert!(rep_div
        .blockers
        .iter()
        .any(|b| b.code == "clean-incremental-disagreement"));

    // Negative 11: Tampered replay bundle -> Exit 2 (`Err(GateError::Incremental(_))`)
    let (_, _, mut tampered) = contracts_incremental::load_replay_bundle(&inc_dir).unwrap();
    tampered.bundle_sha256 = "0".repeat(64);
    let tampered_path = tmp.path().join("tampered-inc.json");
    atomic_write_json(&tampered_path, &tampered).unwrap();
    let mut req_tamper = req.clone();
    req_tamper.incremental_bundle = Some(tampered_path);
    assert!(matches!(
        evaluate_coverage_gate(&req_tamper),
        Err(GateError::Incremental(_))
    ));

    // Negative 12: Symlinked repo_root -> Exit 2
    #[cfg(unix)]
    {
        let sym_repo = tmp.path().join("sym-repo");
        symlink(&repo, &sym_repo).unwrap();
        let req_sym = CoverageGateRequest::for_repo(sym_repo);
        assert!(matches!(
            evaluate_coverage_gate(&req_sym),
            Err(GateError::Integrity(_) | GateError::Schema(SchemaError::SymlinkRejected { .. }))
        ));
    }
}

#[test]
fn review_cycle1_findings_5_6_7_8_10_regressions() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_synthetic_repo(&repo, false);
    let rev = "e".repeat(40);

    // Add a target that matches the #219 boundary `demo::sys_*` in core.hh!
    let tid_sys = "clang:3333333333333333333333333333333333333333333333333333333333333333";
    fs::write(
        repo.join("include/demo/core.hh"),
        "#pragma once\nnamespace demo {\ninline int add1(int x) { return x + 1; }\ninline int sys_call(int x) { return x; }\n}\n",
    )
    .unwrap();
    fs::write(
        repo.join("include/demo/core.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n//@ target demo::add1\n//@ status ready\n//@ bind {{\"id\":\"{TID_A}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/core.hh\",\"line\":3,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x + 1\n//@ throws false\n//@ modifies nothing\nint add1(int x);\n\n//@ target demo::sys_call\n//@ status ready\n//@ bind {{\"id\":\"{tid_sys}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/core.hh\",\"line\":4,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ requires x >= 0\n//@ ensures result >= 0\n//@ throws false\n//@ modifies nothing\nint sys_call(int x);\n"
        ),
    )
    .unwrap();

    let make_reports_with_sys = |sys_assumptions: Vec<String>| {
        let mut reports = make_full_6_profile_reports(&rev);
        for pr in &mut reports {
            pr.functions.push(ProfileReportTarget {
                target_id: tid_sys.to_string(),
                qualified_name: "demo::sys_call".to_string(),
                source_file: "include/demo/core.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Conditional,
                assumptions: sys_assumptions.clone(),
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: vec!["scheduler:fair".to_string()],
                }),
            });
        }
        reports
    };

    // --- Finding 6: real #219 boundary-matched target passes WITH ffi_demo_syscall and FAILS without it! ---
    let mut req_ok = CoverageGateRequest::for_repo(repo.clone());
    req_ok.declared_profiles = seastar_declared_profiles();
    req_ok.profile_reports = Some(make_reports_with_sys(vec!["ffi_demo_syscall".to_string()]));
    let rep_ok = evaluate_coverage_gate(&req_ok).unwrap();
    assert_eq!(rep_ok.exit_code, 1);
    assert_eq!(rep_ok.overall_verdict, ProofStatus::Unproved);
    assert_eq!(rep_ok.blockers.len(), 2);
    assert!(rep_ok.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert!(!rep_ok.whole_project_complete);

    // 6a. Omitting required assumption on boundary-matched target (empty rep.assumptions!) MUST fail closed!
    let mut req_no_assump = req_ok.clone();
    req_no_assump.profile_reports = Some(make_reports_with_sys(vec![]));
    let rep_no_assump = evaluate_coverage_gate(&req_no_assump).unwrap();
    assert_eq!(rep_no_assump.exit_code, 1);
    assert!(
        rep_no_assump
            .blockers
            .iter()
            .any(|b| b.code == "boundary/missing_required_assumption"),
        "expected missing_required_assumption blocker: {:?}",
        rep_no_assump.blockers
    );

    // Even an invalid explicit report replaces the generated audit only.
    let mut explicit = req_no_assump.clone();
    explicit.boundary_report = Some(Value::Null);
    let invalid = evaluate_coverage_gate(&explicit).unwrap();
    assert_eq!(invalid.profiles, rep_no_assump.profiles);
    assert!(invalid
        .blockers
        .iter()
        .any(|b| b.code == "boundary/invalid_report_type"));
    assert!(!invalid
        .blockers
        .iter()
        .any(|b| b.code == "boundary/missing_required_assumption"));

    // 6b. Spoofing qualified_name or source_file in profile_reports fails closed with Exit 2 (Integrity)!
    let mut spoofed = make_reports_with_sys(vec!["ffi_demo_syscall".to_string()]);
    spoofed[0].functions[2].qualified_name = "demo::innocent_fn".to_string();
    let mut req_spoof = req_ok.clone();
    req_spoof.profile_reports = Some(spoofed);
    assert!(matches!(
        evaluate_coverage_gate(&req_spoof),
        Err(GateError::Integrity(_))
    ));

    // --- Finding 5: unknown ProfileReportInput.status -> Exit 2; `inventoried` -> NEVER exit 0 ---
    let mut bad_status = make_reports_with_sys(vec!["ffi_demo_syscall".to_string()]);
    bad_status[0].status = "bogus-status".to_string();
    let mut req_bad_status = req_ok.clone();
    req_bad_status.profile_reports = Some(bad_status);
    assert!(matches!(
        evaluate_coverage_gate(&req_bad_status),
        Err(GateError::InvalidInput(_))
    ));

    let mut inv_status = make_reports_with_sys(vec!["ffi_demo_syscall".to_string()]);
    inv_status[0].status = "inventoried".to_string();
    let mut req_inv = req_ok.clone();
    req_inv.profile_reports = Some(inv_status);
    let rep_inv = evaluate_coverage_gate(&req_inv).unwrap();
    assert_eq!(rep_inv.exit_code, 1);
    assert!(!rep_inv.whole_project_complete);
    assert!(rep_inv
        .blockers
        .iter()
        .any(|b| b.code == "profile-not-checked"));

    // --- Finding 7: replay bundle strictness, ProofScope::Full, boundary_registry_sha256, pair requirement, cfg mismatch ---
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
    let sc_bundle_dir = tmp.path().join("sc-only-bundle");
    let sc_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: tmp.path().join("cache-sc"),
        bundle_out_dir: sc_bundle_dir.clone(),
        selected_sources: vec![
            "include/demo/core.hh".to_string(),
            "include/demo/consumer.hh".to_string(),
        ],
        include_dirs: vec!["include".to_string()],
        profiles: bundle_profiles.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::SourceContracts,
        toolchain: ToolchainIdentity {
            image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
            lock_file: "contracts/toolchain.lock".to_string(),
            lock_sha256: sha256_bytes(b"lock"),
            antt_kernel: "both".to_string(),
            allow_axioms: false,
            allow_holes: false,
            toolkit_digest: sha256_bytes(b"toolkit"),
        },
        source_revision: Some(rev.clone()),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    run_incremental_pass(&sc_cfg, default_source_contract_check).unwrap();

    // 7a. Only one bundle supplied alongside profile_reports -> InvalidInput (exit 2)
    let mut req_half = req_ok.clone();
    req_half.clean_reference_bundle = Some(sc_bundle_dir.clone());
    assert!(matches!(
        evaluate_coverage_gate(&req_half),
        Err(GateError::InvalidInput(_))
    ));

    // 7b. SourceContracts proof_scope bundle rejected for coverage gate -> Integrity (exit 2)
    let mut req_sc = req_ok.clone();
    req_sc.clean_reference_bundle = Some(sc_bundle_dir.clone());
    req_sc.incremental_bundle = Some(sc_bundle_dir);
    assert!(matches!(
        evaluate_coverage_gate(&req_sc),
        Err(GateError::Integrity(_))
    ));

    // --- Finding 8: top_level_source_dirty & budget_check without telemetry fails closed ---
    let mut req_dirty = req_ok.clone();
    req_dirty.top_level_source_dirty = true;
    let rep_dirty = evaluate_coverage_gate(&req_dirty).unwrap();
    assert_eq!(rep_dirty.exit_code, 1);
    assert!(rep_dirty
        .blockers
        .iter()
        .any(|b| b.code == "dirty-working-tree"));

    let mut req_no_telem = req_ok.clone();
    req_no_telem.budget_check = true;
    assert!(matches!(
        evaluate_coverage_gate(&req_no_telem),
        Err(GateError::InvalidInput(_))
    ));

    // --- Finding 10: PR CI handles sidecar syntax errors with exit 1 (not exit 2 crash), symlinked default registry, bad git ref ---
    let repo_ci = tmp.path().join("repo-ci");
    fs::create_dir_all(&repo_ci).unwrap();
    write_synthetic_repo(&repo_ci, false);
    // Corrupt sidecar syntax -> run_pr_ci MUST return Ok(PrCiReport) with exit_code == 1!
    fs::write(
        repo_ci.join("include/demo/core.hh.contracts.hpp"),
        "#pragma once\n//@ status proved\nint broken();\n",
    )
    .unwrap();
    let mut req_syntax = PrCiRequest::for_repo(repo_ci.clone());
    req_syntax.changed_files_override = Some(vec!["include/demo/core.hh".to_string()]);
    let rep_syntax = run_pr_ci(&req_syntax).unwrap();
    assert_eq!(rep_syntax.exit_code, 1);
    assert!(rep_syntax
        .findings
        .iter()
        .any(|f| f.rule_id == "syntax/parse-error"));

    // Symlinked default boundary registry MUST fail closed (NOT silently skipped)!
    #[cfg(unix)]
    {
        let repo_sym_reg = tmp.path().join("repo-sym-reg");
        fs::create_dir_all(&repo_sym_reg).unwrap();
        write_synthetic_repo(&repo_sym_reg, false);
        let outside_reg = tmp.path().join("outside-reg.toml");
        fs::copy(repo_sym_reg.join("contracts/boundaries.toml"), &outside_reg).unwrap();
        fs::remove_file(repo_sym_reg.join("contracts/boundaries.toml")).unwrap();
        symlink(&outside_reg, repo_sym_reg.join("contracts/boundaries.toml")).unwrap();
        let mut req_sym_ci = PrCiRequest::for_repo(repo_sym_reg);
        req_sym_ci.changed_files_override = Some(vec!["include/demo/core.hh".to_string()]);
        assert!(
            run_pr_ci(&req_sym_ci).is_err(),
            "symlinked default boundaries.toml must fail closed"
        );
    }

    // Real git repo: unresolvable --base fails closed; quoted/spaced filenames handled via -z
    let repo_git = tmp.path().join("repo-git-ci");
    fs::create_dir_all(&repo_git).unwrap();
    write_synthetic_repo(&repo_git, false);
    let git_run = |args: &[&str]| {
        let out = std::process::Command::new("git")
            .current_dir(&repo_git)
            .args(args)
            .env("GIT_AUTHOR_NAME", "T")
            .env("GIT_AUTHOR_EMAIL", "t@example.com")
            .env("GIT_COMMITTER_NAME", "T")
            .env("GIT_COMMITTER_EMAIL", "t@example.com")
            .output()
            .unwrap();
        assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    };
    git_run(&["init", "-q"]);
    git_run(&["add", "."]);
    git_run(&["commit", "-q", "-m", "init"]);

    // Unresolvable --base ref fails closed!
    let mut req_bad_ref = PrCiRequest::for_repo(repo_git.clone());
    req_bad_ref.base_ref = Some("nonexistent-ref-xyz".to_string());
    assert!(matches!(run_pr_ci(&req_bad_ref), Err(GateError::InvalidInput(_))));
}

#[test]
fn pr_ci_widens_transitively_diffs_boundaries_and_emits_sarif() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_synthetic_repo(&repo, false);

    // 1. Editing core.hh transitively widens to consumer.hh and passes cleanly!
    let mut req = PrCiRequest::for_repo(repo.clone());
    req.changed_files_override = Some(vec!["include/demo/core.hh".to_string()]);
    req.budget_check = true;
    req.cache_dir = Some(tmp.path().join("cache"));
    let rep = run_pr_ci(&req).unwrap();
    assert_eq!(rep.exit_code, 0, "findings: {:?}", rep.findings);
    assert_eq!(
        rep.widened_sources,
        vec![
            "include/demo/consumer.hh".to_string(),
            "include/demo/core.hh".to_string()
        ]
    );
    assert!(rep.budget_evaluation.as_ref().unwrap().passed);
    assert!(!rep.progress.discharged_by_safety);

    let cold = rep.incremental_telemetry.as_ref().unwrap();
    assert_eq!(cold.cache_hits, 0);
    assert!(cold.cache_misses > 0);
    let warm_report = run_pr_ci(&req).unwrap();
    let warm = warm_report.incremental_telemetry.as_ref().unwrap();
    assert_eq!(warm.cache_hits, cold.cache_misses);
    assert_eq!(warm.cache_misses, 0);
    assert_eq!(warm_report.exit_code, rep.exit_code);
    assert_eq!(warm_report.findings, rep.findings);
    assert!(warm_report.budget_evaluation.unwrap().passed);

    // Renderers including SARIF v2.1.0
    assert!(render_ci_human(&rep).contains("PASSED"));
    assert!(render_ci_markdown(&rep).contains("# Contracts PR CI Verification Report"));
    let _: Value = serde_json::from_str(&render_ci_json(&rep).unwrap()).unwrap();
    let sarif: Value = serde_json::from_str(&render_ci_sarif(&rep).unwrap()).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "contracts-ci");

    // 2. Hollowed boundary registry in HEAD vs base fails closed!
    let base_reg = tmp.path().join("base-boundaries.toml");
    fs::copy(repo.join("contracts/boundaries.toml"), &base_reg).unwrap();
    write_boundary_toml(&repo, "contracts/boundaries.toml", false); // dropped source!

    let mut req_bad_diff = PrCiRequest::for_repo(repo.clone());
    req_bad_diff.changed_files_override = Some(vec!["include/demo/core.hh".to_string()]);
    req_bad_diff.base_boundary_registry_path = Some(base_reg);
    let rep_bad = run_pr_ci(&req_bad_diff).unwrap();
    assert_eq!(rep_bad.exit_code, 1);
    assert!(!rep_bad.boundary_diff.as_ref().unwrap().passed());
    assert!(rep_bad
        .findings
        .iter()
        .any(|f| f.rule_id.starts_with("boundary-diff/")));
}

#[test]
fn projects_must_supply_their_own_profiles() {
    let root = TempDir::new().unwrap();
    let request = CoverageGateRequest::for_repo(root.path().to_owned());
    assert!(matches!(evaluate_coverage_gate(&request),
        Err(GateError::InvalidInput(message)) if message.contains("declared profile")));
}

#[test]
fn generic_rust_gate_requires_live_inventory_and_rejects_fixtures_and_omissions() {
    use contracts_frontend_rust::{
        summarize_profile, CargoArtifactRecord, CargoUnitProfile, CoverageDefinition,
        CoverageInvocation, CoveragePackageTarget, FrontendIdentity, ProfileCoverage,
        WorkspaceCoverageReport, COVERAGE_KIND, COVERAGE_SCHEMA_VERSION,
    };
    use contracts_incremental::{
        contracts_verify::{canonical_domain_target, emit_antt_project, VerificationDomain},
        run_targets_incremental_parallel, DirectTargetPassConfig,
    };
    use contracts_schema::ProfileConfig;

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("rust_demo");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn add1(x: u32) -> u32 { x.wrapping_add(1) }\npub fn add2(x: u32) -> u32 { add1(x).wrapping_add(1) }\n",
    )
    .unwrap();
    let boundary_toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo/rust-crate"

[scope]
policy_statement = "Rust demo boundary policy"

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler"
description = "Compiler boundary"

[[entries]]
id = "compiler/unverified-rustc"
category = "compiler_and_toolchain"
title = "Unverified optimizing rustc"
boundary_kind = "unverified-toolchain"
target_patterns = ["ordinary_rustc::*"]
rationale = "Optimizing rustc is unverified"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/lib.rs"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "rustc_translation"
category = "compiler_translation"
description = "rustc preserves checked source semantics"
discharge_path = "Checked M2 translation validation"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = false
note = "Safety never discharges progress"
"#;
    fs::create_dir_all(repo.join("contracts")).unwrap();
    fs::write(repo.join("contracts/boundaries.toml"), boundary_toml).unwrap();

    let rev = "c".repeat(40);
    let mut declared_profiles = BTreeMap::new();
    let mut bundle_profiles = BTreeMap::new();
    for (pid, mode) in [("rust-dev", "dev"), ("rust-release", "release")] {
        declared_profiles.insert(
            pid.to_string(),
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
        bundle_profiles.insert(
            pid.to_string(),
            json!({
                "profile_id": pid,
                "mode": mode,
                "cargo_profile": mode,
                "target_triple": "x86_64-unknown-linux-gnu",
                "features": [],
            }),
        );
    }

    let make_cov = |annotate_second: bool| -> WorkspaceCoverageReport {
        let mut profiles = Vec::new();
        for prof_id in ["dev", "release"] {
            let unit = format!("demo_crate-{prof_id}");
            let mut invocations = BTreeMap::new();
            invocations.insert(
                unit.clone(),
                CoverageInvocation {
                    crate_hash: "1122334455667788".to_string(),
                    crate_name: "demo_crate".to_string(),
                    target_triple: "x86_64-unknown-linux-gnu".to_string(),
                    pointer_width: 64,
                    opt_level: if prof_id == "dev" { "No" } else { "Aggressive" }.to_string(),
                    debug_assertions: prof_id == "dev",
                    overflow_checks: prof_id == "dev",
                    panic: "unwind".to_string(),
                    features: Vec::new(),
                    mir_stage: "mir_drops_elaborated_and_const_checked".to_string(),
                    rustc_args: vec!["--crate-name".into(), "demo_crate".into()],
                    inputs: BTreeMap::new(),
                    imports: BTreeMap::new(),
                    rlib_archive_sha256: None,
                },
            );
            let mut defs = BTreeMap::new();
            defs.insert(
                "1111-1".to_string(),
                CoverageDefinition {
                    source_file: "src/lib.rs".into(),
                    unit: unit.clone(),
                    name: "demo_crate::add1".to_string(),
                    kind: "Fn".to_string(),
                    stage: "body".to_string(),
                    visibility: Some("pub".to_string()),
                    implements: None,
                    expansion: Vec::new(),
                    uses: Vec::new(),
                    lowering_error: None,
                    annotation: Some("ready".to_string()),
                    outcome: "unproved".to_string(),
                    rlib_artifact_sha256: None,
                    boundaries: None,
                },
            );
            defs.insert(
                "1111-2".to_string(),
                CoverageDefinition {
                    source_file: "src/lib.rs".into(),
                    unit: unit.clone(),
                    name: "demo_crate::add2".to_string(),
                    kind: "Fn".to_string(),
                    stage: "body".to_string(),
                    visibility: Some("pub".to_string()),
                    implements: None,
                    expansion: Vec::new(),
                    uses: Vec::new(),
                    lowering_error: None,
                    annotation: if annotate_second {
                        Some("ready".to_string())
                    } else {
                        None
                    },
                    outcome: "unproved".to_string(),
                    rlib_artifact_sha256: None,
                    boundaries: None,
                },
            );
            let mut pc = ProfileCoverage {
                id: prof_id.to_string(),
                status: "inventoried".to_string(),
                command: vec!["cargo".into(), "build".into()],
                invocations,
                artifacts: vec![CargoArtifactRecord {
                    selected: true,
                    package_id: "path+<workspace>/demo-crate#0.1.0".to_string(),
                    crate_name: "demo_crate".to_string(),
                    kind: vec!["lib".to_string()],
                    features: Vec::new(),
                    profile: CargoUnitProfile {
                        name: prof_id.to_string(),
                        opt_level: if prof_id == "dev" { "0" } else { "3" }.to_string(),
                        debug_assertions: prof_id == "dev",
                        overflow_checks: prof_id == "dev",
                        extra: BTreeMap::new(),
                    },
                }],
                definitions: defs,
                instances: BTreeMap::new(),
                reexports: Vec::new(),
                declarations: BTreeMap::new(),
                unsafe_impls: Vec::new(),
                unit_graph: None,
                counts: BTreeMap::new(),
                roots: Vec::new(),
                reachable_nodes: 0,
                reachable_boundaries: 0,
                edges: 0,
            };
            let summary = summarize_profile(&pc).unwrap();
            pc.counts = summary.counts;
            pc.roots = summary.roots;
            pc.reachable_nodes = summary.reachable_nodes;
            pc.reachable_boundaries = summary.reachable_boundaries;
            pc.edges = summary.edges;
            profiles.push(pc);
        }
        let mut packages = BTreeMap::new();
        packages.insert(
            "demo_crate".to_string(),
            CoveragePackageTarget {
                package: "demo-crate".to_string(),
                version: "0.1.0".to_string(),
                kind: vec!["lib".to_string()],
                feature_map: BTreeMap::new(),
                manifest: "Cargo.toml".to_string(),
            },
        );
        let mut cov = WorkspaceCoverageReport {
            kind: COVERAGE_KIND.to_string(),
            schema_version: COVERAGE_SCHEMA_VERSION,
            source_revision: Some(rev.clone()),
            source_dirty: Some(false),
            cargo_inputs: BTreeMap::new(),
            compiler: "rustc 1.98.1".to_string(),
            frontend: FrontendIdentity {
                name: "rust-rustc-mir".to_string(),
                version: "1.0.0".to_string(),
                pinned_nightly: "nightly-2026-08-20".to_string(),
                files: BTreeMap::new(),
                fingerprint: sha256_bytes(b"frontend"),
            },
            packages,
            profiles,
            whole_driver: ProofStatus::Unproved,
            fingerprint: String::new(),
        };
        cov.fingerprint = cov.compute_fingerprint().unwrap();
        cov
    };

    let build_rust_bundles =
        |tag: &str, targets: &[contracts_incremental::contracts_verify::VerificationTarget], antt_lib_override: Option<String>, include_proof_inputs: bool| {
            let cache_dir = tmp.path().join(format!("cache_{tag}"));
            let clean_dir = tmp.path().join(format!("clean_{tag}"));
            let inc_dir = tmp.path().join(format!("inc_{tag}"));
            let mut cfg = DirectTargetPassConfig {
                repo_root: repo.clone(),
                cache_dir,
                bundle_out_dir: clean_dir.clone(),
                profiles: bundle_profiles.clone(),
                boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
                validate_boundary_paths: true,
                strategy: "modular".to_string(),
                proof_scope: ProofScope::Full,
                toolchain: ToolchainIdentity {
                    image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
                    lock_file: "environment/toolchain.lock.json".to_string(),
                    lock_sha256: sha256_bytes(b"lock"),
                    antt_kernel: "both".to_string(),
                    allow_axioms: false,
                    allow_holes: false,
                    toolkit_digest: sha256_bytes(b"toolkit"),
                },
                source_revision: Some(rev.clone()),
                source_dirty: false,
                progress_premises: DEFAULT_PROGRESS_PREMISES
                    .iter()
                    .map(|s| (*s).to_string())
                    .collect(),
            };
            let checker = |t: &contracts_incremental::contracts_verify::VerificationTarget,
                           closure: &contracts_incremental::TargetDependencyClosure,
                           key: &contracts_incremental::PreparedCacheKey| {
                let mut generated_inputs = BTreeMap::new();
                let rsha = sha256_bytes(format!("receipt:{}:{}", closure.profile_id, t.id).as_bytes());
                if include_proof_inputs {
                    let lib_sha = antt_lib_override.clone().unwrap_or_else(|| {
                        sha256_bytes(format!("prod-rust-antt:{}:{}", closure.profile_id, t.id).as_bytes())
                    });
                    generated_inputs.insert("antt_lib_sha256".to_string(), json!(lib_sha));
                    generated_inputs.insert("antt_receipt_sha256".to_string(), json!(rsha));
                }
                let mut checks = BTreeMap::new();
                checks.insert(
                    "source_to_model".to_string(),
                    CheckReceipt {
                        status: "checked".to_string(),
                        log_sha256: None,
                        selected_verdict: None,
                        retained_artifacts: None,
                    },
                );
                checks.insert(
                    "source_contract".to_string(),
                    CheckReceipt {
                        status: "checked".to_string(),
                        log_sha256: None,
                        selected_verdict: None,
                        retained_artifacts: None,
                    },
                );
                checks.insert(
                    "source_contract_kernel".to_string(),
                    CheckReceipt {
                        status: "checked".to_string(),
                        log_sha256: Some(rsha.clone()),
                        selected_verdict: None,
                        retained_artifacts: None,
                    },
                );
                let mut retained = BTreeMap::new();
                retained.insert("checked-artifacts/checked".to_string(), rsha.clone());
                retained.insert("checked-artifacts/checked.verdict".to_string(), rsha.clone());
                retained.insert(
                    "checked-artifacts/checked.theorem".to_string(),
                    key.inputs().theorem_digest.clone(),
                );
                checks.insert(
                    "ir_to_rattle_mir".to_string(),
                    CheckReceipt {
                        status: "checked".to_string(),
                        log_sha256: Some(rsha.clone()),
                        selected_verdict: Some("conditional".to_string()),
                        retained_artifacts: Some(retained),
                    },
                );
                checks.insert(
                    "backend_action_graph".to_string(),
                    CheckReceipt {
                        status: "checked".to_string(),
                        log_sha256: Some(rsha),
                        selected_verdict: Some("conditional".to_string()),
                        retained_artifacts: None,
                    },
                );
                Ok(TargetCheckOutput {
                    outcome: ProofStatus::Conditional,
                    checks,
                    obligations: BTreeMap::from([(format!("{}::scalar", t.id), "conditional".into())]),
                    generated_inputs,
                })
            };
            run_targets_incremental_parallel(&cfg, targets, 2, checker).unwrap();
            cfg.bundle_out_dir = inc_dir.clone();
            run_targets_incremental_parallel(&cfg, targets, 2, checker).unwrap();
            (clean_dir, inc_dir)
        };

    let make_target = |id: &str, qname: &str| {
        let mut t = canonical_domain_target(VerificationDomain::Scalar);
        t.id = id.to_string();
        t.qualified_name = qname.to_string();
        t.source_file = "src/lib.rs".to_string();
        t.annotation_status = AnnotationStatus::Ready;
        t
    };

    let both_targets = vec![
        make_target(
            &contracts_frontend_rust::rust_definition_id(
                "demo_crate",
                "1111-1",
                "demo_crate::add1",
            )
            .unwrap(),
            "demo_crate::add1",
        ),
        make_target(
            &contracts_frontend_rust::rust_definition_id(
                "demo_crate",
                "1111-2",
                "demo_crate::add2",
            )
            .unwrap(),
            "demo_crate::add2",
        ),
    ];
    let (clean_ok, inc_ok) = build_rust_bundles("ok", &both_targets, None, true);

    // 1. Positive: native Rust repo (zero C++ sidecars) with validated WorkspaceCoverageReport
    //    covering all 2 definitions and real non-fixture AnTT proof inputs passes cleanly.
    let mut req_ok = CoverageGateRequest::for_repo(repo.clone());
    req_ok.declared_profiles = declared_profiles.clone();
    req_ok.source_roots = vec!["src".to_string()];
    req_ok.clean_reference_bundle = Some(clean_ok.clone());
    req_ok.incremental_bundle = Some(inc_ok.clone());
    req_ok.rust_coverage_report = Some(make_cov(true));
    let rep_ok = evaluate_coverage_gate(&req_ok).unwrap();
    assert_eq!(rep_ok.exit_code, 1);
    assert_eq!(rep_ok.overall_verdict, ProofStatus::Unproved);
    assert_eq!(rep_ok.blockers.len(), 2);
    assert!(rep_ok.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert!(!rep_ok.whole_project_complete);
    assert_eq!(rep_ok.source_verdict, ProofStatus::Conditional);
    assert_eq!(rep_ok.annotation_readiness.total_targets, 2);
    assert_eq!(rep_ok.annotation_readiness.ready, 2);
    assert_eq!(rep_ok.annotation_readiness.pending, 0);

    let mut wrong_file = req_ok.clone();
    let mut inventory = make_cov(true);
    inventory.profiles[0]
        .definitions
        .get_mut("1111-1")
        .unwrap()
        .source_file = "src/other.rs".into();
    inventory.fingerprint = inventory.compute_fingerprint().unwrap();
    wrong_file.rust_coverage_report = Some(inventory);
    assert!(
        matches!(evaluate_coverage_gate(&wrong_file), Err(GateError::Integrity(msg)) if msg.contains("identity mismatch"))
    );

    // 2. Negative: omitting WorkspaceCoverageReport when `.rs` files exist MUST fail closed!
    let mut req_no_inv = req_ok.clone();
    req_no_inv.rust_coverage_report = None;
    let rep_no_inv = evaluate_coverage_gate(&req_no_inv).unwrap();
    assert_eq!(rep_no_inv.exit_code, 1);
    assert!(!rep_no_inv.whole_project_complete);
    assert!(rep_no_inv
        .blockers
        .iter()
        .any(|b| b.code == "missing-live-rust-inventory"));

    // 3. Negative: unannotated Rust definition in WorkspaceCoverageReport MUST fail closed!
    let mut req_unann = req_ok.clone();
    req_unann.rust_coverage_report = Some(make_cov(false));
    let rep_unann = evaluate_coverage_gate(&req_unann).unwrap();
    assert_eq!(rep_unann.exit_code, 1);
    assert!(!rep_unann.whole_project_complete);
    assert_eq!(rep_unann.annotation_readiness.pending, 1);
    assert!(rep_unann
        .blockers
        .iter()
        .any(|b| b.code == "pending-annotations"));

    // 4. Negative: omitting 1 live Rust definition from bundles MUST fail closed!
    let (clean_sub, inc_sub) = build_rust_bundles("subset", &both_targets[..1], None, true);
    let mut req_sub = req_ok.clone();
    req_sub.clean_reference_bundle = Some(clean_sub);
    req_sub.incremental_bundle = Some(inc_sub);
    let rep_sub = evaluate_coverage_gate(&req_sub).unwrap();
    assert_eq!(rep_sub.exit_code, 1);
    assert!(!rep_sub.whole_project_complete);
    assert!(rep_sub
        .blockers
        .iter()
        .any(|b| b.code == "unchecked-covered-target"));

    // An unrelated ID with the exact live display path is still unrelated.
    let mut renamed = both_targets.clone();
    renamed[1].id = "rustc:other_definition".to_string();
    let (clean_other, inc_other) = build_rust_bundles("same_name", &renamed, None, true);
    let mut req_other = req_ok.clone();
    req_other.clean_reference_bundle = Some(clean_other);
    req_other.incremental_bundle = Some(inc_other);
    let rep_other = evaluate_coverage_gate(&req_other).unwrap();
    for code in [
        "unchecked-covered-target",
        "unknown-target-not-in-live-inventory",
    ] {
        assert!(rep_other.blockers.iter().any(|b| b.code == code), "{code}");
    }

    // 5. Negative: synthetic target ID absent from live Rust inventory MUST fail closed!
    let mut with_fake = both_targets.clone();
    with_fake.push(make_target("demo:antt:FakeModel", "demo_crate::fake_model"));
    let (clean_fake, inc_fake) = build_rust_bundles("fake_id", &with_fake, None, true);
    let mut req_fake = req_ok.clone();
    req_fake.clean_reference_bundle = Some(clean_fake);
    req_fake.incremental_bundle = Some(inc_fake);
    let rep_fake = evaluate_coverage_gate(&req_fake).unwrap();
    assert_eq!(rep_fake.exit_code, 1);
    assert!(!rep_fake.whole_project_complete);
    assert!(rep_fake
        .blockers
        .iter()
        .any(|b| b.code == "unknown-target-not-in-live-inventory"));

    // 6. Negative: canonical VerificationDomain fixture digest in a Rust bundle MUST fail closed!
    let fixture_proj = emit_antt_project(&canonical_domain_target(VerificationDomain::Scalar)).unwrap();
    let fixture_sha = sha256_bytes(fixture_proj.files["src/Lib.antt"].as_bytes());
    let (clean_fix, inc_fix) = build_rust_bundles("fixture", &both_targets, Some(fixture_sha), true);
    let mut req_fix = req_ok.clone();
    req_fix.clean_reference_bundle = Some(clean_fix);
    req_fix.incremental_bundle = Some(inc_fix);
    let rep_fix = evaluate_coverage_gate(&req_fix).unwrap();
    assert_eq!(rep_fix.exit_code, 1);
    assert!(!rep_fix.whole_project_complete);
    assert!(rep_fix
        .blockers
        .iter()
        .any(|b| b.code == "domain-fixture-as-proof"));

    // 7. Negative: missing antt_lib_sha256 / antt_receipt_sha256 in a Rust bundle MUST fail closed!
    let (clean_miss, inc_miss) = build_rust_bundles("missing_in", &both_targets, None, false);
    let mut req_miss = req_ok.clone();
    req_miss.clean_reference_bundle = Some(clean_miss);
    req_miss.incremental_bundle = Some(inc_miss);
    let rep_miss = evaluate_coverage_gate(&req_miss).unwrap();
    assert_eq!(rep_miss.exit_code, 1);
    assert!(!rep_miss.whole_project_complete);
    assert!(rep_miss
        .blockers
        .iter()
        .any(|b| b.code == "missing-antt-proof-input"));
}

#[test]
fn gate_discharges_declaration_verdicts_and_rejects_forged_fixtures_and_unsupported() {
    use contracts_incremental::{
        compute_profile_dependencies_from_pinned,
        contracts_verify::{canonical_domain_target, emit_antt_project, VerificationDomain},
        obligations::{Catalog, DeclarationKind, DeclarationWitness, Evidence, Fact, Kind},
        parse_and_pin_selected_sources, run_incremental_pass, IncrementalPassConfig, ProofScope,
        ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
    };
    use contracts_schema::ProfileConfig;

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("decl_gate_repo");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join("contracts")).unwrap();

    let boundary_toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo/decl-gate"

[scope]
policy_statement = "Declaration gate policy; progress.discharged_by_safety is always false."

[[categories]]
id = "ffi"
title = "FFI"
description = "External FFI boundaries"

[[entries]]
id = "ffi/c-ares"
category = "ffi"
title = "c-ares external library"
boundary_kind = "external-trusted-component"
target_patterns = ["demo::ffi::ares_*"]
rationale = "External c-ares library lies outside first-party source verification."
strongest_achievable_guarantee = "Assumed boundary under explicit ABI contract."
allowed_verdicts = ["conditional", "assumed-boundary", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/api.hh"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "c_ares_ffi_abi_contract"
category = "external_ffi_abi"
description = "Pinned c-ares obeys C ABI."
discharge_path = "Verify external c-ares binary."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "FFI boundary safety never discharges liveness."
"#;
    fs::write(repo.join("contracts/boundaries.toml"), boundary_toml).unwrap();
    fs::write(
        repo.join("include/demo/api.hh"),
        "#pragma once\nnamespace demo {\nstruct nc { nc(const nc&) = delete; };\nstruct iface { virtual void run() = 0; };\nnamespace ffi { extern \"C\" int ares_init(); }\n}\n",
    )
    .unwrap();

    let tid_del = format!("clang:{}", "a".repeat(64));
    let tid_pv = format!("clang:{}", "b".repeat(64));
    let tid_ext = format!("clang:{}", "c".repeat(64));
    let sidecar = format!(
        "#pragma once\n\n\
//@ target demo::nc::nc\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_del}\",\"canonical_signature\":\"void (const nc &)\",\"owner\":{{\"file\":\"include/demo/api.hh\",\"line\":3,\"column\":13,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
void nc_del();\n\n\
//@ target demo::iface::run\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_pv}\",\"canonical_signature\":\"void ()\",\"owner\":{{\"file\":\"include/demo/api.hh\",\"line\":4,\"column\":29,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
void iface_run();\n\n\
//@ target demo::ffi::ares_init\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_ext}\",\"canonical_signature\":\"int ()\",\"owner\":{{\"file\":\"include/demo/api.hh\",\"line\":5,\"column\":32,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
int ares_init();\n"
    );
    fs::write(repo.join("include/demo/api.hh.contracts.hpp"), sidecar).unwrap();

    let rev = "d".repeat(40);
    let pid = "c++23-dev".to_string();
    let mut declared_profiles = BTreeMap::new();
    declared_profiles.insert(
        pid.clone(),
        ProfileConfig {
            std: Some("c++23".to_string()),
            mode: Some("dev".to_string()),
            compile_commands: None,
            target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
            features: Vec::new(),
            cargo_profile: None,
            cfgs: Vec::new(),
            rustflags: Vec::new(),
        },
    );
    let mut bundle_profiles = BTreeMap::new();
    bundle_profiles.insert(
        pid.clone(),
        json!({
            "profile_id": pid,
            "std": "c++23",
            "mode": "dev",
            "target_triple": "x86_64-unknown-linux-gnu",
        }),
    );

    let selected = vec!["include/demo/api.hh".to_string()];
    let include_dirs = vec!["include".to_string()];
    let pinned = parse_and_pin_selected_sources(&repo, &selected, &include_dirs).unwrap();
    let graphs = compute_profile_dependencies_from_pinned(
        &pinned,
        std::slice::from_ref(&pid),
        &BTreeSet::new(),
    )
    .unwrap();
    let graph = &graphs[&pid];

    let build_pair = |label: &str, antt_lib_sha: String| -> (std::path::PathBuf, std::path::PathBuf) {
        let antt_receipt_sha = sha256_bytes(format!("receipt:{label}").as_bytes());
        let decl_receipt_sha = sha256_bytes(format!("ast-batch:{label}").as_bytes());
        let mut entries = Vec::new();
        let mut witnesses = Vec::new();
        for (tid, kind, claim) in [
            (&tid_del, DeclarationKind::Deleted, "decl-kind:deleted"),
            (&tid_pv, DeclarationKind::PureVirtual, "decl-kind:pure-virtual"),
            (
                &tid_ext,
                DeclarationKind::ExternBoundary,
                "decl-kind:extern-boundary",
            ),
        ] {
            let c = &graph.targets[tid];
            let ast_sha = sha256_bytes(format!("ast:{tid}").as_bytes());
            entries.push(Evidence {
                profile_id: pid.clone(),
                target_id: c.target_id.clone(),
                qualified_name: c.qualified_name.clone(),
                source_file: c.source_relpath.clone(),
                source_sha256: c.source_sha256.clone(),
                sidecar_sha256: c.sidecar_sha256.clone(),
                block_sha256: c.block_sha256.clone(),
                facts: BTreeMap::from([(
                    Kind::Declaration,
                    Fact {
                        receipt_sha256: decl_receipt_sha.clone(),
                        claims: BTreeSet::from([claim.into(), format!("ast-sha256:{ast_sha}")]),
                        premises: BTreeSet::new(),
                    },
                )]),
            });
            witnesses.push(DeclarationWitness {
                profile_id: pid.clone(),
                target_id: c.target_id.clone(),
                decl_kind: kind,
                ast_body_sha256: ast_sha,
                block_sha256: c.block_sha256.clone(),
                antt_lib_sha256: antt_lib_sha.clone(),
                antt_receipt_sha256: antt_receipt_sha.clone(),
            });
        }
        let mut catalog = Catalog::new(entries).unwrap();
        for w in witnesses {
            catalog.add_declaration_witness(w).unwrap();
        }
        let cache = tmp.path().join(format!("cache_{label}"));
        let clean = tmp.path().join(format!("clean_{label}"));
        let warm = tmp.path().join(format!("warm_{label}"));
        let cfg = IncrementalPassConfig {
            repo_root: repo.clone(),
            contracts_dir: None,
            cache_dir: cache,
            bundle_out_dir: clean.clone(),
            selected_sources: selected.clone(),
            include_dirs: include_dirs.clone(),
            profiles: bundle_profiles.clone(),
            boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
            validate_boundary_paths: true,
            strategy: "modular".to_string(),
            proof_scope: ProofScope::Full,
            toolchain: ToolchainIdentity {
                image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
                lock_file: "contracts/toolchain.lock".to_string(),
                lock_sha256: sha256_bytes(b"decl-gate-lock"),
                antt_kernel: "both".to_string(),
                allow_axioms: false,
                allow_holes: false,
                toolkit_digest: sha256_bytes(b"decl-gate-toolkit"),
            },
            source_revision: Some(rev.clone()),
            source_dirty: false,
            progress_premises: DEFAULT_PROGRESS_PREMISES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            incomplete_closure_targets: BTreeSet::new(),
        };
        let c_res = run_incremental_pass(&cfg, |c, k| catalog.check(c, k)).unwrap();
        assert_eq!(c_res.stored_entries, 3);
        let mut w_cfg = cfg;
        w_cfg.bundle_out_dir = warm.clone();
        let w_res = run_incremental_pass(&w_cfg, |c, k| catalog.check(c, k)).unwrap();
        assert_eq!(w_res.cache_hits, 3);
        (clean, warm)
    };

    // 1. Positive: NonCallable + InterfaceContract + #219-backed AssumedBoundary pass source checks
    //    with a conditional source verdict and missing expectation evidence.
    let (clean_ok, warm_ok) = build_pair(
        "ok",
        sha256_bytes(b"-- genuine production declaration hygiene Lib.antt\n"),
    );
    let mut req = CoverageGateRequest::for_repo(repo.clone());
    req.declared_profiles = declared_profiles.clone();
    req.source_roots = vec!["include".to_string()];
    req.clean_reference_bundle = Some(clean_ok);
    req.incremental_bundle = Some(warm_ok);
    let rep = evaluate_coverage_gate(&req).unwrap();
    assert_eq!(rep.exit_code, 1);
    assert_eq!(rep.overall_verdict, ProofStatus::Unproved);
    assert_eq!(rep.blockers.len(), 2);
    assert!(rep.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert!(!rep.whole_project_complete);
    assert_eq!(rep.source_verdict, ProofStatus::Conditional);
    assert!(!rep.unconditional_proved);
    assert_eq!(rep.profiles[0].checked_targets, 3);
    assert_eq!(rep.profiles[0].verdict_counts.get("non-callable"), Some(&1));
    assert_eq!(
        rep.profiles[0].verdict_counts.get("interface-contract"),
        Some(&1)
    );
    assert_eq!(
        rep.profiles[0].verdict_counts.get("assumed-boundary"),
        Some(&1)
    );

    // 2. Negative: Forging declaration verdicts with a canonical domain fixture digest fails closed!
    let fixture_proj = emit_antt_project(&canonical_domain_target(VerificationDomain::Scalar)).unwrap();
    let fixture_sha = sha256_bytes(fixture_proj.files["src/Lib.antt"].as_bytes());
    let (clean_fix, warm_fix) = build_pair("fixture", fixture_sha);
    let mut req_fix = req.clone();
    req_fix.clean_reference_bundle = Some(clean_fix);
    req_fix.incremental_bundle = Some(warm_fix);
    let rep_fix = evaluate_coverage_gate(&req_fix).unwrap();
    assert_eq!(rep_fix.exit_code, 1);
    assert!(!rep_fix.whole_project_complete);
    assert!(rep_fix
        .blockers
        .iter()
        .any(|b| b.code == "domain-fixture-as-proof"));

    // 3. Negative: Unsupported ALWAYS blocks whole_project_complete!
    let mut req_unsup = CoverageGateRequest::for_repo(repo.clone());
    req_unsup.declared_profiles = declared_profiles;
    req_unsup.source_roots = vec!["include".to_string()];
    req_unsup.profile_reports = Some(vec![ProfileReportInput {
        id: pid.clone(),
        status: "checked".to_string(),
        std: Some("c++23".to_string()),
        mode: Some("dev".to_string()),
        configuration: Some(bundle_profiles[&pid].clone()),
        configuration_fingerprint: Some(canonical_json_sha256(&bundle_profiles[&pid]).unwrap()),
        source_revision: Some(rev),
        source_dirty: false,
        unobserved_source_files: Vec::new(),
        functions: vec![
            ProfileReportTarget {
                target_id: tid_del,
                qualified_name: "demo::nc::nc".to_string(),
                source_file: "include/demo/api.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::NonCallable,
                assumptions: Vec::new(),
                progress: None,
            },
            ProfileReportTarget {
                target_id: tid_pv,
                qualified_name: "demo::iface::run".to_string(),
                source_file: "include/demo/api.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Unsupported,
                assumptions: Vec::new(),
                progress: None,
            },
            ProfileReportTarget {
                target_id: tid_ext,
                qualified_name: "demo::ffi::ares_init".to_string(),
                source_file: "include/demo/api.hh".to_string(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::AssumedBoundary,
                assumptions: vec!["c_ares_ffi_abi_contract".to_string()],
                progress: None,
            },
        ],
    }]);
    let rep_unsup = evaluate_coverage_gate(&req_unsup).unwrap();
    assert_eq!(rep_unsup.exit_code, 1);
    assert!(!rep_unsup.whole_project_complete);
    assert_eq!(rep_unsup.overall_verdict, ProofStatus::Unsupported);
    assert!(rep_unsup
        .blockers
        .iter()
        .any(|b| b.code == "proof-not-passing"));
}

#[test]
fn ws0_per_target_proved_vs_conditional_and_tcb_vs_premises_honesty_controls() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("ws0_repo");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join("src/net")).unwrap();
    fs::create_dir_all(repo.join("contracts")).unwrap();

    fs::write(
        repo.join("include/demo/pure.hh"),
        "namespace demo { inline int add(int a, int b) { return a + b; } }\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/net/tls.cc"),
        "namespace demo::net { int tls_handshake(int fd) { return fd; } }\n",
    )
    .unwrap();

    let tid_pure = "clang:1111111111111111111111111111111111111111111111111111111111111111";
    let tid_tls = "clang:2222222222222222222222222222222222222222222222222222222222222222";

    fs::write(
        repo.join("include/demo/pure.hh.contracts.hpp"),
        format!(
            "#pragma once\n\
//@ target demo::add\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_pure}\",\"canonical_signature\":\"int (int, int)\",\"owner\":{{\"file\":\"include/demo/pure.hh\",\"line\":1,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ ensures result == a + b\n\
//@ throws false\n\
int add(int a, int b);\n"
        ),
    )
    .unwrap();
    fs::write(
        repo.join("src/net/tls.cc.contracts.hpp"),
        format!(
            "#pragma once\n\
//@ target demo::net::tls_handshake\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_tls}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"src/net/tls.cc\",\"line\":1,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ ensures result == fd\n\
//@ throws false\n\
int tls_handshake(int fd);\n"
        ),
    )
    .unwrap();

    // Registry with 1 unverified-tcb (ffi/openssl) and 1 specification-premise (environment/silent-peer)
    fs::write(
        repo.join("contracts/boundaries.toml"),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "demo/ws0"

[scope]
policy_statement = "Separates unverified-tcb from specification-premise; progress.discharged_by_safety is always false."

[[categories]]
id = "ffi"
title = "FFI"
description = "External FFI"

[[categories]]
id = "impossibility"
title = "Specification premises"
description = "Domain and liveness premises"

[[entries]]
id = "environment/silent-peer"
category = "impossibility"
title = "Silent remote peer"
boundary_kind = "impossible-unconditional-guarantee"
boundary_class = "specification-premise"
target_patterns = ["demo::net::peer_recv*"]
rationale = "Remote peer response is a protocol premise."
strongest_achievable_guarantee = "Conditional on peer response."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/net/tls.cc"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "peer_responds"
category = "peer_network_liveness"
description = "Remote peer responds or disconnects."
discharge_path = "Protocol timeout."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges peer liveness."

[[entries]]
id = "ffi/openssl"
category = "ffi"
title = "OpenSSL library"
boundary_kind = "external-trusted-component"
boundary_class = "unverified-tcb"
target_patterns = ["demo::net::tls_*"]
rationale = "External OpenSSL binary is unverified."
strongest_achievable_guarantee = "Conditional on OpenSSL ABI."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/net/tls.cc"
generated = false
scope = "whole-file"

[[entries.required_assumptions]]
id = "openssl_abi"
category = "external_ffi_abi"
description = "OpenSSL obeys C ABI."
discharge_path = "Verify OpenSSL."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "TLS safety never discharges handshake liveness."
"#,
    )
    .unwrap();

    let pid = "c++23-dev".to_string();
    let mut declared = BTreeMap::new();
    declared.insert(
        pid.clone(),
        contracts_schema::ProfileConfig {
            std: Some("c++23".to_string()),
            mode: Some("dev".to_string()),
            compile_commands: None,
            target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
            features: Vec::new(),
            cargo_profile: None,
            cfgs: Vec::new(),
            rustflags: Vec::new(),
        },
    );
    let cfg_val = json!({"profile_id": pid, "std": "c++23", "mode": "dev"});
    let cfg_fp = canonical_json_sha256(&cfg_val).unwrap();
    let rev = "a".repeat(40);

    // 1. Positive control: pure self-contained target (`demo::add`) gets per-target `Proved`
    //    (`proved_pure_targets == 1`), TCB target (`demo::net::tls_handshake`) stays `Conditional`
    //    (`conditional_tcb_targets == 1`), and whole-repo `unconditional_proved` stays `false`
    //    because `unverified_tcb_boundaries == 1 > 0`.
    let make_req = |tls_status: ProofStatus, tls_assumps: Vec<String>| {
        let mut req = CoverageGateRequest::for_repo(repo.clone());
        req.declared_profiles = declared.clone();
        req.source_roots = vec!["include".to_string(), "src".to_string()];
        req.profile_reports = Some(vec![ProfileReportInput {
            id: pid.clone(),
            status: "checked".to_string(),
            std: Some("c++23".to_string()),
            mode: Some("dev".to_string()),
            configuration: Some(cfg_val.clone()),
            configuration_fingerprint: Some(cfg_fp.clone()),
            source_revision: Some(rev.clone()),
            source_dirty: false,
            unobserved_source_files: Vec::new(),
            functions: vec![
                ProfileReportTarget {
                    target_id: tid_pure.to_string(),
                    qualified_name: "demo::add".to_string(),
                    source_file: "include/demo/pure.hh".to_string(),
                    annotation_status: AnnotationStatus::Ready,
                    proof_status: ProofStatus::Proved,
                    assumptions: Vec::new(),
                    progress: Some(ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: Vec::new(),
                    }),
                },
                ProfileReportTarget {
                    target_id: tid_tls.to_string(),
                    qualified_name: "demo::net::tls_handshake".to_string(),
                    source_file: "src/net/tls.cc".to_string(),
                    annotation_status: AnnotationStatus::Ready,
                    proof_status: tls_status,
                    assumptions: tls_assumps,
                    progress: Some(ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: vec!["peer_responds".to_string()],
                    }),
                },
            ],
        }]);
        req
    };

    let rep = evaluate_coverage_gate(&make_req(
        ProofStatus::Conditional,
        vec!["openssl_abi".to_string()],
    ))
    .unwrap();
    assert_eq!(rep.exit_code, 1);
    assert_eq!(rep.overall_verdict, ProofStatus::Unproved);
    assert_eq!(rep.blockers.len(), 2);
    assert!(rep.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert_eq!(rep.proved_pure_targets, 1);
    assert_eq!(rep.conditional_tcb_targets, 1);
    assert_eq!(rep.profiles[0].proved_pure_targets, 1);
    assert_eq!(rep.profiles[0].conditional_tcb_targets, 1);
    assert_eq!(rep.boundary_audit.entry_count, 2);
    assert_eq!(rep.boundary_audit.unverified_tcb_boundaries, 1);
    assert_eq!(rep.boundary_audit.specification_premises, 1);
    assert_eq!(rep.source_verdict, ProofStatus::Conditional);
    assert!(!rep.unconditional_proved);
    assert!(!rep.whole_project_complete);

    // 2. Negative control: target matching `unverified-tcb` trying to claim `Proved` fails closed!
    let rep_forged = evaluate_coverage_gate(&make_req(ProofStatus::Proved, Vec::new())).unwrap();
    assert_eq!(rep_forged.exit_code, 1);
    assert!(!rep_forged.whole_project_complete);
    assert!(!rep_forged.unconditional_proved);
    assert_eq!(rep_forged.proved_pure_targets, 1); // Only demo::add, NEVER the TCB target
    assert!(rep_forged
        .blockers
        .iter()
        .any(|b| b.code == "unverified-tcb-proved-promotion"));

    // 3. Negative control: claiming `claimed_verdict = Proved` while `unverified_tcb_boundaries > 0` fails closed!
    let mut req_claim = make_req(ProofStatus::Conditional, vec!["openssl_abi".to_string()]);
    req_claim.claimed_verdict = Some(ProofStatus::Proved);
    let rep_claim = evaluate_coverage_gate(&req_claim).unwrap();
    assert_eq!(rep_claim.exit_code, 1);
    assert!(!rep_claim.unconditional_proved);
    assert!(rep_claim
        .blockers
        .iter()
        .any(|b| b.code == "unconditional-proved-forbidden"));

    // 4. Positive control: repo with ONLY `specification-premise` entries (0 `unverified-tcb`)
    //    and pure self-contained targets proves source obligations only.
    let pure_repo = tmp.path().join("ws0_pure_only");
    fs::create_dir_all(pure_repo.join("include/demo")).unwrap();
    fs::create_dir_all(pure_repo.join("contracts")).unwrap();
    fs::copy(
        repo.join("include/demo/pure.hh"),
        pure_repo.join("include/demo/pure.hh"),
    )
    .unwrap();
    fs::copy(
        repo.join("include/demo/pure.hh.contracts.hpp"),
        pure_repo.join("include/demo/pure.hh.contracts.hpp"),
    )
    .unwrap();
    fs::write(
        pure_repo.join("contracts/boundaries.toml"),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "demo/ws0-pure"

[scope]
policy_statement = "Only unused specification premises; 0 unverified-tcb entries."

[[categories]]
id = "impossibility"
title = "Specification premises"
description = "Domain and liveness premises"

[[entries]]
id = "environment/silent-peer"
category = "impossibility"
title = "Silent remote peer"
boundary_kind = "impossible-unconditional-guarantee"
boundary_class = "specification-premise"
target_patterns = ["demo::net::peer_recv*"]
rationale = "Remote peer response is a protocol premise."
strongest_achievable_guarantee = "Conditional on peer response."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/pure.hh"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "peer_responds"
category = "peer_network_liveness"
description = "Remote peer responds or disconnects."
discharge_path = "Protocol timeout."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges peer liveness."
"#,
    )
    .unwrap();

    let mut req_pure = CoverageGateRequest::for_repo(pure_repo);
    req_pure.declared_profiles = declared;
    req_pure.source_roots = vec!["include".to_string()];
    req_pure.profile_reports = Some(vec![ProfileReportInput {
        id: pid,
        status: "checked".to_string(),
        std: Some("c++23".to_string()),
        mode: Some("dev".to_string()),
        configuration: Some(cfg_val),
        configuration_fingerprint: Some(cfg_fp),
        source_revision: Some(rev),
        source_dirty: false,
        unobserved_source_files: Vec::new(),
        functions: vec![ProfileReportTarget {
            target_id: tid_pure.to_string(),
            qualified_name: "demo::add".to_string(),
            source_file: "include/demo/pure.hh".to_string(),
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Proved,
            assumptions: Vec::new(),
            progress: Some(ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            }),
        }],
    }]);
    let rep_pure = evaluate_coverage_gate(&req_pure).unwrap();
    assert_eq!(rep_pure.exit_code, 1);
    assert_eq!(rep_pure.overall_verdict, ProofStatus::Unproved);
    assert_eq!(rep_pure.blockers.len(), 2);
    assert!(rep_pure.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));
    assert_eq!(rep_pure.boundary_audit.unverified_tcb_boundaries, 0);
    assert_eq!(rep_pure.boundary_audit.specification_premises, 1);
    assert_eq!(rep_pure.proved_pure_targets, 1);
    assert_eq!(rep_pure.conditional_tcb_targets, 0);
    assert_eq!(rep_pure.source_verdict, ProofStatus::Proved);
    assert!(!rep_pure.unconditional_proved);

    // 5. Negative control: when a profile-wide `unverified-tcb` compiler boundary matches
    //    `demo::add`, it MUST stay `Conditional` and fails closed if it claims `Proved`!
    let compiler_tcb_repo = tmp.path().join("ws0_compiler_tcb");
    fs::create_dir_all(compiler_tcb_repo.join("include/demo")).unwrap();
    fs::create_dir_all(compiler_tcb_repo.join("contracts")).unwrap();
    fs::copy(
        repo.join("include/demo/pure.hh"),
        compiler_tcb_repo.join("include/demo/pure.hh"),
    )
    .unwrap();
    fs::copy(
        repo.join("include/demo/pure.hh.contracts.hpp"),
        compiler_tcb_repo.join("include/demo/pure.hh.contracts.hpp"),
    )
    .unwrap();
    fs::write(
        compiler_tcb_repo.join("contracts/boundaries.toml"),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "demo/ws0-compiler"

[scope]
policy_statement = "Profile-wide unverified compiler boundary matches all demo targets."

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler"
description = "Unverified optimizing compiler"

[[entries]]
id = "compiler/unverified-o2"
category = "compiler_and_toolchain"
title = "Unverified optimizing compiler"
boundary_kind = "unverified-toolchain"
boundary_class = "unverified-tcb"
target_patterns = ["demo::*"]
rationale = "Unverified optimizing compiler applies to every target in this profile."
strongest_achievable_guarantee = "Conditional on compiler translation."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/pure.hh"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "compiler_translation_ok"
category = "compiler_translation"
description = "Compiler preserves source semantics."
discharge_path = "Checked M2 preservation."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = false
note = "Safety never discharges progress."
"#,
    )
    .unwrap();
    let mut req_compiler = req_pure;
    req_compiler.repo_root = compiler_tcb_repo;
    let rep_compiler_forged = evaluate_coverage_gate(&req_compiler).unwrap();
    assert_eq!(rep_compiler_forged.exit_code, 1);
    assert_eq!(rep_compiler_forged.proved_pure_targets, 0);
    assert!(!rep_compiler_forged.unconditional_proved);
    assert!(rep_compiler_forged
        .blockers
        .iter()
        .any(|b| b.code == "unverified-tcb-proved-promotion"));
}

#[test]
fn pr_ci_persists_default_cache_across_invocations_and_honors_no_cache() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_synthetic_repo(&repo, false);

    // Leave cache_dir = None (same as default CLI invocation): first pass is cold,
    // second pass MUST reuse the persistent repo-keyed cache without dirtying `repo`.
    let mut req = PrCiRequest::for_repo(repo.clone());
    req.changed_files_override = Some(vec!["include/demo/core.hh".to_string()]);
    assert!(req.cache_dir.is_none());
    assert!(!req.no_cache);

    let cold_report = run_pr_ci(&req).unwrap();
    assert_eq!(cold_report.exit_code, 0, "findings: {:?}", cold_report.findings);
    let cold = cold_report.incremental_telemetry.as_ref().unwrap();
    assert_eq!(cold.cache_hits, 0);
    assert!(cold.cache_misses > 0);

    // Repo root must remain untouched (no cache artifacts created inside repo_root).
    assert!(!repo.join("cache").exists());
    assert!(!repo.join(".contracts-cache").exists());

    let warm_report = run_pr_ci(&req).unwrap();
    assert_eq!(warm_report.exit_code, 0, "findings: {:?}", warm_report.findings);
    let warm = warm_report.incremental_telemetry.as_ref().unwrap();
    assert_eq!(warm.cache_hits, cold.cache_misses);
    assert_eq!(warm.cache_misses, 0);

    // Explicit `no_cache = true` must bypass persistent cache reuse.
    let mut no_cache_req = req.clone();
    no_cache_req.no_cache = true;
    let isolated_report = run_pr_ci(&no_cache_req).unwrap();
    let isolated = isolated_report.incremental_telemetry.as_ref().unwrap();
    assert_eq!(isolated.cache_hits, 0);
    assert_eq!(isolated.cache_misses, cold.cache_misses);
}

#[test]
fn gate_enforces_deny_unwind_in_public_api_max_unwind_and_deny_anti_masking() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_synthetic_repo(&repo, false);

    let mut base_req = CoverageGateRequest::for_repo(repo.clone());
    base_req.declared_profiles = BTreeMap::from([(
        "c++23-dev".into(),
        contracts_schema::ProfileConfig {
            std: Some("c++23".into()),
            mode: Some("dev".into()),
            compile_commands: None,
            target_triple: Some("x86_64-unknown-linux-gnu".into()),
            features: Vec::new(),
            cargo_profile: None,
            cfgs: Vec::new(),
            rustflags: Vec::new(),
        },
    )]);
    base_req.require_canonical_boundaries = false;
    base_req.profile_reports = Some(vec![ProfileReportInput {
        id: "c++23-dev".into(),
        status: "checked".into(),
        std: Some("c++23".into()),
        mode: Some("dev".into()),
        configuration: Some(json!({"profile_id": "c++23-dev", "std": "c++23", "mode": "dev"})),
        configuration_fingerprint: None,
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        unobserved_source_files: Vec::new(),
        functions: vec![
            ProfileReportTarget {
                target_id: TID_A.into(),
                qualified_name: "demo::add1".into(),
                source_file: "include/demo/core.hh".into(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Conditional,
                assumptions: vec![
                    "mir-exits-unwind-cleanup-only".into(),
                    "public-api-unwind-cleanup-only".into(),
                    "anti-masking-warning".into(),
                ],
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }),
            },
            ProfileReportTarget {
                target_id: TID_B.into(),
                qualified_name: "demo::add2".into(),
                source_file: "include/demo/consumer.hh".into(),
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Conditional,
                assumptions: vec!["ffi_demo_syscall".into()],
                progress: Some(ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }),
            },
        ],
    }]);

    let ok_rep = evaluate_coverage_gate(&base_req).unwrap();
    assert_eq!(ok_rep.unwind_allowed_count, 1);
    assert_eq!(ok_rep.public_api_unwind_count, 1);
    assert_eq!(ok_rep.anti_masking_warning_count, 1);
    assert_eq!(ok_rep.exit_code, 1);
    assert_eq!(ok_rep.overall_verdict, ProofStatus::Unproved);
    assert_eq!(ok_rep.blockers.len(), 2);
    assert!(ok_rep.blockers.iter().all(|b| b.code == "expectation-unsatisfied"));

    let mut req_pub = base_req.clone();
    req_pub.deny_unwind_in_public_api = true;
    let rep_pub = evaluate_coverage_gate(&req_pub).unwrap();
    assert_eq!(rep_pub.exit_code, 1);
    assert!(rep_pub
        .blockers
        .iter()
        .any(|b| b.code == "unwind-in-public-api"));

    let mut req_max = base_req.clone();
    req_max.max_unwind = Some(0);
    let rep_max = evaluate_coverage_gate(&req_max).unwrap();
    assert_eq!(rep_max.exit_code, 1);
    assert!(rep_max
        .blockers
        .iter()
        .any(|b| b.code == "max-unwind-exceeded"));

    let mut req_mask = base_req;
    req_mask.deny_anti_masking = true;
    let rep_mask = evaluate_coverage_gate(&req_mask).unwrap();
    assert_eq!(rep_mask.exit_code, 1);
    assert!(rep_mask
        .blockers
        .iter()
        .any(|b| b.code == "anti-masking-warnings"));
}
