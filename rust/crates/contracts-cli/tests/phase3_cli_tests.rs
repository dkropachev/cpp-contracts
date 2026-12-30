use contracts_antt::{
    audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput, AnTTReceipt,
    AnTTToolIdentity, DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
    ANTT_RECEIPT_SCHEMA_VERSION,
};
use contracts_cli::check_cmd::build_sidecar_coverage_snapshot;
use contracts_cli::run_with_io;
use contracts_frontend_cpp::coverage_policy::{
    seal_annotation_baseline, validate_synchronization_ancestor, AnnotationBaseline, CoverageScope,
    ForkSynchronizationRecord, GitRefRecord, SynchronizationMethod, BASELINE_KIND,
    BASELINE_SCHEMA_VERSION,
};
use contracts_incremental::{
    verify_equivalence_with_contracts_verify, verify_incremental_equivalence,
    verify_targets_with_contracts_verify, DirectTargetPassConfig, IncrementalPassConfig,
    ProofScope, ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::reports::{
    ReportEnvelope, ReportKind, ReportProvenance, REPORT_SCHEMA_VERSION,
};
use contracts_schema::{
    atomic_write_json, sha256_bytes, BoundaryVerdict, ExitCode, ProgressRecord, ProofStatus,
    RunManager,
};
use contracts_sidecar::{discover_and_parse_parallel, ParsedSidecarOutcome, ScanOptions};
use contracts_verify::{
    canonical_domain_target, AnTTExecutor, VerificationDomain, VerificationEngine,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn run_args(args: &[&str]) -> (ExitCode, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(args, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn git_cmd(repo: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(repo)
        .args(args)
        .env("GIT_AUTHOR_NAME", "CI")
        .env("GIT_AUTHOR_EMAIL", "ci@example.test")
        .env("GIT_COMMITTER_NAME", "CI")
        .env("GIT_COMMITTER_EMAIL", "ci@example.test")
        .output()
        .expect("git command should execute");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn make_envelope(
    kind: ReportKind,
    rev: &str,
    outcome: BoundaryVerdict,
    completed: bool,
    succeeded: bool,
    assumptions: &[&str],
    payload: Value,
) -> ReportEnvelope {
    let mut prov = ReportProvenance::new(format!("cli-test-{}", kind.as_str()));
    prov.source_revision = Some(rev.to_string());
    prov.declared_profiles = vec!["c++23-dev".to_string()];
    prov.examined_profiles = vec!["c++23-dev".to_string()];
    prov.external_assumptions = assumptions.iter().map(|s| (*s).to_string()).collect();

    ReportEnvelope {
        schema_version: REPORT_SCHEMA_VERSION,
        kind,
        source_revision: Some(rev.to_string()),
        provenance: prov,
        outcome,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec!["scheduler:fair".to_string()],
        },
        completed,
        succeeded,
        payload,
    }
}

#[test]
fn report_combines_embedded_and_external_inputs_in_order_and_stops_on_invalid_input() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let report = |stage| {
        serde_json::to_value(make_envelope(
            ReportKind::AnnotationCoverage,
            &"a".repeat(40),
            BoundaryVerdict::Unproved,
            true,
            true,
            &[],
            json!({"stage": stage, "proof_status": "unproved"}),
        ))
        .unwrap()
    };
    let mut run = RunManager::create_fresh(root, "gate").unwrap();
    run.add_artifact("z.json", &report(2)).unwrap();
    run.add_artifact("a.json", &report(1)).unwrap();
    run.add_artifact("misc.json", &json!({"kind": "other"}))
        .unwrap();
    run.finish(ExitCode::Pass).unwrap();
    let (code, out, err) = run_args(&[
        "contracts",
        "report",
        "--run",
        run.directory().to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(code, ExitCode::Pass, "{err}");
    let rendered: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(rendered["artifacts"]["a.json"], report(1));
    assert_eq!(rendered["artifacts"]["z.json"], report(2));

    let external = root.join("external.json");
    atomic_write_json(&external, &report(3)).unwrap();
    let ext = external.to_str().unwrap();
    let (code, out, err) = run_args(&[
        "contracts",
        "report",
        "--run",
        run.directory().to_str().unwrap(),
        "--combine",
        ext,
        ext,
        "--format",
        "json",
    ]);
    assert_eq!(code, ExitCode::Pass, "{err}");
    let expected =
        contracts_schema::combine_reports(&[report(1), report(2), report(3), report(3)]).unwrap();
    assert_eq!(
        out,
        contracts_schema::to_pretty_canonical_json_string(&expected).unwrap()
    );

    let mut bad = report(4);
    bad["progress"]["discharged_by_safety"] = json!(true);
    atomic_write_json(&external, &bad).unwrap();
    let (code, out, err) = run_args(&["contracts", "report", "--combine", ext, "missing.json"]);
    assert_eq!(code, ExitCode::ToolOrIntegrityError);
    assert!(out.is_empty());
    assert!(
        err.contains("external.json") && err.contains("discharged_by_safety"),
        "{err}"
    );

    let mut failed = RunManager::create_fresh(root, "gate").unwrap();
    failed.add_artifact("bad.json", &bad).unwrap();
    failed.finish(ExitCode::GateFailed).unwrap();
    let (code, out, err) = run_args(&[
        "contracts",
        "report",
        "--run",
        failed.directory().to_str().unwrap(),
        "--require-success",
        "--combine",
        ext,
    ]);
    assert_eq!(code, ExitCode::ToolOrIntegrityError);
    assert!(out.is_empty());
    assert!(
        err.contains("invalid native report envelope in `bad.json`"),
        "{err}"
    );
}

#[test]
fn cli_report_require_completed_require_success_and_combine() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let rev = "a".repeat(40);

    // 1. Sealed completed run with exit_code=1 passes default `report --run` & `--require-completed`
    //    but FAILS `--require-success` with ExitCode::GateFailed!
    let mut failed_run = RunManager::create_fresh(root, "gate").unwrap();
    let failed_dir = failed_run.directory().to_path_buf();
    failed_run
        .add_artifact("gate.json", &json!({"status": "failed"}))
        .unwrap();
    failed_run.finish(ExitCode::GateFailed).unwrap();

    let (c_ok, _, err_ok) = run_args(&[
        "contracts",
        "report",
        "--run",
        failed_dir.to_str().unwrap(),
        "--require-completed",
        "--format",
        "json",
    ]);
    assert_eq!(c_ok, ExitCode::Pass, "err={err_ok}");

    let (c_fail, _, err_fail) = run_args(&[
        "contracts",
        "report",
        "--run",
        failed_dir.to_str().unwrap(),
        "--require-success",
        "--format",
        "json",
    ]);
    assert_eq!(c_fail, ExitCode::GateFailed);
    assert!(err_fail.contains("did not succeed"), "err={err_fail}");

    // 2. Write schema-1 report envelopes and combine via `--combine`
    let cov_path = root.join("cov.json");
    let verif_path = root.join("verif.json");
    let abi_path = root.join("abi.json");
    let mismatch_path = root.join("mismatch.json");
    let incomplete_path = root.join("incomplete.json");
    let violated_path = root.join("violated.json");
    let legacy_path = root.join("legacy.json");

    atomic_write_json(
        &cov_path,
        &make_envelope(
            ReportKind::AnnotationCoverage,
            &rev,
            BoundaryVerdict::Unproved,
            true,
            true,
            &[],
            json!({"proof_status": "unproved"}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &verif_path,
        &make_envelope(
            ReportKind::CheckedVerification,
            &rev,
            BoundaryVerdict::Proved,
            true,
            true,
            &[],
            json!({}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &abi_path,
        &make_envelope(
            ReportKind::AbiLinkingBoundaryAssessment,
            &rev,
            BoundaryVerdict::Conditional,
            true,
            true,
            &["ffi_abi"],
            json!({"unconditional_proved": false}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &mismatch_path,
        &make_envelope(
            ReportKind::CheckedVerification,
            &"b".repeat(40),
            BoundaryVerdict::Proved,
            true,
            true,
            &[],
            json!({}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &incomplete_path,
        &make_envelope(
            ReportKind::CheckedVerification,
            &rev,
            BoundaryVerdict::Unproved,
            false,
            false,
            &[],
            json!({}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &violated_path,
        &make_envelope(
            ReportKind::SharedVerificationReport,
            &rev,
            BoundaryVerdict::Violated,
            true,
            false,
            &[],
            json!({}),
        ),
    )
    .unwrap();
    atomic_write_json(
        &legacy_path,
        &json!({"schema_version": 6, "kind": "verification-ir"}),
    )
    .unwrap();

    // Positive: combine coverage + verification + abi -> conditional, completed=true, succeeded=true
    let (c_comb, out_comb, err_comb) = run_args(&[
        "contracts",
        "report",
        "--combine",
        cov_path.to_str().unwrap(),
        verif_path.to_str().unwrap(),
        abi_path.to_str().unwrap(),
        "--require-completed",
        "--require-success",
        "--format",
        "json",
    ]);
    assert_eq!(c_comb, ExitCode::Pass, "err={err_comb}");
    let combined: Value = serde_json::from_str(&out_comb).unwrap();
    assert_eq!(combined["kind"], "combined-contract-report");
    assert_eq!(combined["overall_outcome"], "conditional");
    assert_eq!(combined["progress"]["discharged_by_safety"], false);
    assert_eq!(combined["report_count"], 3);

    // Table, Markdown, and SARIF rendering for `--combine`
    for fmt in ["table", "markdown", "sarif"] {
        let (cf, of, ef) = run_args(&[
            "contracts",
            "report",
            "--combine",
            cov_path.to_str().unwrap(),
            verif_path.to_str().unwrap(),
            "--format",
            fmt,
        ]);
        assert_eq!(cf, ExitCode::Pass, "fmt={fmt} err={ef}");
        assert!(!of.is_empty(), "fmt={fmt} produced empty output");
        if fmt == "sarif" {
            let sarif: Value = serde_json::from_str(&of).unwrap();
            let results = &sarif["runs"][0]["results"];
            assert_eq!(results[0]["ruleId"], "report/annotation-coverage");
            assert_eq!(results[1]["ruleId"], "report/checked-verification");
            assert_eq!(
                of,
                contracts_schema::to_pretty_canonical_json_string(&sarif).unwrap()
            );
        }
    }

    // Negative 1: coverage alone never promotes to proved
    let (c_cov_only, out_cov_only, _) = run_args(&[
        "contracts",
        "report",
        "--combine",
        cov_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(c_cov_only, ExitCode::Pass);
    let cov_only: Value = serde_json::from_str(&out_cov_only).unwrap();
    assert_eq!(cov_only["overall_outcome"], "unproved");

    // Negative 2: mismatched source_revision fails closed (exit 2)
    let (c_mis, _, err_mis) = run_args(&[
        "contracts",
        "report",
        "--combine",
        cov_path.to_str().unwrap(),
        mismatch_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(c_mis, ExitCode::ToolOrIntegrityError);
    assert!(err_mis.contains("source_revision"), "err={err_mis}");

    // Negative 3: incomplete report with `--require-completed` exits 1
    let (c_inc, _, err_inc) = run_args(&[
        "contracts",
        "report",
        "--combine",
        cov_path.to_str().unwrap(),
        incomplete_path.to_str().unwrap(),
        "--require-completed",
        "--format",
        "json",
    ]);
    assert_eq!(c_inc, ExitCode::GateFailed);
    assert!(err_inc.contains("completed=false"), "err={err_inc}");

    // Negative 4: violated report with `--require-success` exits 1
    let (c_viol, _, err_viol) = run_args(&[
        "contracts",
        "report",
        "--combine",
        verif_path.to_str().unwrap(),
        violated_path.to_str().unwrap(),
        "--require-success",
        "--format",
        "json",
    ]);
    assert_eq!(c_viol, ExitCode::GateFailed);
    assert!(err_viol.contains("succeeded=false"), "err={err_viol}");

    // Negative 5: legacy schema_version=6 rejected fail-closed (exit 2)
    let (c_leg, _, err_leg) = run_args(&[
        "contracts",
        "report",
        "--combine",
        legacy_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(c_leg, ExitCode::ToolOrIntegrityError);
    assert!(err_leg.contains("schema_version"), "err={err_leg}");
}

#[test]
fn cli_check_trusted_baseline_enforces_immutable_git_zero_regression() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join(".contracts")).unwrap();

    let tid = "clang:1111111111111111111111111111111111111111111111111111111111111111";
    let hdr_rel = "include/demo/calc.hh";
    let sc_rel = "include/demo/calc.hh.contracts.hpp";
    let write_sidecar = |status: &str| {
        fs::write(
            repo.join(sc_rel),
            format!(
                "#pragma once\n\n\
//@ target demo::inc\n\
//@ status {status}\n\
//@ bind {{\"id\":\"{tid}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"{hdr_rel}\",\"line\":2,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ requires x >= 0\n\
//@ ensures result == x + 1\n\
//@ throws false\n\
//@ modifies nothing\n\
int inc(int x);\n"
            ),
        )
        .unwrap();
    };

    fs::write(
        repo.join(hdr_rel),
        "#pragma once\nnamespace demo { inline int inc(int x) { return x + 1; } }\n",
    )
    .unwrap();
    write_sidecar("pending");

    git_cmd(repo, &["init", "-b", "main"]);
    git_cmd(repo, &["add", "."]);
    git_cmd(repo, &["commit", "-m", "upstream sync"]);
    let upstream_sha = git_cmd(repo, &["rev-parse", "HEAD"]);

    fs::write(repo.join("README.md"), "fork base\n").unwrap();
    git_cmd(repo, &["add", "README.md"]);
    git_cmd(repo, &["commit", "-m", "fork sync"]);
    let fork_sha = git_cmd(repo, &["rev-parse", "HEAD"]);

    let sync_prov = validate_synchronization_ancestor(
        repo,
        &ForkSynchronizationRecord {
            baseline: GitRefRecord {
                sha: fork_sha.clone(),
                repository: Some("demo/fork".to_string()),
            },
            upstream: GitRefRecord {
                sha: upstream_sha,
                repository: Some("demo/upstream".to_string()),
            },
            synchronization: SynchronizationMethod {
                method: "fast-forward".to_string(),
            },
        },
    )
    .unwrap();

    // Build sealed immutable baseline from live sidecars
    let scan_opts = ScanOptions {
        source_roots: vec!["include".to_string()],
        exclude_prefixes: Vec::new(),
        paths: Vec::new(),
        sidecar_root: None,
    };
    let parsed: Vec<_> = discover_and_parse_parallel(repo, &scan_opts)
        .unwrap()
        .into_iter()
        .filter_map(|o| match o {
            ParsedSidecarOutcome::Parsed(sf) => Some(sf),
            _ => None,
        })
        .collect();
    let scope = CoverageScope {
        include_prefixes: vec!["include".to_string()],
        exclude_prefixes: Vec::new(),
        whole_library_status: "partial".to_string(),
    };
    let toolchain_fp = sha256_bytes(b"clang-22.1.8");
    let snap = build_sidecar_coverage_snapshot(
        repo,
        &parsed,
        &["c++23-dev".to_string()],
        &["c++23-dev".to_string()],
        &[],
        &scope,
        &toolchain_fp,
        Some(fork_sha.clone()),
        false,
    )
    .unwrap();

    let baseline = seal_annotation_baseline(AnnotationBaseline {
        schema_version: BASELINE_SCHEMA_VERSION,
        kind: BASELINE_KIND.to_string(),
        synchronization: sync_prov,
        source_revision: fork_sha,
        source_dirty: false,
        scope,
        declared_profiles: snap.declared_profiles.clone(),
        examined_profiles: snap.examined_profiles.clone(),
        unexamined_profiles: snap.unexamined_profiles.clone(),
        profiles: snap.profiles.clone(),
        source_files: snap.source_files.clone(),
        functions: snap.functions.clone(),
        toolchain_fingerprint: toolchain_fp,
        baseline_fingerprint: String::new(),
    })
    .unwrap();

    let baseline_rel = ".contracts/baseline.json";
    atomic_write_json(&repo.join(baseline_rel), &baseline).unwrap();
    git_cmd(repo, &["add", baseline_rel]);
    git_cmd(repo, &["commit", "-m", "commit immutable baseline"]);
    let base_commit = git_cmd(repo, &["rev-parse", "HEAD"]);

    // Adversarially corrupt .contracts/baseline.json in PR HEAD!
    fs::write(repo.join(baseline_rel), "{\"tampered\": true}\n").unwrap();
    git_cmd(repo, &["add", baseline_rel]);
    git_cmd(repo, &["commit", "-m", "adversarial PR head tamper"]);

    let spec = format!("{base_commit}:{baseline_rel}");
    let root_str = repo.to_str().unwrap();

    // 1. Positive: unchanged pending backlog passes against immutable Git blob (ignoring PR-head tamper!)
    let (c_ok, out_ok, err_ok) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--format",
        "json",
        "check",
        "--trusted-baseline",
        &spec,
    ]);
    assert_eq!(c_ok, ExitCode::Pass, "out={out_ok}\nerr={err_ok}");
    let rep_ok: Value = serde_json::from_str(&out_ok).unwrap();
    assert_eq!(rep_ok["proof_status"], "unproved");
    assert_eq!(rep_ok["baseline_evidence"]["revision"], base_commit);
    assert_eq!(rep_ok["baseline_coverage"]["passed"], true);
    assert_eq!(rep_ok["baseline_coverage"]["counts"]["backlog"], 1);

    // 2. Negative: modifying source of pending function without marking `ready` fails exit 1 (`baseline/completion-required`)!
    fs::write(
        repo.join(hdr_rel),
        "#pragma once\nnamespace demo { inline int inc(int x) { return x + 2; } }\n",
    )
    .unwrap();
    let (c_reg, out_reg, err_reg) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--format",
        "json",
        "check",
        "--trusted-baseline",
        &spec,
    ]);
    assert_eq!(c_reg, ExitCode::GateFailed, "out={out_reg}\nerr={err_reg}");
    let rep_reg: Value = serde_json::from_str(&out_reg).unwrap();
    assert_eq!(rep_reg["baseline_coverage"]["passed"], false);
    assert!(rep_reg["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["rule_id"] == "baseline/completion-required"));

    // 3. Positive: marking modified function `ready` restores passing zero-regression check (still `unproved`!)
    write_sidecar("ready");
    let (c_ready, out_ready, err_ready) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--format",
        "json",
        "check",
        "--trusted-baseline",
        &spec,
    ]);
    assert_eq!(c_ready, ExitCode::Pass, "out={out_ready}\nerr={err_ready}");
    let rep_ready: Value = serde_json::from_str(&out_ready).unwrap();
    assert_eq!(rep_ready["proof_status"], "unproved");
    assert_eq!(rep_ready["baseline_coverage"]["counts"]["complete"], 1);

    // 4. Negative: malformed --trusted-baseline specs fail closed with exit 2
    for bad in [
        "HEAD:.contracts/baseline.json",
        "not-a-spec",
        &format!("{base_commit}:../.contracts/baseline.json"),
        &format!("{base_commit}:nonexistent.json"),
    ] {
        let (cb, _, eb) = run_args(&[
            "contracts",
            "--root",
            root_str,
            "check",
            "--trusted-baseline",
            bad,
        ]);
        assert_eq!(
            cb,
            ExitCode::ToolOrIntegrityError,
            "expected exit 2 for bad spec {bad:?}, stderr={eb}"
        );
    }
}

/// Constructive-auditing mock AnTT executor exercising real `VerificationEngine`
/// dispatch inside `contracts_incremental::verify_with_contracts_verify` and
/// `verify_targets_with_contracts_verify` across both C++ and Rust targets.
struct ConstructiveTestExecutor;

impl AnTTExecutor for ConstructiveTestExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let mut input_digests = BTreeMap::new();
        for (rel, content) in &project.files {
            audit_antt_source(content).map_err(|diagnostics| {
                AnTTError::ConstructiveAuditFailed {
                    summary: "audit failed".to_string(),
                    diagnostics,
                }
            })?;
            input_digests.insert(rel.clone(), sha256_bytes(content.as_bytes()));
        }
        let mut oantt_digests = BTreeMap::new();
        oantt_digests.insert(
            format!("{}.oantt", project.project_name),
            OanttReceiptEntry {
                module: project.project_name.clone(),
                format_version: 98,
                sha256: sha256_bytes(b"ATB2PHASE3"),
                body_len: 10,
                axioms_count: 0,
                holes_count: 0,
                refused_count: 0,
            },
        );
        let mut receipt = AnTTReceipt {
            schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
            kind: ANTT_RECEIPT_KIND.to_string(),
            project_name: project.project_name.clone(),
            allow_axioms_used: false,
            allow_holes_used: false,
            native_extensions: project.native_extensions.clone(),
            input_digests,
            library_digests: BTreeMap::new(),
            oantt_digests,
            tools: AnTTToolIdentity {
                antt_version: "antt 0.0.0 (phase3-audit)".to_string(),
                antt_sha256: sha256_bytes(b"p3-antt"),
                antt_core_sha256: sha256_bytes(b"p3-antt-core"),
            },
            elaboration: AnTTCheckSummary {
                exit_code: 0,
                modules_checked: 1,
                declarations_admitted: 1,
                declarations_rejected: 0,
                declarations_with_holes: 0,
                modules: vec![ModuleCheckLine {
                    path: "src/Lib.antt".to_string(),
                    admitted: 1,
                    rejected: 0,
                    with_holes: 0,
                }],
            },
            dual_kernel: AnTTCoreSummary {
                exit_code: 0,
                saw_kernel_new: true,
                saw_kernel_proved: true,
                items_checked: 12,
                shown_theorems: project.shown_theorems.clone(),
                axioms_none_count: project.shown_theorems.len().max(1),
                terminal_passed: true,
            },
            verdict: DualKernelVerdict::Passed,
            receipt_sha256: String::new(),
        };
        receipt.receipt_sha256 = receipt.compute_sha256()?;
        Ok(receipt)
    }
}

#[test]
fn incremental_dispatches_real_verification_engine_for_cpp_and_rust_targets() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::create_dir_all(repo.join("contracts")).unwrap();

    // Valid boundary registry with non-matching external boundary entry so individual clean targets
    // reach `Proved` while overall_verdict is conservatively capped at `Conditional` (#219).
    fs::write(
        repo.join("contracts/boundaries.toml"),
        r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo"

[scope]
policy_statement = "Test policy"

[[categories]]
id = "impossibility"
title = "Impossibility"
description = "Impossibility"

[[categories]]
id = "ffi"
title = "FFI"
description = "FFI"

[[categories]]
id = "syscall_and_kernel"
title = "Syscall"
description = "Syscall"

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler"
description = "Compiler"

[[categories]]
id = "callback_and_policy"
title = "Callback"
description = "Callback"

[[entries]]
id = "ffi/demo-ext"
category = "ffi"
title = "External boundary"
boundary_kind = "external-trusted-component"
target_patterns = ["demo::ext_*"]
rationale = "External boundary"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/add.hh"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "ffi_demo_ext"
category = "external_ffi_abi"
description = "External ABI contract"
discharge_path = "Audit external ABI"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress"
"#,
    )
    .unwrap();

    fs::write(
        repo.join("include/demo/add.hh"),
        "#pragma once\nnamespace demo { inline int add(int x) { return x + 1; } }\n",
    )
    .unwrap();
    let tid = "clang:2222222222222222222222222222222222222222222222222222222222222222";
    fs::write(
        repo.join("include/demo/add.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n\
//@ target demo::add\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/add.hh\",\"line\":2,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ pure\n\
//@ requires x >= 0\n\
//@ ensures result == x + 1\n\
//@ throws false\n\
//@ modifies nothing\n\
int add(int x);\n"
        ),
    )
    .unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn rust_scalar(x: u32) -> u32 { x }\n",
    )
    .unwrap();

    let engine = VerificationEngine::new(ConstructiveTestExecutor);
    let tc = ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
        lock_file: "contracts/toolchain.lock".to_string(),
        lock_sha256: sha256_bytes(b"lock"),
        antt_kernel: "both".to_string(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: sha256_bytes(b"toolkit"),
    };

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({"profile_id": "c++23-dev", "std": "c++23", "mode": "dev"}),
    );
    profiles.insert(
        "c++26-release".to_string(),
        json!({"profile_id": "c++26-release", "std": "c++26", "mode": "release"}),
    );

    // 1. C++ sidecar pass dispatched through VerificationEngine + equivalence verification!
    let inc_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
        contracts_dir: None,
        cache_dir: tmp.path().join("cpp-cache"),
        bundle_out_dir: tmp.path().join("cpp-clean"),
        selected_sources: vec!["include/demo/add.hh".to_string()],
        include_dirs: vec!["include".to_string()],
        profiles: profiles.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "shared".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: tc.clone(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    let (clean, warm, eq) = verify_equivalence_with_contracts_verify(
        &inc_cfg,
        &tmp.path().join("cpp-warm"),
        &engine,
        2,
    )
    .unwrap();
    assert_eq!(clean.cache_hits, 0);
    assert_eq!(clean.cache_misses, 2);
    assert_eq!(warm.cache_hits, 0);
    assert_eq!(warm.cache_misses, 2);
    assert!(eq.equivalent, "discrepancies: {:?}", eq.discrepancies);
    assert_eq!(clean.manifest.overall_verdict, ProofStatus::Unproved);
    // Neither source-model result constitutes an executable proof.
    for row in &clean.manifest.targets {
        assert_eq!(row.outcome, ProofStatus::Unproved);
        assert_eq!(row.generated_inputs["source_model_outcome"], "proved");
        assert!(!row.checks.contains_key("ir_to_rattle_mir"));
        assert!(!row.checks.contains_key("backend_action_graph"));
    }
    assert!(clean.manifest.targets[0]
        .generated_inputs
        .contains_key("antt_receipt_sha256"));

    // 2. Direct mixed C++ + Rust VerificationTargets dispatched through VerificationEngine!
    let mut cpp_t = canonical_domain_target(VerificationDomain::Scalar);
    cpp_t.id = "clang:demo::add".to_string();
    cpp_t.source_file = "include/demo/add.hh".to_string();

    let mut rust_t = canonical_domain_target(VerificationDomain::Loans);
    rust_t.id = "rustc:driver::rust_scalar".to_string();
    rust_t.source_file = "src/lib.rs".to_string();

    let direct_cfg = DirectTargetPassConfig {
        repo_root: repo,
        cache_dir: tmp.path().join("direct-cache"),
        bundle_out_dir: tmp.path().join("direct-clean"),
        profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "shared".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: tc,
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
    };

    let d_clean = verify_targets_with_contracts_verify(
        &direct_cfg,
        &engine,
        &[rust_t.clone(), cpp_t.clone()],
        2,
    )
    .unwrap();
    assert_eq!(d_clean.cache_hits, 0);
    assert_eq!(d_clean.cache_misses, 4);
    assert_eq!(d_clean.manifest.overall_verdict, ProofStatus::Unproved);
    assert!(d_clean
        .manifest
        .targets
        .iter()
        .all(|t| t.outcome == ProofStatus::Unproved));

    let mut d_warm_cfg = direct_cfg;
    d_warm_cfg.bundle_out_dir = tmp.path().join("direct-warm");
    let d_warm =
        verify_targets_with_contracts_verify(&d_warm_cfg, &engine, &[cpp_t, rust_t], 4).unwrap();
    assert_eq!(d_warm.cache_hits, 0);
    assert_eq!(d_warm.cache_misses, 4);

    let d_eq = verify_incremental_equivalence(&d_clean.manifest, &d_warm.manifest).unwrap();
    assert!(d_eq.equivalent, "discrepancies: {:?}", d_eq.discrepancies);
    assert_eq!(d_eq.compared_targets, 4);
}
