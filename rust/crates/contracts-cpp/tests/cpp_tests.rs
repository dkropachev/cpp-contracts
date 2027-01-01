use clap::Parser;
use contracts_antt::{
    AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput, AnTTReceipt, AnTTToolIdentity,
    DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
    ANTT_RECEIPT_SCHEMA_VERSION, MIN_OANTT_FORMAT_VERSION,
};
use contracts_boundaries::load_registry;
use contracts_cpp::cli::{execute as execute_cpp_cli, Args as CppCliArgs};
use contracts_cpp::{
    assert_pilot_receipt_honesty, assess_cpp_async_target, audit_cpp_coverage_policy,
    build_cpp_core_suite_spec, build_cpp_pilot_config, check_cpp_suite_reusability,
    combine_cpp_profile_matrix, inspect_cpp_core_suite, load_project_model,
    prepare_cpp_pilot_workspace, project_manifest_sha256, read_core_fixture,
    resolve_cpp_core_area, run_cpp_core_suite, stage_all_harnesses, stage_core_suite_fixtures,
    stage_harness, stage_project_models, verify_cpp_pilot_receipt, verify_pilot_source_anchors,
    verify_project_harnesses_and_fixtures, verify_project_manifest, CppProjectConfig,
};
use contracts_exec::llvm_ir::CompilerIdentity;
use contracts_exec::pilot::{
    compute_cxx_flags_digest, InvalidationAxis as PilotInvalidationAxis, PilotEvidenceReceipt,
    PilotStage1Source, PilotStage2LlvmIr, PilotStage3X86, PilotStage4ConcurrencyAndProof,
    PilotToolchainDigests, PILOT_RECEIPT_KIND, PILOT_RECEIPT_SCHEMA_VERSION,
};
use contracts_frontend_cpp::libclang::ProfileInventory;
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, load_config, sha256_bytes, sha256_file,
    AnnotationStatus, ProgressRecord, ProofStatus,
};
use contracts_sidecar::{discover_sidecars, scan_repository, ScanOptions};
use contracts_verify::cpp_engines::asynchronous::DependencyPropagationReport;
use contracts_verify::engine::{AnTTExecutor, VerificationEngine};
use contracts_verify::model::{
    ActiveBoundary, ObligationSpec, ScalarExpr, VerificationDomain, VerificationTarget,
};
use contracts_verify::suite::{
    CaseProvenance, InvalidationAxis as SuiteInvalidationAxis, SuiteRunReport,
};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

#[derive(Debug, Parser)]
struct TestCliHarness {
    #[command(flatten)]
    cpp: CppCliArgs,
}

fn live_cpp_repo_root() -> Option<PathBuf> {
    if let Ok(env_root) = std::env::var("SEASTAR_ROOT") {
        let p = PathBuf::from(&env_root);
        assert!(
            p.is_dir(),
            "SEASTAR_ROOT was explicitly set to `{env_root}` but directory does not exist"
        );
        return Some(p);
    }
    None
}

macro_rules! require_live_cpp_repo {
    () => {
        match live_cpp_repo_root() {
            Some(p) => p,
            None => {
                eprintln!(
                    "skipping live C++ repository integration test (set SEASTAR_ROOT to run)"
                );
                return;
            }
        }
    };
}

// ============================================================================
// 1. Generic synthetic C++ project manifest, `.antt` manifest, & harness tests
// ============================================================================

#[test]
fn generic_cpp_project_verifies_models_harnesses_and_refuses_symlinks() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("demo-cpp");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join("contracts/antt")).unwrap();
    fs::create_dir_all(repo.join("contracts/harnesses")).unwrap();
    fs::create_dir_all(repo.join("contracts/fixtures")).unwrap();

    let model_text = "pub id_nat : (n : Nat) -> Nat\nid_nat n = n\n";
    let model_sha = sha256_bytes(model_text.as_bytes());
    fs::write(repo.join("contracts/antt/Demo.antt"), model_text).unwrap();
    let manifest_json = serde_json::json!({
        "schema_version": 1,
        "kind": "contracts-cpp-antt-manifest",
        "models": [{
            "id": "Demo",
            "module_name": "Demo",
            "relative_path": "Demo.antt",
            "kind": "antt",
            "sha256": model_sha,
            "byte_len": model_text.len()
        }]
    });
    fs::write(
        repo.join("contracts/antt/manifest.json"),
        serde_json::to_string_pretty(&manifest_json).unwrap(),
    )
    .unwrap();

    let harness_text = "int main() { return 0; }\n";
    let harness_sha = sha256_bytes(harness_text.as_bytes());
    fs::write(repo.join("contracts/harnesses/demo-harness.cc"), harness_text).unwrap();

    let fixture_text = "// fixture\n";
    let fixture_sha = sha256_bytes(fixture_text.as_bytes());
    fs::write(repo.join("contracts/fixtures/demo.cc"), fixture_text).unwrap();

    fs::write(
        repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[assets.harnesses]]
name = "demo-harness.cc"
sha256 = "{harness_sha}"

[[assets.fixtures]]
name = "demo.cc"
sha256 = "{fixture_sha}"
"#
        ),
    )
    .unwrap();

    let verified = verify_project_manifest(&repo).expect("manifest and constructive audit pass");
    assert_eq!(verified.antt_count, 1);
    assert_eq!(verified.rt_count, 0);
    assert_eq!(verified.digests.len(), 1);
    assert_eq!(load_project_model(&repo, "Demo").unwrap().sha256, model_sha);

    let staged = stage_project_models(&repo, &tmp.path().join("staged-models")).unwrap();
    assert_eq!(staged.antt_count, 1);
    assert_eq!(staged.staged_files["Demo.antt"], model_sha);

    let real_dir = tmp.path().join("real");
    fs::create_dir_all(&real_dir).unwrap();
    let link_dir = tmp.path().join("link");
    symlink(&real_dir, &link_dir).unwrap();
    assert!(stage_project_models(&repo, &link_dir)
        .unwrap_err()
        .to_string()
        .to_lowercase()
        .contains("symlink"));

    let asset_digests = verify_project_harnesses_and_fixtures(&repo).unwrap();
    assert_eq!(asset_digests.len(), 2);
    let staged_h = stage_all_harnesses(&repo, &tmp.path().join("staged-h")).unwrap();
    assert_eq!(staged_h.staged_files["demo-harness.cc"], harness_sha);
    assert_eq!(
        staged_h.include_flag,
        format!("-I{}", repo.join("include").display())
    );
    let (fx_text, fx_sha) = read_core_fixture(&repo, "demo.cc").unwrap();
    assert_eq!(fx_text, fixture_text);
    assert_eq!(fx_sha, fixture_sha);

    // Unknown harness fails closed.
    assert!(stage_harness(&repo, "nonexistent.cc", &tmp.path().join("out")).is_err());

    // Constructive purity rejects injected axiom or hole.
    assert!(contracts_antt::require_constructive_source("Bad.antt", "axiom bogus : Type\n").is_err());
    assert!(contracts_antt::require_constructive_source("Hole.antt", "pub f : Nat\nf = ?hole\n").is_err());
}

#[test]
fn cpp_project_toml_parses_optional_verified_dependencies_and_validates_fail_closed() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("dep-manifest-test");
    fs::create_dir_all(repo.join("contracts")).unwrap();

    // 1. Existing manifests without `[[verified_dependencies]]` parse cleanly with empty vec.
    fs::write(repo.join("contracts/cpp-project.toml"), "schema_version = 1\n").unwrap();
    let empty_proj = CppProjectConfig::load(&repo).unwrap();
    assert!(empty_proj.verified_dependencies.is_empty());

    // 2. Valid `[[verified_dependencies]]` parses cleanly.
    let sha_a = "a".repeat(64);
    let sha_b = "b".repeat(64);
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/libcodec"
bundle_sha256 = "{sha_a}"
library_path = "third_party/lib/libcodec.a"
library_elf_sha256 = "{sha_b}"
"#
        ),
    )
    .unwrap();
    let parsed = CppProjectConfig::load(&repo).unwrap();
    assert_eq!(parsed.verified_dependencies.len(), 1);
    assert_eq!(parsed.verified_dependencies[0].name, "libcodec");
    assert_eq!(
        parsed.verified_dependencies[0].bundle_path,
        "contracts/bundles/libcodec"
    );
    assert_eq!(parsed.verified_dependencies[0].bundle_sha256, sha_a);
    assert_eq!(
        parsed.verified_dependencies[0].library_path.as_deref(),
        Some("third_party/lib/libcodec.a")
    );
    assert_eq!(
        parsed.verified_dependencies[0].library_elf_sha256.as_deref(),
        Some(sha_b.as_str())
    );

    // 3. Duplicate dependency names fail closed.
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/a"
bundle_sha256 = "{sha_a}"

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/b"
bundle_sha256 = "{sha_b}"
"#
        ),
    )
    .unwrap();
    assert!(CppProjectConfig::load(&repo).is_err());

    // 4. Missing library_elf_sha256 when library_path is set fails closed.
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/a"
bundle_sha256 = "{sha_a}"
library_path = "third_party/lib/libcodec.a"
"#
        ),
    )
    .unwrap();
    assert!(CppProjectConfig::load(&repo).is_err());
}

// ============================================================================
// 2. Live target-repository asset, pilot, core-suite, & coverage tests
// ============================================================================

#[test]
fn live_repo_models_harnesses_and_fixtures_verify_cleanly() {
    let repo = require_live_cpp_repo!();
    let verified = verify_project_manifest(&repo).expect("manifest and constructive audit pass");
    assert_eq!(verified.antt_count, 28);
    assert_eq!(verified.rt_count, 1);
    assert_eq!(verified.digests.len(), 29);

    assert!(load_project_model(&repo, "Accounting").is_ok());
    assert!(load_project_model(&repo, "GateMethods").is_ok());
    assert!(load_project_model(&repo, "GateDrain.rt").is_ok());
    assert!(load_project_model(&repo, "Observe").is_ok());

    let manifest_sha = project_manifest_sha256(&repo).unwrap();
    assert_eq!(manifest_sha.len(), 64);

    let tmp = TempDir::new().unwrap();
    let staged = stage_project_models(&repo, &tmp.path().join("models")).unwrap();
    assert_eq!(staged.antt_count, 28);
    assert_eq!(staged.rt_count, 1);
    assert_eq!(staged.staged_files.len(), 29);
    assert_eq!(staged.manifest_sha256, manifest_sha);
    for (rel, sha) in &staged.staged_files {
        assert_eq!(&sha256_file(&staged.dest_dir.join(rel)).unwrap(), sha);
    }

    let digests = verify_project_harnesses_and_fixtures(&repo).unwrap();
    assert_eq!(digests.len(), 17);
    let staged_h = stage_all_harnesses(&repo, &tmp.path().join("harnesses")).unwrap();
    assert_eq!(staged_h.staged_files.len(), 7);
    let staged_f = stage_core_suite_fixtures(&repo, &tmp.path().join("fixtures")).unwrap();
    assert_eq!(staged_f.staged_files.len(), 10);
    assert!(staged_f.dest_dir.join("deferred.cc.contracts.hpp").is_file());
}

#[test]
fn live_repo_pilot_anchors_and_workspace_staging() {
    let repo = require_live_cpp_repo!();
    let project = CppProjectConfig::load(&repo).unwrap();
    let tmp = TempDir::new().unwrap();

    for spec in &project.pilots {
        let anchors = verify_pilot_source_anchors(&repo, &spec.name).expect("anchors valid");
        assert_eq!(anchors.proof_status, ProofStatus::Unproved);
        assert!(!anchors.progress_discharged_by_safety);
        assert!(anchors.compiler_boundary_enforced);
        assert_eq!(anchors.verified_anchors.len(), spec.required_anchors.len());
        assert_eq!(anchors.pending_sidecar_targets, 0);
        for a in &anchors.verified_anchors {
            assert_eq!(a.annotation_status, AnnotationStatus::Ready);
            assert_eq!(a.proof_status, ProofStatus::Unproved);
        }

        let prepared = prepare_cpp_pilot_workspace(
            &repo,
            &spec.name,
            "c++23-dev",
            tmp.path(),
            None,
            Vec::new(),
            true,
        )
        .expect("workspace staged");
        assert!(prepared.workspace_dir.join("antt/GateMethods.antt").is_file());
        assert!(prepared
            .workspace_dir
            .join(format!("harnesses/{}", spec.harness_name))
            .is_file());
        assert!(prepared
            .staged_config
            .exec
            .as_ref()
            .unwrap()
            .pilots
            .contains_key(&spec.name));
    }

    // Unlisted profile fails closed.
    assert!(build_cpp_pilot_config(
        &repo,
        "gate",
        "c++20-dev",
        tmp.path(),
        None,
        Vec::new(),
        true,
    )
    .is_err());
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        if src_path.is_dir() {
            copy_dir_recursive(&src_path, &dst_path);
        } else {
            fs::copy(&src_path, &dst_path).unwrap();
        }
    }
}

fn build_synthetic_pilot_fixture(
    repo_src: &Path,
    pilot_name: &str,
) -> (
    TempDir,
    PathBuf,
    PathBuf,
    contracts_exec::pilot::PilotConfig,
    PilotEvidenceReceipt,
) {
    let tmp = TempDir::new().unwrap();
    let mini = tmp.path().join("mini-repo");
    let project = CppProjectConfig::load(repo_src).unwrap();
    let spec = project.pilot_spec(pilot_name).unwrap();

    fs::create_dir_all(mini.join("include/seastar/core")).unwrap();
    fs::create_dir_all(mini.join("contracts")).unwrap();

    fs::copy(
        repo_src.join(&spec.header_relpath),
        mini.join(&spec.header_relpath),
    )
    .unwrap();
    fs::copy(
        repo_src.join(&spec.sidecar_relpath),
        mini.join(&spec.sidecar_relpath),
    )
    .unwrap();
    fs::copy(
        repo_src.join("contracts/boundaries.toml"),
        mini.join("contracts/boundaries.toml"),
    )
    .unwrap();
    fs::copy(
        repo_src.join("contracts/verifier.rev"),
        mini.join("contracts/verifier.rev"),
    )
    .unwrap();
    fs::copy(
        repo_src.join("contracts/cpp-project.toml"),
        mini.join("contracts/cpp-project.toml"),
    )
    .unwrap();
    fs::copy(repo_src.join("contracts.toml"), mini.join("contracts.toml")).unwrap();
    copy_dir_recursive(&repo_src.join("contracts/antt"), &mini.join("contracts/antt"));
    copy_dir_recursive(
        &repo_src.join("contracts/harnesses"),
        &mini.join("contracts/harnesses"),
    );

    let work_dir = tmp.path().join("work");
    let prepared = prepare_cpp_pilot_workspace(
        &mini,
        pilot_name,
        "c++23-dev",
        &work_dir,
        None,
        Vec::new(),
        false,
    )
    .unwrap();

    let tools_dir = tmp.path().join("tools");
    fs::create_dir_all(&tools_dir).unwrap();
    let clang_bin = tools_dir.join("clang++");
    let antt_bin = tools_dir.join("antt");
    let antt_core_bin = tools_dir.join("antt-core");
    atomic_write_text(&clang_bin, "#!/bin/sh\n").unwrap();
    atomic_write_text(&antt_bin, "#!/bin/sh\n").unwrap();
    atomic_write_text(&antt_core_bin, "#!/bin/sh\n").unwrap();

    let ll_path = work_dir.join(format!("{}_c++23-dev.ll", spec.name));
    atomic_write_text(&ll_path, "target triple = \"x86_64-unknown-linux-gnu\"\n").unwrap();

    let obj_path = work_dir.join(format!("{}_c++23-dev.o", spec.name));
    let tiny_c = work_dir.join("tiny.cc");
    atomic_write_text(&tiny_c, "extern \"C\" int ok() { return 0; }\n").unwrap();
    let status = std::process::Command::new("clang++")
        .args(["-c", "-O0"])
        .arg(&tiny_c)
        .arg("-o")
        .arg(&obj_path)
        .status()
        .expect("host clang++ available for test object");
    assert!(status.success());

    let verified_manifest = verify_project_manifest(&mini).unwrap();
    let mut model_file_sha256s = BTreeMap::new();
    for (rel, sha) in verified_manifest.digests {
        if rel.ends_with(".antt") {
            model_file_sha256s.insert(format!("antt/{rel}"), sha);
        }
    }

    let include_dirs_str: Vec<String> = prepared
        .pilot_config
        .include_dirs
        .iter()
        .map(|p| p.display().to_string())
        .collect();

    let mut compiler_flags = vec![
        "-std=c++23".to_string(),
        "-target".to_string(),
        "x86_64-unknown-linux-gnu".to_string(),
        "-O0".to_string(),
    ];
    let enables_exceptions = prepared
        .pilot_config
        .cxx_flags
        .iter()
        .any(|f| f == "-fexceptions" || f == "-fcxx-exceptions");
    if !enables_exceptions {
        compiler_flags.push("-fno-exceptions".to_string());
    }
    compiler_flags.push("-fcf-protection=none".to_string());
    compiler_flags.push(format!("-I{}", prepared.workspace_dir.display()));
    compiler_flags.push(format!(
        "-I{}",
        prepared.workspace_dir.join("include").display()
    ));
    for dir in &prepared.pilot_config.include_dirs {
        compiler_flags.push(format!("-I{}", dir.display()));
    }
    compiler_flags.extend(prepared.pilot_config.cxx_flags.iter().cloned());

    let cxx_flags_sha256 = compute_cxx_flags_digest(
        &compiler_flags,
        &prepared.pilot_config.cxx_flags,
        &include_dirs_str,
    )
    .unwrap();

    let mut extra_source_sha256s = BTreeMap::new();
    for extra in &spec.extra_harnesses {
        let rel = format!("harnesses/{extra}");
        let sha = sha256_file(&prepared.workspace_dir.join(&rel)).unwrap();
        extra_source_sha256s.insert(rel, sha);
    }

    let mut stage1 = PilotStage1Source {
        header_relpath: spec.header_relpath.clone(),
        header_sha256: sha256_file(&mini.join(&spec.header_relpath)).unwrap(),
        sidecar_relpath: spec.sidecar_relpath.clone(),
        sidecar_sha256: sha256_file(&mini.join(&spec.sidecar_relpath)).unwrap(),
        harness_relpath: format!("harnesses/{}", spec.harness_name),
        harness_sha256: sha256_file(
            &prepared
                .workspace_dir
                .join(format!("harnesses/{}", spec.harness_name)),
        )
        .unwrap(),
        extra_source_sha256s,
        include_dirs: include_dirs_str,
        models_dir_relpath: "antt".to_string(),
        model_file_sha256s,
        exec_library_manifest_sha256: contracts_exec::embedded_exec_manifest_sha256(),
        constructive_seplogic_overlay_sha256: None,
        ready_anchors: Vec::new(),
        pending_anchor_count: 0,
        stage_out_digest: String::new(),
    };
    stage1.stage_out_digest = stage1.compute_stage_out_digest().unwrap();

    let mut stage2 = PilotStage2LlvmIr {
        stage_in_digest: stage1.stage_out_digest.clone(),
        llvm_ir_path: ll_path.display().to_string(),
        llvm_ir_sha256: sha256_file(&ll_path).unwrap(),
        extra_llvm_ir_sha256s: BTreeMap::new(),
        canonical_module_sha256: sha256_bytes(b"canon"),
        target_triple: "x86_64-unknown-linux-gnu".to_string(),
        target_datalayout: "e-m:e-p270:32:32".to_string(),
        defined_functions: vec!["ok".to_string()],
        compiler_flags,
        cxx_flags: prepared.pilot_config.cxx_flags.clone(),
        cxx_flags_sha256,
        dep_file_sha256s: BTreeMap::new(),
        stage_out_digest: String::new(),
    };
    stage2.stage_out_digest = stage2.compute_stage_out_digest().unwrap();

    let mut stage3 = PilotStage3X86 {
        stage_in_digest: stage2.stage_out_digest.clone(),
        object_path: obj_path.display().to_string(),
        object_sha256: sha256_file(&obj_path).unwrap(),
        extra_object_sha256s: BTreeMap::new(),
        decoded_functions: vec!["ok".to_string()],
        required_cpu_features: vec!["x86-64".to_string()],
        executable_inspection: None,
        stage_out_digest: String::new(),
    };
    stage3.stage_out_digest = stage3.compute_stage_out_digest().unwrap();

    let (reg, _) = load_registry(&mini.join("contracts/boundaries.toml"), &mini, false).unwrap();
    let active_boundary_ids: Vec<String> = reg.entries.iter().map(|e| e.id.clone()).collect();

    let mut oantt_digests = BTreeMap::new();
    oantt_digests.insert(
        "Lib.oantt".to_string(),
        OanttReceiptEntry {
            module: "Lib".to_string(),
            format_version: MIN_OANTT_FORMAT_VERSION,
            sha256: "c".repeat(64),
            body_len: 128,
            axioms_count: 0,
            holes_count: 0,
            refused_count: 0,
        },
    );

    let mut antt_receipt = AnTTReceipt {
        schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
        kind: ANTT_RECEIPT_KIND.to_string(),
        project_name: "pilot_obligations".to_string(),
        allow_axioms_used: false,
        allow_holes_used: false,
        native_extensions: vec!["nat".to_string()],
        input_digests: BTreeMap::new(),
        library_digests: BTreeMap::new(),
        oantt_digests,
        tools: AnTTToolIdentity {
            antt_version: "antt test".to_string(),
            antt_sha256: sha256_file(&antt_bin).unwrap(),
            antt_core_sha256: sha256_file(&antt_core_bin).unwrap(),
        },
        elaboration: AnTTCheckSummary {
            exit_code: 0,
            modules_checked: 1,
            declarations_admitted: 4,
            declarations_rejected: 0,
            declarations_with_holes: 0,
            modules: vec![ModuleCheckLine {
                path: "src/Lib.antt".to_string(),
                admitted: 4,
                rejected: 0,
                with_holes: 0,
            }],
        },
        dual_kernel: AnTTCoreSummary {
            exit_code: 0,
            saw_kernel_new: true,
            saw_kernel_proved: true,
            items_checked: 4,
            shown_theorems: vec![
                "pilot_obligations.pilot_halo_safe".to_string(),
                "pilot_obligations.pilot_progress_separated".to_string(),
            ],
            axioms_none_count: 2,
            terminal_passed: true,
        },
        verdict: DualKernelVerdict::Passed,
        receipt_sha256: String::new(),
    };
    antt_receipt.receipt_sha256 = antt_receipt.compute_sha256().unwrap();

    let mut stage4 = PilotStage4ConcurrencyAndProof {
        stage_in_digest: stage3.stage_out_digest.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        boundary_registry_sha256: sha256_file(&mini.join("contracts/boundaries.toml")).unwrap(),
        active_boundary_ids,
        runtime_boundary_hooks: prepared.pilot_config.runtime_boundary_hooks.clone(),
        halo_checked_functions: vec!["ok".to_string()],
        halo_all_safe: true,
        memory_event_count_ir: 0,
        memory_event_count_x86: 0,
        antt_receipt,
        stage_out_digest: String::new(),
    };
    stage4.stage_out_digest = stage4.compute_stage_out_digest().unwrap();

    let toolchain = PilotToolchainDigests {
        lock_file_relpath: "contracts/verifier.rev".to_string(),
        lock_file_sha256: Some(sha256_file(&mini.join("contracts/verifier.rev")).unwrap()),
        compiler: CompilerIdentity {
            name: "clang++".to_string(),
            binary_path: fs::canonicalize(&clang_bin).unwrap().display().to_string(),
            binary_sha256: sha256_file(&clang_bin).unwrap(),
            version_line: "clang test".to_string(),
        },
        antt_bin_path: fs::canonicalize(&antt_bin).unwrap().display().to_string(),
        antt_sha256: sha256_file(&antt_bin).unwrap(),
        antt_core_bin_path: fs::canonicalize(&antt_core_bin)
            .unwrap()
            .display()
            .to_string(),
        antt_core_sha256: sha256_file(&antt_core_bin).unwrap(),
    };

    let mut receipt = PilotEvidenceReceipt {
        schema_version: PILOT_RECEIPT_SCHEMA_VERSION,
        kind: PILOT_RECEIPT_KIND.to_string(),
        pilot_name: spec.name.clone(),
        profile_id: "c++23-dev".to_string(),
        opt_level: 0,
        language_std: "c++23".to_string(),
        unconditional_proved: false,
        executable_outcome: ProofStatus::Unproved,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec!["progress never discharged by safety".to_string()],
        },
        toolchain,
        stage1_source: stage1,
        stage2_llvm_ir: stage2,
        stage3_x86_64: stage3,
        stage4_concurrency: stage4,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256().unwrap();

    (tmp, mini, prepared.workspace_dir, prepared.pilot_config, receipt)
}

#[test]
fn pilot_10_axis_invalidation_and_219_non_promotion() {
    let repo_src = require_live_cpp_repo!();
    let project = CppProjectConfig::load(&repo_src).unwrap();
    let gate_spec = project.pilot_spec("gate").unwrap();
    let (_tmp, mini, workspace, pilot_cfg, receipt) =
        build_synthetic_pilot_fixture(&repo_src, "gate");

    assert_pilot_receipt_honesty(&receipt, &project, gate_spec).unwrap();
    let baseline = verify_cpp_pilot_receipt(&receipt, &mini, &workspace, &pilot_cfg);
    assert!(
        baseline.valid,
        "baseline should verify cleanly, diagnostics={:?}",
        baseline.diagnostics
    );

    let mut forged = receipt.clone();
    forged.executable_outcome = ProofStatus::Proved;
    forged.unconditional_proved = true;
    assert!(assert_pilot_receipt_honesty(&forged, &project, gate_spec).is_err());

    let mut bad_prog = receipt.clone();
    bad_prog.progress.discharged_by_safety = true;
    assert!(assert_pilot_receipt_honesty(&bad_prog, &project, gate_spec).is_err());

    let mut cfg_flags = pilot_cfg.clone();
    cfg_flags.cxx_flags = vec!["-fno-exceptions".to_string()];
    assert!(verify_cpp_pilot_receipt(&receipt, &mini, &workspace, &cfg_flags)
        .invalidated_axes
        .contains(&PilotInvalidationAxis::CompilerFlags));

    let mut cfg_prof = pilot_cfg.clone();
    cfg_prof.profile_id = "c++26-release".to_string();
    assert!(verify_cpp_pilot_receipt(&receipt, &mini, &workspace, &cfg_prof)
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Profile));

    let gate_hh = mini.join("include/seastar/core/gate.hh");
    let orig_gate_hh = fs::read(&gate_hh).unwrap();
    fs::write(&gate_hh, [orig_gate_hh.as_slice(), b"\n// mutated\n"].concat()).unwrap();
    assert!(verify_cpp_pilot_receipt(&receipt, &mini, &workspace, &pilot_cfg)
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Source));
    fs::write(&gate_hh, &orig_gate_hh).unwrap();

    let staged_antt = workspace.join("antt/Accounting.antt");
    let orig_antt = fs::read(&staged_antt).unwrap();
    fs::write(&staged_antt, [orig_antt.as_slice(), b"\n-- drift\n"].concat()).unwrap();
    assert!(verify_cpp_pilot_receipt(&receipt, &mini, &workspace, &pilot_cfg)
        .invalidated_axes
        .contains(&PilotInvalidationAxis::AnTTLibrary));
    fs::write(&staged_antt, &orig_antt).unwrap();
}

#[test]
fn live_repo_core_suite_alignment_and_coverage_policy() {
    let repo = require_live_cpp_repo!();
    let project = CppProjectConfig::load(&repo).unwrap();
    let cfg = load_config(&repo.join("contracts.toml")).unwrap();
    let profiles = project.declared_profiles(&cfg);

    let report = inspect_cpp_core_suite(&repo).expect("core suite alignment passes");
    assert_eq!(report.status, ProofStatus::Unproved);
    assert!(!report.full_suite_acceptance);
    assert!(!report.progress.discharged_by_safety);
    let registry_path =
        contracts_schema::strict_contained_path(&repo, &cfg.boundaries.registry).unwrap();
    let (registry, _) = load_registry(&registry_path, &repo, true).unwrap();
    assert!(!registry.entries.is_empty());
    assert_eq!(report.boundary_entry_count, registry.entries.len());
    assert_eq!(
        report.boundary_registry_sha256,
        sha256_file(&registry_path).unwrap()
    );
    assert_eq!(report.required_areas.len(), 7);
    assert_eq!(report.areas.len(), 7);
    assert_eq!(
        resolve_cpp_core_area(&project, "gate").unwrap(),
        "gate-closure-accounting"
    );
    assert!(resolve_cpp_core_area(&project, "nonexistent").is_err());

    let cov = audit_cpp_coverage_policy(&repo, None).expect("coverage policy passes");
    assert!(cov.passed);
    assert_eq!(cov.proof_status, ProofStatus::Unproved);
    assert_eq!(cov.declared_profiles.len(), 6);
    assert_eq!(cov.known_unlisted_headers.len(), 5);

    let mut inv_map: BTreeMap<String, Vec<ProfileInventory>> = BTreeMap::new();
    for selected in &profiles {
        let mut profs = Vec::new();
        for pid in &profiles {
            let mut parts = pid.rsplitn(2, '-');
            let mode = parts.next().unwrap().to_string();
            let dialect = parts.next().unwrap().to_string();
            let status = if pid == selected {
                "inventoried"
            } else {
                "unexamined"
            };
            profs.push(ProfileInventory {
                id: pid.clone(),
                dialect,
                mode,
                status: status.to_string(),
                reason: None,
                translation_units: Vec::new(),
                functions: Vec::new(),
                records: Vec::new(),
                unobserved_source_files: Vec::new(),
                error_diagnostic_count: 0,
                input_fingerprint: canonical_json_sha256(&(pid, status)).unwrap(),
            });
        }
        inv_map.insert(selected.clone(), profs);
    }
    let matrix = combine_cpp_profile_matrix(&profiles, &inv_map).unwrap();
    assert_eq!(matrix.declared_profiles.len(), 6);
    assert_eq!(matrix.profiles.len(), 6);
    assert!(matrix.profiles.iter().all(|p| p.status == "inventoried"));

    // Exercise CLI subcommands against live repo
    for argv in [
        vec!["cpp", "verify-assets", "--json"],
        vec!["cpp", "suite", "--json"],
        vec!["cpp", "coverage", "--json"],
        vec!["cpp", "pilot", "anchors", "--name", "align", "--json"],
        vec!["cpp", "pilot", "anchors", "--name", "gate", "--json"],
    ] {
        let parsed = TestCliHarness::try_parse_from(argv).unwrap();
        let mut out = Vec::new();
        assert!(execute_cpp_cli(&repo, &parsed.cpp, &mut out).unwrap());
    }

    // Async target assessment enforces progress.discharged_by_safety == false
    let dep_prop = DependencyPropagationReport {
        root_target: "clang:demo".into(),
        effective_closure_status: ProofStatus::Conditional.to_string(),
        incomplete_dependencies: Vec::new(),
        unsupported_dependencies: Vec::new(),
        axiom_dependencies: Vec::new(),
    };
    let assessment = assess_cpp_async_target(
        "c++23-dev",
        "clang:demo",
        ProofStatus::Conditional,
        None,
        dep_prop,
        None,
        None,
        false,
    )
    .unwrap();
    assert!(!assessment.progress.discharged_by_safety);

    // Sidecar scan works across repo
    let discovered = discover_sidecars(
        &repo,
        &ScanOptions {
            source_roots: cfg.project.source_roots.clone(),
            exclude_prefixes: cfg.project.exclude_prefixes.clone(),
            paths: Vec::new(),
            sidecar_root: None,
        },
    )
    .unwrap();
    assert!(discovered.len() >= 300);
    let _ = scan_repository(&repo, &ScanOptions::default()).unwrap();
}

struct MockPassingExecutor;

impl AnTTExecutor for MockPassingExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let violated = project.files.values().any(|src| src.contains("999999"));
        let verdict = if violated {
            DualKernelVerdict::Rejected
        } else {
            DualKernelVerdict::Passed
        };
        let mut oantt_digests = BTreeMap::new();
        if !violated {
            oantt_digests.insert(
                "Lib.oantt".into(),
                OanttReceiptEntry {
                    module: "Lib".into(),
                    format_version: MIN_OANTT_FORMAT_VERSION,
                    sha256: "a".repeat(64),
                    body_len: 64,
                    axioms_count: 0,
                    holes_count: 0,
                    refused_count: 0,
                },
            );
        }
        let mut receipt = AnTTReceipt {
            schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
            kind: ANTT_RECEIPT_KIND.to_string(),
            project_name: project.project_name.clone(),
            allow_axioms_used: false,
            allow_holes_used: false,
            native_extensions: vec!["nat".into()],
            input_digests: BTreeMap::new(),
            library_digests: BTreeMap::new(),
            oantt_digests,
            tools: AnTTToolIdentity {
                antt_version: "mock".into(),
                antt_sha256: "1".repeat(64),
                antt_core_sha256: "2".repeat(64),
            },
            elaboration: AnTTCheckSummary {
                exit_code: i32::from(violated),
                modules_checked: 1,
                declarations_admitted: u64::from(!violated),
                declarations_rejected: u64::from(violated),
                declarations_with_holes: 0,
                modules: vec![ModuleCheckLine {
                    path: "src/Lib.antt".into(),
                    admitted: u64::from(!violated),
                    rejected: u64::from(violated),
                    with_holes: 0,
                }],
            },
            dual_kernel: AnTTCoreSummary {
                exit_code: i32::from(violated),
                saw_kernel_new: !violated,
                saw_kernel_proved: !violated,
                items_checked: u64::from(!violated),
                shown_theorems: project.shown_theorems.clone(),
                axioms_none_count: if violated {
                    0
                } else {
                    project.shown_theorems.len()
                },
                terminal_passed: !violated,
            },
            verdict,
            receipt_sha256: String::new(),
        };
        receipt.receipt_sha256 = receipt.compute_sha256().unwrap();
        Ok(receipt)
    }
}

#[test]
fn core_suite_runner_and_6_axis_reusability() {
    let repo = require_live_cpp_repo!();
    let suite = build_cpp_core_suite_spec(&repo, "c++23-dev").unwrap();
    let engine = VerificationEngine::new(MockPassingExecutor);
    let mut targets = BTreeMap::new();
    let mut provs = BTreeMap::new();
    for case in &suite.cases {
        let key = (case.profile_id.clone(), case.target_id.clone());
        let is_neg = case.expected_outcome == contracts_verify::suite::CaseExpectedOutcome::Violated;
        let t = VerificationTarget {
            id: case.target_id.clone(),
            qualified_name: case.name.clone(),
            source_file: "include/demo.hh".into(),
            domain: VerificationDomain::Scalar,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::ScalarEval {
                expr: ScalarExpr::Literal { value: 1 },
                env_default: 0,
                expected: if is_neg { 999_999 } else { 1 },
                guard_expr: None,
            },
            active_boundaries: if is_neg {
                Vec::new()
            } else {
                vec![ActiveBoundary {
                    boundary_id: case.external_assumptions[0].clone(),
                    category: "external_ffi_abi".into(),
                    reason: "explicit boundary".into(),
                    assumption_text: case.external_assumptions[0].clone(),
                }]
            },
            internal_dependencies: Vec::new(),
            async_progress: None,
        };
        targets.insert(key.clone(), t);
        let p = CaseProvenance::seal(
            case.target_id.clone(),
            case.profile_id.clone(),
            "a".repeat(40),
            false,
            canonical_json_sha256(&case.name).unwrap(),
            "b".repeat(64),
            "c".repeat(64),
            "d".repeat(64),
            "e".repeat(64),
            "f".repeat(64),
            case.external_assumptions.clone(),
        )
        .unwrap();
        provs.insert(key, p);
    }

    let report: SuiteRunReport = run_cpp_core_suite(&suite, &engine, &targets, &provs).unwrap();
    assert!(report.passed);
    assert!(!report.progress.discharged_by_safety);
    let same = check_cpp_suite_reusability(&report, &report).unwrap();
    assert!(same.invalidated_cases.is_empty());

    let first_key = provs.keys().next().unwrap().clone();
    let mut mutated_provs = provs.clone();
    mutated_provs.get_mut(&first_key).unwrap().source_sha256 = "9".repeat(64);
    let report2 = run_cpp_core_suite(&suite, &engine, &targets, &mutated_provs).unwrap();
    let diff = check_cpp_suite_reusability(&report, &report2).unwrap();
    assert_eq!(diff.invalidated_cases.len(), 1);
    assert!(diff
        .invalidated_axes
        .contains(&SuiteInvalidationAxis::Source));
}
