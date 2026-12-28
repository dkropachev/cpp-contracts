use clap::Parser;
use contracts_antt::{
    AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput, AnTTReceipt, AnTTToolIdentity,
    DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
    ANTT_RECEIPT_SCHEMA_VERSION, MIN_OANTT_FORMAT_VERSION,
};
use contracts_boundaries::load_registry;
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
use contracts_seastar::cli::{execute as execute_seastar_cli, Args as SeastarCliArgs};
use contracts_seastar::{
    assert_pilot_receipt_honesty, assess_seastar_async_target, audit_seastar_coverage_policy,
    build_seastar_core_suite_spec, build_seastar_pilot_config, check_seastar_suite_reusability,
    combine_seastar_profile_matrix, embedded_seastar_manifest_sha256, find_core_fixture,
    find_harness, find_seastar_model, inspect_seastar_core_suite, pilot_spec,
    prepare_seastar_pilot_workspace, resolve_seastar_core_area, run_seastar_core_suite,
    stage_all_harnesses, stage_core_suite_fixtures, stage_seastar_models,
    verify_embedded_harnesses_and_fixtures, verify_embedded_seastar_manifest,
    verify_pilot_source_anchors, verify_seastar_pilot_receipt, SeastarPilotKind,
    CLANG_CODEGEN_REPRESENTATION, CLANG_COMPILER_BOUNDARY_ID, EMBEDDED_ANTT_COUNT,
    EMBEDDED_MODEL_TOTAL, SEASTAR_CORE_FIXTURES, SEASTAR_DECLARED_PROFILES,
    SEASTAR_FIXTURE_METADATA, SEASTAR_HARNESSES, SEASTAR_UNLISTED_HEADERS,
};
use contracts_sidecar::{discover_sidecars, scan_repository, ScanOptions};
use contracts_verify::cpp_engines::asynchronous::{DependencyPropagationReport, ShardModel};
use contracts_verify::engine::{AnTTExecutor, VerificationEngine};
use contracts_verify::model::{
    ActiveBoundary, ObligationSpec, ScalarExpr, VerificationDomain, VerificationTarget,
};
use contracts_verify::suite::{
    CaseProvenance, InvalidationAxis as SuiteInvalidationAxis, SuiteRunReport, CORE_SEASTAR_AREAS,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

const DEFAULT_LOCAL_SEASTAR_ROOT: &str = "/extra/dkropachev/seastar-contracts-migration";

#[derive(Debug, Parser)]
struct TestCliHarness {
    #[command(flatten)]
    seastar: SeastarCliArgs,
}

fn live_seastar_root() -> Option<PathBuf> {
    if let Ok(env_root) = std::env::var("SEASTAR_ROOT") {
        let p = PathBuf::from(&env_root);
        assert!(
            p.is_dir(),
            "SEASTAR_ROOT was explicitly set to `{env_root}` but directory does not exist"
        );
        return Some(p);
    }
    let p = PathBuf::from(DEFAULT_LOCAL_SEASTAR_ROOT);
    if p.is_dir() {
        Some(p)
    } else if std::env::var("SEASTAR_REQUIRE_LIVE").ok().as_deref() == Some("1") {
        panic!("SEASTAR_REQUIRE_LIVE=1 but live Seastar checkout missing at `{DEFAULT_LOCAL_SEASTAR_ROOT}`");
    } else {
        None
    }
}

macro_rules! require_live_seastar {
    () => {
        match live_seastar_root() {
            Some(p) => p,
            None => {
                eprintln!("skipping live Seastar integration test (no local checkout; set SEASTAR_ROOT to run)");
                return;
            }
        }
    };
}

// ============================================================================
// 1. Embedded `.antt` + `.rt` library & constructive purity tests
// ============================================================================

#[test]
fn embedded_seastar_models_pass_manifest_and_constructive_audit() {
    let digests = verify_embedded_seastar_manifest().expect("manifest and constructive audit pass");
    assert_eq!(digests.len(), EMBEDDED_MODEL_TOTAL);
    assert_eq!(EMBEDDED_ANTT_COUNT, 28);
    assert_eq!(EMBEDDED_MODEL_TOTAL, 29);

    assert!(find_seastar_model("Accounting").is_some());
    assert!(find_seastar_model("GateMethods").is_some());
    assert!(find_seastar_model("GateDrain.rt").is_some());
    assert!(find_seastar_model("Observe").is_some());

    let manifest_sha = embedded_seastar_manifest_sha256();
    assert_eq!(manifest_sha.len(), 64);

    let tmp = TempDir::new().unwrap();
    let staged = stage_seastar_models(&tmp.path().join("models")).expect("stage cleanly");
    assert_eq!(staged.antt_count, 28);
    assert_eq!(staged.rt_count, 1);
    assert_eq!(staged.staged_files.len(), 29);
    assert_eq!(staged.manifest_sha256, manifest_sha);
    for (rel, sha) in &staged.staged_files {
        let on_disk = sha256_file(&staged.dest_dir.join(rel)).unwrap();
        assert_eq!(&on_disk, sha);
    }
}

#[test]
fn staging_seastar_models_refuses_symlink_destination() {
    let tmp = TempDir::new().unwrap();
    let real_dir = tmp.path().join("real");
    fs::create_dir_all(&real_dir).unwrap();
    let link_dir = tmp.path().join("link");
    symlink(&real_dir, &link_dir).unwrap();

    let err = stage_seastar_models(&link_dir).expect_err("symlink destination must fail closed");
    assert!(err.to_string().to_lowercase().contains("symlink"));
}

#[test]
fn constructive_auditor_rejects_injected_axiom_or_hole() {
    let bad_axiom = "axiom bogus : Type\n";
    assert!(contracts_antt::require_constructive_source("Bad.antt", bad_axiom).is_err());

    let bad_hole = "pub f : Nat\nf = ?hole\n";
    assert!(contracts_antt::require_constructive_source("Hole.antt", bad_hole).is_err());
}

// ============================================================================
// 2. Embedded harnesses & core-suite fixtures tests
// ============================================================================

#[test]
fn embedded_harnesses_and_fixtures_verify_and_stage_with_seastar_include() {
    let digests = verify_embedded_harnesses_and_fixtures().expect("all hashes verified");
    assert_eq!(SEASTAR_HARNESSES.len(), 7);
    assert_eq!(SEASTAR_CORE_FIXTURES.len(), 8);
    assert_eq!(SEASTAR_FIXTURE_METADATA.len(), 2);
    assert_eq!(digests.len(), 17);

    assert!(find_harness("align-harness.cc").is_some());
    assert!(find_harness("gate-harness.cc").is_some());
    assert!(find_harness("gate-runtime-hooks.cc").is_some());
    assert!(find_core_fixture("deferred.cc").is_some());
    assert!(find_core_fixture("deferred.cc.contracts.hpp").is_some());

    let tmp = TempDir::new().unwrap();
    let fake_seastar = tmp.path().join("seastar");
    fs::create_dir_all(fake_seastar.join("include")).unwrap();

    let staged_h = stage_all_harnesses(&tmp.path().join("harnesses"), &fake_seastar).unwrap();
    assert_eq!(staged_h.staged_files.len(), 7);
    assert_eq!(
        staged_h.include_flag,
        format!("-I{}", fake_seastar.join("include").display())
    );

    let staged_f = stage_core_suite_fixtures(&tmp.path().join("fixtures"), &fake_seastar).unwrap();
    assert_eq!(staged_f.staged_files.len(), 10);
    assert!(staged_f.dest_dir.join("deferred.cc.contracts.hpp").is_file());
}

#[test]
fn staging_harnesses_rejects_unknown_name_and_symlinked_include() {
    let tmp = TempDir::new().unwrap();
    let real_seastar = tmp.path().join("real-seastar");
    fs::create_dir_all(real_seastar.join("include")).unwrap();
    assert!(
        contracts_seastar::stage_harness("nonexistent.cc", &tmp.path().join("out"), &real_seastar)
            .is_err()
    );

    let fake_root = tmp.path().join("fake-seastar");
    fs::create_dir_all(&fake_root).unwrap();
    symlink(real_seastar.join("include"), fake_root.join("include")).unwrap();
    assert!(stage_all_harnesses(&tmp.path().join("h"), &fake_root).is_err());
}

// ============================================================================
// 3. Executable pilots (`align` and `gate`), #219 honesty, & 10-axis invalidation
// ============================================================================

#[test]
fn pilot_configs_enforce_per_pilot_cxx_flags_and_runtime_boundary_hooks() {
    let tmp = TempDir::new().unwrap();
    let seastar = tmp.path().join("seastar");
    fs::create_dir_all(seastar.join("include")).unwrap();

    let align_cfg = build_seastar_pilot_config(
        &seastar,
        SeastarPilotKind::Align,
        "c++23-dev",
        tmp.path(),
        None,
        Vec::new(),
        true,
    )
    .unwrap();
    assert_eq!(align_cfg.pilot_name, "align");
    assert_eq!(align_cfg.cxx_flags, vec!["-fno-exceptions"]);
    assert!(align_cfg.extra_sources.is_empty());
    assert!(align_cfg
        .runtime_boundary_hooks
        .contains(&CLANG_COMPILER_BOUNDARY_ID.to_string()));
    assert_eq!(align_cfg.include_dirs, vec![seastar.join("include")]);

    for prof in SEASTAR_DECLARED_PROFILES {
        let gate_cfg = build_seastar_pilot_config(
            &seastar,
            SeastarPilotKind::Gate,
            prof,
            tmp.path(),
            None,
            Vec::new(),
            true,
        )
        .unwrap();
        assert_eq!(gate_cfg.pilot_name, "gate");
        assert_eq!(
            gate_cfg.cxx_flags,
            vec!["-fexceptions", "-DSEASTAR_SCHEDULING_GROUPS_COUNT=16"]
        );
        assert_eq!(
            gate_cfg.extra_sources,
            vec![PathBuf::from("harnesses/gate-runtime-hooks.cc")]
        );
        assert!(gate_cfg.runtime_boundary_hooks.len() >= 4);
        assert!(gate_cfg
            .runtime_boundary_hooks
            .contains(&CLANG_COMPILER_BOUNDARY_ID.to_string()));
        assert!(gate_cfg
            .runtime_boundary_hooks
            .contains(&"ffi/glibc-libstdcxx-runtime".to_string()));
    }

    // Unlisted profile fails closed.
    assert!(build_seastar_pilot_config(
        &seastar,
        SeastarPilotKind::Gate,
        "c++20-dev",
        tmp.path(),
        None,
        Vec::new(),
        true,
    )
    .is_err());
}

#[test]
fn live_seastar_pilot_anchors_and_workspace_staging_for_align_and_gate() {
    let seastar = require_live_seastar!();
    let tmp = TempDir::new().unwrap();

    for (kind, expected_anchors) in [
        (SeastarPilotKind::Align, 4usize),
        (SeastarPilotKind::Gate, 5usize),
    ] {
        let anchors = verify_pilot_source_anchors(&seastar, kind).expect("anchors valid");
        assert_eq!(anchors.proof_status, ProofStatus::Unproved);
        assert!(!anchors.progress_discharged_by_safety);
        assert!(anchors.compiler_boundary_enforced);
        assert_eq!(anchors.codegen_representation, CLANG_CODEGEN_REPRESENTATION);
        assert_eq!(anchors.verified_anchors.len(), expected_anchors);
        assert_eq!(anchors.pending_sidecar_targets, 0);
        for a in &anchors.verified_anchors {
            assert_eq!(a.annotation_status, AnnotationStatus::Ready);
            assert_eq!(a.proof_status, ProofStatus::Unproved);
        }

        let prepared = prepare_seastar_pilot_workspace(
            &seastar,
            kind,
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
            .join(format!("harnesses/{}", pilot_spec(kind).harness_name))
            .is_file());
        assert!(prepared
            .staged_config
            .exec
            .as_ref()
            .unwrap()
            .pilots
            .contains_key(kind.as_str()));
    }
}

/// Build a complete synthetic mini-Seastar checkout + sealed `PilotEvidenceReceipt`
/// so we can deterministically test EVERY single one of the 10 invalidation axes
/// and #219 non-promotion without requiring live `antt` binaries on the host.
fn build_synthetic_pilot_fixture(
    seastar_src: &Path,
    kind: SeastarPilotKind,
) -> (TempDir, PathBuf, PathBuf, contracts_exec::pilot::PilotConfig, PilotEvidenceReceipt) {
    let tmp = TempDir::new().unwrap();
    let mini_seastar = tmp.path().join("mini-seastar");
    fs::create_dir_all(mini_seastar.join("include/seastar/core")).unwrap();
    fs::create_dir_all(mini_seastar.join("contracts")).unwrap();

    let spec = pilot_spec(kind);
    fs::copy(
        seastar_src.join(spec.header_relpath),
        mini_seastar.join(spec.header_relpath),
    )
    .unwrap();
    fs::copy(
        seastar_src.join(spec.sidecar_relpath),
        mini_seastar.join(spec.sidecar_relpath),
    )
    .unwrap();
    fs::copy(
        seastar_src.join("contracts/boundaries.toml"),
        mini_seastar.join("contracts/boundaries.toml"),
    )
    .unwrap();
    fs::copy(
        seastar_src.join("contracts/verifier.rev"),
        mini_seastar.join("contracts/verifier.rev"),
    )
    .unwrap();
    fs::copy(
        seastar_src.join("contracts.toml"),
        mini_seastar.join("contracts.toml"),
    )
    .unwrap();

    let work_dir = tmp.path().join("work");
    let prepared = prepare_seastar_pilot_workspace(
        &mini_seastar,
        kind,
        "c++23-dev",
        &work_dir,
        None,
        Vec::new(),
        false,
    )
    .unwrap();

    // Create dummy tool binaries + LLVM IR + minimal valid ELF64 relocatable object on disk.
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

    // Compile a tiny real object file via local clang++ (or craft valid ELF64) so `parse_elf64_object` passes!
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

    let mut model_file_sha256s = BTreeMap::new();
    for (rel, sha) in verify_embedded_seastar_manifest().unwrap() {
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
    compiler_flags.push(format!("-I{}", prepared.workspace_dir.join("include").display()));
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
    for extra in spec.extra_harnesses {
        let rel = format!("harnesses/{extra}");
        let sha = sha256_file(&prepared.workspace_dir.join(&rel)).unwrap();
        extra_source_sha256s.insert(rel, sha);
    }

    let mut stage1 = PilotStage1Source {
        header_relpath: spec.header_relpath.to_string(),
        header_sha256: sha256_file(&mini_seastar.join(spec.header_relpath)).unwrap(),
        sidecar_relpath: spec.sidecar_relpath.to_string(),
        sidecar_sha256: sha256_file(&mini_seastar.join(spec.sidecar_relpath)).unwrap(),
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

    let (reg, _) = load_registry(
        &mini_seastar.join("contracts/boundaries.toml"),
        &mini_seastar,
        false,
    )
    .unwrap();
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
        boundary_registry_sha256: sha256_file(&mini_seastar.join("contracts/boundaries.toml"))
            .unwrap(),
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
        lock_file_sha256: Some(sha256_file(&mini_seastar.join("contracts/verifier.rev")).unwrap()),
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
        pilot_name: spec.name.to_string(),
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

    (
        tmp,
        mini_seastar,
        prepared.workspace_dir,
        prepared.pilot_config,
        receipt,
    )
}

#[test]
fn pilot_10_axis_invalidation_and_219_non_promotion() {
    let seastar_src = require_live_seastar!();
    let (_tmp, mini_seastar, workspace, pilot_cfg, receipt) =
        build_synthetic_pilot_fixture(&seastar_src, SeastarPilotKind::Gate);

    // Baseline receipt verifies cleanly across all 10 axes!
    assert_pilot_receipt_honesty(&receipt, pilot_spec(SeastarPilotKind::Gate)).unwrap();
    let baseline = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(
        baseline.valid,
        "baseline should verify cleanly, diagnostics={:?}",
        baseline.diagnostics
    );

    // Negative: promoting #219 compiler boundary to `proved` is forbidden!
    let mut forged = receipt.clone();
    forged.executable_outcome = ProofStatus::Conditional;
    forged.receipt_sha256 = forged.compute_sha256().unwrap();
    assert!(!verify_seastar_pilot_receipt(&forged, &mini_seastar, &workspace, &pilot_cfg).valid);
    assert!(
        serde_json::from_value::<PilotEvidenceReceipt>(serde_json::to_value(&forged).unwrap())
            .is_err()
    );
    forged.executable_outcome = ProofStatus::Proved;
    forged.unconditional_proved = true;
    assert!(assert_pilot_receipt_honesty(&forged, pilot_spec(SeastarPilotKind::Gate)).is_err());
    let forged_json = serde_json::to_string(&forged).unwrap();
    assert!(
        serde_json::from_str::<PilotEvidenceReceipt>(&forged_json).is_err(),
        "PilotEvidenceReceipt Deserialize must reject #219 promotion to proved"
    );

    // Negative: progress.discharged_by_safety = true is forbidden!
    let mut bad_prog = receipt.clone();
    bad_prog.progress.discharged_by_safety = true;
    assert!(assert_pilot_receipt_honesty(&bad_prog, pilot_spec(SeastarPilotKind::Gate)).is_err());

    // Axis 3 (CompilerFlags): drop `-fexceptions`
    // A relocatable object receipt cannot be replayed as a PIE build.
    let mut cfg_pie = pilot_cfg.clone();
    cfg_pie.link_pie_executable = true;
    let linked = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &cfg_pie);
    assert!(!linked.valid);

    let mut cfg_flags = pilot_cfg.clone();
    cfg_flags.cxx_flags = vec!["-fno-exceptions".to_string()];
    let r_flags = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &cfg_flags);
    assert!(!r_flags.valid);
    assert!(r_flags
        .invalidated_axes
        .contains(&PilotInvalidationAxis::CompilerFlags));

    // Axis 4 (Profile): change expected profile
    let mut cfg_prof = pilot_cfg.clone();
    cfg_prof.profile_id = "c++26-release".to_string();
    let r_prof = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &cfg_prof);
    assert!(!r_prof.valid);
    assert!(r_prof
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Profile));

    // Axis 6 (BoundaryRegistry via runtime_boundary_hooks drift)
    let mut cfg_hooks = pilot_cfg.clone();
    cfg_hooks.runtime_boundary_hooks = vec![CLANG_COMPILER_BOUNDARY_ID.to_string()];
    let r_hooks = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &cfg_hooks);
    assert!(!r_hooks.valid);
    assert!(r_hooks
        .invalidated_axes
        .contains(&PilotInvalidationAxis::BoundaryRegistry));

    // Axis 10 (Receipt): tamper receipt_sha256
    let mut bad_seal = receipt.clone();
    bad_seal.receipt_sha256 = "0".repeat(64);
    let r_seal = verify_seastar_pilot_receipt(&bad_seal, &mini_seastar, &workspace, &pilot_cfg);
    assert!(!r_seal.valid);
    assert!(r_seal
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Receipt));

    // Mutate on-disk artifacts for Axes 1, 2, 5, 6, 7, 8, 9!
    // Axis 1 (Source): mutate live gate.hh
    let gate_hh = mini_seastar.join("include/seastar/core/gate.hh");
    let orig_gate_hh = fs::read(&gate_hh).unwrap();
    fs::write(&gate_hh, [orig_gate_hh.as_slice(), b"\n// mutated\n"].concat()).unwrap();
    let r_src = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_src
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Source));
    fs::write(&gate_hh, &orig_gate_hh).unwrap();

    // Axis 2 (Sidecar): mutate live gate.hh.contracts.hpp
    let gate_sc = mini_seastar.join("include/seastar/core/gate.hh.contracts.hpp");
    let orig_gate_sc = fs::read(&gate_sc).unwrap();
    fs::write(&gate_sc, [orig_gate_sc.as_slice(), b"\n// mutated\n"].concat()).unwrap();
    let r_sc = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_sc
        .invalidated_axes
        .contains(&PilotInvalidationAxis::Sidecar));
    fs::write(&gate_sc, &orig_gate_sc).unwrap();

    // Axis 5 (AnTTLibrary): mutate staged Accounting.antt
    let staged_antt = workspace.join("antt/Accounting.antt");
    let orig_antt = fs::read(&staged_antt).unwrap();
    fs::write(&staged_antt, [orig_antt.as_slice(), b"\n-- drift\n"].concat()).unwrap();
    let r_antt = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_antt
        .invalidated_axes
        .contains(&PilotInvalidationAxis::AnTTLibrary));
    fs::write(&staged_antt, &orig_antt).unwrap();

    // Axis 6 (BoundaryRegistry): mutate live boundaries.toml
    let b_toml = mini_seastar.join("contracts/boundaries.toml");
    let orig_b = fs::read(&b_toml).unwrap();
    fs::write(&b_toml, [orig_b.as_slice(), b"\n# drift\n"].concat()).unwrap();
    let r_b = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_b
        .invalidated_axes
        .contains(&PilotInvalidationAxis::BoundaryRegistry));
    fs::write(&b_toml, &orig_b).unwrap();

    // Axis 7 (LlvmIr): mutate .ll
    let ll_path = PathBuf::from(&receipt.stage2_llvm_ir.llvm_ir_path);
    let orig_ll = fs::read(&ll_path).unwrap();
    fs::write(&ll_path, [orig_ll.as_slice(), b"; drift\n"].concat()).unwrap();
    let r_ll = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_ll
        .invalidated_axes
        .contains(&PilotInvalidationAxis::LlvmIr));
    fs::write(&ll_path, &orig_ll).unwrap();

    // Axis 8 (ObjectAsm): mutate .o
    let obj_path = PathBuf::from(&receipt.stage3_x86_64.object_path);
    let orig_obj = fs::read(&obj_path).unwrap();
    fs::write(&obj_path, [orig_obj.as_slice(), b"\x90"].concat()).unwrap();
    let r_obj = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_obj
        .invalidated_axes
        .contains(&PilotInvalidationAxis::ObjectAsm));
    fs::write(&obj_path, &orig_obj).unwrap();

    // Axis 9 (ToolchainDigest): mutate live contracts/verifier.rev
    let vrev = mini_seastar.join("contracts/verifier.rev");
    let orig_vrev = fs::read(&vrev).unwrap();
    fs::write(&vrev, format!("{}\n", "b".repeat(40))).unwrap();
    let r_tc = verify_seastar_pilot_receipt(&receipt, &mini_seastar, &workspace, &pilot_cfg);
    assert!(r_tc
        .invalidated_axes
        .contains(&PilotInvalidationAxis::ToolchainDigest));
    fs::write(&vrev, &orig_vrev).unwrap();
}

// ============================================================================
// 4. 7-area core-suite alignment & 6-axis provenance invalidation tests
// ============================================================================

#[test]
fn live_seastar_core_suite_alignment_covers_all_7_areas_without_promoting_proofs() {
    let seastar = require_live_seastar!();
    let report = inspect_seastar_core_suite(&seastar).expect("core suite alignment passes");

    assert_eq!(report.status, ProofStatus::Unproved);
    assert!(!report.full_suite_acceptance);
    assert!(!report.progress.discharged_by_safety);
    assert_eq!(report.progress.outcome, ProofStatus::Unproved);
    assert_eq!(report.boundary_entry_count, 27);
    assert_eq!(report.required_areas.len(), 7);
    assert_eq!(report.areas.len(), 7);

    for area in CORE_SEASTAR_AREAS {
        let rec = report.areas.get(*area).expect("missing core area");
        assert_eq!(rec.status, ProofStatus::Unproved);
        assert_eq!(rec.mir_status, ProofStatus::Unproved);
        assert!(!rec.retained_anchors.is_empty());
        for sc in &rec.sidecars {
            assert_eq!(sc.proof_status, ProofStatus::Unproved);
        }
    }

    // Verify alias resolution + unknown area rejection.
    assert_eq!(
        resolve_seastar_core_area("gate").unwrap(),
        "gate-closure-accounting"
    );
    assert_eq!(
        resolve_seastar_core_area("shard-ownership").unwrap(),
        "shard-ownership"
    );
    assert!(resolve_seastar_core_area("unknown-area").is_err());
}

struct MockSuiteExecutor;

impl AnTTExecutor for MockSuiteExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let violated = project.files.values().any(|v| v.contains("999999"));
        let verdict = if violated {
            DualKernelVerdict::Rejected
        } else {
            DualKernelVerdict::Passed
        };
        let mut oantt_digests = BTreeMap::new();
        if !violated {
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
        }
        let mut r = AnTTReceipt {
            schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
            kind: ANTT_RECEIPT_KIND.to_string(),
            project_name: project.project_name.clone(),
            allow_axioms_used: false,
            allow_holes_used: false,
            native_extensions: project.native_extensions.clone(),
            input_digests: BTreeMap::new(),
            library_digests: BTreeMap::new(),
            oantt_digests,
            tools: AnTTToolIdentity {
                antt_version: "antt mock".to_string(),
                antt_sha256: "a".repeat(64),
                antt_core_sha256: "b".repeat(64),
            },
            elaboration: AnTTCheckSummary {
                exit_code: i32::from(violated),
                modules_checked: 1,
                declarations_admitted: u64::from(!violated),
                declarations_rejected: u64::from(violated),
                declarations_with_holes: 0,
                modules: vec![ModuleCheckLine {
                    path: "src/Lib.antt".to_string(),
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
        r.receipt_sha256 = r.compute_sha256().unwrap();
        Ok(r)
    }
}

fn run_mock_7_area_suite(
    source_sha: &str,
    contracts_sha: &str,
    deps_sha: &str,
    model_sha: &str,
    profile_sha: &str,
    toolchain_sha: &str,
) -> SuiteRunReport {
    let suite = build_seastar_core_suite_spec("c++23-dev").unwrap();
    let mut targets = BTreeMap::new();
    let mut provenances = BTreeMap::new();

    for case in &suite.cases {
        let is_neg = case.name.ends_with("-negative");
        let target = VerificationTarget {
            id: case.target_id.clone(),
            qualified_name: case.name.clone(),
            source_file: "include/seastar/core/gate.hh".to_string(),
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
                    category: "external_ffi_abi".to_string(),
                    reason: "explicit boundary".to_string(),
                    assumption_text: case.external_assumptions[0].clone(),
                }]
            },
            internal_dependencies: Vec::new(),
            async_progress: None,
        };
        let prov = CaseProvenance::seal(
            &case.target_id,
            &case.profile_id,
            "a1b0600f01af1d079e52892a892c659f10673ef8",
            false,
            source_sha,
            contracts_sha,
            deps_sha,
            model_sha,
            profile_sha,
            toolchain_sha,
            case.external_assumptions.clone(),
        )
        .unwrap();
        let key = (case.profile_id.clone(), case.target_id.clone());
        targets.insert(key.clone(), target);
        provenances.insert(key, prov);
    }

    let engine = VerificationEngine::new(MockSuiteExecutor);
    run_seastar_core_suite(&suite, &engine, &targets, &provenances).unwrap()
}

#[test]
fn declarative_7_area_suite_and_6_axis_invalidation() {
    let base = "1".repeat(64);
    let mutated = "2".repeat(64);

    let r0 = run_mock_7_area_suite(&base, &base, &base, &base, &base, &base);
    assert!(r0.passed);
    assert_eq!(r0.area_coverage.len(), 7);
    assert!(!r0.progress.discharged_by_safety);

    // Identical run -> reusable across all 14 cases, zero invalidations.
    let r_same = run_mock_7_area_suite(&base, &base, &base, &base, &base, &base);
    let diff_same = check_seastar_suite_reusability(&r0, &r_same).unwrap();
    assert!(diff_same.all_valid);
    assert!(diff_same.invalidated_axes.is_empty());
    assert_eq!(diff_same.reusable_cases.len(), 14);

    // Mutate each of the 6 provenance axes individually and verify exact attribution.
    let cases = [
        (
            SuiteInvalidationAxis::Source,
            run_mock_7_area_suite(&mutated, &base, &base, &base, &base, &base),
        ),
        (
            SuiteInvalidationAxis::Contracts,
            run_mock_7_area_suite(&base, &mutated, &base, &base, &base, &base),
        ),
        (
            SuiteInvalidationAxis::Dependencies,
            run_mock_7_area_suite(&base, &base, &mutated, &base, &base, &base),
        ),
        (
            SuiteInvalidationAxis::Model,
            run_mock_7_area_suite(&base, &base, &base, &mutated, &base, &base),
        ),
        (
            SuiteInvalidationAxis::Profile,
            run_mock_7_area_suite(&base, &base, &base, &base, &mutated, &base),
        ),
        (
            SuiteInvalidationAxis::Toolchain,
            run_mock_7_area_suite(&base, &base, &base, &base, &base, &mutated),
        ),
    ];

    for (axis, mutated_report) in cases {
        let diff = check_seastar_suite_reusability(&r0, &mutated_report).unwrap();
        assert!(!diff.all_valid);
        assert!(diff.stale_reuse_refused);
        assert_eq!(diff.invalidated_axes, vec![axis]);
    }

    // Async shard ownership violation fails safety without discharging progress.
    let mut shard = ShardModel::new();
    shard.allocate_resource("gate-0", 0).unwrap();
    let _ = shard.access_resource(1, "gate-0");
    let dep = DependencyPropagationReport {
        root_target: "clang:0000".to_string(),
        effective_closure_status: "extracted".to_string(),
        incomplete_dependencies: Vec::new(),
        unsupported_dependencies: Vec::new(),
        axiom_dependencies: Vec::new(),
    };
    let async_res = assess_seastar_async_target(
        "c++23-dev",
        "clang:0000",
        ProofStatus::Conditional,
        Some(&shard),
        dep,
        None,
        None,
        false,
    )
    .unwrap();
    assert_eq!(async_res.safety_status, ProofStatus::Violated);
    assert!(!async_res.progress.discharged_by_safety);
}

// ============================================================================
// 5. Coverage policy (6 profiles + 5 known unlisted headers) tests
// ============================================================================

#[test]
fn live_seastar_coverage_policy_verifies_6_profiles_and_5_unlisted_headers() {
    let seastar = require_live_seastar!();
    let report = audit_seastar_coverage_policy(&seastar, None).expect("coverage policy passes");

    assert!(
        report.passed,
        "expected coverage policy pass, diagnostics={:?}",
        report.diagnostics
    );
    assert_eq!(report.proof_status, ProofStatus::Unproved);
    assert_eq!(report.declared_profiles.len(), 6);
    assert!(report.missing_profiles.is_empty());
    assert_eq!(report.known_unlisted_headers.len(), 5);
    for h in &report.known_unlisted_headers {
        assert!(SEASTAR_UNLISTED_HEADERS.contains(&h.header.as_str()));
        assert!(h.ready_targets > 0);
        assert_eq!(h.pending_targets, 0);
        assert_eq!(h.proof_status, ProofStatus::Unproved);
    }

    // Negative: providing an incomplete CMake header list MUST report unlisted headers fail-closed!
    let mut partial = BTreeSet::new();
    partial.insert("include/seastar/core/gate.hh".to_string());
    let partial_report = audit_seastar_coverage_policy(&seastar, Some(&partial)).unwrap();
    assert!(!partial_report.passed);
    assert!(!partial_report.header_policy.unlisted_headers.is_empty());
}

#[test]
fn six_profile_configuration_matrix_combines_cleanly() {
    let mut reports = BTreeMap::new();
    for selected in SEASTAR_DECLARED_PROFILES {
        let mut profiles = Vec::new();
        for pid in SEASTAR_DECLARED_PROFILES {
            let mut parts = pid.rsplitn(2, '-');
            let mode = parts.next().unwrap().to_string();
            let dialect = parts.next().unwrap().to_string();
            let status = if pid == selected {
                "inventoried"
            } else {
                "unexamined"
            };
            profiles.push(ProfileInventory {
                id: (*pid).to_string(),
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
        reports.insert((*selected).to_string(), profiles);
    }
    let matrix = combine_seastar_profile_matrix(&reports).unwrap();
    assert_eq!(matrix.declared_profiles.len(), 6);
    assert_eq!(matrix.profiles.len(), 6);
    assert!(matrix.profiles.iter().all(|p| p.status == "inventoried"));
}

// ============================================================================
// 6. CLI subcommand tree & live thinned Seastar overlay validation
// ============================================================================

#[test]
fn cli_subcommands_parse_and_execute_against_live_seastar() {
    let seastar = require_live_seastar!();

    for argv in [
        vec!["seastar-test", "verify-assets", "--json"],
        vec!["seastar-test", "suite", "--json"],
        vec!["seastar-test", "suite", "--area", "gate", "--json"],
        vec!["seastar-test", "coverage", "--json"],
        vec!["seastar-test", "pilot", "anchors", "--name", "align", "--json"],
        vec!["seastar-test", "pilot", "anchors", "--name", "gate", "--json"],
    ] {
        let parsed = TestCliHarness::try_parse_from(&argv)
            .unwrap_or_else(|e| panic!("failed to parse {argv:?}: {e}"));
        let mut buf = Vec::new();
        let ok = execute_seastar_cli(&seastar, &parsed.seastar, &mut buf)
            .unwrap_or_else(|e| panic!("failed to execute {argv:?}: {e}"));
        assert!(ok, "command {argv:?} returned false");
        let parsed_json: serde_json::Value =
            serde_json::from_slice(&buf).expect("valid canonical JSON output");
        assert!(parsed_json.is_object());
    }
}

#[test]
fn live_seastar_thinned_overlay_invariants() {
    let seastar = require_live_seastar!();

    // 1. contracts.toml is valid, pins verifier.rev, has 6 profiles, zero axioms/holes.
    let cfg = load_config(&seastar.join("contracts.toml")).expect("valid contracts.toml");
    assert_eq!(cfg.project.name, "seastar");
    assert_eq!(cfg.toolchain.lock_file, "contracts/verifier.rev");
    assert!(!cfg.toolchain.allow_axioms);
    assert!(!cfg.toolchain.allow_holes);
    assert_eq!(cfg.profiles.len(), 6);

    // 2. contracts/verifier.rev is a clean 40-char lowercase Git SHA; toolchain.lock.json is gone.
    let rev = fs::read_to_string(seastar.join("contracts/verifier.rev")).unwrap();
    let rev = rev.trim();
    assert_eq!(rev.len(), 40);
    assert!(rev
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)));
    assert!(!seastar.join("contracts/toolchain.lock.json").exists());
    assert!(!seastar.join("contracts/executable-pilot").exists());
    assert!(!seastar.join("contracts/core-suite/fixtures").exists());
    assert!(!seastar.join("contracts/coverage/header-checks.cmake").exists());
    assert!(!seastar.join("contracts/coverage/initial-backlog.json").exists());
    assert!(!seastar.join("contracts/ci/contexts.json").exists());

    // 3. boundaries.toml validates with all 27 entries.
    let (reg, summary) =
        load_registry(&seastar.join("contracts/boundaries.toml"), &seastar, false).unwrap();
    assert_eq!(reg.entries.len(), 27);
    assert_eq!(summary.entry_count, 27);

    // 4. All 323 *.contracts.hpp sidecars remain untouched with 0 pending targets.
    let opts = ScanOptions {
        source_roots: cfg.project.source_roots.clone(),
        exclude_prefixes: cfg.project.exclude_prefixes.clone(),
        paths: Vec::new(),
    };
    let discovered = discover_sidecars(&seastar, &opts).unwrap();
    assert_eq!(discovered.len(), 323);
    let backlog = scan_repository(&seastar, &opts).unwrap();
    assert_eq!(backlog.sidecar_files, 323);
    assert_eq!(backlog.ready, 9069);
    assert_eq!(backlog.pending, 0);
    assert_eq!(backlog.proof_status, ProofStatus::Unproved);

    // 5. Zero Python files under contracts/.
    fn count_py(dir: &Path) -> usize {
        let mut count = 0;
        if let Ok(entries) = fs::read_dir(dir) {
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    count += count_py(&p);
                } else if p.extension().and_then(|s| s.to_str()) == Some("py") {
                    count += 1;
                }
            }
        }
        count
    }
    assert_eq!(count_py(&seastar.join("contracts")), 0);
}

#[test]
fn seastar_domain_classification_and_new_cli_subcommands_parse() {
    use contracts_seastar::classify_seastar_source_domain;
    assert_eq!(
        classify_seastar_source_domain("include/seastar/core/align.hh"),
        VerificationDomain::Scalar
    );
    assert_eq!(
        classify_seastar_source_domain("include/seastar/core/gate.hh"),
        VerificationDomain::Interference
    );
    assert_eq!(
        classify_seastar_source_domain("include/seastar/core/future.hh"),
        VerificationDomain::AsyncFrameLifetime
    );
    assert_eq!(
        classify_seastar_source_domain("include/seastar/http/httpd.hh"),
        VerificationDomain::Boundary
    );
    assert_eq!(
        classify_seastar_source_domain("include/seastar/json/json_elements.hh"),
        VerificationDomain::Structured
    );

    // Verify new `verify` and `matrix` CLI subcommands parse cleanly.
    assert!(TestCliHarness::try_parse_from([
        "seastar-test",
        "verify",
        "--output",
        "/tmp/out",
        "--workers",
        "4",
        "--json"
    ])
    .is_ok());
    assert!(TestCliHarness::try_parse_from([
        "seastar-test",
        "matrix",
        "--output",
        "/tmp/out",
        "--json"
    ])
    .is_ok());
}
