use contracts_incremental::{
    contracts_verify_source_check, run_and_verify_incremental_equivalence,
    run_incremental_pass_parallel, run_source_contracts_ci, run_targets_incremental_parallel,
    verify_incremental_equivalence, CheckReceipt, DirectTargetPassConfig, IncrementalError,
    IncrementalPassConfig, ProofScope, TargetCheckOutput, TargetLanguage, ToolchainIdentity,
    DEFAULT_PROGRESS_PREMISES, INCREMENTAL_EQUIVALENCE_REPORT_KIND,
};
use contracts_schema::{sha256_bytes, ProofStatus};
use contracts_verify::{
    canonical_domain_target, emit_antt_project, validate_target_preflight, VerificationDomain,
    VerificationTarget,
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use tempfile::TempDir;

fn write_boundary_registry(root: &Path) {
    let toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo"

[scope]
policy_statement = "Parallel incremental verification policy"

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
id = "ffi/demo-ext"
category = "ffi"
title = "Demo external boundary"
boundary_kind = "external-trusted-component"
target_patterns = ["demo::ext_*"]
rationale = "External boundary"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/ops.hh"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "ffi_demo_ext"
category = "external_ffi_abi"
description = "External ABI contract holds"
discharge_path = "Audit external ABI"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress"
"#;
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::write(root.join("contracts/boundaries.toml"), toml).unwrap();
}

fn write_multi_target_cpp_repo(root: &Path) {
    write_boundary_registry(root);
    fs::create_dir_all(root.join("include/demo")).unwrap();
    let src = "#pragma once\nnamespace demo {\ninline int fn0(int x) { return x; }\ninline int fn1(int x) { return x + 1; }\ninline int fn2(int x) { return x + 2; }\ninline int fn3(int x) { return x + 3; }\n}\n";
    fs::write(root.join("include/demo/ops.hh"), src).unwrap();

    let mut sc = String::from("#pragma once\n\n");
    for i in 0..4 {
        let tid = format!("clang:{}", format!("{i}").repeat(64));
        sc.push_str(&format!(
            "//@ target demo::fn{i}\n//@ status ready\n//@ bind {{\"id\":\"{tid}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/ops.hh\",\"line\":{},\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x + {i}\n//@ throws false\n//@ modifies nothing\nint fn{i}(int x);\n\n",
            i + 3
        ));
    }
    fs::write(root.join("include/demo/ops.hh.contracts.hpp"), sc).unwrap();
}

fn test_toolchain() -> ToolchainIdentity {
    ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
        lock_file: "contracts/toolchain.lock".to_string(),
        lock_sha256: sha256_bytes(b"lock-phase3"),
        antt_kernel: "both".to_string(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: sha256_bytes(b"toolkit-phase3"),
    }
}

fn full_verify_emitted_checker(
    closure: &contracts_incremental::TargetDependencyClosure,
    prepared: &contracts_incremental::PreparedCacheKey,
) -> Result<TargetCheckOutput, IncrementalError> {
    let mut out = contracts_verify_source_check(closure, prepared)?;
    let verdict_sha = sha256_bytes(format!("verdict:{}", closure.target_id).as_bytes());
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
    Ok(out)
}

#[test]
fn parallel_workers_preserve_deterministic_order_and_verify_equivalence() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_multi_target_cpp_repo(&repo);

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({"profile_id": "c++23-dev", "std": "c++23", "mode": "dev"}),
    );
    profiles.insert(
        "c++26-release".to_string(),
        json!({"profile_id": "c++26-release", "std": "c++26", "mode": "release"}),
    );

    // 1. Source-contracts pass via real contracts_verify_source_check (emits real AnTT modules!)
    let sc_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: tmp.path().join("cache-sc"),
        bundle_out_dir: tmp.path().join("bundle-sc-clean"),
        selected_sources: vec!["include/demo/ops.hh".to_string()],
        include_dirs: vec!["include".to_string()],
        profiles: profiles.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::SourceContracts,
        toolchain: test_toolchain(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    let (sc_clean, sc_warm, sc_eq) = run_and_verify_incremental_equivalence(
        &sc_cfg,
        &tmp.path().join("bundle-sc-warm"),
        4,
        contracts_verify_source_check,
    )
    .unwrap();
    assert_eq!(sc_clean.cache_hits, 0);
    assert_eq!(sc_clean.cache_misses, 8);
    assert_eq!(sc_warm.cache_hits, 8);
    assert_eq!(sc_warm.cache_misses, 0);
    assert_eq!(sc_eq.kind, INCREMENTAL_EQUIVALENCE_REPORT_KIND);
    assert!(sc_eq.equivalent, "discrepancies: {:?}", sc_eq.discrepancies);
    assert!(sc_eq.coverage_match);
    assert!(sc_eq.verdicts_match);
    assert!(sc_eq.premises_match);
    assert!(sc_eq.generated_inputs_match);
    assert_eq!(sc_eq.clean_cache_hits, 0);
    assert_eq!(sc_eq.incremental_cache_hits, 8);
    assert_eq!(sc_clean.manifest.overall_verdict, ProofStatus::Unproved);
    // Confirm real contracts-verify AnTT emission metadata was stored & restored identically!
    for t in &sc_warm.manifest.targets {
        assert!(t.generated_inputs.contains_key("emitted_antt_files"));
        assert!(t.generated_inputs.contains_key("verification_domain"));
        assert!(t.generated_inputs.contains_key("theorem_names"));
        assert_eq!(t.generated_inputs["language"], json!("cpp"));
    }

    // CI publishes cache entries without exporting an otherwise unused bundle,
    // including when no bundle output directory is requested at all.
    let ci_no_bundle_cfg = IncrementalPassConfig {
        cache_dir: tmp.path().join("cache-ci-nobundle"),
        bundle_out_dir: std::path::PathBuf::new(),
        ..sc_cfg.clone()
    };
    let ci_nb_cold = run_source_contracts_ci(&ci_no_bundle_cfg, 2).unwrap();
    let ci_nb_warm = run_source_contracts_ci(&ci_no_bundle_cfg, 2).unwrap();
    assert_eq!((ci_nb_cold.cache_hits, ci_nb_cold.cache_misses), (0, 8));
    assert_eq!((ci_nb_warm.cache_hits, ci_nb_warm.cache_misses), (8, 0));
    // Full bundle-exporting passes MUST reject an empty bundle_out_dir fail-closed.
    assert!(matches!(
        run_incremental_pass_parallel(&ci_no_bundle_cfg, 2, contracts_verify_source_check),
        Err(IncrementalError::Validation(_))
    ));

    let ci_cfg = IncrementalPassConfig {
        cache_dir: tmp.path().join("cache-ci"),
        bundle_out_dir: tmp.path().join("bundle-ci"),
        ..sc_cfg.clone()
    };
    let cold = run_source_contracts_ci(&ci_cfg, 2).unwrap();
    let warm = run_source_contracts_ci(&ci_cfg, 2).unwrap();
    assert_eq!((cold.cache_hits, cold.cache_misses), (0, 8));
    assert_eq!((warm.cache_hits, warm.cache_misses), (8, 0));
    assert!(!ci_cfg.bundle_out_dir.exists());
    let replay = run_incremental_pass_parallel(&ci_cfg, 2, contracts_verify_source_check).unwrap();
    assert_eq!(replay.cache_hits, 8);
    assert!(ci_cfg.bundle_out_dir.join("bundle.json").is_file());
    assert!(verify_incremental_equivalence(&sc_clean.manifest, &replay.manifest)
        .unwrap()
        .equivalent);

    // 2. Full-scope pass with 1 worker vs 4 workers produces bit-for-bit identical target ordering & digests!
    let full_1_cfg = IncrementalPassConfig {
        cache_dir: tmp.path().join("cache-w1"),
        bundle_out_dir: tmp.path().join("bundle-w1"),
        proof_scope: ProofScope::Full,
        ..sc_cfg.clone()
    };
    let full_4_cfg = IncrementalPassConfig {
        cache_dir: tmp.path().join("cache-w4"),
        bundle_out_dir: tmp.path().join("bundle-w4"),
        proof_scope: ProofScope::Full,
        ..sc_cfg
    };

    let invocations = AtomicUsize::new(0);
    let res_1 = run_incremental_pass_parallel(&full_1_cfg, 1, |c, k| {
        invocations.fetch_add(1, Ordering::Relaxed);
        full_verify_emitted_checker(c, k)
    })
    .unwrap();
    let res_4 =
        run_incremental_pass_parallel(&full_4_cfg, 4, full_verify_emitted_checker).unwrap();
    assert_eq!(invocations.load(Ordering::Relaxed), 8);
    assert_eq!(res_1.manifest.targets.len(), 8);
    assert_eq!(res_4.manifest.targets.len(), 8);
    for (t1, t4) in res_1
        .manifest
        .targets
        .iter()
        .zip(res_4.manifest.targets.iter())
    {
        assert_eq!(t1.profile_id, t4.profile_id);
        assert_eq!(t1.target_id, t4.target_id);
        assert_eq!(t1.target_sha256, t4.target_sha256);
        assert_eq!(t1.generated_inputs, t4.generated_inputs);
    }

    // Warm pass with 4 workers hits cache 100% (0 checker invocations!) and matches clean reference.
    let mut warm_4_cfg = full_4_cfg.clone();
    warm_4_cfg.bundle_out_dir = tmp.path().join("bundle-w4-warm");
    let warm_4 = run_incremental_pass_parallel(&warm_4_cfg, 4, |_, _| {
        panic!("warm parallel run must reuse cached receipts without invoking checker")
    })
    .unwrap();
    assert_eq!(warm_4.cache_hits, 8);
    assert_eq!(warm_4.cache_misses, 0);

    let eq = verify_incremental_equivalence(&res_4.manifest, &warm_4.manifest).unwrap();
    assert!(eq.equivalent, "discrepancies: {:?}", eq.discrepancies);
    assert_eq!(eq.clean_status, ProofStatus::Conditional);
    assert_eq!(eq.incremental_status, ProofStatus::Conditional);
    assert_eq!(eq.compared_profiles, 2);
    assert_eq!(eq.compared_targets, 8);
}

#[test]
fn direct_cpp_and_rust_targets_parallel_caching_and_equivalence() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    write_boundary_registry(&repo);
    fs::write(
        repo.join("include/demo/ops.hh"),
        "#pragma once\ninline int cpp_add(int a, int b) { return a + b; }\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn rust_add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n",
    )
    .unwrap();

    let mut cpp_target = canonical_domain_target(VerificationDomain::Scalar);
    cpp_target.id = "clang:cpp::add".to_string();
    cpp_target.qualified_name = "demo::cpp_add".to_string();
    cpp_target.source_file = "include/demo/ops.hh".to_string();

    let mut rust_target = canonical_domain_target(VerificationDomain::Loans);
    rust_target.id = "rustc:driver::rust_add".to_string();
    rust_target.qualified_name = "driver::rust_add".to_string();
    rust_target.source_file = "src/lib.rs".to_string();

    assert_eq!(
        TargetLanguage::from_source_path(&cpp_target.source_file),
        TargetLanguage::Cpp
    );
    assert_eq!(
        TargetLanguage::from_source_path(&rust_target.source_file),
        TargetLanguage::Rust
    );

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "dev".to_string(),
        json!({"profile_id": "dev", "mode": "dev"}),
    );
    profiles.insert(
        "release".to_string(),
        json!({"profile_id": "release", "mode": "release"}),
    );

    let cfg = DirectTargetPassConfig {
        repo_root: repo.clone(),
        cache_dir: tmp.path().join("direct-cache"),
        bundle_out_dir: tmp.path().join("direct-clean"),
        profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "shared".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: test_toolchain(),
        source_revision: Some("c".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
    };

    let targets: Vec<VerificationTarget> = vec![rust_target, cpp_target]; // unsorted input!
    let checker = |target: &VerificationTarget,
                   closure: &contracts_incremental::TargetDependencyClosure,
                   prepared: &contracts_incremental::PreparedCacheKey|
     -> Result<TargetCheckOutput, IncrementalError> {
        validate_target_preflight(target)?;
        let emitted = emit_antt_project(target)?;
        let mut out = full_verify_emitted_checker(closure, prepared)?;
        out.generated_inputs
            .insert("theorem_names".to_string(), json!(emitted.shown_theorems));
        out.generated_inputs.insert(
            "language".to_string(),
            json!(TargetLanguage::from_source_path(&target.source_file).as_str()),
        );
        Ok(out)
    };

    let clean = run_targets_incremental_parallel(&cfg, &targets, 2, checker).unwrap();
    assert_eq!(clean.cache_hits, 0);
    assert_eq!(clean.cache_misses, 4);
    assert_eq!(clean.manifest.targets.len(), 4);
    // Deterministic sorted order by (profile_id, target_id): clang before rustc!
    assert_eq!(clean.manifest.targets[0].profile_id, "dev");
    assert_eq!(clean.manifest.targets[0].target_id, "clang:cpp::add");
    assert_eq!(clean.manifest.targets[1].target_id, "rustc:driver::rust_add");
    assert_eq!(clean.manifest.targets[1].generated_inputs["language"], json!("rust"));

    let mut warm_cfg = cfg.clone();
    warm_cfg.bundle_out_dir = tmp.path().join("direct-warm");
    let warm = run_targets_incremental_parallel(&warm_cfg, &targets, 4, |_, _, _| {
        panic!("warm run must hit cache for both C++ and Rust targets")
    })
    .unwrap();
    assert_eq!(warm.cache_hits, 4);
    assert_eq!(warm.cache_misses, 0);

    let eq = verify_incremental_equivalence(&clean.manifest, &warm.manifest).unwrap();
    assert!(eq.equivalent, "discrepancies: {:?}", eq.discrepancies);
    assert_eq!(eq.compared_targets, 4);
    for record in clean.manifest.files.values() {
        let bytes = fs::read(cfg.bundle_out_dir.join(&record.bundle_relpath)).unwrap();
        assert_eq!(record.sha256, sha256_bytes(&bytes));
    }

    // Hits enter the output before misses. The freshly published key must
    // follow its target when sorting restores canonical order.
    let mixed_cfg = DirectTargetPassConfig {
        bundle_out_dir: tmp.path().join("direct-mixed"),
        ..cfg.clone()
    };
    fs::write(
        repo.join("include/demo/ops.hh.contracts.hpp"),
        "#pragma once\n",
    )
    .unwrap();
    let mixed = run_targets_incremental_parallel(&mixed_cfg, &targets, 2, checker).unwrap();
    assert_eq!((mixed.cache_hits, mixed.stored_entries), (2, 2));
    for (old, new) in clean.manifest.targets.iter().zip(&mixed.manifest.targets) {
        assert_eq!(old.target_id, new.target_id);
        assert_eq!(old.profile_id, new.profile_id);
        assert_eq!(new.cache_hit, new.target_id.starts_with("rustc:"));
        assert_eq!(old.proof_input_key == new.proof_input_key, new.cache_hit);
        assert!(new.proof_input_key.starts_with("pik:v1:"));
    }

    // Multiple IDs sharing the same sidecar must use one pin. Changing it
    // during checking must prevent both cache and bundle publication.
    let mut shared = vec![targets[1].clone(), targets[1].clone()];
    shared[1].id.push_str("_other");
    let sidecar = repo.join("include/demo/ops.hh.contracts.hpp");
    let cfg = DirectTargetPassConfig {
        cache_dir: tmp.path().join("shared-cache"),
        bundle_out_dir: tmp.path().join("shared-bundle"),
        proof_scope: ProofScope::SourceContracts,
        ..cfg
    };
    let calls = AtomicUsize::new(0);
    let result = run_targets_incremental_parallel(&cfg, &shared, 1, |_, closure, prepared| {
        assert_eq!(
            prepared.inputs().sidecar_sha256,
            sha256_bytes(b"#pragma once\n")
        );
        if calls.fetch_add(1, Ordering::Relaxed) == 0 {
            fs::write(&sidecar, "// changed\n").unwrap();
        }
        contracts_verify_source_check(closure, prepared)
    });
    assert!(matches!(
        result,
        Err(IncrementalError::Integrity(msg)) if msg.contains("sidecar") && msg.contains("mutated")
    ));
    assert!(!cfg.bundle_out_dir.exists());
    let cache = cfg
        .cache_dir
        .join(format!("v{}", contracts_incremental::CACHE_SCHEMA_VERSION));
    assert_eq!(fs::read_dir(cache).unwrap().count(), 0);
}

#[test]
fn adversarial_negative_controls_for_parallel_and_equivalence() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_multi_target_cpp_repo(&repo);

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({"profile_id": "c++23-dev", "std": "c++23", "mode": "dev"}),
    );
    let cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: tmp.path().join("cache"),
        bundle_out_dir: tmp.path().join("clean"),
        selected_sources: vec!["include/demo/ops.hh".to_string()],
        include_dirs: vec!["include".to_string()],
        profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "shared".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: test_toolchain(),
        source_revision: Some("d".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };

    assert!(matches!(
        run_source_contracts_ci(&cfg, 1),
        Err(IncrementalError::Validation(_))
    ));
    let mut ci_cfg = cfg.clone();
    ci_cfg.proof_scope = ProofScope::SourceContracts;
    ci_cfg.bundle_out_dir = cfg.cache_dir.join("bundle");
    assert!(matches!(
        run_source_contracts_ci(&ci_cfg, 1),
        Err(IncrementalError::Integrity(_))
    ));
    // Even summary-only runs must still reject invalid late file inputs.
    ci_cfg.bundle_out_dir = tmp.path().join("bundle-ci");
    fs::create_dir(repo.join("contracts.toml")).unwrap();
    assert!(run_source_contracts_ci(&ci_cfg, 1).is_err());
    fs::remove_dir(repo.join("contracts.toml")).unwrap();

    // 1. max_workers == 0 rejected fail-closed
    assert!(matches!(
        run_incremental_pass_parallel(&cfg, 0, full_verify_emitted_checker),
        Err(IncrementalError::Validation(_))
    ));

    let clean = run_incremental_pass_parallel(&cfg, 2, full_verify_emitted_checker).unwrap();
    let mut warm_cfg = cfg.clone();
    warm_cfg.bundle_out_dir = tmp.path().join("warm");
    let warm = run_incremental_pass_parallel(&warm_cfg, 2, |_, _| {
        panic!("must hit cache")
    })
    .unwrap();

    // 2. Passing warm bundle (cache_hit == true) as `clean` reference fails closed!
    let err_non_clean = verify_incremental_equivalence(&warm.manifest, &warm.manifest).unwrap_err();
    assert!(
        err_non_clean.to_string().contains("non-clean reference"),
        "err={err_non_clean}"
    );

    // 3. Tampered bundle_sha256 rejected fail-closed
    let mut tampered = warm.manifest.clone();
    tampered.bundle_sha256 = "0".repeat(64);
    assert!(matches!(
        verify_incremental_equivalence(&clean.manifest, &tampered),
        Err(IncrementalError::Integrity(_))
    ));

    // 4. progress.discharged_by_safety == true rejected fail-closed (even re-sealed!)
    let mut bad_prog = warm.manifest.clone();
    bad_prog.progress.discharged_by_safety = true;
    bad_prog.seal().unwrap();
    assert!(verify_incremental_equivalence(&clean.manifest, &bad_prog).is_err());

    // 5. Diverged verdicts produce equivalent == false with verdicts_match == false
    let mut div_cfg = cfg.clone();
    div_cfg.cache_dir = tmp.path().join("cache-div");
    div_cfg.bundle_out_dir = tmp.path().join("div");
    let div = run_incremental_pass_parallel(&div_cfg, 2, |c, k| {
        let mut out = full_verify_emitted_checker(c, k)?;
        if c.qualified_name == "demo::fn0" {
            out.outcome = ProofStatus::Unproved;
            out.checks.insert(
                "source_contract_kernel".to_string(),
                CheckReceipt {
                    status: "checked".to_string(),
                    log_sha256: Some("e".repeat(64)),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            );
        }
        Ok(out)
    })
    .unwrap();
    let eq_div = verify_incremental_equivalence(&clean.manifest, &div.manifest).unwrap();
    assert!(!eq_div.equivalent);
    assert!(!eq_div.verdicts_match);
    assert!(!eq_div.discrepancies.is_empty());
}
