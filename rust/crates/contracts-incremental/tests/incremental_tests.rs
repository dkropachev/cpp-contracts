use contracts_incremental::{
    compare_clean_and_incremental, compute_profile_dependencies, default_source_contract_check,
    evaluate_budgets, export_replay_bundle, export_replay_bundle_from_run, inspect_replay_bundle,
    load_replay_bundle, replay_bundle, run_incremental_pass, select_affected_targets,
    BudgetThresholds, CacheEntry, CacheKeyInputs, CacheStore, CheckReceipt, IncrementalError,
    IncrementalPassConfig, PhaseTelemetry, ProofScope, ReplayOptions, TargetCheckOutput,
    ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, sha256_bytes, AnnotationStatus, ExitCode,
    ProgressRecord, ProofStatus, RunManager, SchemaError,
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;
use tempfile::TempDir;

fn write_minimal_boundary_registry(root: &Path) {
    let toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo"

[scope]
policy_statement = "Test boundary policy"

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
id = "ffi/demo-runtime"
category = "ffi"
title = "Demo runtime boundary"
boundary_kind = "external-trusted-component"
target_patterns = ["demo::runtime_*"]
rationale = "External runtime call"
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/base.hh"
scope = "symbol-scoped"
generated = false

[[entries.required_assumptions]]
id = "ffi_demo_runtime"
category = "external_ffi_abi"
description = "Demo external runtime satisfies its ABI contract"
discharge_path = "Audit external runtime"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress"
"#;
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::write(root.join("contracts/boundaries.toml"), toml).unwrap();
}

#[allow(clippy::too_many_arguments)]
fn make_sidecar_target(
    tid: &str,
    qname: &str,
    sig: &str,
    file: &str,
    line: usize,
    offset: u64,
    status: &str,
    profiles: Option<&[&str]>,
    clauses: &[&str],
    stub: &str,
) -> String {
    let profiles_json = match profiles {
        Some(ps) => {
            let entries: Vec<String> = ps
                .iter()
                .map(|p| format!("\"{p}\": {{\"source_fingerprint\": \"{}\"}}", "a".repeat(64)))
                .collect();
            format!("{{{}}}", entries.join(", "))
        }
        None => "{}".to_string(),
    };
    let bind = format!(
        "{{\"id\":\"{tid}\",\"canonical_signature\":\"{sig}\",\"owner\":{{\"file\":\"{file}\",\"line\":{line},\"column\":1,\"offset\":{offset}}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{profiles_json}}}"
    );
    let mut lines = vec![
        format!("//@ target {qname}"),
        format!("//@ status {status}"),
        format!("//@ bind {bind}"),
    ];
    if let Some(ps) = profiles {
        lines.push(format!("//@ profiles {}", ps.join(" ")));
    }
    for c in clauses {
        lines.push((*c).to_string());
    }
    lines.push(stub.to_string());
    lines.join("\n")
}

fn write_demo_repo(root: &Path) {
    write_minimal_boundary_registry(root);
    fs::create_dir_all(root.join("include/demo")).unwrap();

    // Non-selected transitive helper header
    fs::write(
        root.join("include/demo/detail.hh"),
        "#pragma once\nnamespace demo { inline int detail_magic() { return 42; } }\n",
    )
    .unwrap();

    // Base header with anchor + non-anchor target, including detail.hh
    let base_src = "#pragma once\n#include \"demo/detail.hh\"\nnamespace demo {\nclass gate {\npublic:\n    bool is_closed() const { return false; }\n    void enter() { if (is_closed()) return; }\n    void leave() { int v = detail_magic(); (void)v; }\n    class holder {\n    public:\n        void release() {}\n    };\n};\nclass named_gate : public gate {\npublic:\n    void enter_named() {}\n};\ntemplate <typename F>\nvoid with_gate(gate& g, F&& fn) { g.enter(); fn(); g.leave(); }\n}\n";
    fs::write(root.join("include/demo/base.hh"), base_src).unwrap();

    let enter_off = base_src.find("void enter()").unwrap() as u64;
    let leave_off = base_src.find("void leave()").unwrap() as u64;
    let with_off = base_src.find("void with_gate").unwrap() as u64;
    let holder_off = base_src.find("void release()").unwrap() as u64;
    let named_off = base_src.find("void enter_named()").unwrap() as u64;

    let base_sc = format!(
        "#pragma once\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n",
        make_sidecar_target(
            "clang:1111111111111111111111111111111111111111111111111111111111111111",
            "demo::gate::is_closed",
            "bool () const",
            "include/demo/base.hh",
            6,
            0,
            "ready",
            None,
            &["//@ ensures result == false || result == true"],
            "bool is_closed();",
        ),
        make_sidecar_target(
            "clang:2222222222222222222222222222222222222222222222222222222222222222",
            "demo::gate::enter",
            "void ()",
            "include/demo/base.hh",
            7,
            enter_off,
            "ready",
            None,
            &["//@ requires !self.is_closed()"],
            "void enter();",
        ),
        make_sidecar_target(
            "clang:3333333333333333333333333333333333333333333333333333333333333333",
            "demo::gate::leave",
            "void ()",
            "include/demo/base.hh",
            8,
            leave_off,
            "ready",
            None,
            &["//@ ensures !self.is_closed() || self.is_closed()"],
            "void leave();",
        ),
        make_sidecar_target(
            "clang:4444444444444444444444444444444444444444444444444444444444444444",
            "demo::gate::holder::release",
            "void ()",
            "include/demo/base.hh",
            11,
            holder_off,
            "ready",
            None,
            &["//@ ensures true"],
            "void release();",
        ),
        make_sidecar_target(
            "clang:5555555555555555555555555555555555555555555555555555555555555555",
            "demo::named_gate::enter_named",
            "void ()",
            "include/demo/base.hh",
            16,
            named_off,
            "ready",
            None,
            &["//@ ensures true"],
            "void enter_named();",
        ),
        make_sidecar_target(
            "clang:6666666666666666666666666666666666666666666666666666666666666666",
            "demo::with_gate",
            "void (demo::gate&, F&&)",
            "include/demo/base.hh",
            19,
            with_off,
            "ready",
            None,
            &["//@ requires !g.is_closed()"],
            "void with_gate();",
        ),
    );
    fs::write(root.join("include/demo/base.hh.contracts.hpp"), base_sc).unwrap();

    // Consumer header including base.hh
    let consumer_src = "#pragma once\n#include \"demo/base.hh\"\nnamespace demo {\ninline void use_gate(gate& g) { g.enter(); g.leave(); }\n}\n";
    fs::write(root.join("include/demo/consumer.hh"), consumer_src).unwrap();
    let consumer_sc = format!(
        "#pragma once\n\n{}\n",
        make_sidecar_target(
            "clang:7777777777777777777777777777777777777777777777777777777777777777",
            "demo::use_gate",
            "void (demo::gate&)",
            "include/demo/consumer.hh",
            4,
            0,
            "ready",
            None,
            &["//@ ensures true"],
            "void use_gate();",
        )
    );
    fs::write(
        root.join("include/demo/consumer.hh.contracts.hpp"),
        consumer_sc,
    )
    .unwrap();
}

fn demo_toolchain() -> ToolchainIdentity {
    ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
        lock_file: "contracts/toolchain.lock".to_string(),
        lock_sha256: sha256_bytes(b"lock-v1"),
        antt_kernel: "both".to_string(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: sha256_bytes(b"toolkit-v1"),
    }
}

fn full_scope_passing_checker(
    closure: &contracts_incremental::TargetDependencyClosure,
    key_inputs: &CacheKeyInputs,
) -> Result<TargetCheckOutput, IncrementalError> {
    let mut out = default_source_contract_check(closure, key_inputs)?;
    let verdict_sha = sha256_bytes(format!("verdict:{}", closure.target_id).as_bytes());
    let thm_sha = sha256_bytes(format!("theorem:{}", closure.target_id).as_bytes());
    let mut retained = BTreeMap::new();
    retained.insert("checked-artifacts/checked".to_string(), verdict_sha.clone());
    retained.insert(
        "checked-artifacts/checked.verdict".to_string(),
        verdict_sha,
    );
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
fn cold_warm_cross_header_intra_header_and_transitive_invalidation() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_demo_repo(&repo);

    let cache_dir = tmp.path().join("cache");
    let cold_bundle_dir = tmp.path().join("bundle-cold");
    let warm_bundle_dir = tmp.path().join("bundle-warm");

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({ "profile_id": "c++23-dev", "std": "c++23", "mode": "dev" }),
    );
    let sources = vec![
        "include/demo/base.hh".to_string(),
        "include/demo/consumer.hh".to_string(),
    ];

    // 1. Cold run: 0 hits, 7 misses
    let cold_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
        cache_dir: cache_dir.clone(),
        bundle_out_dir: cold_bundle_dir.clone(),
        selected_sources: sources.clone(),
        include_dirs: vec!["include".to_string()],
        profiles: profiles.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: demo_toolchain(),
        source_revision: Some("0".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    let cold_res = run_incremental_pass(&cold_cfg, full_scope_passing_checker).unwrap();
    assert_eq!(cold_res.cache_hits, 0);
    assert_eq!(cold_res.cache_misses, 7);
    assert_eq!(cold_res.stored_entries, 7);
    assert_eq!(cold_res.manifest.overall_verdict, ProofStatus::Conditional);
    assert!(!cold_res.manifest.progress.discharged_by_safety);

    // 2. Warm run: 100% cache hits, identical generated_inputs, Phase 1 & Phase 2 pass!
    let mut warm_cfg = cold_cfg.clone();
    warm_cfg.bundle_out_dir = warm_bundle_dir.clone();
    let warm_res = run_incremental_pass(&warm_cfg, |_, _| {
        panic!("checker must not run on warm cache hits!");
    })
    .unwrap();
    assert_eq!(warm_res.cache_hits, 7);
    assert_eq!(warm_res.cache_misses, 0);

    let r1 = replay_bundle(
        &cold_bundle_dir,
        &ReplayOptions {
            verify_against_source: Some(repo.clone()),
            strict: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(r1.passed);
    assert!(r1.verified_against_source);

    let r2 = replay_bundle(
        &warm_bundle_dir,
        &ReplayOptions {
            verify_against_source: Some(repo.clone()),
            strict: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(r2.passed);

    let eq = compare_clean_and_incremental(&cold_res.manifest, &warm_res.manifest).unwrap();
    assert!(eq.equivalent, "mismatches: {:?}", eq.mismatches);
    assert_eq!(eq.checked_target_pairs, 7);

    // Verify generated_inputs restored identically on warm cache hits!
    for (ct, wt) in cold_res
        .manifest
        .targets
        .iter()
        .zip(warm_res.manifest.targets.iter())
    {
        assert_eq!(ct.generated_inputs, wt.generated_inputs);
        assert!(!ct.generated_inputs.is_empty());
    }

    // 3. Intra-header widening: editing demo::gate::enter widens to with_gate, holder::release, named_gate::enter_named!
    let graphs = compute_profile_dependencies(
        &repo,
        &sources,
        &["c++23-dev".to_string()],
        &["include".to_string()],
        &BTreeSet::new(),
    )
    .unwrap();
    let g = &graphs["c++23-dev"];
    let mut changed = BTreeSet::new();
    changed.insert(
        "clang:2222222222222222222222222222222222222222222222222222222222222222".to_string(),
    );
    let affected = select_affected_targets(g, &changed);
    assert!(
        affected.contains("clang:6666666666666666666666666666666666666666666666666666666666666666"),
        "gate::enter must widen to with_gate combinator: {affected:?}"
    );
    assert!(
        affected.contains("clang:4444444444444444444444444444444444444444444444444444444444444444"),
        "gate::enter must widen to nested gate::holder::release: {affected:?}"
    );
    assert!(
        affected.contains("clang:5555555555555555555555555555555555555555555555555555555555555555"),
        "gate::enter must widen to derived named_gate::enter_named: {affected:?}"
    );

    // 4. Cross-header non-anchor edit: editing a non-anchor target's sidecar in base.hh
    //    must change consumer.hh's dependency_fingerprint and invalidate cache!
    let consumer_dep_before = g.targets
        ["clang:7777777777777777777777777777777777777777777777777777777777777777"]
        .dependency_fingerprint
        .clone();
    let sc_path = repo.join("include/demo/base.hh.contracts.hpp");
    let mut sc_text = fs::read_to_string(&sc_path).unwrap();
    sc_text.push_str("\n// non-anchor comment edit\n");
    fs::write(&sc_path, sc_text).unwrap();

    let graphs_after_non_anchor = compute_profile_dependencies(
        &repo,
        &sources,
        &["c++23-dev".to_string()],
        &["include".to_string()],
        &BTreeSet::new(),
    )
    .unwrap();
    let consumer_dep_after = &graphs_after_non_anchor["c++23-dev"].targets
        ["clang:7777777777777777777777777777777777777777777777777777777777777777"]
        .dependency_fingerprint;
    assert_ne!(
        &consumer_dep_before, consumer_dep_after,
        "editing non-anchor sidecar in base.hh must widen consumer.hh dependency_fingerprint"
    );

    // 5. Mutating a transitive NON-SELECTED header (detail.hh) must invalidate cache
    //    AND fail Phase 1 replay --verify-against-source!
    let detail_path = repo.join("include/demo/detail.hh");
    fs::write(
        &detail_path,
        "#pragma once\nnamespace demo { inline int detail_magic() { return 99; } }\n",
    )
    .unwrap();

    let replay_after_hdr_mut = replay_bundle(
        &cold_bundle_dir,
        &ReplayOptions {
            verify_against_source: Some(repo.clone()),
            strict: true,
            ..Default::default()
        },
    );
    assert!(
        matches!(replay_after_hdr_mut, Err(IncrementalError::Integrity(_))),
        "mutated transitive non-selected header must fail replay: {replay_after_hdr_mut:?}"
    );

    let mut inc_after_hdr = cold_cfg.clone();
    inc_after_hdr.bundle_out_dir = tmp.path().join("bundle-after-detail-mut");
    let inc_res = run_incremental_pass(&inc_after_hdr, full_scope_passing_checker).unwrap();
    assert_eq!(
        inc_res.cache_hits, 0,
        "transitive non-selected header mutation must invalidate all dependent cache entries"
    );
    assert_eq!(inc_res.cache_misses, 7);
}

#[test]
fn per_profile_disjoint_229_variants_and_cross_file_overlap_rejection() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    write_minimal_boundary_registry(&repo);

    let hdr = "#pragma once\nnamespace demo {\nvoid helper_dev();\nvoid helper_debug();\nvoid fn();\n}\n";
    fs::write(repo.join("include/demo/mod.hh"), hdr).unwrap();
    let dev_off = hdr.find("void helper_dev").unwrap() as u64;
    let dbg_off = hdr.find("void helper_debug").unwrap() as u64;
    let fn_off = hdr.find("void fn").unwrap() as u64;
    let shared_tid = "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let dev_helper = "clang:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    let dbg_helper = "clang:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";

    // #229 disjoint profile variants of the same target_id with DIFFERENT callees!
    let sc = format!(
        "#pragma once\n\n{}\n\n{}\n\n{}\n\n{}\n",
        make_sidecar_target(
            dev_helper,
            "demo::helper_dev",
            "void ()",
            "include/demo/mod.hh",
            3,
            dev_off,
            "ready",
            None,
            &["//@ ensures true"],
            "void helper_dev();",
        ),
        make_sidecar_target(
            dbg_helper,
            "demo::helper_debug",
            "void ()",
            "include/demo/mod.hh",
            4,
            dbg_off,
            "ready",
            None,
            &["//@ ensures true"],
            "void helper_debug();",
        ),
        make_sidecar_target(
            shared_tid,
            "demo::fn",
            "void ()",
            "include/demo/mod.hh",
            5,
            fn_off,
            "ready",
            Some(&["c++23-dev"]),
            &["//@ requires self.helper_dev()"],
            "void fn();",
        ),
        make_sidecar_target(
            shared_tid,
            "demo::fn",
            "void ()",
            "include/demo/mod.hh",
            5,
            fn_off,
            "ready",
            Some(&["c++23-debug"]),
            &["//@ requires self.helper_debug()"],
            "void fn();",
        ),
    );
    fs::write(repo.join("include/demo/mod.hh.contracts.hpp"), sc).unwrap();

    let graphs = compute_profile_dependencies(
        &repo,
        &["include/demo/mod.hh".to_string()],
        &["c++23-dev".to_string(), "c++23-debug".to_string()],
        &["include".to_string()],
        &BTreeSet::new(),
    )
    .unwrap();

    // Dev deps MUST point to helper_dev (NOT overwritten by Debug variant)!
    let dev_deps = &graphs["c++23-dev"].forward[shared_tid];
    let dbg_deps = &graphs["c++23-debug"].forward[shared_tid];
    assert_eq!(dev_deps, &vec![dev_helper.to_string()]);
    assert_eq!(dbg_deps, &vec![dbg_helper.to_string()]);
    assert_ne!(
        graphs["c++23-dev"].targets[shared_tid].dependency_fingerprint,
        graphs["c++23-debug"].targets[shared_tid].dependency_fingerprint
    );

    // Cross-file overlapping (target_id, profile) MUST fail closed!
    fs::write(repo.join("include/demo/other.hh"), "#pragma once\nnamespace demo { void fn(); }\n")
        .unwrap();
    let dup_sc = format!(
        "#pragma once\n\n{}\n",
        make_sidecar_target(
            shared_tid,
            "demo::fn",
            "void ()",
            "include/demo/other.hh",
            2,
            0,
            "ready",
            Some(&["c++23-dev"]), // overlaps mod.hh's c++23-dev!
            &["//@ ensures true"],
            "void fn();",
        )
    );
    fs::write(repo.join("include/demo/other.hh.contracts.hpp"), dup_sc).unwrap();

    let err = compute_profile_dependencies(
        &repo,
        &[
            "include/demo/mod.hh".to_string(),
            "include/demo/other.hh".to_string(),
        ],
        &["c++23-dev".to_string()],
        &["include".to_string()],
        &BTreeSet::new(),
    );
    assert!(
        matches!(err, Err(IncrementalError::Integrity(_))),
        "cross-file overlapping (target_id, profile) must fail closed: {err:?}"
    );
}

#[test]
fn cache_store_fails_closed_on_tamper_cross_profile_swap_and_symlinks() {
    let tmp = TempDir::new().unwrap();
    let store_dir = tmp.path().join("store");
    let store = CacheStore::open(&store_dir).unwrap();

    let key_dev = CacheKeyInputs {
        profile_id: "c++23-dev".to_string(),
        profile_configuration_fingerprint: "1".repeat(64),
        target_id: "clang:demo::foo".to_string(),
        qualified_name: "demo::foo".to_string(),
        strategy: "async".to_string(),
        proof_scope: ProofScope::SourceContracts,
        source_sha256: "2".repeat(64),
        sidecar_sha256: "3".repeat(64),
        transitive_headers_sha256: "4".repeat(64),
        dependency_fingerprint: "5".repeat(64),
        boundary_registry_sha256: "6".repeat(64),
        toolchain_digest: "7".repeat(64),
        theorem_digest: "8".repeat(64),
        assumptions: vec![],
        progress_premises: vec!["scheduler:fair".to_string()],
    };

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
            log_sha256: Some("9".repeat(64)),
            selected_verdict: None,
            retained_artifacts: None,
        },
    );

    let mut obligations = BTreeMap::new();
    obligations.insert("source_contract".to_string(), "demo.hh.contracts.hpp".to_string());
    let mut gen_in = BTreeMap::new();
    gen_in.insert("seed".to_string(), json!("deterministic-v1"));

    let entry = CacheEntry::build(
        &key_dev,
        AnnotationStatus::Ready,
        ProofStatus::Unproved,
        ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec!["scheduler:fair".to_string()],
        },
        checks,
        obligations,
        gen_in.clone(),
    )
    .unwrap();

    let saved_path = store.store(&key_dev, &entry).unwrap();
    let hit = store.lookup(&key_dev).unwrap().expect("cache hit");
    assert_eq!(hit.generated_inputs, gen_in);

    // 1. Tamper stored entry on disk -> fails closed with Integrity error (never silently reused!)
    let mut raw: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&saved_path).unwrap()).unwrap();
    raw["generated_inputs"]["seed"] = json!("tampered");
    atomic_write_json(&saved_path, &raw).unwrap();
    assert!(matches!(
        store.lookup(&key_dev),
        Err(IncrementalError::Integrity(_))
    ));

    // 2. Cross-profile cache swap: copy a valid dev entry under debug's key filename -> rejected!
    store.store(&key_dev, &entry).unwrap();
    let mut key_debug = key_dev.clone();
    key_debug.profile_id = "c++23-debug".to_string();
    key_debug.profile_configuration_fingerprint = "f".repeat(64);
    let debug_path = store.entry_path(&key_debug.compute_key().unwrap()).unwrap();
    fs::copy(&saved_path, &debug_path).unwrap();
    assert!(matches!(
        store.lookup(&key_debug),
        Err(IncrementalError::Integrity(_))
    ));

    // 3. Symlinked cache root rejected fail-closed!
    #[cfg(unix)]
    {
        let sym_root = tmp.path().join("sym-store");
        symlink(&store_dir, &sym_root).unwrap();
        assert!(matches!(
            CacheStore::open(&sym_root),
            Err(IncrementalError::Integrity(_) | IncrementalError::Schema(SchemaError::SymlinkRejected { .. }))
        ));
    }
}

#[test]
fn replay_bundle_rejects_all_tampering_stage_conflation_and_equivalence_mismatches() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_demo_repo(&repo);

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({ "profile_id": "c++23-dev", "std": "c++23", "mode": "dev" }),
    );
    let cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
        cache_dir: tmp.path().join("cache"),
        bundle_out_dir: tmp.path().join("bundle-clean"),
        selected_sources: vec![
            "include/demo/base.hh".to_string(),
            "include/demo/consumer.hh".to_string(),
        ],
        include_dirs: vec!["include".to_string()],
        profiles,
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: demo_toolchain(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };
    let clean = run_incremental_pass(&cfg, full_scope_passing_checker).unwrap();

    // Inspect succeeds
    let info = inspect_replay_bundle(&cfg.bundle_out_dir).unwrap();
    assert_eq!(info.target_count, 7);
    assert!(!info.progress_discharged_by_safety);

    // Negative 1: tampered bundle_sha256
    let bad_sha_path = tmp.path().join("bad-sha.json");
    let mut bad_sha = clean.manifest.clone();
    bad_sha.overall_verdict = ProofStatus::Proved;
    atomic_write_json(&bad_sha_path, &bad_sha).unwrap();
    assert!(matches!(
        replay_bundle(&bad_sha_path, &ReplayOptions::default()),
        Err(IncrementalError::Integrity(_))
    ));

    // Negative 2: re-sealed bundle claiming unconditional Proved while boundary_entry_count > 0
    let bad_proved_path = tmp.path().join("bad-proved.json");
    let mut bad_proved = clean.manifest.clone();
    bad_proved.overall_verdict = ProofStatus::Proved;
    bad_proved.seal().unwrap();
    atomic_write_json(&bad_proved_path, &bad_proved).unwrap();
    assert!(matches!(
        replay_bundle(&bad_proved_path, &ReplayOptions::default()),
        Err(IncrementalError::Replay(_))
    ));

    // Negative 3: progress.discharged_by_safety == true
    let bad_prog_path = tmp.path().join("bad-prog.json");
    let mut bad_prog = clean.manifest.clone();
    bad_prog.progress.discharged_by_safety = true;
    bad_prog.seal().unwrap();
    atomic_write_json(&bad_prog_path, &bad_prog).unwrap();
    assert!(replay_bundle(&bad_prog_path, &ReplayOptions::default()).is_err());

    // Negative 4: tampered toolkit_digest
    assert!(matches!(
        replay_bundle(
            &cfg.bundle_out_dir,
            &ReplayOptions {
                expected_toolkit_digest: Some("0".repeat(64)),
                ..Default::default()
            }
        ),
        Err(IncrementalError::Integrity(_))
    ));

    // Negative 5: Phase 2 equivalence detects outcome / generated_inputs mismatch
    let mut diverged = clean.manifest.clone();
    diverged.targets[0].outcome = ProofStatus::Unproved;
    diverged.seal().unwrap();
    let eq = compare_clean_and_incremental(&clean.manifest, &diverged).unwrap();
    assert!(!eq.equivalent);
    assert!(!eq.mismatches.is_empty());

    // Negative 6: unknown JSON field rejected (`deny_unknown_fields`)
    let unknown_path = tmp.path().join("unknown-field.json");
    let mut val = serde_json::to_value(&clean.manifest).unwrap();
    val["injected_flag"] = json!(true);
    atomic_write_json(&unknown_path, &val).unwrap();
    assert!(load_replay_bundle(&unknown_path).is_err());

    // Negative 7: boolean-as-int schema_version rejected
    let bool_ver_path = tmp.path().join("bool-ver.json");
    let mut val2 = serde_json::to_value(&clean.manifest).unwrap();
    val2["schema_version"] = json!(true);
    atomic_write_json(&bool_ver_path, &val2).unwrap();
    assert!(load_replay_bundle(&bool_ver_path).is_err());

    // Negative 8: export_replay_bundle_from_run works on sealed run and rejects unsealed run
    let mut run_mgr = RunManager::create_fresh(&repo, "verify").unwrap();
    run_mgr
        .add_artifact("summary.json", &json!({"ok": true}))
        .unwrap();
    let unsealed_out = tmp.path().join("export-unsealed");
    assert!(export_replay_bundle_from_run(run_mgr.directory(), &unsealed_out, Some(&repo)).is_err());
    run_mgr.finish(ExitCode::Pass).unwrap();
    let sealed_out = tmp.path().join("export-sealed");
    let exported =
        export_replay_bundle_from_run(run_mgr.directory(), &sealed_out, Some(&repo)).unwrap();
    assert_eq!(exported.proof_scope, ProofScope::SourceContracts);
    assert_eq!(exported.overall_verdict, ProofStatus::Unproved);
    assert!(replay_bundle(&sealed_out, &ReplayOptions::default()).is_ok());

    // Negative 9: re-exporting into non-empty directory fails closed
    assert!(export_replay_bundle(exported, &BTreeMap::new(), &sealed_out).is_err());
}

#[test]
fn budget_thresholds_and_telemetry_validation_fail_closed() {
    // Reject NaN, inf, negative elapsed, <1 memory, ratios outside [0, 1]
    for bad in [
        BudgetThresholds {
            max_cold_elapsed_ms: f64::NAN,
            ..Default::default()
        },
        BudgetThresholds {
            max_warm_elapsed_ms: f64::INFINITY,
            ..Default::default()
        },
        BudgetThresholds {
            max_incremental_elapsed_ms: -1.0,
            ..Default::default()
        },
        BudgetThresholds {
            max_peak_memory_kib: 0,
            ..Default::default()
        },
        BudgetThresholds {
            min_warm_cache_hit_rate: 1.5,
            ..Default::default()
        },
        BudgetThresholds {
            max_incremental_reverified_ratio: -0.1,
            ..Default::default()
        },
    ] {
        assert!(bad.validate().is_err(), "expected invalid threshold: {bad:?}");
    }

    let thresholds = BudgetThresholds::default();
    let cold = PhaseTelemetry::from_measured(120.0, 64_000, 0, 10, false).unwrap();
    let warm = PhaseTelemetry::from_measured(15.0, 64_000, 10, 0, false).unwrap();
    let inc = PhaseTelemetry::from_measured(35.0, 64_000, 8, 2, false).unwrap();
    let ok = evaluate_budgets(&cold, Some(&warm), Some(&inc), &thresholds).unwrap();
    assert!(ok.passed, "violations: {:?}", ok.violations);

    // Warm hit-rate regression fails closed
    let bad_warm = PhaseTelemetry::from_measured(15.0, 64_000, 5, 5, false).unwrap();
    let fail = evaluate_budgets(&cold, Some(&bad_warm), None, &thresholds).unwrap();
    assert!(!fail.passed);
    assert!(fail
        .violations
        .iter()
        .any(|v| v.contains("warm.cache_hit_rate")));

    // Inconsistent reverified_targets != cache_misses fails closed
    let mut bad_cold = cold.clone();
    bad_cold.reverified_targets = 3;
    let fail_inconsistent = evaluate_budgets(&bad_cold, None, None, &thresholds).unwrap();
    assert!(!fail_inconsistent.passed);
    assert!(fail_inconsistent
        .violations
        .iter()
        .any(|v| v.contains("reverified_matches_misses")));

    // Keep unused import check satisfied
    let _ = canonical_json_sha256(&json!({"ok": true})).unwrap();
}
