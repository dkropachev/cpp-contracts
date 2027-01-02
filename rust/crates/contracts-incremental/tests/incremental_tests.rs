use contracts_incremental::{
    compare_clean_and_incremental, compute_profile_dependencies,
    compute_profile_dependencies_from_pinned, default_source_contract_check, evaluate_budgets,
    export_replay_bundle, export_replay_bundle_from_run, inspect_replay_bundle, load_replay_bundle,
    parse_and_pin_selected_sources, replay_bundle, run_incremental_pass,
    run_incremental_pass_parallel, select_affected_targets, BudgetThresholds, CacheEntry,
    CacheKeyInputs, CacheStore, CheckReceipt, IncrementalError, IncrementalPassConfig,
    PhaseTelemetry, ProofScope, ReplayOptions, TargetCheckOutput, ToolchainIdentity,
    DEFAULT_PROGRESS_PREMISES,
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
    key_inputs: &contracts_incremental::PreparedCacheKey,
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
            contracts_dir: None,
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
    let rejected = contracts_incremental::run_incremental_pass_parallel_with_preflight(
        &warm_cfg,
        2,
        || Err(IncrementalError::Integrity("stale probe".into())),
        |_, _| panic!("preflight must precede verification"),
    );
    assert!(matches!(rejected, Err(IncrementalError::Integrity(msg)) if msg == "stale probe"));
    assert!(!warm_bundle_dir.exists());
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
    assert_eq!(r1.evidence_coverage.no_scoped_evidence, 7);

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
    assert_eq!(r1.evidence_coverage, r2.evidence_coverage);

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
        generator_input_sha256: None,
        generated_output_sha256: None,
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

    let expected_key = key_dev.compute_key().unwrap();
    let key_dev = key_dev.prepare().unwrap();
    assert_eq!(key_dev.key(), expected_key);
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
    let mut key_debug = key_dev.inputs().clone();
    key_debug.profile_id = "c++23-debug".to_string();
    key_debug.profile_configuration_fingerprint = "f".repeat(64);
    let key_debug = key_debug.prepare().unwrap();
    let debug_path = store.entry_path(key_debug.key()).unwrap();
    assert!(matches!(
        store.store(&key_debug, &entry),
        Err(IncrementalError::Integrity(_))
    ));
    assert!(!debug_path.exists());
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
            contracts_dir: None,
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

#[test]
fn review_cycle1_findings_1_2_3_4_9_11_12_regressions() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_demo_repo(&repo);

    // Build a valid full-scope bundle directory first
    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c++23-dev".to_string(),
        json!({ "profile_id": "c++23-dev", "std": "c++23", "mode": "dev" }),
    );
    let base_cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: tmp.path().join("cache"),
        bundle_out_dir: tmp.path().join("bundle-valid"),
        selected_sources: vec![
            "include/demo/base.hh".to_string(),
            "include/demo/consumer.hh".to_string(),
        ],
        include_dirs: vec!["include".to_string()],
        profiles: profiles.clone(),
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
    let clean = run_incremental_pass(&base_cfg, full_scope_passing_checker).unwrap();

    // --- Finding 1: mandatory files/roles, strict bare-JSON rejection, verified_files=0 on bare JSON ---
    // 1a. Bare bundle.json under strict=true is rejected
    let bare_path = tmp.path().join("bare-bundle.json");
    atomic_write_json(&bare_path, &clean.manifest).unwrap();
    assert!(matches!(
        replay_bundle(
            &bare_path,
            &ReplayOptions {
                strict: true,
                ..Default::default()
            }
        ),
        Err(IncrementalError::Integrity(_))
    ));
    // 1b. Bare bundle.json under strict=false without verify_against_source reports verified_files == 0!
    let bare_rep = replay_bundle(&bare_path, &ReplayOptions::default()).unwrap();
    assert_eq!(bare_rep.verified_files, 0);

    // 1c. Dropping boundary_registry_path from manifest.files fails closed!
    let mut missing_reg = clean.manifest.clone();
    missing_reg.files.remove(&missing_reg.boundary_registry_path.clone());
    missing_reg.seal().unwrap();
    let missing_reg_path = tmp.path().join("missing-reg.json");
    atomic_write_json(&missing_reg_path, &missing_reg).unwrap();
    assert!(matches!(
        replay_bundle(&missing_reg_path, &ReplayOptions::default()),
        Err(IncrementalError::Integrity(_))
    ));

    // 1d. Dropping a target's source_file from manifest.files fails closed!
    let mut missing_src = clean.manifest.clone();
    let first_src = missing_src.targets[0].source_file.clone();
    missing_src.files.remove(&first_src);
    missing_src.seal().unwrap();
    let missing_src_path = tmp.path().join("missing-src.json");
    atomic_write_json(&missing_src_path, &missing_src).unwrap();
    assert!(matches!(
        replay_bundle(&missing_src_path, &ReplayOptions::default()),
        Err(IncrementalError::Integrity(_))
    ));

    // --- Finding 2: overall_verdict contradiction, checked_targets mismatch, tampered proof_input_key, progress.outcome=Proved ---
    // 2a. overall_verdict=Conditional contradicted by an Unproved target
    let mut bad_overall = clean.manifest.clone();
    bad_overall.targets[0].outcome = ProofStatus::Unproved;
    bad_overall.profiles.get_mut("c++23-dev").unwrap().checked_targets -= 1;
    bad_overall.seal().unwrap();
    let bad_overall_path = tmp.path().join("bad-overall.json");
    atomic_write_json(&bad_overall_path, &bad_overall).unwrap();
    assert!(matches!(
        replay_bundle(&bad_overall_path, &ReplayOptions::default()),
        Err(IncrementalError::Replay(_))
    ));

    // 2b. checked_targets mismatch against actual checked target count
    let mut bad_checked_cnt = clean.manifest.clone();
    bad_checked_cnt.profiles.get_mut("c++23-dev").unwrap().checked_targets = 99;
    bad_checked_cnt.seal().unwrap();
    let bad_cnt_path = tmp.path().join("bad-cnt.json");
    atomic_write_json(&bad_cnt_path, &bad_checked_cnt).unwrap();
    assert!(matches!(
        replay_bundle(&bad_cnt_path, &ReplayOptions::default()),
        Err(IncrementalError::Integrity(_))
    ));

    // 2c. Tampered proof_input_key (valid hex format, re-sealed) fails recomputation!
    let mut bad_pik = clean.manifest.clone();
    bad_pik.targets[0].proof_input_key = format!("pik:v1:{}", "0".repeat(64));
    bad_pik.seal().unwrap();
    let bad_pik_path = tmp.path().join("bad-pik.json");
    atomic_write_json(&bad_pik_path, &bad_pik).unwrap();
    assert!(matches!(
        replay_bundle(&bad_pik_path, &ReplayOptions::default()),
        Err(IncrementalError::Integrity(_))
    ));

    // 2d. progress.outcome == ProofStatus::Proved rejected fail-closed!
    let mut bad_prog_outcome = clean.manifest.clone();
    bad_prog_outcome.progress.outcome = ProofStatus::Proved;
    bad_prog_outcome.seal().unwrap();
    let bad_po_path = tmp.path().join("bad-prog-outcome.json");
    atomic_write_json(&bad_po_path, &bad_prog_outcome).unwrap();
    assert!(matches!(
        replay_bundle(&bad_po_path, &ReplayOptions::default()),
        Err(IncrementalError::Replay(_))
    ));

    // --- Finding 3: path traversal in replay-bundle.json inside run dir & symlinked source_root ---
    let mut run_trav = RunManager::create_fresh(&repo, "verify").unwrap();
    let mut trav_manifest = clean.manifest.clone();
    trav_manifest
        .files
        .values_mut()
        .next()
        .unwrap()
        .bundle_relpath = "../escape.txt".to_string();
    run_trav
        .add_artifact("replay-bundle.json", &trav_manifest)
        .unwrap();
    run_trav.finish(ExitCode::Pass).unwrap();
    let trav_out = tmp.path().join("export-trav");
    assert!(export_replay_bundle_from_run(run_trav.directory(), &trav_out, Some(&repo)).is_err());

    #[cfg(unix)]
    {
        let sym_src_root = tmp.path().join("sym-src-root");
        symlink(&repo, &sym_src_root).unwrap();
        let sym_out = tmp.path().join("export-sym-root");
        assert!(
            export_replay_bundle_from_run(run_trav.directory(), &sym_out, Some(&sym_src_root))
                .is_err()
        );
    }

    // --- Finding 4: check receipts reject violated selected_verdict, failing extra checks, empty obligations, progress=Proved ---
    let key_in = CacheKeyInputs {
        profile_id: "c++23-dev".to_string(),
        profile_configuration_fingerprint: "1".repeat(64),
        target_id: "clang:demo::chk".to_string(),
        qualified_name: "demo::chk".to_string(),
        strategy: "async".to_string(),
        proof_scope: ProofScope::Full,
        source_sha256: "2".repeat(64),
        sidecar_sha256: "3".repeat(64),
        transitive_headers_sha256: "4".repeat(64),
        dependency_fingerprint: "5".repeat(64),
        boundary_registry_sha256: "6".repeat(64),
        toolchain_digest: "7".repeat(64),
        theorem_digest: "8".repeat(64),
        assumptions: vec![],
        progress_premises: vec!["scheduler:fair".to_string()],
        generator_input_sha256: None,
        generated_output_sha256: None,
    };
    let key_in = key_in.prepare().unwrap();
    let make_full_checks = |verdict: &str, extra_status: Option<&str>| {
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
        let mut ret = BTreeMap::new();
        ret.insert("checked-artifacts/checked".to_string(), "a".repeat(64));
        ret.insert("checked-artifacts/checked.verdict".to_string(), "a".repeat(64));
        ret.insert("checked-artifacts/checked.theorem".to_string(), "b".repeat(64));
        checks.insert(
            "ir_to_rattle_mir".to_string(),
            CheckReceipt {
                status: "checked".to_string(),
                log_sha256: None,
                selected_verdict: Some(verdict.to_string()),
                retained_artifacts: Some(ret),
            },
        );
        checks.insert(
            "backend_action_graph".to_string(),
            CheckReceipt {
                status: "checked".to_string(),
                log_sha256: None,
                selected_verdict: Some(verdict.to_string()),
                retained_artifacts: None,
            },
        );
        if let Some(st) = extra_status {
            checks.insert(
                "extra_obligation".to_string(),
                CheckReceipt {
                    status: st.to_string(),
                    log_sha256: None,
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            );
        }
        checks
    };
    let mut obls = BTreeMap::new();
    obls.insert("source_contract".to_string(), "demo.hh.contracts.hpp".to_string());
    let ok_prog = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec!["scheduler:fair".to_string()],
    };
    // 4a. selected_verdict = "violated" rejected for Conditional outcome
    assert!(CacheEntry::build(
        &key_in,
        AnnotationStatus::Ready,
        ProofStatus::Conditional,
        ok_prog.clone(),
        make_full_checks("violated", None),
        obls.clone(),
        BTreeMap::new(),
    )
    .is_err());
    // 4b. extra check with status="failed" rejected
    assert!(CacheEntry::build(
        &key_in,
        AnnotationStatus::Ready,
        ProofStatus::Conditional,
        ok_prog.clone(),
        make_full_checks("conditional", Some("failed")),
        obls.clone(),
        BTreeMap::new(),
    )
    .is_err());
    // 4c. empty obligation value rejected
    let mut bad_obls = BTreeMap::new();
    bad_obls.insert("source_contract".to_string(), "   ".to_string());
    assert!(CacheEntry::build(
        &key_in,
        AnnotationStatus::Ready,
        ProofStatus::Conditional,
        ok_prog.clone(),
        make_full_checks("conditional", None),
        bad_obls,
        BTreeMap::new(),
    )
    .is_err());
    // 4d. progress.outcome == Proved rejected in CacheEntry
    let mut bad_cache_prog = ok_prog.clone();
    bad_cache_prog.outcome = ProofStatus::Proved;
    assert!(CacheEntry::build(
        &key_in,
        AnnotationStatus::Ready,
        ProofStatus::Conditional,
        bad_cache_prog,
        make_full_checks("conditional", None),
        obls,
        BTreeMap::new(),
    )
    .is_err());

    // --- Finding 9: cache/bundle disjointness via non-existent subpath & symlinked contracts.toml ---
    let mut overlap_cfg = base_cfg.clone();
    overlap_cfg.bundle_out_dir = overlap_cfg.cache_dir.join("nested").join("bundle");
    assert!(matches!(
        run_incremental_pass(&overlap_cfg, full_scope_passing_checker),
        Err(IncrementalError::Integrity(_))
    ));

    #[cfg(unix)]
    {
        let repo_sym_cfg = tmp.path().join("repo-sym-cfg");
        fs::create_dir_all(&repo_sym_cfg).unwrap();
        write_demo_repo(&repo_sym_cfg);
        let outside_toml = tmp.path().join("outside.toml");
        fs::write(&outside_toml, "schema_version = 1\n").unwrap();
        symlink(&outside_toml, repo_sym_cfg.join("contracts.toml")).unwrap();
        let mut sym_cfg = base_cfg.clone();
        sym_cfg.repo_root = repo_sym_cfg;
        sym_cfg.cache_dir = tmp.path().join("cache-sym");
        sym_cfg.bundle_out_dir = tmp.path().join("bundle-sym");
        assert!(
            run_incremental_pass(&sym_cfg, full_scope_passing_checker).is_err(),
            "symlinked contracts.toml must fail closed instead of being swallowed"
        );
    }

    // --- Finding 11: C++14 digit separator, template calls, arrow calls, non-anchor cross-header select_affected_targets ---
    let repo_w = tmp.path().join("repo-widen");
    fs::create_dir_all(repo_w.join("include/w")).unwrap();
    write_minimal_boundary_registry(&repo_w);
    let h_src = "#pragma once\nnamespace w {\nclass box {\npublic:\n    template <typename T> int tpl_helper(T x) { return x; }\n    int inner_fn() { return 1; }\n    int caller() { int n = 1'000'000; (void)n; return this->inner_fn() + tpl_helper<int>(2); }\n};\n}\n";
    fs::write(repo_w.join("include/w/box.hh"), h_src).unwrap();
    let tpl_tid = "clang:1000000000000000000000000000000000000000000000000000000000000001";
    let inner_tid = "clang:1000000000000000000000000000000000000000000000000000000000000002";
    let caller_tid = "clang:1000000000000000000000000000000000000000000000000000000000000003";
    let tpl_off = h_src.find("template <typename T>").unwrap() as u64;
    let inner_off = h_src.find("int inner_fn").unwrap() as u64;
    let caller_off = h_src.find("int caller").unwrap() as u64;
    fs::write(
        repo_w.join("include/w/box.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n{}\n\n{}\n\n{}\n",
            make_sidecar_target(
                tpl_tid,
                "w::box::tpl_helper",
                "int (T)",
                "include/w/box.hh",
                5,
                tpl_off,
                "ready",
                None,
                &["//@ ensures true"],
                "int tpl_helper();",
            ),
            make_sidecar_target(
                inner_tid,
                "w::box::inner_fn",
                "int ()",
                "include/w/box.hh",
                6,
                inner_off,
                "ready",
                None,
                &["//@ ensures true"],
                "int inner_fn();",
            ),
            make_sidecar_target(
                caller_tid,
                "w::box::caller",
                "int ()",
                "include/w/box.hh",
                7,
                caller_off,
                "ready",
                None,
                &["//@ requires this->inner_fn() > 0"],
                "int caller();",
            ),
        ),
    )
    .unwrap();
    let c_src = "#pragma once\n#include \"w/box.hh\"\nnamespace w { inline int use_box() { return 0; } }\n";
    fs::write(repo_w.join("include/w/use.hh"), c_src).unwrap();
    let use_tid = "clang:1000000000000000000000000000000000000000000000000000000000000004";
    fs::write(
        repo_w.join("include/w/use.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n{}\n",
            make_sidecar_target(
                use_tid,
                "w::use_box",
                "int ()",
                "include/w/use.hh",
                3,
                c_src.find("inline int use_box").unwrap() as u64,
                "ready",
                None,
                &["//@ ensures true"],
                "int use_box();",
            )
        ),
    )
    .unwrap();
    let wg = compute_profile_dependencies(
        &repo_w,
        &["include/w/box.hh".to_string(), "include/w/use.hh".to_string()],
        &["c++23-dev".to_string()],
        &["include".to_string()],
        &BTreeSet::new(),
    )
    .unwrap();
    let g_dev = &wg["c++23-dev"];
    // caller() must depend on BOTH tpl_helper<int> AND this->inner_fn() despite 1'000'000 digit separator!
    assert!(
        g_dev.forward[caller_tid].contains(&tpl_tid.to_string()),
        "template call after digit separator must be widened: {:?}",
        g_dev.forward[caller_tid]
    );
    assert!(
        g_dev.forward[caller_tid].contains(&inner_tid.to_string()),
        "this->inner_fn() must be widened: {:?}",
        g_dev.forward[caller_tid]
    );
    // Changing non-anchor tpl_tid in box.hh must widen to use_box in use.hh via transitive_selected_includes!
    let mut changed_non_anchor = BTreeSet::new();
    changed_non_anchor.insert(tpl_tid.to_string());
    let aff_cross = select_affected_targets(g_dev, &changed_non_anchor);
    assert!(
        aff_cross.contains(use_tid),
        "non-anchor target change in included header must widen to consumer: {aff_cross:?}"
    );

    // --- Finding 12: u64 overflow in budgets & duplicate targets / extra fields in compare_clean_and_incremental ---
    assert!(PhaseTelemetry::from_measured(1.0, 100, u64::MAX, 1, false).is_err());

    let mut dup_inc = clean.manifest.clone();
    let dup_target = dup_inc.targets[0].clone();
    dup_inc.targets.push(dup_target);
    assert!(matches!(
        compare_clean_and_incremental(&clean.manifest, &dup_inc),
        Err(IncrementalError::Integrity(_))
    ));

    let mut rev_diff = clean.manifest.clone();
    rev_diff.source_revision = Some("f".repeat(40));
    let eq_rev = compare_clean_and_incremental(&clean.manifest, &rev_diff).unwrap();
    assert!(!eq_rev.equivalent);
    assert!(eq_rev.mismatches.iter().any(|m| m.field == "source_revision"));
}

#[test]
fn scoped_results_reuse_only_the_checked_binding_and_preserve_full_gaps() {
    use contracts_incremental::obligations::{Catalog, Evidence, Fact, Kind};
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_demo_repo(&repo);
    let profile = "c++23-dev".to_string();
    let mut cfg = IncrementalPassConfig {
        repo_root: repo,
            contracts_dir: None,
        cache_dir: tmp.path().join("cache"),
        bundle_out_dir: tmp.path().join("cold"),
        selected_sources: vec!["include/demo/base.hh".into()],
        include_dirs: vec!["include".into()],
        profiles: BTreeMap::from([(profile.clone(), json!({"profile_id":profile}))]),
        boundary_registry_relpath: "contracts/boundaries.toml".into(),
        validate_boundary_paths: true,
        strategy: "modular".into(),
        proof_scope: ProofScope::Full,
        toolchain: demo_toolchain(),
        source_revision: Some("0".repeat(40)),
        source_dirty: false,
        progress_premises: vec!["fair scheduler".into()],
        incomplete_closure_targets: BTreeSet::new(),
    };
    let graphs = compute_profile_dependencies(
        &cfg.repo_root,
        &cfg.selected_sources,
        std::slice::from_ref(&profile),
        &cfg.include_dirs,
        &BTreeSet::new(),
    )
    .unwrap();
    let t = graphs[&profile].targets.values().next().unwrap();
    let fact = Fact {
        claims: BTreeSet::from(["count".into()]),
        receipt_sha256: sha256_bytes(b"receipt"),
        premises: BTreeSet::from(["exclusive access".into()]),
    };
    let evidence = Evidence {
        profile_id: profile,
        target_id: t.target_id.clone(),
        qualified_name: t.qualified_name.clone(),
        source_file: t.source_relpath.clone(),
        source_sha256: t.source_sha256.clone(),
        sidecar_sha256: t.sidecar_sha256.clone(),
        block_sha256: t.block_sha256.clone(),
        facts: BTreeMap::from([(Kind::SourceSafety, fact.clone())]),
    };
    assert!(Catalog::new([evidence.clone(), evidence.clone()]).is_err());
    let mut mixed = evidence.clone();
    mixed.facts.insert(Kind::Declaration, fact.clone());
    assert!(Catalog::new([mixed]).is_err());
    let catalog = Catalog::new([evidence.clone()]).unwrap();
    let run = |cfg: &IncrementalPassConfig| run_incremental_pass(cfg, |c, k| catalog.check(c, k));
    let cold = run(&cfg).unwrap();
    assert_eq!(cold.stored_entries, 0);
    let counts = catalog.reconcile(&cold.manifest.targets).unwrap();
    assert_eq!((counts.checked_targets, counts.reused_targets), (1, 0));
    assert_eq!(counts.evidence_coverage.partial, 1);
    assert_eq!(counts.evidence_coverage.no_scoped_evidence, counts.missing_targets);
    let replay = replay_bundle(&cfg.bundle_out_dir, &ReplayOptions::default()).unwrap();
    assert_eq!(counts.evidence_coverage, replay.evidence_coverage);
    let mut cases = contracts_incremental::obligations::EvidenceCoverage::default();
    for kinds in [
        vec![Kind::Declaration],
        vec![Kind::MemberEquation, Kind::SourceSafety],
        vec![Kind::SourceContract, Kind::MemberEquation],
        vec![Kind::Preservation, Kind::ReturnBits],
        vec![Kind::SourceContract, Kind::Preservation, Kind::MemberEquation],
    ] {
        let mut entry = evidence.clone();
        entry.facts = kinds.into_iter().map(|k| (k, fact.clone())).collect();
        cases.record(Some(&entry));
    }
    cases.record(None);
    assert_eq!(serde_json::to_value(cases).unwrap(), serde_json::json!({
        "no_scoped_evidence":1, "partial":1, "declaration_only":1,
        "source_only":1, "preservation_only":1, "source_and_preservation":1
    }));

    cfg.bundle_out_dir = tmp.path().join("warm");
    let warm = run(&cfg).unwrap();
    assert_eq!(warm.cache_hits, 0);
    assert_eq!(
        catalog
            .reconcile(&warm.manifest.targets)
            .unwrap()
            .reused_targets,
        1
    );
    assert!(
        compare_clean_and_incremental(&cold.manifest, &warm.manifest)
            .unwrap()
            .equivalent
    );
    let mut rows = warm.manifest.targets;
    let row = rows
        .iter_mut()
        .find(|r| r.target_id == t.target_id)
        .unwrap();
    let original = row.clone();
    row.generated_inputs.insert("production_projection".into(),serde_json::json!({}));
    assert!(Evidence::from_row(row).is_err());
    row.checks.get_mut("target_obligations").unwrap().retained_artifacts = Some(
        BTreeMap::from([("production_projection".into(),sha256_bytes(b"other"))]));
    row.generated_inputs.remove("production_projection");
    assert!(Evidence::from_row(row).is_err());
    *row = original;
    row.outcome = ProofStatus::Conditional;
    assert!(Evidence::from_row(row).is_err());
    row.outcome = ProofStatus::Unproved;
    row.checks.clear();
    row.generated_inputs.clear();
    assert!(catalog.reconcile(&rows).is_err());
    cfg.bundle_out_dir = tmp.path().join("changed");
    cfg.toolchain.toolkit_digest = sha256_bytes(b"other");
    assert!(run(&cfg).is_err());

    let mut complete = evidence;
    complete.facts.insert(Kind::SourceContract, fact.clone());
    complete.facts.insert(Kind::Preservation, fact.clone());
    let run_full = |cfg: &IncrementalPassConfig| {
        run_incremental_pass(cfg, |c, k| {
            if c.target_id != complete.target_id {
                return full_scope_passing_checker(c, k);
            }
            let mut checks = full_scope_passing_checker(c, k)?.checks;
            assert!(complete.compose(c, k, checks.clone()).is_err());
            checks.get_mut("source_contract_kernel").unwrap().log_sha256 =
                Some(fact.receipt_sha256.clone());
            checks.get_mut("backend_action_graph").unwrap().log_sha256 =
                Some(fact.receipt_sha256.clone());
            checks
                .get_mut("ir_to_rattle_mir")
                .unwrap()
                .retained_artifacts
                .as_mut()
                .unwrap()
                .insert("target_obligations".into(), complete.binding_digest(k)?);
            complete.compose(c, k, checks)
        })
    };
    cfg.bundle_out_dir = tmp.path().join("complete");
    let full = run_full(&cfg).unwrap();
    assert_eq!(full.manifest.overall_verdict, ProofStatus::Conditional);
    cfg.bundle_out_dir = tmp.path().join("complete-warm");
    assert_eq!(run_full(&cfg).unwrap().cache_hits, full.stored_entries);
}

#[test]
fn checked_header_digest_fingerprint_soundness_and_fail_closed_integrity() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    fs::create_dir_all(repo.join("include/demo")).unwrap();

    // Non-selected transitive header included by base.hh
    fs::write(
        repo.join("include/demo/leaf.hh"),
        "#pragma once\ninline constexpr int LEAF_VAL = 1;\n",
    )
    .unwrap();

    // Selected header base.hh including leaf.hh
    let base_src = "#pragma once\n#include \"demo/leaf.hh\"\nnamespace demo { inline int base_fn() { return LEAF_VAL; } }\n";
    fs::write(repo.join("include/demo/base.hh"), base_src).unwrap();
    let base_tid = "clang:a000000000000000000000000000000000000000000000000000000000000001";
    fs::write(
        repo.join("include/demo/base.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n{}\n",
            make_sidecar_target(
                base_tid,
                "demo::base_fn",
                "int ()",
                "include/demo/base.hh",
                3,
                base_src.find("inline int base_fn").unwrap() as u64,
                "ready",
                Some(&["c++23-dev"]),
                &["//@ ensures true"],
                "int base_fn();",
            )
        ),
    )
    .unwrap();

    // Selected consumer.hh including base.hh with multiple active targets (distinct edges)
    let consumer_src = "#pragma once\n#include \"demo/base.hh\"\nnamespace demo {\ninline int helper() { return base_fn(); }\ninline int caller() { return helper(); }\n}\n";
    fs::write(repo.join("include/demo/consumer.hh"), consumer_src).unwrap();
    let helper_tid = "clang:a000000000000000000000000000000000000000000000000000000000000002";
    let caller_tid = "clang:a000000000000000000000000000000000000000000000000000000000000003";
    fs::write(
        repo.join("include/demo/consumer.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n{}\n{}\n",
            make_sidecar_target(
                helper_tid,
                "demo::helper",
                "int ()",
                "include/demo/consumer.hh",
                4,
                consumer_src.find("inline int helper").unwrap() as u64,
                "ready",
                None,
                &["//@ ensures true"],
                "int helper();",
            ),
            make_sidecar_target(
                caller_tid,
                "demo::caller",
                "int ()",
                "include/demo/consumer.hh",
                5,
                consumer_src.find("inline int caller").unwrap() as u64,
                "ready",
                None,
                &["//@ ensures true"],
                "int caller();",
            ),
        ),
    )
    .unwrap();

    let selected = vec![
        "include/demo/base.hh".to_string(),
        "include/demo/consumer.hh".to_string(),
    ];
    let include_dirs = vec!["include".to_string()];
    let profiles = vec!["c++23-dev".to_string(), "c++23-release".to_string()];

    let pinned = parse_and_pin_selected_sources(repo, &selected, &include_dirs).unwrap();
    let graphs =
        compute_profile_dependencies_from_pinned(&pinned, &profiles, &BTreeSet::new()).unwrap();

    // 1. Verify exact compact dependency_fingerprint schema folds transitive_headers_sha256.
    let dev_helper = &graphs["c++23-dev"].targets[helper_tid];
    let dev_caller = &graphs["c++23-dev"].targets[caller_tid];
    let rel_helper = &graphs["c++23-release"].targets[helper_tid];
    for closure in [dev_helper, dev_caller, rel_helper] {
        let expected_fp = canonical_json_sha256(&json!({
            "profile_id": closure.profile_id,
            "source_relpath": closure.source_relpath,
            "transitive_headers_sha256": closure.transitive_headers_sha256,
            "dependencies": closure.dependencies,
        }))
        .unwrap();
        assert_eq!(closure.dependency_fingerprint, expected_fp);
    }
    // Distinct edges (caller calls helper) -> distinct fingerprints
    assert_ne!(
        dev_helper.dependency_fingerprint,
        dev_caller.dependency_fingerprint
    );
    // Distinct profiles -> distinct fingerprints
    assert_ne!(
        dev_helper.dependency_fingerprint,
        rel_helper.dependency_fingerprint
    );

    // 2. Incomplete closure sentinel must change dependency_fingerprint.
    let mut incomplete = BTreeSet::new();
    incomplete.insert(helper_tid.to_string());
    let graphs_inc =
        compute_profile_dependencies_from_pinned(&pinned, &profiles, &incomplete).unwrap();
    assert_ne!(
        graphs_inc["c++23-dev"].targets[helper_tid].dependency_fingerprint,
        dev_helper.dependency_fingerprint
    );

    // 3. Editing non-selected leaf.hh changes transitive_headers_sha256 & dependency_fingerprint.
    fs::write(
        repo.join("include/demo/leaf.hh"),
        "#pragma once\ninline constexpr int LEAF_VAL = 2;\n",
    )
    .unwrap();
    let graphs_after_leaf =
        compute_profile_dependencies(repo, &selected, &profiles, &include_dirs, &BTreeSet::new())
            .unwrap();
    assert_ne!(
        graphs_after_leaf["c++23-dev"].targets[helper_tid].transitive_headers_sha256,
        dev_helper.transitive_headers_sha256
    );
    assert_ne!(
        graphs_after_leaf["c++23-dev"].targets[helper_tid].dependency_fingerprint,
        dev_helper.dependency_fingerprint
    );

    // 4. Fail-closed integrity checks on mutated ParsedSourceUnit inputs.
    let assert_integrity_contains = |res: Result<_, IncrementalError>, expected_substr: &str| {
        match res {
            Err(IncrementalError::Integrity(msg)) => assert!(
                msg.contains(expected_substr),
                "expected integrity error containing `{expected_substr}`, got `{msg}`"
            ),
            other => panic!("expected IncrementalError::Integrity containing `{expected_substr}`, got `{other:?}`"),
        }
    };

    // 4a. Stale/tampered transitive_headers_sha256 on consumer.hh.
    let mut tampered_digest = pinned.clone();
    tampered_digest
        .get_mut("include/demo/consumer.hh")
        .unwrap()
        .transitive_headers_sha256 = "0".repeat(64);
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&tampered_digest, &profiles, &BTreeSet::new()),
        "transitive_headers_sha256 mismatch",
    );

    // 4b. Mutated non-selected header digest in transitive_all_headers without updating transitive_headers_sha256.
    let mut tampered_headers = pinned.clone();
    tampered_headers
        .get_mut("include/demo/consumer.hh")
        .unwrap()
        .transitive_all_headers
        .iter_mut()
        .find(|h| h.relpath == "include/demo/leaf.hh")
        .unwrap()
        .sha256 = "f".repeat(64);
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&tampered_headers, &profiles, &BTreeSet::new()),
        "transitive_headers_sha256 mismatch",
    );

    // 4c. Mutated included unit's sidecar_sha256 without updating consumer's digest.
    let mut tampered_included_sidecar = pinned.clone();
    tampered_included_sidecar
        .get_mut("include/demo/base.hh")
        .unwrap()
        .sidecar_sha256 = "e".repeat(64);
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(
            &tampered_included_sidecar,
            &profiles,
            &BTreeSet::new(),
        ),
        "transitive_headers_sha256 mismatch",
    );

    // 4d. Mutated included unit's source_sha256 (even if consumer's transitive_all_headers is stale) fails closed.
    let mut tampered_included_source = pinned.clone();
    tampered_included_source
        .get_mut("include/demo/base.hh")
        .unwrap()
        .source_sha256 = "d".repeat(64);
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(
            &tampered_included_source,
            &profiles,
            &BTreeSet::new(),
        ),
        "does not match pinned source_sha256",
    );

    // 4e. Missing transitive_selected_includes key fails closed with Integrity (no panic).
    let mut missing_selected = pinned.clone();
    missing_selected
        .get_mut("include/demo/consumer.hh")
        .unwrap()
        .transitive_selected_includes
        .push("include/demo/does_not_exist.hh".to_string());
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&missing_selected, &profiles, &BTreeSet::new()),
        "missing transitive selected include",
    );

    // 4f. Even when a profile has zero active targets in base.hh (c++23-release),
    //     tampering with base.hh's transitive_headers_sha256 still fails closed.
    let mut tampered_inactive_file = pinned.clone();
    tampered_inactive_file
        .get_mut("include/demo/base.hh")
        .unwrap()
        .transitive_headers_sha256 = "1".repeat(64);
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(
            &tampered_inactive_file,
            &["c++23-release".to_string()],
            &BTreeSet::new(),
        ),
        "transitive_headers_sha256 mismatch",
    );

    // 4g. Map-key mismatch (`unit.source_relpath != rel`) fails closed.
    let mut mismatched_rel = pinned.clone();
    mismatched_rel
        .get_mut("include/demo/consumer.hh")
        .unwrap()
        .source_relpath = "include/demo/other.hh".to_string();
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&mismatched_rel, &profiles, &BTreeSet::new()),
        "does not match unit.source_relpath",
    );

    // Helper to recompute transitive_headers_sha256 from mutated header lists.
    let recompute_headers_digest = |selected_vals: serde_json::Value,
                                    all_headers: &[contracts_sidecar::PinnedHeader]|
     -> String {
        let all_hdrs: Vec<_> = all_headers
            .iter()
            .map(|h| json!({"path": h.relpath, "sha256": h.sha256}))
            .collect();
        canonical_json_sha256(&json!({
            "selected": selected_vals,
            "all_headers": all_hdrs,
        }))
        .unwrap()
    };

    // 4h. Omitting a selected include from transitive_selected_includes (even with a recomputed
    //     transitive_headers_sha256!) fails closed.
    let mut omitted_selected = pinned.clone();
    {
        let consumer = omitted_selected
            .get_mut("include/demo/consumer.hh")
            .unwrap();
        consumer.transitive_selected_includes.clear();
        consumer.transitive_headers_sha256 =
            recompute_headers_digest(json!([]), &consumer.transitive_all_headers);
    }
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&omitted_selected, &profiles, &BTreeSet::new()),
        "transitive_selected_includes does not match pinned transitive_all_headers",
    );

    // 4i. Self-referential transitive_selected_includes (even with recomputed digest) fails closed.
    let mut self_selected = pinned.clone();
    {
        let base_u = self_selected.get_mut("include/demo/base.hh").unwrap();
        base_u
            .transitive_selected_includes
            .push("include/demo/base.hh".to_string());
        base_u.transitive_headers_sha256 = recompute_headers_digest(
            json!([{
                "path": "include/demo/base.hh",
                "source_sha256": base_u.source_sha256,
                "sidecar_sha256": base_u.sidecar_sha256,
            }]),
            &base_u.transitive_all_headers,
        );
    }
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&self_selected, &profiles, &BTreeSet::new()),
        "transitive_selected_includes does not match pinned transitive_all_headers",
    );

    // 4j. Unsorted or duplicate transitive_all_headers fails closed.
    let mut unsorted_headers = pinned.clone();
    unsorted_headers
        .get_mut("include/demo/consumer.hh")
        .unwrap()
        .transitive_all_headers
        .reverse();
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&unsorted_headers, &profiles, &BTreeSet::new()),
        "unsorted or duplicate transitive_all_headers",
    );

    let mut duplicate_headers = pinned.clone();
    {
        let consumer = duplicate_headers
            .get_mut("include/demo/consumer.hh")
            .unwrap();
        let first = consumer.transitive_all_headers[0].clone();
        consumer.transitive_all_headers.insert(0, first);
    }
    assert_integrity_contains(
        compute_profile_dependencies_from_pinned(&duplicate_headers, &profiles, &BTreeSet::new()),
        "unsorted or duplicate transitive_all_headers",
    );

    // 5. Multi-profile end-to-end verification through both run_incremental_pass and
    //    run_incremental_pass_parallel confirms single pre-loop verification and warm reuse.
    write_minimal_boundary_registry(repo);
    let mut runner_profiles = BTreeMap::new();
    runner_profiles.insert("c++23-dev".to_string(), json!({"opt": "O2"}));
    runner_profiles.insert("c++23-release".to_string(), json!({"opt": "O3"}));
    let cache_serial = tmp.path().join("cache-serial");
    let bundle_serial_1 = tmp.path().join("bundle-serial-1");
    let bundle_serial_2 = tmp.path().join("bundle-serial-2");
    let make_cfg =
        |cache_dir: std::path::PathBuf, bundle_out_dir: std::path::PathBuf| IncrementalPassConfig {
            repo_root: repo.to_path_buf(),
            contracts_dir: None,
            selected_sources: selected.clone(),
            include_dirs: include_dirs.clone(),
            profiles: runner_profiles.clone(),
            boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
            validate_boundary_paths: false,
            strategy: "shared".to_string(),
            proof_scope: ProofScope::Full,
            toolchain: demo_toolchain(),
            progress_premises: Vec::new(),
            incomplete_closure_targets: BTreeSet::new(),
            cache_dir,
            bundle_out_dir,
            source_revision: None,
            source_dirty: false,
        };
    let s1 = run_incremental_pass(
        &make_cfg(cache_serial.clone(), bundle_serial_1),
        full_scope_passing_checker,
    )
    .unwrap();
    // c++23-dev has 3 targets (base_fn, helper, caller); c++23-release has 2 (helper, caller).
    assert_eq!(s1.manifest.targets.len(), 5);
    assert_eq!(s1.cache_misses, 5);
    assert_eq!(s1.cache_hits, 0);

    let s2 = run_incremental_pass_parallel(
        &make_cfg(cache_serial, bundle_serial_2),
        2,
        full_scope_passing_checker,
    )
    .unwrap();
    assert_eq!(s2.manifest.targets.len(), 5);
    assert_eq!(s2.cache_hits, 5);
    assert_eq!(s2.cache_misses, 0);
    assert!(
        compare_clean_and_incremental(&s1.manifest, &s2.manifest)
            .unwrap()
            .equivalent
    );
}

fn export_unproved_rows(repo: &Path) -> contracts_incremental::BundleManifest {
    use contracts_verify::{DomainFamily, TargetVerdict, VerificationDomain, VerificationReceipt};

    write_minimal_boundary_registry(repo);
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::write(repo.join("include/demo/detail.hh"), "#pragma once").unwrap();
    fs::write(repo.join("include/demo/base.hh"), "#include \"detail.hh\"").unwrap();
    fs::write(
        repo.join("include/demo/consumer.hh"),
        "#include \"base.hh\"",
    )
    .unwrap();
    fs::write(
        repo.join("lib.rs"),
        "fn a() {} fn b() {} fn c() {} fn d() {}",
    )
    .unwrap();
    let rows = [
        ("d", "lib.rs"),
        ("c", "lib.rs"),
        ("b", "lib.rs"),
        ("a", "lib.rs"),
        // Missing sidecars skip verdicts but still pin these files as sources.
        ("w", "include/demo/base.hh"),
        ("x", "include/demo/consumer.hh"),
        ("y", "include/demo/detail.hh"),
    ]
    .into_iter()
    .map(|(id, path)| TargetVerdict {
        unwind_path: None,
        target_id: id.into(),
        qualified_name: id.into(),
        source_file: path.into(),
        domain: VerificationDomain::Scalar,
        family: DomainFamily::Verification,
        annotation_status: AnnotationStatus::Pending,
        proof_status: ProofStatus::Unproved,
        theorem_names: vec![],
        active_boundaries: vec![],
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec![],
        },
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: None,
    })
    .collect();
    let receipt = VerificationReceipt::build("test", "dev", rows).unwrap();
    let mut run = RunManager::create_fresh(repo, "verify").unwrap();
    let artifact = run
        .add_artifact("verification-report.json", &receipt)
        .unwrap();
    run.add_artifact("extra.json", &json!({"note": "included"}))
        .unwrap();
    run.finish(ExitCode::GateFailed).unwrap();
    let bundle = repo.join("export");
    let manifest = export_replay_bundle_from_run(run.directory(), &bundle, None).unwrap();
    assert_eq!(
        fs::read(bundle.join("files/run/verification-report.json")).unwrap(),
        fs::read(artifact).unwrap()
    );
    assert_eq!(
        manifest.files["run/extra.json"].sha256,
        run.manifest().artifacts["extra.json"]
    );
    manifest
}

#[test]
fn replay_returns_the_checked_snapshot_and_rechecks_shared_headers() {
    use contracts_incremental::{replay_bundle_with_manifest, BundledFileRole};

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    let mut manifest = export_unproved_rows(repo);
    let bundle = repo.join("export");
    let opts = ReplayOptions {
        verify_against_source: Some(repo.to_owned()),
        strict: true,
        ..Default::default()
    };
    let (report, snapshot) = replay_bundle_with_manifest(&bundle, &opts).unwrap();
    assert_eq!(snapshot, manifest);
    assert_eq!(report, replay_bundle(&bundle, &opts).unwrap());
    assert_eq!(report.verified_targets, 4);
    assert_eq!(report.overall_verdict, ProofStatus::Unproved);
    assert_eq!(
        snapshot.files["inline/lib.rs"].role,
        BundledFileRole::InlineSpec
    );
    assert_eq!(
        snapshot.files["inline/lib.rs"].sha256,
        snapshot.files["lib.rs"].sha256
    );

    // Both base and consumer reach detail. A pin with another role cannot satisfy the include.
    manifest
        .files
        .get_mut("include/demo/detail.hh")
        .unwrap()
        .role = BundledFileRole::Sidecar;
    manifest.seal().unwrap();
    atomic_write_json(&bundle.join("bundle.json"), &manifest).unwrap();
    let err = replay_bundle_with_manifest(&bundle, &opts).unwrap_err();
    assert!(matches!(err, IncrementalError::Integrity(msg) if msg ==
        "unpinned transitive header `include/demo/detail.hh` discovered in live source `include/demo/base.hh`"));
    assert_eq!(snapshot.bundle_sha256, report.bundle_sha256);
}

#[test]
fn embedded_export_normalizes_and_seals_once_at_publication() {
    use contracts_incremental::BundledFileRole;

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    let mut manifest = export_unproved_rows(repo);
    manifest
        .files
        .retain(|_, rec| rec.role != BundledFileRole::RunArtifact);
    manifest.targets.reverse();
    manifest.targets[0].target_sha256.clear();
    let mut run = RunManager::create_fresh(repo, "verify").unwrap();
    run.add_artifact("replay-bundle.json", &manifest).unwrap();
    run.add_artifact("verification-report.json", &json!({}))
        .unwrap();
    run.finish(ExitCode::GateFailed).unwrap();
    let out = repo.join("embedded");
    let exported =
        export_replay_bundle_from_run(run.directory(), &out, Some(&repo.join("export/files")))
            .unwrap();
    manifest.seal().unwrap();
    assert_eq!(exported, manifest);
    replay_bundle(&out, &ReplayOptions::default()).unwrap();
}

#[test]
fn target_merge_preserves_order_counts_and_first_duplicate() {
    let tmp = TempDir::new().unwrap();
    let mut clean = export_unproved_rows(tmp.path());
    let mut inc = clean.clone();
    clean.targets.remove(0); // b, c, d
    inc.targets.remove(2); // a, b, d
    inc.targets[1].outcome = ProofStatus::Unsupported;
    inc.targets[2].profile_id = "other".into();
    let expected = compare_clean_and_incremental(&clean, &inc).unwrap();
    assert_eq!(expected.checked_target_pairs, 1);
    assert_eq!(
        expected
            .mismatches
            .iter()
            .map(|m| (m.target_id.as_deref().unwrap(), m.clean_value.as_str()))
            .collect::<Vec<_>>(),
        [
            ("a", "missing"),
            ("b", "unproved"),
            ("c", "present"),
            ("d", "present"),
            ("d", "missing")
        ]
    );
    clean.targets.reverse();
    assert_eq!(
        compare_clean_and_incremental(&clean, &inc).unwrap(),
        expected
    );
    inc.targets.reverse();
    assert_eq!(
        compare_clean_and_incremental(&clean, &inc).unwrap(),
        expected
    );
    clean.targets.push(clean.targets[0].clone());
    clean.targets.push(clean.targets[2].clone());
    inc.targets.push(inc.targets[1].clone());
    assert!(
        matches!(compare_clean_and_incremental(&clean, &inc), Err(IncrementalError::Integrity(msg)) if msg == "duplicate target (dev, d) in clean replay bundle")
    );
}

#[test]
fn declaration_verdict_taxonomy_caching_replay_and_adversarial_controls() {
    use contracts_incremental::{
        obligations::{
            Catalog, DeclarationKind, DeclarationWitness, Evidence, Fact, Kind, DECL_WITNESS_KEY,
        },
        BundledTargetVerdict,
    };

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("decl_repo");
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::create_dir_all(repo.join("contracts")).unwrap();

    // Boundary registry matching ONLY `demo::ffi::ares_init` (not `demo::unreg_extern`).
    let boundary_toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "demo/decl"

[scope]
policy_statement = "Declaration verdict taxonomy test registry; progress.discharged_by_safety is always false."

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
path = "include/demo/decls.hh"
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

    let hdr_src = r#"#pragma once
namespace demo {
struct noncopy {
    noncopy(const noncopy&) = delete;
};
struct iface {
    virtual void run() = 0;
};
namespace ffi {
    extern "C" int ares_init();
}
extern "C" int unreg_extern();
}
"#;
    fs::write(repo.join("include/demo/decls.hh"), hdr_src).unwrap();

    let tid_del = format!("clang:{}", "1".repeat(64));
    let tid_pv = format!("clang:{}", "2".repeat(64));
    let tid_ext_matched = format!("clang:{}", "3".repeat(64));
    let tid_ext_unreg = format!("clang:{}", "4".repeat(64));

    let sidecar = format!(
        "#pragma once\n\n\
//@ target demo::noncopy::noncopy\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_del}\",\"canonical_signature\":\"void (const noncopy &)\",\"owner\":{{\"file\":\"include/demo/decls.hh\",\"line\":4,\"column\":5,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
void noncopy_del();\n\n\
//@ target demo::iface::run\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_pv}\",\"canonical_signature\":\"void ()\",\"owner\":{{\"file\":\"include/demo/decls.hh\",\"line\":7,\"column\":18,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
void iface_run();\n\n\
//@ target demo::ffi::ares_init\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_ext_matched}\",\"canonical_signature\":\"int ()\",\"owner\":{{\"file\":\"include/demo/decls.hh\",\"line\":10,\"column\":20,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
int ares_init();\n\n\
//@ target demo::unreg_extern\n\
//@ status ready\n\
//@ bind {{\"id\":\"{tid_ext_unreg}\",\"canonical_signature\":\"int ()\",\"owner\":{{\"file\":\"include/demo/decls.hh\",\"line\":12,\"column\":16,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n\
//@ throws false\n\
//@ modifies nothing\n\
int unreg_extern();\n"
    );
    fs::write(repo.join("include/demo/decls.hh.contracts.hpp"), sidecar).unwrap();

    let selected = vec!["include/demo/decls.hh".to_string()];
    let include_dirs = vec!["include".to_string()];
    let profile = "c++23-dev".to_string();
    let pinned = parse_and_pin_selected_sources(&repo, &selected, &include_dirs).unwrap();
    let graphs = compute_profile_dependencies_from_pinned(
        &pinned,
        std::slice::from_ref(&profile),
        &BTreeSet::new(),
    )
    .unwrap();
    let graph = &graphs[&profile];

    let antt_lib_sha = sha256_bytes(b"-- genuine declaration hygiene AnTT module\n");
    let antt_receipt_sha = sha256_bytes(b"genuine dual-kernel antt receipt");
    let decl_receipt_sha = sha256_bytes(b"clang ast declaration batch receipt");

    let mut entries = Vec::new();
    let mut witnesses = Vec::new();
    for (tid, kind, claim) in [
        (&tid_del, DeclarationKind::Deleted, "decl-kind:deleted"),
        (&tid_pv, DeclarationKind::PureVirtual, "decl-kind:pure-virtual"),
        (
            &tid_ext_matched,
            DeclarationKind::ExternBoundary,
            "decl-kind:extern-boundary",
        ),
        (
            &tid_ext_unreg,
            DeclarationKind::ExternBoundary,
            "decl-kind:extern-boundary",
        ),
    ] {
        let c = &graph.targets[tid];
        let ast_sha = sha256_bytes(format!("ast:{tid}").as_bytes());
        entries.push(Evidence {
            profile_id: profile.clone(),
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
            profile_id: profile.clone(),
            target_id: c.target_id.clone(),
            decl_kind: kind,
            ast_body_sha256: ast_sha,
            block_sha256: c.block_sha256.clone(),
            antt_lib_sha256: antt_lib_sha.clone(),
            antt_receipt_sha256: antt_receipt_sha.clone(),
        });
    }

    // Mixing Kind::Declaration with executable Kind::Exit/SourceContract/Preservation/Progress MUST fail closed!
    for exec_kind in [
        Kind::Exit,
        Kind::SourceContract,
        Kind::Preservation,
        Kind::Progress,
    ] {
        let mut mixed = entries[0].clone();
        mixed.facts.insert(
            exec_kind,
            Fact {
                receipt_sha256: decl_receipt_sha.clone(),
                claims: BTreeSet::from(["exec".into()]),
                premises: BTreeSet::from(["p".into()]),
            },
        );
        assert!(
            Catalog::new([mixed]).is_err(),
            "mixing Kind::Declaration with {exec_kind:?} must fail closed"
        );
    }

    let mut catalog = Catalog::new(entries).unwrap();
    for w in witnesses {
        catalog.add_declaration_witness(w).unwrap();
    }

    let mut profiles = BTreeMap::new();
    profiles.insert(profile.clone(), json!({"std": "c++23", "mode": "dev"}));
    let cache_dir = tmp.path().join("decl-cache");
    let cold_dir = tmp.path().join("decl-cold");
    let warm_dir = tmp.path().join("decl-warm");

    let cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
            contracts_dir: None,
        cache_dir: cache_dir.clone(),
        bundle_out_dir: cold_dir.clone(),
        selected_sources: selected.clone(),
        include_dirs: include_dirs.clone(),
        profiles: profiles.clone(),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "modular".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: demo_toolchain(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: Vec::new(),
        incomplete_closure_targets: BTreeSet::new(),
    };

    let cold = run_incremental_pass(&cfg, |c, k| catalog.check(c, k)).unwrap();
    let by_id: BTreeMap<&str, &BundledTargetVerdict> = cold
        .manifest
        .targets
        .iter()
        .map(|t| (t.target_id.as_str(), t))
        .collect();
    assert_eq!(by_id[tid_del.as_str()].outcome, ProofStatus::NonCallable);
    assert_eq!(by_id[tid_pv.as_str()].outcome, ProofStatus::InterfaceContract);
    assert_eq!(
        by_id[tid_ext_matched.as_str()].outcome,
        ProofStatus::AssumedBoundary
    );
    assert_eq!(by_id[tid_ext_unreg.as_str()].outcome, ProofStatus::Unproved);
    // 3 discharged declarations stored in CacheStore; unregistered extern (Unproved) NEVER cached!
    assert_eq!(cold.stored_entries, 3);
    assert_eq!(cold.cache_misses, 4);
    assert_eq!(cold.cache_hits, 0);
    // Overall verdict is Unproved because of unregistered extern (NOT Unsupported).
    assert_eq!(cold.manifest.overall_verdict, ProofStatus::Unproved);

    // Warm pass: all 3 discharged declarations hit CacheStore; unregistered extern misses again!
    let mut warm_cfg = cfg.clone();
    warm_cfg.bundle_out_dir = warm_dir.clone();
    let warm = run_incremental_pass(&warm_cfg, |c, k| catalog.check(c, k)).unwrap();
    assert_eq!(warm.cache_hits, 3);
    assert_eq!(warm.cache_misses, 1);
    assert_eq!(warm.stored_entries, 0);
    assert!(
        compare_clean_and_incremental(&cold.manifest, &warm.manifest)
            .unwrap()
            .equivalent
    );

    // Phase 1 strict replay against live source succeeds for both cold and warm bundles.
    let replay_opts = ReplayOptions {
        verify_against_source: Some(repo.clone()),
        contracts_dir: None,
        strict: true,
        expected_toolkit_digest: None,
        include_dirs: include_dirs.clone(),
    };
    let r_cold = replay_bundle(&cold_dir, &replay_opts).unwrap();
    let r_warm = replay_bundle(&warm_dir, &replay_opts).unwrap();
    assert_eq!(r_cold.evidence_coverage.declaration_only, 4);
    assert_eq!(r_warm.evidence_coverage.declaration_only, 4);
    let stats = catalog.reconcile(&warm.manifest.targets).unwrap();
    assert_eq!(stats.evidence_coverage.declaration_only, 4);
    assert_eq!(stats.reused_targets, 4); // 3 from CacheStore + 1 partial in-memory

    // Adversarial control 1: Unsupported is NEVER cacheable under ProofScope::Full.
    let del_row = by_id[tid_del.as_str()].clone();
    let del_closure = &graph.targets[&tid_del];
    let sample_key_inputs = CacheKeyInputs {
        profile_id: profile.clone(),
        profile_configuration_fingerprint: cold.manifest.profiles[&profile]
            .configuration_fingerprint
            .clone(),
        target_id: del_closure.target_id.clone(),
        qualified_name: del_closure.qualified_name.clone(),
        strategy: "modular".to_string(),
        proof_scope: ProofScope::Full,
        source_sha256: del_closure.source_sha256.clone(),
        sidecar_sha256: del_closure.sidecar_sha256.clone(),
        transitive_headers_sha256: del_closure.transitive_headers_sha256.clone(),
        dependency_fingerprint: del_closure.dependency_fingerprint.clone(),
        boundary_registry_sha256: cold.manifest.boundary_registry_sha256.clone(),
        toolchain_digest: cfg.toolchain.toolkit_digest.clone(),
        theorem_digest: del_row.theorem_digest.clone(),
        assumptions: Vec::new(),
        progress_premises: del_row.progress.premises.clone(),
        generator_input_sha256: None,
        generated_output_sha256: None,
    };
        let prepared_sample = sample_key_inputs.prepare().unwrap();
        for uncacheable in [
            ProofStatus::Unsupported,
            ProofStatus::Unproved,
            ProofStatus::Violated,
            ProofStatus::ToolError,
        ] {
            assert!(
                CacheEntry::build(
                    &prepared_sample,
                    AnnotationStatus::Ready,
                    uncacheable,
                    del_row.progress.clone(),
                    del_row.checks.clone(),
                    BTreeMap::from([("target_obligations".into(), "a".repeat(64))]),
                    del_row.generated_inputs.clone(),
                )
                .is_err(),
                "{uncacheable} must never be storable in CacheStore under Full scope"
            );
        }

    // Adversarial control 2: Forging NonCallable / InterfaceContract / AssumedBoundary
    // without authentic DeclarationWitness or with tampered witness fails closed in
    // Evidence::from_row AND replay_bundle!
    {
        // (a) Stripping declaration_witness while claiming NonCallable fails closed.
        let mut forged = del_row.clone();
        forged.generated_inputs.remove(DECL_WITNESS_KEY);
        assert!(Evidence::from_row(&forged).is_err());

        // (b) Forging AssumedBoundary on unregistered target (empty assumptions/boundaries) fails closed.
        let mut forged_unreg = by_id[tid_ext_unreg.as_str()].clone();
        forged_unreg.outcome = ProofStatus::AssumedBoundary;
        assert!(Evidence::from_row(&forged_unreg).is_err());

        // (c) Mutating decl_kind in witness (ExternBoundary -> Deleted) fails closed.
        let mut tampered_kind = by_id[tid_ext_matched.as_str()].clone();
        tampered_kind.generated_inputs.get_mut(DECL_WITNESS_KEY).unwrap()["decl_kind"] =
            json!("deleted");
        assert!(Evidence::from_row(&tampered_kind).is_err());

        // (d) Tampered bundle claiming NonCallable without target_obligations/DeclarationWitness fails replay_bundle.
        let forged_bundle_dir = tmp.path().join("forged-decl-bundle");
        let mut forged_manifest = cold.manifest.clone();
        let target_mut = forged_manifest
            .targets
            .iter_mut()
            .find(|t| t.target_id == tid_del)
            .unwrap();
        target_mut.generated_inputs.clear();
        target_mut.checks.clear();
        forged_manifest.seal().unwrap();
        let mut file_contents = BTreeMap::new();
        for (rel, rec) in &forged_manifest.files {
            file_contents.insert(
                rel.clone(),
                fs::read(cold_dir.join(&rec.bundle_relpath)).unwrap(),
            );
        }
        export_replay_bundle(forged_manifest, &file_contents, &forged_bundle_dir).unwrap();
        assert!(
            replay_bundle(&forged_bundle_dir, &replay_opts).is_err(),
            "forged NonCallable without DeclarationWitness must fail replay_bundle"
        );
    }
}

#[test]
fn streaming_bundle_inspect_matches_full_manifest_and_rejects_malformed() {
    use serde_json::Value;

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    write_demo_repo(&repo);

    let cache_dir = tmp.path().join("cache");
    let bundle_dir = tmp.path().join("bundle");
    let cfg = IncrementalPassConfig {
        repo_root: repo.clone(),
        contracts_dir: None,
        cache_dir,
        bundle_out_dir: bundle_dir.clone(),
        selected_sources: vec![
            "include/demo/base.hh".to_string(),
            "include/demo/consumer.hh".to_string(),
        ],
        include_dirs: vec!["include".to_string()],
        profiles: BTreeMap::from([
            (
                "c++23-dev".to_string(),
                json!({"profile_id": "c++23-dev", "std": "c++23", "mode": "dev"}),
            ),
            (
                "c++26-release".to_string(),
                json!({"profile_id": "c++26-release", "std": "c++26", "mode": "release"}),
            ),
        ]),
        boundary_registry_relpath: "contracts/boundaries.toml".to_string(),
        validate_boundary_paths: true,
        strategy: "async".to_string(),
        proof_scope: ProofScope::SourceContracts,
        toolchain: demo_toolchain(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        progress_premises: DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        incomplete_closure_targets: BTreeSet::new(),
    };

    let res = run_incremental_pass(&cfg, |closure, prepared| {
        let mut out = default_source_contract_check(closure, prepared)?;
        // Attach a sizeable payload to verify streaming inspect skips it cleanly.
        out.generated_inputs.insert(
            "large_evidence_blob".to_string(),
            json!({"nested": vec!["payload"; 256], "depth": 3}),
        );
        Ok(out)
    })
    .unwrap();

    let info = inspect_replay_bundle(&bundle_dir).unwrap();
    let (_, _, full) = load_replay_bundle(&bundle_dir).unwrap();
    assert_eq!(info.schema_version, full.schema_version);
    assert_eq!(info.kind, full.kind);
    assert_eq!(info.created_at, full.created_at);
    assert_eq!(info.source_revision, full.source_revision);
    assert_eq!(info.proof_scope, full.proof_scope);
    assert_eq!(info.strategy, full.strategy);
    assert_eq!(info.overall_verdict, full.overall_verdict);
    assert_eq!(
        info.progress_discharged_by_safety,
        full.progress.discharged_by_safety
    );
    assert_eq!(
        info.profile_ids,
        full.profiles.keys().cloned().collect::<Vec<_>>()
    );
    assert_eq!(info.target_count, full.targets.len());
    assert_eq!(info.pinned_file_count, full.files.len());
    assert_eq!(info.boundary_entry_count, full.boundary_entry_count);
    assert_eq!(info.boundary_registry_sha256, full.boundary_registry_sha256);
    assert_eq!(info.bundle_sha256, res.manifest.bundle_sha256);
    assert_eq!(info.cache_hits, 0);
    assert_eq!(info.cache_misses, full.targets.len());
    assert_eq!(info.abi_export_count, 0);
    assert_eq!(info.library_artifact_count, 0);

    // Unknown top-level field must still be rejected fail-closed.
    let bad_unknown = tmp.path().join("bad-unknown.json");
    let mut raw_val: Value =
        serde_json::from_str(&fs::read_to_string(bundle_dir.join("bundle.json")).unwrap()).unwrap();
    raw_val
        .as_object_mut()
        .unwrap()
        .insert("unexpected_extra_field".to_string(), json!(123));
    fs::write(&bad_unknown, serde_json::to_string(&raw_val).unwrap()).unwrap();
    assert!(inspect_replay_bundle(&bad_unknown).is_err());

    // Wrong schema_version must still be rejected fail-closed.
    let bad_ver = tmp.path().join("bad-ver.json");
    let mut raw_ver: Value =
        serde_json::from_str(&fs::read_to_string(bundle_dir.join("bundle.json")).unwrap()).unwrap();
    raw_ver["schema_version"] = json!(99);
    fs::write(&bad_ver, serde_json::to_string(&raw_ver).unwrap()).unwrap();
    assert!(inspect_replay_bundle(&bad_ver).is_err());

    // Export from a sealed run whose verification-report.json has multiple verdicts
    // sharing the same source + sidecar files must pin each shared source cleanly.
    let run_dir = repo.join("build/sealed-run");
    let mut mgr = contracts_schema::RunManager::create_at(&run_dir, &repo, "test-export").unwrap();
    let v1 = contracts_verify::TargetVerdict {
        unwind_path: None,
        target_id: "clang:t1".to_string(),
        qualified_name: "demo::gate::enter".to_string(),
        source_file: "include/demo/base.hh".to_string(),
        domain: contracts_verify::VerificationDomain::Scalar,
        family: contracts_verify::VerificationDomain::Scalar.family(),
        annotation_status: contracts_schema::AnnotationStatus::Ready,
        proof_status: ProofStatus::Unproved,
        theorem_names: vec!["thm_1".to_string()],
        active_boundaries: Vec::new(),
        progress: contracts_schema::ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: Vec::new(),
        },
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: None,
    };
    let mut v2 = v1.clone();
    v2.target_id = "clang:t2".to_string();
    v2.qualified_name = "demo::gate::leave".to_string();
    let mut v3 = v1.clone();
    v3.target_id = "clang:t3".to_string();
    v3.qualified_name = "demo::with_gate".to_string();
    let receipt = contracts_verify::VerificationReceipt {
        rust_builds: Vec::new(),
        schema_version: 1,
        kind: "contracts-verification-receipt".to_string(),
        profile: "c++23-dev".to_string(),
        suite: "scalar".to_string(),
        overall_status: ProofStatus::Unproved,
        library_manifest_sha256: "b".repeat(64),
        target_count: 3,
        proved_count: 0,
        conditional_count: 0,
        violated_count: 0,
        unproved_count: 3,
        unsupported_count: 0,
        tool_error_count: 0,
        unlowered_clause_count: 0,
        structural_ast_audit_count: 0,
        semantic_vc_proved_count: 0,
        verdicts: vec![v1, v2, v3],
        receipt_sha256: "a".repeat(64),
    };
    mgr.add_artifact("verification-report.json", &receipt)
        .unwrap();
    mgr.finish(contracts_schema::ExitCode::Pass).unwrap();

    let exported_dir = tmp.path().join("exported-from-run");
    let exported = export_replay_bundle_from_run(&run_dir, &exported_dir, Some(&repo)).unwrap();
    assert_eq!(exported.targets.len(), 3);
    assert_eq!(exported.targets[0].source_sha256, exported.targets[1].source_sha256);
    assert_eq!(exported.targets[1].source_sha256, exported.targets[2].source_sha256);
    assert_eq!(
        exported.targets[0].sidecar_sha256,
        exported.targets[2].sidecar_sha256
    );
    let rep = replay_bundle(&exported_dir, &ReplayOptions::default()).unwrap();
    assert!(rep.passed);
    assert_eq!(rep.verified_targets, 3);
}

#[test]
fn replay_pins_reviewed_inventory_and_evidence() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    fs::create_dir_all(repo.join("contracts")).unwrap();
    let inventory = repo.join(contracts_schema::expectations::MANIFEST);
    fs::write(&inventory, json!({
        "repository":"org/project","expectations":[{
            "id":"stable","behavior":"retain the flag","profiles":["dev"],
            "evidence":["intent.md"],"assumptions":[],"exclusions":[],
            "trigger":"flag","property":"after",
            "binding":{"kind":"transition","operations":["step"],"fairness":[],
                       "variables":{"flag":"bool","after":"bool"}},
            "require_executable":false
        }]
    }).to_string()).unwrap();
    fs::write(repo.join("intent.md"), "keep flag").unwrap();
    let manifest = export_unproved_rows(repo);
    assert_eq!(manifest.files["intent.md"].role, contracts_incremental::BundledFileRole::Expectation);
    let replay = || replay_bundle(&repo.join("export"), &ReplayOptions {
        verify_against_source: Some(repo.to_owned()),
        ..Default::default()
    });
    replay().unwrap();
    fs::write(repo.join("intent.md"), "flip flag").unwrap();
    assert!(replay().unwrap_err().to_string().contains("stale expectation"));
    fs::write(repo.join("intent.md"), "keep flag").unwrap();
    fs::remove_file(inventory).unwrap();
    assert!(replay().is_err());
}
