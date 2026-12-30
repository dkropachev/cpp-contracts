use contracts_frontend_cpp::{
    adapt_ir_body_to_shared, adapt_typed_contract_expr, associated_role_queries,
    build_coverage_snapshot, build_macro_owner_query_plan, build_shared_contract_from_clauses,
    check_coverage_against_baseline, check_embed_raw_tokens, check_unlisted_headers,
    check_volatile_macros, combine_configuration_matrix, dump_clang_ast_json, execute_ir_function,
    extract_builtin_calls_from_ast_json, extract_instantiated_destructors_from_ast_json,
    extract_scalar_ir_from_file, find_embed_candidates, invoke_clang_query,
    ir_implementation_identity, is_valid_git_sha, load_compile_commands, load_trusted_baseline,
    lower_clang_ast_json, parse_clang_query_diagnostic, parse_clang_query_sections,
    parse_make_depfile, run_embed_raw_token_guard, seal_annotation_baseline,
    to_shared_verification_unit, validate_annotation_baseline, validate_builtin_call_descriptor,
    validate_clang_query_commands, validate_ir_report, validate_lifecycle_descriptor,
    validate_replay_arguments, validate_synchronization_ancestor, AnnotationBaseline,
    AnnotationSession, CombinedDurableInventory, CoverageScope, ExecOutcomeKind, ExtractedFunction,
    ExtractionStatus, ForkSynchronizationRecord, FrozenVfsOverlay, FunctionCompletion,
    FunctionParam, FunctionQualifiers, GitRefRecord, IncludedFile, LibClang, LintedContractEntry,
    MachineValue, MacroOwner, PinnedFile, PinnedFileSet, ProfileInventory, ProfileSpec,
    ScopeFilter, SourceLoc, SynchronizationMethod, TuExtractionResult, BASELINE_KIND,
    BASELINE_SCHEMA_VERSION, NATIVE_AST_DEP_TARGET,
};
use contracts_ir::{SharedExpr, SharedLanguage};
use contracts_schema::{sha256_bytes, AnnotationStatus, ProofStatus};
use contracts_sidecar::{
    parse_contract_expression, ContractPhase, ExprContext, ExprDomainMode, ExprType, ValueCategory,
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use tempfile::TempDir;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .expect("workspace root")
        .to_path_buf()
}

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
    panic!("clang++ is required for Phase 1A tests");
}

fn find_clang_query() -> Option<PathBuf> {
    for cand in [
        "/usr/local/bin/clang-query",
        "/usr/lib/llvm-22/bin/clang-query",
        "/usr/lib/llvm-21/bin/clang-query",
        "/usr/bin/clang-query-21",
        "/usr/bin/clang-query",
    ] {
        let p = Path::new(cand);
        if p.exists() {
            return Some(p.to_path_buf());
        }
    }
    None
}

fn git_cmd(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(["-C"])
        .arg(dir)
        .args(args)
        .output()
        .expect("git invocation");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn synthetic_profile(
    id: &str,
    status: &str,
    funcs: Vec<ExtractedFunction>,
    files: &[(&str, &str)],
) -> ProfileInventory {
    let deps: Vec<IncludedFile> = files
        .iter()
        .map(|(p, content)| IncludedFile {
            path: (*p).to_string(),
            sha256: sha256_bytes(content.as_bytes()),
        })
        .collect();
    let tus = if status == "inventoried" {
        vec![TuExtractionResult {
            context_id: format!("{id}#0000000000000001"),
            file: files.first().map(|(p, _)| (*p).to_string()).unwrap_or_default(),
            status: "parsed".to_string(),
            exclusion_reason: None,
            arguments: vec!["-std=c++23".to_string()],
            diagnostics: Vec::new(),
            dependencies: deps,
            functions: funcs.clone(),
            records: Vec::new(),
        }]
    } else {
        Vec::new()
    };
    let mut parts = id.rsplitn(2, '-');
    let mode = parts.next().unwrap_or("dev").to_string();
    let dialect = parts.next().unwrap_or("c++23").to_string();
    ProfileInventory {
        id: id.to_string(),
        dialect,
        mode,
        status: status.to_string(),
        reason: None,
        translation_units: tus,
        functions: funcs,
        records: Vec::new(),
        unobserved_source_files: Vec::new(),
        error_diagnostic_count: 0,
        input_fingerprint: sha256_bytes(id.as_bytes()),
    }
}

fn synthetic_fn(id_seed: &str, qname: &str, file: &str, src_sha: &str) -> ExtractedFunction {
    let loc = SourceLoc {
        file: file.to_string(),
        line: 1,
        column: 1,
        offset: 0,
    };
    ExtractedFunction {
        id: format!("clang:{}", sha256_bytes(id_seed.as_bytes())),
        usr: format!("c:@F@{id_seed}#I#"),
        kind: "FunctionDecl".to_string(),
        qualified_name: qname.to_string(),
        display_name: format!("{qname}(int)"),
        signature: "int (int)".to_string(),
        canonical_signature: "int (int)".to_string(),
        result_type: "int".to_string(),
        canonical_result_type: "int".to_string(),
        parameters: vec![FunctionParam {
            name: "value".to_string(),
            cpp_type: "int".to_string(),
            canonical_type: "int".to_string(),
        }],
        template_parameters: Vec::new(),
        template_context: Vec::new(),
        qualifiers: FunctionQualifiers {
            is_const: false,
            is_static: false,
            is_virtual: false,
            is_pure_virtual: false,
            ref_qualifier: "none".to_string(),
            exception_specification: 0,
        },
        access: "public".to_string(),
        classification: "definition".to_string(),
        owner: loc.clone(),
        spelling_location: loc,
        ownership: "definition".to_string(),
        macro_owners: Vec::new(),
        translation_units: vec![format!("{file}#0000000000000001")],
        source_fingerprint: src_sha.to_string(),
        dependency_fingerprint: sha256_bytes(b"deps"),
        template_args: Vec::new(),
        primary_template_usr: None,
        constraints: Vec::new(),
        references: Vec::new(),
    }
}

// ============================================================================
// 1. Coverage Policy: Git trusted_baseline, Zero-Regression, Matrix & Headers
// ============================================================================

#[test]
fn coverage_policy_git_trusted_baseline_zero_regression_matrix_and_unlisted_headers() {
    let fixture_cov = repo_root().join("tests/fixtures/coverage");
    let api_hh = fs::read_to_string(fixture_cov.join("api.hh")).unwrap();
    let api_cc = fs::read_to_string(fixture_cov.join("api.cc")).unwrap();

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    fs::create_dir_all(repo.join("include/cov")).unwrap();
    fs::create_dir_all(repo.join("src/cov")).unwrap();
    fs::create_dir_all(repo.join(".contracts")).unwrap();
    fs::write(repo.join("include/cov/api.hh"), &api_hh).unwrap();
    fs::write(repo.join("src/cov/api.cc"), &api_cc).unwrap();

    git_cmd(repo, &["init", "-b", "main"]);
    git_cmd(repo, &["config", "user.email", "ci@example.test"]);
    git_cmd(repo, &["config", "user.name", "CI"]);
    git_cmd(repo, &["add", "."]);
    git_cmd(repo, &["commit", "-m", "upstream sync"]);
    let upstream_sha = git_cmd(repo, &["rev-parse", "HEAD"]);
    assert!(is_valid_git_sha(&upstream_sha));

    // Fork synchronization commit descending from upstream
    fs::write(repo.join("README.md"), "fork\n").unwrap();
    git_cmd(repo, &["add", "README.md"]);
    git_cmd(repo, &["commit", "-m", "fork base"]);
    let fork_sha = git_cmd(repo, &["rev-parse", "HEAD"]);

    let sync_rec = ForkSynchronizationRecord {
        baseline: GitRefRecord {
            sha: fork_sha.clone(),
            repository: Some("org/fork".to_string()),
        },
        upstream: GitRefRecord {
            sha: upstream_sha.clone(),
            repository: Some("org/upstream".to_string()),
        },
        synchronization: SynchronizationMethod {
            method: "fast-forward".to_string(),
        },
    };
    let sync_prov = validate_synchronization_ancestor(repo, &sync_rec).unwrap();
    assert_eq!(sync_prov.revision, fork_sha);

    let scope = CoverageScope {
        include_prefixes: vec!["include/cov".to_string(), "src/cov".to_string()],
        exclude_prefixes: Vec::new(),
        whole_library_status: "partial".to_string(),
    };
    let api_cc_sha = sha256_bytes(api_cc.as_bytes());
    let fn_inc = synthetic_fn("increment", "increment", "src/cov/api.cc", &api_cc_sha);
    let prof_dev = synthetic_profile(
        "c++23-dev",
        "inventoried",
        vec![fn_inc.clone()],
        &[("src/cov/api.cc", &api_cc), ("include/cov/api.hh", &api_hh)],
    );
    let prof_rel = synthetic_profile("c++23-release", "unexamined", vec![], &[]);

    let lint_pending = vec![LintedContractEntry {
        profile_id: "c++23-dev".to_string(),
        target_id: fn_inc.id.clone(),
        status: AnnotationStatus::Pending,
        proof_status: ProofStatus::Unproved,
        source_fingerprint: fn_inc.source_fingerprint.clone(),
        dependency_fingerprint: fn_inc.dependency_fingerprint.clone(),
        contract_fingerprint: sha256_bytes(b"pending-v1"),
    }];
    let all_files = vec!["include/cov/api.hh".to_string(), "src/cov/api.cc".to_string()];
    let toolchain_fp = sha256_bytes(b"clang-22.1.8");

    let snap = build_coverage_snapshot(
        &[prof_dev.clone(), prof_rel.clone()],
        &lint_pending,
        &[],
        &scope,
        &all_files,
        &toolchain_fp,
        Some(fork_sha.clone()),
        false,
    )
    .unwrap();

    let baseline = seal_annotation_baseline(AnnotationBaseline {
        schema_version: BASELINE_SCHEMA_VERSION,
        kind: BASELINE_KIND.to_string(),
        synchronization: sync_prov,
        source_revision: fork_sha.clone(),
        source_dirty: false,
        scope: scope.clone(),
        declared_profiles: snap.declared_profiles.clone(),
        examined_profiles: snap.examined_profiles.clone(),
        unexamined_profiles: snap.unexamined_profiles.clone(),
        profiles: snap.profiles.clone(),
        source_files: snap.source_files.clone(),
        functions: snap.functions.clone(),
        toolchain_fingerprint: toolchain_fp.clone(),
        baseline_fingerprint: String::new(),
    })
    .unwrap();
    validate_annotation_baseline(&baseline).unwrap();

    // Commit immutable baseline to Git base commit
    let baseline_rel = ".contracts/baseline.json";
    fs::write(
        repo.join(baseline_rel),
        serde_json::to_string_pretty(&baseline).unwrap(),
    )
    .unwrap();
    git_cmd(repo, &["add", baseline_rel]);
    git_cmd(repo, &["commit", "-m", "record immutable baseline"]);
    let base_commit = git_cmd(repo, &["rev-parse", "HEAD"]);

    // PR head commit adversarially deletes/weakens .contracts/baseline.json in working tree!
    fs::write(repo.join(baseline_rel), "{\"tampered\": true}\n").unwrap();
    git_cmd(repo, &["add", baseline_rel]);
    git_cmd(repo, &["commit", "-m", "adversarial PR head tampering with baseline"]);

    // load_trusted_baseline MUST ignore PR-head bytes and read base_commit blob via git cat-file!
    let (loaded, evidence) = load_trusted_baseline(repo, &base_commit, baseline_rel).unwrap();
    assert_eq!(loaded.baseline_fingerprint, baseline.baseline_fingerprint);
    assert_eq!(evidence.revision, base_commit);
    assert_eq!(evidence.path, baseline_rel);

    // Negative controls on load_trusted_baseline
    assert!(load_trusted_baseline(repo, "HEAD", baseline_rel).is_err());
    assert!(load_trusted_baseline(repo, &base_commit, "../.contracts/baseline.json").is_err());
    assert!(load_trusted_baseline(repo, &base_commit, "nonexistent.json").is_err());

    // Zero-regression check: unchanged pending backlog PASSES
    let ok_report = check_coverage_against_baseline(&snap, &loaded).unwrap();
    assert!(ok_report.passed);
    assert_eq!(ok_report.counts.backlog, 1);
    assert_eq!(ok_report.proof_status, ProofStatus::Unproved);
    assert_eq!(ok_report.functions[0].completion, FunctionCompletion::Backlog);

    // Zero-regression negative 1: changed function while still pending FAILS `completion-required`
    let mut changed_snap = snap.clone();
    changed_snap.functions[0].input_fingerprint = sha256_bytes(b"modified-body");
    let fail_req = check_coverage_against_baseline(&changed_snap, &loaded).unwrap();
    assert!(!fail_req.passed);
    assert!(fail_req.diagnostics.iter().any(|d| d.code == "completion-required"));

    // Marking changed function `Ready` restores passing status (still `proof_status: Unproved`)
    changed_snap.functions[0].annotation_status = AnnotationStatus::Ready;
    let ready_report = check_coverage_against_baseline(&changed_snap, &loaded).unwrap();
    assert!(ready_report.passed);
    assert_eq!(ready_report.counts.complete, 1);
    assert_eq!(ready_report.proof_status, ProofStatus::Unproved);

    // Zero-regression negative 2: disappeared baseline function FAILS `function-unexamined`
    let mut dropped_snap = snap.clone();
    dropped_snap.functions.clear();
    let fail_drop = check_coverage_against_baseline(&dropped_snap, &loaded).unwrap();
    assert!(!fail_drop.passed);
    assert!(fail_drop.diagnostics.iter().any(|d| d.code == "function-unexamined"));

    // Zero-regression negative 3: scope narrowed FAILS `scope-changed`
    let mut scope_snap = snap.clone();
    scope_snap.scope.include_prefixes = vec!["src/cov".to_string()];
    let fail_scope = check_coverage_against_baseline(&scope_snap, &loaded).unwrap();
    assert!(!fail_scope.passed);
    assert!(fail_scope.diagnostics.iter().any(|d| d.code == "scope-changed"));

    // Zero-regression negative 4: new unobserved source file FAILS `new-unobserved-source`
    let mut unobs_snap = snap.clone();
    unobs_snap.source_files.push("include/cov/unlisted.hh".to_string());
    unobs_snap.profiles[0]
        .unobserved_source_files
        .push("include/cov/unlisted.hh".to_string());
    let fail_unobs = check_coverage_against_baseline(&unobs_snap, &loaded).unwrap();
    assert!(!fail_unobs.passed);
    assert!(fail_unobs
        .diagnostics
        .iter()
        .any(|d| d.code == "new-unobserved-source"));

    // Zero-regression negative 5: forging ProofStatus::Proved in lint rejected fail-closed
    let mut forged_lint = lint_pending.clone();
    forged_lint[0].proof_status = ProofStatus::Proved;
    assert!(build_coverage_snapshot(
        &[prof_dev.clone(), prof_rel.clone()],
        &forged_lint,
        &[],
        &scope,
        &all_files,
        &toolchain_fp,
        Some(fork_sha.clone()),
        false,
    )
    .is_err());

    // Configuration matrix joining (positive + negative)
    let declared = vec!["c++23-dev".to_string(), "c++23-release".to_string()];
    let mut reports = BTreeMap::new();
    reports.insert(
        "c++23-dev".to_string(),
        vec![prof_dev.clone(), prof_rel.clone()],
    );
    let matrix = combine_configuration_matrix(&declared, &reports).unwrap();
    assert_eq!(matrix.profile_visibility[&fn_inc.id]["c++23-dev"], "visible");
    assert_eq!(
        matrix.profile_visibility[&fn_inc.id]["c++23-release"],
        "unexamined"
    );
    // Negative: examining foreign profile inside single-profile report rejected
    let mut bad_reports = BTreeMap::new();
    bad_reports.insert(
        "c++23-release".to_string(),
        vec![prof_dev.clone(), prof_rel.clone()],
    );
    assert!(combine_configuration_matrix(&declared, &bad_reports).is_err());

    // Declarative unlisted-header check replacing Seastar's header-checks.cmake
    let scope_filter = ScopeFilter::new(
        repo,
        vec!["include/cov".to_string(), "src/cov".to_string()],
        Vec::new(),
    )
    .unwrap();
    let listed = BTreeSet::from(["include/cov/api.hh".to_string()]);
    let hdr_ok = check_unlisted_headers(&scope_filter, &listed).unwrap();
    assert!(hdr_ok.passed);
    assert!(hdr_ok.unlisted_headers.is_empty());

    // Add an unlisted header -> fails declarative check!
    fs::write(repo.join("include/cov/extra.hh"), "#pragma once\n").unwrap();
    let hdr_fail = check_unlisted_headers(&scope_filter, &listed).unwrap();
    assert!(!hdr_fail.passed);
    assert_eq!(hdr_fail.unlisted_headers, vec!["include/cov/extra.hh"]);

    // Symlinked header in scope -> rejected fail-closed!
    #[cfg(unix)]
    {
        symlink(
            repo.join("include/cov/api.hh"),
            repo.join("include/cov/link.hh"),
        )
        .unwrap();
        assert!(check_unlisted_headers(&scope_filter, &listed).is_err());
    }
}

// ============================================================================
// 2. Native Replay: VFS Overlay, Depfile, Macro/Flag Guards, #embed, FD Pinning, clang-query
// ============================================================================

#[test]
fn native_replay_vfs_depfile_embed_fd_pinning_and_clang_query() {
    let clang_bin = find_clang_driver();

    // 1. Volatile macros & prohibited arguments
    assert!(check_volatile_macros(&[MacroOwner {
        name: "MY_MACRO".to_string(),
        file: "a.cc".to_string(),
        line: 1,
        column: 1,
        begin_offset: 0,
        end_offset: 8,
    }])
    .is_ok());
    for bad in ["__DATE__", "__TIME__", "__TIMESTAMP__"] {
        assert!(check_volatile_macros(&[MacroOwner {
            name: bad.to_string(),
            file: "a.cc".to_string(),
            line: 1,
            column: 1,
            begin_offset: 0,
            end_offset: 8,
        }])
        .is_err());
    }
    assert!(validate_replay_arguments(&["-std=c++23".to_string(), "-Iinclude".to_string()]).is_ok());
    for bad_arg in ["-include-pch", "-ivfsoverlay=x", "@flags.rsp", "-Xclang", "-fmodules", "-o"] {
        assert!(validate_replay_arguments(&[bad_arg.to_string()]).is_err());
    }

    // 2. GNU Make `.d` depfile parser
    let dep = "cpp-contracts-native-ast: src/a.cc \\\n  include/my\\ header.hh \\\n  dir/price$$1.hh include/hash\\#1.hh\n";
    let parsed = parse_make_depfile(dep, NATIVE_AST_DEP_TARGET).unwrap();
    assert_eq!(
        parsed,
        vec![
            "src/a.cc",
            "include/my header.hh",
            "dir/price$1.hh",
            "include/hash#1.hh"
        ]
    );
    assert!(parse_make_depfile("wrong-target: a.cc", NATIVE_AST_DEP_TARGET).is_err());
    assert!(parse_make_depfile("cpp-contracts-native-ast: a.cc\\", NATIVE_AST_DEP_TARGET).is_err());

    // 3. FrozenVfsOverlay creation & tamper detection
    let mut virt = BTreeMap::new();
    let mut bufs = BTreeMap::new();
    virt.insert("/virtual/api.cc".to_string(), "/phys/api.cc".to_string());
    bufs.insert("/phys/api.cc".to_string(), b"int ok() { return 1; }\n".to_vec());
    let overlay = FrozenVfsOverlay::create(&virt, &bufs, 1024 * 1024, false).unwrap();
    assert!(!overlay.receipt().fallthrough);
    assert!(!overlay.receipt().use_external_names);
    overlay.verify_intact().unwrap();
    // Bound overflow rejected
    assert!(FrozenVfsOverlay::create(&virt, &bufs, 4, false).is_err());

    // 4. Held-open O_NOFOLLOW FD pinning (`st_nlink == 1`) + AnnotationSession integration
    let tmp = TempDir::new().unwrap();
    let regular = tmp.path().join("pinned.hh");
    fs::write(&regular, "int pinned = 1;\n").unwrap();
    let pinned = PinnedFile::open(&regular).unwrap();
    pinned.verify_still_pinned().unwrap();

    // Hardlink increases st_nlink to 2 -> verify_still_pinned() AND new open() MUST fail!
    let hardlink = tmp.path().join("pinned_hardlink.hh");
    fs::hard_link(&regular, &hardlink).unwrap();
    assert!(pinned.verify_still_pinned().is_err());
    assert!(PinnedFile::open(&regular).is_err());
    fs::remove_file(&hardlink).unwrap();

    // Unlink + replace inode -> verify_still_pinned() catches replacement!
    let pinned2 = PinnedFile::open(&regular).unwrap();
    fs::remove_file(&regular).unwrap();
    fs::write(&regular, "int pinned = 1;\n").unwrap();
    assert!(pinned2.verify_still_pinned().is_err());

    // Symlink rejected by O_NOFOLLOW!
    #[cfg(unix)]
    {
        let link = tmp.path().join("sym.hh");
        symlink(&regular, &link).unwrap();
        assert!(PinnedFile::open(&link).is_err());
    }

    // PinnedFileSet inside AnnotationSession catches hardlinking of tracked source!
    let sess_src = tmp.path().join("sess_repo");
    fs::create_dir_all(sess_src.join("src")).unwrap();
    let src_file = sess_src.join("src/unit.cc");
    let src_bytes = b"int unit(int x) { return x; }\n";
    fs::write(&src_file, src_bytes).unwrap();
    let src_sha = sha256_bytes(src_bytes);
    let inv_dir = tmp.path().join("inv");
    let out_dir = tmp.path().join("sess_out");
    let f1 = synthetic_fn("unit", "unit", "src/unit.cc", &src_sha);
    let p1 = synthetic_profile(
        "c++23-dev",
        "inventoried",
        vec![f1],
        &[("src/unit.cc", std::str::from_utf8(src_bytes).unwrap())],
    );
    CombinedDurableInventory::write(&inv_dir, &sess_src, None, &[p1]).unwrap();
    let sess = AnnotationSession::bootstrap(&inv_dir, &out_dir, &sess_src, &[]).unwrap();
    assert_eq!(sess.pinned_file_count(), 1);
    assert!(sess.check().unwrap().intact);
    // Hardlink the tracked source file -> AnnotationSession::check() fails closed!
    let src_hl = sess_src.join("src/unit_alias.cc");
    fs::hard_link(&src_file, &src_hl).unwrap();
    assert!(sess.check().is_err());
    // Even after removing the hardlink, ctime tamper-evidence keeps check() failing closed!
    fs::remove_file(&src_hl).unwrap();
    assert!(sess.check().is_err());
    let _ = PinnedFileSet::new();

    // 5. `#embed` raw-token guard (static + live clang++)
    let benign_path = tmp.path().join("benign.cc");
    let benign_path_str = benign_path.to_string_lossy().into_owned();
    let benign = b"// #embed \"comment\"\nconst char* s = \"#embed\";\n#define STR(embed) #embed\nconst char* x = STR(ok);\n";
    fs::write(&benign_path, benign).unwrap();
    let benign_cands = find_embed_candidates(&benign_path_str, benign);
    assert_eq!(benign_cands.len(), 1); // Only the `#embed` inside #define STR(embed)
    let mut benign_bufs = BTreeMap::new();
    benign_bufs.insert(benign_path_str, benign.to_vec());
    let another = tmp.path().join("another.cc");
    fs::write(&another, benign).unwrap();
    benign_bufs.insert(another.to_string_lossy().into_owned(), benign.to_vec());
    let guard_ok = run_embed_raw_token_guard(
        &clang_bin,
        tmp.path(),
        &["-std=c++23".to_string()],
        &benign_bufs,
        1024 * 1024,
        Duration::from_secs(30),
    )
    .unwrap();
    assert_eq!(guard_ok.checked_files, 2);
    assert_eq!(guard_ok.non_directive_candidates.len(), 2);
    assert_eq!(
        guard_ok.non_directive_candidates[0].source,
        another.to_string_lossy()
    );
    assert!(!guard_ok.non_directive_candidates[0].start_of_line);

    // Inactive `#embed` inside `#if 0` MUST STILL BE REJECTED!
    let evil_path = tmp.path().join("evil.cc");
    let evil_path_str = evil_path.to_string_lossy().into_owned();
    let evil = b"#if 0\n#embed \"/etc/passwd\"\n#endif\nint f() { return 0; }\n";
    fs::write(&evil_path, evil).unwrap();
    let mut evil_bufs = BTreeMap::new();
    evil_bufs.insert(evil_path_str, evil.to_vec());
    assert!(run_embed_raw_token_guard(
        &clang_bin,
        tmp.path(),
        &["-std=c++23".to_string()],
        &evil_bufs,
        1024 * 1024,
        Duration::from_secs(30),
    )
    .is_err());

    // Direct check_embed_raw_tokens missing/ambiguous negative test
    assert!(check_embed_raw_tokens(&benign_cands, "", 1).is_err());

    // 6. `clang-query` command validation, macro-owner planner, section/diag parsers, and live query
    let role_queries = associated_role_queries();
    assert_eq!(
        validate_clang_query_commands(&role_queries, "associated-roles-v1").unwrap(),
        8
    );
    assert!(validate_clang_query_commands(&["quit".to_string()], "associated-roles-v1").is_err());
    assert!(validate_clang_query_commands(&role_queries, "BAD_ID").is_err());

    let plan = build_macro_owner_query_plan(&[
        "functionDecl(hasName(\"a\")).bind(\"macro-owner\")".to_string(),
        "functionDecl(hasName(\"b\")).bind(\"macro-owner\")".to_string(),
    ])
    .unwrap();
    assert_eq!(plan.selector_count, 2);
    assert_eq!(plan.transaction_count, 1);

    let fake_out = "Match #1:\n\n/repo/a.cc:4:5: note: \"owner-functiondecl\" binds here\n/repo/a.cc:2:1: note: expanded from macro 'M'\n1 match.\n";
    let secs = parse_clang_query_sections(fake_out.to_owned(), 1).unwrap();
    let diag =
        parse_clang_query_diagnostic(secs.match_lines(0, 0).unwrap(), &["owner-functiondecl"])
            .unwrap();
    assert_eq!(diag["owner-functiondecl"].len(), 2);
    // Nonsequential match rejected
    assert!(parse_clang_query_sections("Match #2:\n1 match.\n".to_owned(), 1).is_err());

    if let Some(cq_bin) = find_clang_query() {
        let cov_dir = repo_root().join("tests/fixtures/coverage");
        let cc_abs = cov_dir.join("api.cc").to_string_lossy().into_owned();
        let hh_abs = cov_dir.join("api.hh").to_string_lossy().into_owned();
        let mut q_virt = BTreeMap::new();
        let mut q_bufs = BTreeMap::new();
        q_virt.insert(cc_abs.clone(), cc_abs.clone());
        q_virt.insert(hh_abs.clone(), hh_abs.clone());
        q_bufs.insert(cc_abs.clone(), fs::read(&cc_abs).unwrap());
        q_bufs.insert(hh_abs.clone(), fs::read(&hh_abs).unwrap());
        let q_overlay = FrozenVfsOverlay::create(&q_virt, &q_bufs, 1024 * 1024, false).unwrap();
        let queries = vec![
            "set bind-root false".to_string(),
            "set output diag".to_string(),
            r#"match functionDecl(hasName("increment")).bind("owner-functiondecl")"#.to_string(),
        ];
        let (parsed_secs, receipt) = invoke_clang_query(
            &cq_bin,
            &cov_dir,
            &cc_abs,
            &["-std=c++23".to_string()],
            &queries,
            "test-role-query-v1",
            &q_overlay,
            Duration::from_secs(30),
            4 * 1024 * 1024,
        )
        .unwrap();
        assert_eq!(receipt.section_count, 1);
        assert!(parsed_secs.match_count(0).unwrap() > 0);
        assert_eq!(
            receipt.raw_output_sha256,
            sha256_bytes(parsed_secs.raw_output().as_bytes())
        );
    }
}

// ============================================================================
// 3. Inventory Fixtures: LibClang Canonical IDs (C++20 requires, lambdas, internal linkage, body refs)
// ============================================================================

#[test]
fn libclang_canonical_ids_constraints_anonymous_internal_and_body_refs() {
    let Some(clang) = LibClang::load(None).ok() else {
        eprintln!("skipping live libclang canonical-ID test: libclang.so unavailable");
        return;
    };

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();

    // Copy real `tests/fixtures/inventory/include/macro_constraints.hh`
    let macro_hdr = repo_root().join("tests/fixtures/inventory/include/macro_constraints.hh");
    fs::copy(&macro_hdr, root.join("include/macro_constraints.hh")).unwrap();

    fs::write(
        root.join("src/a.cc"),
        r#"#include "macro_constraints.hh"
static int helper_internal(int x) { return x + 1; }
int caller_a(int x) {
    auto lam1 = [](int v) { return v + 1; };
    auto lam2 = [](int v) { return v + 2; };
    return helper_internal(lam1(x) + lam2(x));
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/b.cc"),
        r#"static int helper_internal(int x) { return x + 2; }
int caller_b(int x) { return helper_internal(x); }
"#,
    )
    .unwrap();

    let db_path = root.join("compile_commands.json");
    fs::write(
        &db_path,
        serde_json::to_string_pretty(&json!([
            {
                "directory": root.to_str().unwrap(),
                "file": "src/a.cc",
                "arguments": ["clang++", "-std=c++23", "-Iinclude", "-c", "src/a.cc"]
            },
            {
                "directory": root.to_str().unwrap(),
                "file": "src/b.cc",
                "arguments": ["clang++", "-std=c++23", "-Iinclude", "-c", "src/b.cc"]
            }
        ]))
        .unwrap(),
    )
    .unwrap();

    let scope = ScopeFilter::new(
        root,
        vec!["include".to_string(), "src".to_string()],
        Vec::new(),
    )
    .unwrap();
    let db = load_compile_commands(&db_path, &scope).unwrap();
    let profile = ProfileSpec::new("c++23-dev", "c++23", "dev", Vec::new());
    let inv = clang
        .extract_profile_parallel(&db, &profile, &scope, 2, false)
        .unwrap();
    assert_eq!(inv.status, "inventoried");

    // The key must match independently generated inventory sidecars.
    let caller = inv.functions.iter().find(|f| f.qualified_name == "caller_b").unwrap();
    let key = br#"{"anonymous_contexts":[],"canonical_type":"int (int)","constraints":[],"template_constraints":[],"usr":"c:@F@caller_b#I#"}"#;
    assert_eq!(caller.id, format!("clang:{}", contracts_schema::sha256_bytes(key)));

    // 1. C++20 `requires(sizeof(T) > 1)` vs `requires(sizeof(T) > 2)` yield 2 DISTINCT canonical IDs,
    //    and their parameter-renamed redeclarations merge cleanly into those exact 2 IDs!
    let constrained_fs: Vec<&ExtractedFunction> = inv
        .functions
        .iter()
        .filter(|f| f.qualified_name == "nested_macro_constraint::f")
        .collect();
    assert_eq!(
        constrained_fs.len(),
        2,
        "expected exactly 2 distinct canonical IDs for sizeof(T)>1 and sizeof(T)>2, got {:?}",
        constrained_fs.iter().map(|f| (&f.id, &f.constraints)).collect::<Vec<_>>()
    );
    assert_ne!(constrained_fs[0].id, constrained_fs[1].id);
    assert!(constrained_fs.iter().all(|f| !f.constraints.is_empty()));

    // 2. Two distinct lambdas in caller_a get 2 DISTINCT canonical IDs (anonymous anchors!)
    let lambdas: Vec<&ExtractedFunction> = inv
        .functions
        .iter()
        .filter(|f| f.kind == "LambdaCallOperator")
        .collect();
    assert_eq!(lambdas.len(), 2);
    assert_ne!(lambdas[0].id, lambdas[1].id);
    assert!(!lambdas[0].qualified_name.contains(root.to_str().unwrap()));

    // 3. Static/internal functions with identical signature in a.cc vs b.cc get DISTINCT canonical IDs!
    let internals: Vec<&ExtractedFunction> = inv
        .functions
        .iter()
        .filter(|f| f.qualified_name == "helper_internal")
        .collect();
    assert_eq!(internals.len(), 2);
    assert_ne!(internals[0].id, internals[1].id);

    // 4. Body references captured on caller_a
    let caller_a = inv
        .functions
        .iter()
        .find(|f| f.qualified_name == "caller_a")
        .unwrap();
    assert!(
        caller_a.references.iter().any(|r| r.contains("helper_internal")),
        "expected caller_a body references to include helper_internal, got {:?}",
        caller_a.references
    );
}

// ============================================================================
// 4. Scalar IR v1: Real `tests/fixtures/ir/src/cases.cc` Lowering, Machine Execution & Native Capture
// ============================================================================

#[test]
fn scalar_ir_cases_fixture_lowering_machine_execution_and_native_capture() {
    let clang_bin = find_clang_driver();
    let root = repo_root();
    let cases_rel = Path::new("tests/fixtures/ir/src/cases.cc");

    let report = extract_scalar_ir_from_file(
        &clang_bin,
        &root,
        cases_rel,
        "c++23-dev",
        &["-std=c++23".to_string()],
        None,
    )
    .unwrap();
    validate_ir_report(&report).unwrap();
    assert_eq!(
        report.implementation_fingerprint,
        ir_implementation_identity().unwrap().fingerprint
    );

    let funcs = &report.profiles[0].functions;
    let by_name = |name: &str| -> &contracts_frontend_cpp::IrFunction {
        funcs
            .iter()
            .find(|f| f.qualified_name == format!("specimen::{name}"))
            .unwrap_or_else(|| panic!("missing specimen::{name}"))
    };

    // Normal scalar control flow, arithmetic, wrapping, short-circuit, calls
    let r_loop = execute_ir_function(
        funcs,
        &by_name("branch_loop").id,
        vec![MachineValue::Int { value: 6 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_loop.proof_status, ProofStatus::Unproved);
    assert_eq!(r_loop.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_loop.outcome.value, Some(MachineValue::Int { value: 18 }));

    let r_wrap = execute_ir_function(
        funcs,
        &by_name("wrap").id,
        vec![MachineValue::Int { value: u32::MAX as i128 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_wrap.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_wrap.outcome.value, Some(MachineValue::Int { value: 0 }));

    let r_div0 = execute_ir_function(
        funcs,
        &by_name("quotient").id,
        vec![MachineValue::Int { value: 10 }, MachineValue::Int { value: 0 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_div0.outcome.kind, ExecOutcomeKind::Undefined);

    let r_min_div = execute_ir_function(
        funcs,
        &by_name("quotient").id,
        vec![
            MachineValue::Int { value: i32::MIN as i128 },
            MachineValue::Int { value: -1 },
        ],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_min_div.outcome.kind, ExecOutcomeKind::Undefined);

    let r_shift = execute_ir_function(
        funcs,
        &by_name("shift").id,
        vec![MachineValue::Int { value: 1 }, MachineValue::Int { value: 32 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_shift.outcome.kind, ExecOutcomeKind::Undefined);

    let r_short = execute_ir_function(
        funcs,
        &by_name("logical").id,
        vec![MachineValue::Bool { value: false }, MachineValue::Int { value: 0 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_short.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_short.outcome.value, Some(MachineValue::Bool { value: false }));

    let r_call = execute_ir_function(
        funcs,
        &by_name("internal_call").id,
        vec![MachineValue::Int { value: 41 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_call.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_call.outcome.value, Some(MachineValue::Int { value: 42 }));

    // Step-limit exhaustion -> Unproved
    let r_step = execute_ir_function(
        funcs,
        &by_name("recursive").id,
        vec![MachineValue::Int { value: 50 }],
        "c++23",
        30,
        None,
    )
    .unwrap();
    assert_eq!(r_step.outcome.kind, ExecOutcomeKind::Unproved);

    // Exceptions: typed catch (`throw_negative(-7)` throws +7; `catch_negative` returns -e = -7)
    let r_catch = execute_ir_function(
        funcs,
        &by_name("catch_negative").id,
        vec![MachineValue::Int { value: -7 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_catch.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_catch.outcome.value, Some(MachineValue::Int { value: -7 }));

    let r_catch_all = execute_ir_function(
        funcs,
        &by_name("catch_all").id,
        vec![MachineValue::Int { value: -5 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_catch_all.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_catch_all.outcome.value, Some(MachineValue::Int { value: 42 }));

    let r_noexcept = execute_ir_function(
        funcs,
        &by_name("noexcept_escape").id,
        vec![MachineValue::Int { value: -1 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_noexcept.outcome.kind, ExecOutcomeKind::Terminate);

    // Heap allocation, zero-init, bad_alloc injection, throwing new initializer rollback, UAF, double-delete, scope escape
    let r_heap = execute_ir_function(
        funcs,
        &by_name("heap_roundtrip").id,
        vec![MachineValue::Int { value: 10 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_heap.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_heap.outcome.value, Some(MachineValue::Int { value: 21 }));

    let r_bad_alloc = execute_ir_function(
        funcs,
        &by_name("heap_roundtrip").id,
        vec![MachineValue::Int { value: 10 }],
        "c++23",
        10_000,
        Some(1),
    )
    .unwrap();
    assert_eq!(r_bad_alloc.outcome.kind, ExecOutcomeKind::Exception);
    assert_eq!(
        r_bad_alloc.outcome.exception_type.as_deref(),
        Some("std::bad_alloc")
    );

    let r_heap_zero = execute_ir_function(
        funcs,
        &by_name("heap_zero").id,
        vec![],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_heap_zero.outcome.kind, ExecOutcomeKind::Normal);
    assert_eq!(r_heap_zero.outcome.value, Some(MachineValue::Int { value: 0 }));

    let r_heap_throw = execute_ir_function(
        funcs,
        &by_name("heap_throw_initializer").id,
        vec![MachineValue::Int { value: -3 }],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_heap_throw.outcome.kind, ExecOutcomeKind::Exception);
    assert!(r_heap_throw.trace.iter().any(|e| e.event == "deallocate"));

    for ub_fn in ["heap_indeterminate", "heap_use_after_delete", "double_delete", "scope_escape", "empty_return"] {
        let args = if matches!(ub_fn, "heap_use_after_delete" | "double_delete") {
            vec![MachineValue::Int { value: 5 }]
        } else {
            vec![]
        };
        let r = execute_ir_function(funcs, &by_name(ub_fn).id, args, "c++23", 10_000, None).unwrap();
        assert_eq!(
            r.outcome.kind,
            ExecOutcomeKind::Undefined,
            "expected Undefined for specimen::{ub_fn}, got {:?}",
            r.outcome
        );
    }

    // C++23 Undefined vs C++26 Erroneous for uninitialized automatic scalar!
    let r_auto_23 = execute_ir_function(
        funcs,
        &by_name("automatic_uninitialized").id,
        vec![],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_auto_23.outcome.kind, ExecOutcomeKind::Undefined);
    let r_auto_26 = execute_ir_function(
        funcs,
        &by_name("automatic_uninitialized").id,
        vec![],
        "c++26",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_auto_26.outcome.kind, ExecOutcomeKind::Erroneous);

    // Discarded value expressions (must NOT read uninitialized variables!)
    for (fname, expected) in [
        ("discarded_comma", 7),
        ("discarded_statement", 9),
        ("discarded_nested", 13),
        ("discarded_effects", 4),
        ("discarded_deref", 17),
    ] {
        let r = execute_ir_function(funcs, &by_name(fname).id, vec![], "c++23", 10_000, None).unwrap();
        assert_eq!(r.outcome.kind, ExecOutcomeKind::Normal, "failed {fname}: {:?}", r.outcome);
        assert_eq!(r.outcome.value, Some(MachineValue::Int { value: expected }));
    }

    // Invalid pointer value use -> Incomplete (implementation-defined)
    let r_dang = execute_ir_function(
        funcs,
        &by_name("dangling_pointer_bool").id,
        vec![],
        "c++23",
        10_000,
        None,
    )
    .unwrap();
    assert_eq!(r_dang.outcome.kind, ExecOutcomeKind::Incomplete);

    // Unsupported constructs refuse partial bodies (body == None)
    for unsup in [
        "unsupported_switch",
        "nontrivial_lifetime",
        "arrays",
        "floating",
        "unspecified_effects",
        "uninitialized_friendly",
        "thread_storage",
        "cast_aliasing",
        "parameter_attribute",
    ] {
        let f = by_name(unsup);
        assert_eq!(
            f.extraction_status,
            ExtractionStatus::Unsupported,
            "expected Unsupported for specimen::{unsup}"
        );
        assert!(f.body.is_none());
        assert!(f.unsupported_reason.is_some());
    }

    // Call-graph closure propagation
    assert_eq!(by_name("missing_caller").closure_status, ExtractionStatus::Incomplete);
    assert_eq!(by_name("missing_outer").closure_status, ExtractionStatus::Incomplete);
    assert_eq!(by_name("unsupported_caller").closure_status, ExtractionStatus::Unsupported);
    assert_eq!(by_name("unsupported_outer").closure_status, ExtractionStatus::Unsupported);

    // Native compiler-builtin & compiler-instantiated destructor capture via real clang++ AST JSON
    let tmp = TempDir::new().unwrap();
    let native_cc = tmp.path().join("native_capture.cc");
    fs::write(
        &native_cc,
        r#"#include <utility>
template<typename T>
struct OwnedBox {
    T* ptr;
    ~OwnedBox() noexcept { delete ptr; }
};
int take_move(int x) {
    int y = std::move(x);
    OwnedBox<int> b{new int(y)};
    return *b.ptr;
}
"#,
    )
    .unwrap();
    let native_ast = dump_clang_ast_json(
        &clang_bin,
        tmp.path(),
        &native_cc,
        &["-std=c++23".to_string()],
        None,
        Duration::from_secs(30),
        32 * 1024 * 1024,
    )
    .unwrap();

    // Builtin capture (std::move -> BuiltinAttr / BuiltinFnToFnPtr)
    let builtins = extract_builtin_calls_from_ast_json(&native_ast).unwrap();
    assert!(
        builtins.iter().any(|b| b.callee_name == "move" && b.body_claim == "none"),
        "expected std::move builtin call capture, got {builtins:?}"
    );
    for b in &builtins {
        validate_builtin_call_descriptor(b).unwrap();
        let mut tampered = b.clone();
        tampered.body_claim = "claimed".to_string();
        assert!(validate_builtin_call_descriptor(&tampered).is_err());
    }

    // Compiler-instantiated destructor capture (`OwnedBox<int>::~OwnedBox()`)
    let lifecycles = extract_instantiated_destructors_from_ast_json(&native_ast).unwrap();
    assert!(
        lifecycles
            .iter()
            .any(|d| d.owner.cpp == "OwnedBox<int>" && d.native_kind == "CXXDestructorDecl"),
        "expected OwnedBox<int> destructor capture, got {lifecycles:?}"
    );
    for d in &lifecycles {
        validate_lifecycle_descriptor(d).unwrap();
        let mut tampered = d.clone();
        tampered.proof_status = ProofStatus::Proved;
        assert!(validate_lifecycle_descriptor(&tampered).is_err());
    }
}

// ============================================================================
// 5. Cross-Language Fixture (`tests/fixtures/cross_language/cpp/src/scalar.cc`):
//    Real IR Body + Typed Sidecar Contract -> Sealed SharedVerificationUnit
// ============================================================================

#[test]
fn cross_language_real_ir_body_and_typed_contract_in_shared_verification_unit() {
    let clang_bin = find_clang_driver();
    let root = repo_root();
    let scalar_rel = Path::new("tests/fixtures/cross_language/cpp/src/scalar.cc");
    let scalar_bytes = fs::read(root.join(scalar_rel)).unwrap();
    let scalar_sha = sha256_bytes(&scalar_bytes);

    let ast = dump_clang_ast_json(
        &clang_bin,
        &root,
        scalar_rel,
        &["-std=c++23".to_string()],
        None,
        Duration::from_secs(30),
        16 * 1024 * 1024,
    )
    .unwrap();
    let ir_funcs = lower_clang_ast_json(&ast, "tests/fixtures/cross_language/cpp/src/scalar.cc")
        .unwrap();

    let min_ir = ir_funcs
        .iter()
        .find(|f| f.qualified_name == "cross_lang::min_u32")
        .unwrap();
    let add_ir = ir_funcs
        .iter()
        .find(|f| f.qualified_name == "cross_lang::wrap_add_u32")
        .unwrap();

    // Build typed contract clauses via contracts_sidecar::expressions
    let u32_ty = ExprType::integer(32, false, Some("unsigned int".to_string()));
    let mut req_syms = BTreeMap::new();
    req_syms.insert("a".to_string(), u32_ty.clone());
    req_syms.insert("b".to_string(), u32_ty.clone());
    let req_ctx = ExprContext {
        symbols: req_syms.clone(),
        phase: ContractPhase::Requires,
        domain: ExprDomainMode::Mathematical,
        ..ExprContext::default()
    };
    let mut ens_syms = req_syms;
    ens_syms.insert("result".to_string(), u32_ty);
    let ens_ctx = ExprContext {
        symbols: ens_syms,
        phase: ContractPhase::Ensures,
        domain: ExprDomainMode::Mathematical,
        result_category: ValueCategory::RValue,
        ..ExprContext::default()
    };

    let contract = build_shared_contract_from_clauses(
        AnnotationStatus::Ready,
        &["a <= 1000 && b <= 1000".to_string()],
        &["result <= a && result <= b && (result == a || result == b)".to_string()],
        Vec::new(),
        Vec::new(),
        &req_ctx,
        &ens_ctx,
    )
    .unwrap();
    assert_eq!(contract.proof_status, ProofStatus::Unproved);

    // Typed expression adaptation to SharedExpr
    let typed_ens = parse_contract_expression("a <= b ==> result == a", &ens_ctx).unwrap();
    let shared_ens = adapt_typed_contract_expr(&typed_ens).unwrap();
    shared_ens.validate("contract_expr").unwrap();

    // Negative control: non-bool or unknown-symbol contract clause rejected fail-closed!
    assert!(build_shared_contract_from_clauses(
        AnnotationStatus::Ready,
        &["a + b".to_string()],
        &[],
        Vec::new(),
        Vec::new(),
        &req_ctx,
        &ens_ctx,
    )
    .is_err());
    assert!(build_shared_contract_from_clauses(
        AnnotationStatus::Ready,
        &["unknown_param > 0".to_string()],
        &[],
        Vec::new(),
        Vec::new(),
        &req_ctx,
        &ens_ctx,
    )
    .is_err());

    // Adapt `min_u32` and `wrap_add_u32` into sealed `SharedVerificationUnit` with REAL bodies!
    let make_extracted = |ir_fn: &contracts_frontend_cpp::IrFunction| ExtractedFunction {
        id: ir_fn.id.clone(),
        usr: ir_fn.usr.clone(),
        kind: "FunctionDecl".to_string(),
        qualified_name: ir_fn.qualified_name.clone(),
        display_name: ir_fn.qualified_name.clone(),
        signature: ir_fn.canonical_signature.clone(),
        canonical_signature: ir_fn.canonical_signature.clone(),
        result_type: "unsigned int".to_string(),
        canonical_result_type: "unsigned int".to_string(),
        parameters: vec![
            FunctionParam {
                name: "a".to_string(),
                cpp_type: "unsigned int".to_string(),
                canonical_type: "unsigned int".to_string(),
            },
            FunctionParam {
                name: "b".to_string(),
                cpp_type: "unsigned int".to_string(),
                canonical_type: "unsigned int".to_string(),
            },
        ],
        template_parameters: Vec::new(),
        template_context: Vec::new(),
        qualifiers: FunctionQualifiers {
            is_const: false,
            is_static: false,
            is_virtual: false,
            is_pure_virtual: false,
            ref_qualifier: "none".to_string(),
            exception_specification: 4,
        },
        access: "public".to_string(),
        classification: "definition".to_string(),
        owner: SourceLoc {
            file: "tests/fixtures/cross_language/cpp/src/scalar.cc".to_string(),
            line: 3,
            column: 1,
            offset: 24,
        },
        spelling_location: SourceLoc {
            file: "tests/fixtures/cross_language/cpp/src/scalar.cc".to_string(),
            line: 3,
            column: 1,
            offset: 24,
        },
        ownership: "definition".to_string(),
        macro_owners: Vec::new(),
        translation_units: vec!["tests/fixtures/cross_language/cpp/src/scalar.cc#1".to_string()],
        source_fingerprint: scalar_sha.clone(),
        dependency_fingerprint: scalar_sha.clone(),
        template_args: Vec::new(),
        primary_template_usr: None,
        constraints: Vec::new(),
        references: Vec::new(),
    };

    let min_unit = to_shared_verification_unit(
        &make_extracted(min_ir),
        "c++23-release",
        &scalar_sha,
        Some(min_ir),
        Some(&contract),
        None,
    )
    .unwrap();
    min_unit.validate().unwrap();
    assert_eq!(min_unit.language, SharedLanguage::Cpp);
    assert!(matches!(min_unit.body, Some(SharedExpr::Conditional { .. })));
    assert_eq!(min_unit.contract.annotation_status, AnnotationStatus::Ready);
    assert_eq!(min_unit.contract.proof_status, ProofStatus::Unproved);

    let add_unit = to_shared_verification_unit(
        &make_extracted(add_ir),
        "c++23-release",
        &scalar_sha,
        Some(add_ir),
        None,
        None,
    )
    .unwrap();
    add_unit.validate().unwrap();
    assert!(matches!(
        add_unit.body,
        Some(SharedExpr::Binary { ref operator, .. }) if operator == "+"
    ));

    // Direct body adapter rejects non-terminal loop bodies cleanly!
    let cases_ir = extract_scalar_ir_from_file(
        &clang_bin,
        &root,
        Path::new("tests/fixtures/ir/src/cases.cc"),
        "c++23-dev",
        &["-std=c++23".to_string()],
        None,
    )
    .unwrap();
    let loop_fn = cases_ir.profiles[0]
        .functions
        .iter()
        .find(|f| f.qualified_name == "specimen::branch_loop")
        .unwrap();
    assert!(adapt_ir_body_to_shared(loop_fn.body.as_ref().unwrap(), &loop_fn.parameters).is_err());
}

#[test]
fn libclang_type_constraint_tracks_the_concept_and_bound_arguments() {
    use contracts_frontend_cpp::CompileCommandEntry;
    let Ok(clang) = LibClang::load(None) else {
        return;
    };
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    let file = root.join("check.cc");
    let entry = CompileCommandEntry {
        directory: root.to_owned(),
        file: file.clone(),
        rel_path: Some("check.cc".into()),
        cleaned_args: vec![],
        is_header_probe: false,
        is_c_source: false,
        source_std: None,
        exclusion_reason: None,
        context_id: "test".into(),
    };
    let profile = ProfileSpec::new("test", "c++23", "", vec![]);
    let scope = ScopeFilter::new(root, vec![".".into()], vec![]).unwrap();
    let capture = |param: &str, arg: &str, default: &str| {
        let code = format!(
            r#"
            namespace demo {{
                template<class T> concept Ready = sizeof(T) > 0;
                template<class T,class U> concept Pair = Ready<T> && Ready<U>;
                template<Ready {param} = {default}> struct Box {{
                    int read() {{ return 1; }}
                    int next() {{ return 2; }}
                    template<Pair<{param}> U> struct Inner {{
                        int left() {{ return 3; }}
                        int right() {{ return 4; }}
                    }};
                }};
                template<class T> struct Unconstrained {{
                    int read() {{ return 3; }}
                }};
                template<typename {param}, Pair<{arg}> W> void connect(W) {{}}
                template<class T, bool E = Ready<T>> void plain(T) {{}}
            }}
        "#
        );
        fs::write(&file, code).unwrap();
        let inv = clang
            .extract_translation_unit(&entry, &profile, &scope)
            .unwrap();
        assert_eq!(inv.status, "parsed", "{:?}", inv.diagnostics);
        inv.functions
            .into_iter()
            .map(|f| (f.qualified_name.clone(), f))
            .collect::<BTreeMap<_, _>>()
    };
    let first = capture("T", "T", "int");
    let renamed = capture("Other", "Other", "long");
    let changed = capture("T", "long", "int");
    let read = &first["demo::Box::read"];
    let record =
        json!({"kind":"type-constraint","concepts":["c:@N@demo@CT@Ready"],"tokens":["Ready"]});
    assert_eq!(json!(read.template_context[0].constraints), json!([record]));
    assert_eq!(
        read.template_context,
        first["demo::Box::next"].template_context
    );
    let nested = &first["demo::Box::Inner::left"].template_context;
    assert_eq!(*nested, first["demo::Box::Inner::right"].template_context);
    assert_eq!(nested.len(), 2);
    assert_eq!(nested[0], read.template_context[0]);
    assert!(!nested[1].constraints.is_empty());
    assert_ne!(nested[1].constraints, nested[0].constraints);
    assert!(first["demo::Unconstrained::read"].template_context[0]
        .constraints
        .is_empty());
    let key = json!({"usr":read.usr,"canonical_type":"int ()","constraints":[],
        "template_constraints":[[record]],"anonymous_contexts":[]});
    assert_eq!(
        read.id,
        format!(
            "clang:{}",
            contracts_schema::canonical_json_sha256(&key).unwrap()
        )
    );
    assert_eq!(read.id, renamed["demo::Box::read"].id);
    assert_eq!(first["demo::connect"].id, renamed["demo::connect"].id);
    assert_ne!(first["demo::connect"].id, changed["demo::connect"].id);
    assert!(first["demo::plain"].constraints.is_empty());
}

#[test]
fn scalar_closure_traversal_matches_snapshot_rounds() {
    use ExtractionStatus::{Extracted, Incomplete, Unsupported};

    let tmp = TempDir::new().unwrap();
    fs::write(tmp.path().join("external.hh"), "int external(int);\n").unwrap();
    fs::write(
        tmp.path().join("closures.cc"),
        r#"
#include "external.hh"
int missing(int);
int unsupported(int x) { switch (x) { default: return 0; } }
int via_missing(int x) { return missing(x); }
int via_unsupported(int x) { return unsupported(x); }
int tie(int x) { return x ? via_missing(x) : via_unsupported(x); }
int mixed_depth(int x) { return x ? unsupported(x) : via_missing(x); }
int outside(int x) { return external(x); }
int cycle(int);
int back(int x) { return cycle(x); }
int cycle(int x) { return x ? back(x) : outside(x); }
int recursive(int x) { return x ? recursive(x) : 0; }
int pure(int x) { return x + x + x + x + x + x; }
int effect(int x) { return ((x = 1), 3) + x; }
"#,
    )
    .unwrap();
    let report = extract_scalar_ir_from_file(
        &find_clang_driver(),
        tmp.path(),
        Path::new("closures.cc"),
        "c++23-dev",
        &["-std=c++23".to_string()],
        None,
    )
    .unwrap();
    let functions = &report.profiles[0].functions;
    assert!(functions.windows(2).all(|pair| pair[0].id < pair[1].id));

    // Compare the work queue with the original synchronous rounds on the
    // graph extracted by Clang, starting from body statuses alone.
    let mut expected: BTreeMap<_, _> = functions
        .iter()
        .map(|f| (&f.id, f.extraction_status))
        .collect();
    loop {
        let previous = expected.clone();
        for f in functions {
            if previous[&f.id] != Extracted {
                continue;
            }
            let mut dependencies = f.dependencies.iter().map(|id| previous.get(id));
            if dependencies.clone().any(|s| s == Some(&Unsupported)) {
                expected.insert(&f.id, Unsupported);
            } else if dependencies.any(|s| s != Some(&Extracted)) {
                expected.insert(&f.id, Incomplete);
            }
        }
        if expected == previous {
            break;
        }
    }
    for function in functions {
        assert_eq!(function.closure_status, expected[&function.id]);
        assert_eq!(
            function.ir_fingerprint,
            contracts_frontend_cpp::compute_function_ir_fingerprint(function).unwrap()
        );
    }
    for (name, status) in [
        ("tie", Unsupported),
        ("outside", Incomplete),
        ("cycle", Incomplete),
        ("back", Incomplete),
        ("recursive", Extracted),
        ("pure", Extracted),
    ] {
        let function = functions.iter().find(|f| f.qualified_name == name).unwrap();
        assert_eq!(function.extraction_status, Extracted, "{name}");
        assert_eq!(function.closure_status, status, "{name}");
    }
    let effect = functions
        .iter()
        .find(|f| f.qualified_name == "effect")
        .unwrap();
    assert_eq!(effect.extraction_status, Unsupported);
    assert!(effect
        .unsupported_reason
        .as_deref()
        .unwrap()
        .contains("unsequenced effectful"));
}
