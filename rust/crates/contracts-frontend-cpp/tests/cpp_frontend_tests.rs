use contracts_frontend_cpp::{
    build_virtual_dispatch_contract, compute_unobserved_source_files, extract_dispatch_table,
    extract_intrusive_model, extract_subobject_model, extract_template_receipts,
    extract_unwinding_model, load_compile_commands, merge_cross_profile_variants,
    prefix_matches_component_boundary, seal_template_receipt, split_shell_command,
    to_shared_verification_unit, validate_dispatch_contract, validate_intrusive_model,
    validate_session_receipt, validate_subobject_model, validate_template_receipt,
    validate_unwinding_model, AnnotationSession, CombinedDurableInventory, Cpp191Bundle,
    ExceptionSpecKind, ExtractedBase, ExtractedField, ExtractedFunction, ExtractedRecord,
    FunctionParam, FunctionQualifiers, IncludedFile, IntrusiveLinkMode, LandingPadCleanup,
    LibClang, ProfileInventory, ProfileSpec, ScopeFilter, SourceLoc, SpecializationKind,
    TemplateArgument, TuExtractionResult, UnwindingEdgeKind, INITIAL_BACKLOG_FILENAME,
    SESSION_RECEIPT_FILENAME,
};
use contracts_schema::{sha256_bytes, AnnotationStatus, ProofStatus};
use contracts_sidecar::{scaffold_from_inventory_file, ScaffoldOptions};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;
use tempfile::TempDir;

fn synthetic_function(
    id_seed: &str,
    qname: &str,
    file: &str,
    line: u32,
    canon_sig: &str,
    est: i32,
    is_virtual: bool,
) -> ExtractedFunction {
    let id = format!("clang:{}", sha256_bytes(id_seed.as_bytes()));
    let loc = SourceLoc {
        file: file.to_string(),
        line,
        column: 1,
        offset: line * 20,
    };
    ExtractedFunction {
        id,
        usr: format!("c:@F@{id_seed}#I#"),
        kind: if is_virtual { "CXXMethod" } else { "FunctionDecl" }.to_string(),
        qualified_name: qname.to_string(),
        display_name: format!("{qname}(int)"),
        signature: canon_sig.to_string(),
        canonical_signature: canon_sig.to_string(),
        result_type: "int".to_string(),
        canonical_result_type: "int".to_string(),
        parameters: vec![FunctionParam {
            name: "x".to_string(),
            cpp_type: "int".to_string(),
            canonical_type: "int".to_string(),
        }],
        template_parameters: Vec::new(),
        template_context: Vec::new(),
        qualifiers: FunctionQualifiers {
            is_const: false,
            is_static: false,
            is_virtual,
            is_pure_virtual: false,
            ref_qualifier: "none".to_string(),
            exception_specification: est,
        },
        access: "public".to_string(),
        classification: "definition".to_string(),
        owner: loc.clone(),
        spelling_location: loc,
        ownership: "definition".to_string(),
        macro_owners: Vec::new(),
        translation_units: vec!["src/demo.cc#0123456789abcdef".to_string()],
        source_fingerprint: sha256_bytes(b"src"),
        dependency_fingerprint: sha256_bytes(b"dep"),
        template_args: Vec::new(),
        primary_template_usr: None,
    }
}

#[test]
fn compile_commands_loader_scope_probes_unobserved_and_negative_controls() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/seastar/core")).unwrap();
    fs::create_dir_all(root.join("include/seastar_extra")).unwrap();
    fs::create_dir_all(root.join("src/core")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(root.join("include/seastar/core/gate.hh"), "int gate();\n").unwrap();
    fs::write(
        root.join("include/seastar/core/unobserved.hh"),
        "int never_included();\n",
    )
    .unwrap();
    fs::write(
        root.join("include/seastar_extra/other.hh"),
        "int outside_prefix();\n",
    )
    .unwrap();
    fs::write(root.join("src/core/gate.cc"), "#include \"seastar/core/gate.hh\"\nint gate() { return 0; }\n").unwrap();
    fs::write(root.join("tests/gate_test.cc"), "int main() { return 0; }\n").unwrap();

    // Component-boundary prefix check
    assert!(prefix_matches_component_boundary(
        Path::new("include/seastar/core/gate.hh"),
        "include/seastar"
    ));
    assert!(!prefix_matches_component_boundary(
        Path::new("include/seastar_extra/other.hh"),
        "include/seastar"
    ));

    let scope = ScopeFilter::new(
        root,
        vec!["include/seastar".to_string(), "src".to_string()],
        vec!["src/ignored".to_string()],
    )
    .unwrap();

    assert_eq!(
        scope.exclusion_reason(&root.join("include/seastar/core/gate.hh")),
        None
    );
    assert_eq!(
        scope.exclusion_reason(&root.join("include/seastar_extra/other.hh")),
        Some("outside-library-prefixes")
    );
    assert_eq!(
        scope.exclusion_reason(&root.join("tests/gate_test.cc")),
        Some("tests-apps-vendored-generated")
    );

    // Shell command splitting with quotes
    let split = split_shell_command(
        r#"/usr/local/bin/clang++ -DFOO="hello world" '-DBAR=1 2' -c src/core/gate.cc -o gate.o"#,
    )
    .unwrap();
    assert_eq!(split[1], "-DFOO=hello world");
    assert_eq!(split[2], "-DBAR=1 2");

    // Valid compile_commands.json with normal TU + header probe + excluded test TU
    let db_path = root.join("compile_commands.json");
    let db_json = json!([
        {
            "directory": root.to_str().unwrap(),
            "file": "src/core/gate.cc",
            "command": "/usr/local/bin/clang++ -Iinclude -std=c++23 -O2 -c src/core/gate.cc -o gate.o"
        },
        {
            "directory": root.to_str().unwrap(),
            "file": "include/seastar/core/gate.hh",
            "arguments": ["/usr/local/bin/clang++", "-x", "c++-header", "-Iinclude", "-c", "include/seastar/core/gate.hh"]
        },
        {
            "directory": root.to_str().unwrap(),
            "file": "tests/gate_test.cc",
            "arguments": ["/usr/local/bin/clang++", "-Iinclude", "-c", "tests/gate_test.cc"]
        }
    ]);
    fs::write(&db_path, serde_json::to_string_pretty(&db_json).unwrap()).unwrap();

    let db = load_compile_commands(&db_path, &scope).unwrap();
    assert_eq!(db.entries.len(), 3);
    assert!(!db.entries[0].is_header_probe);
    assert!(db.entries[0].exclusion_reason.is_none());
    assert!(db.entries[1].is_header_probe);
    assert_eq!(
        db.entries[2].exclusion_reason.as_deref(),
        Some("tests-apps-vendored-generated")
    );
    assert_eq!(db.selected_entries(false).len(), 1);
    assert_eq!(db.selected_entries(true).len(), 2);

    // Unobserved source file computation
    let observed = BTreeSet::from([
        "src/core/gate.cc".to_string(),
        "include/seastar/core/gate.hh".to_string(),
    ]);
    let unobserved = compute_unobserved_source_files(&scope, &observed).unwrap();
    assert_eq!(
        unobserved,
        vec!["include/seastar/core/unobserved.hh".to_string()]
    );

    // Negative 1: compiler wrapper (ccache) rejected
    let bad_wrapper = root.join("bad_wrapper.json");
    fs::write(
        &bad_wrapper,
        serde_json::to_string(&json!([{
            "directory": root.to_str().unwrap(),
            "file": "src/core/gate.cc",
            "arguments": ["ccache", "clang++", "-c", "src/core/gate.cc"]
        }]))
        .unwrap(),
    )
    .unwrap();
    assert!(load_compile_commands(&bad_wrapper, &scope).is_err());

    // Negative 2: response file / PCH rejected
    let bad_pch = root.join("bad_pch.json");
    fs::write(
        &bad_pch,
        serde_json::to_string(&json!([{
            "directory": root.to_str().unwrap(),
            "file": "src/core/gate.cc",
            "arguments": ["clang++", "@flags.rsp", "-c", "src/core/gate.cc"]
        }]))
        .unwrap(),
    )
    .unwrap();
    assert!(load_compile_commands(&bad_pch, &scope).is_err());

    // Negative 3: symlinked compile_commands.json rejected
    #[cfg(unix)]
    {
        let link_db = root.join("link_cc.json");
        symlink(&db_path, &link_db).unwrap();
        assert!(load_compile_commands(&link_db, &scope).is_err());
    }
}

#[test]
fn durable_multiprofile_disjoint_229_and_sealed_annotation_session_tamper_rejection() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    let hdr_path = root.join("include/demo/calc.hh");
    let hdr_src = b"namespace demo { int step(int x) noexcept; }\n";
    fs::write(&hdr_path, hdr_src).unwrap();
    let hdr_sha = sha256_bytes(hdr_src);

    // Same function ID (`step`) diverges across c++23-debug (throws) vs c++26-release (noexcept)!
    let fn_debug = synthetic_function(
        "demo_step",
        "demo::step",
        "include/demo/calc.hh",
        1,
        "int (int)",
        0,
        false,
    );
    let mut fn_release = synthetic_function(
        "demo_step",
        "demo::step",
        "include/demo/calc.hh",
        1,
        "int (int) noexcept",
        4,
        false,
    );
    fn_release.id = fn_debug.id.clone();

    let tu_debug = TuExtractionResult {
        context_id: "src/calc.cc#1111111111111111".to_string(),
        file: "src/calc.cc".to_string(),
        status: "parsed".to_string(),
        exclusion_reason: None,
        arguments: vec!["-std=c++23".to_string(), "-O0".to_string()],
        diagnostics: Vec::new(),
        dependencies: vec![IncludedFile {
            path: "include/demo/calc.hh".to_string(),
            sha256: hdr_sha.clone(),
        }],
        functions: vec![fn_debug.clone()],
        records: Vec::new(),
    };
    let tu_release = TuExtractionResult {
        context_id: "src/calc.cc#2222222222222222".to_string(),
        file: "src/calc.cc".to_string(),
        status: "parsed".to_string(),
        exclusion_reason: None,
        arguments: vec!["-std=c++26".to_string(), "-O2".to_string()],
        diagnostics: Vec::new(),
        dependencies: vec![IncludedFile {
            path: "include/demo/calc.hh".to_string(),
            sha256: hdr_sha,
        }],
        functions: vec![fn_release.clone()],
        records: Vec::new(),
    };

    let p_debug = ProfileInventory {
        id: "c++23-debug".to_string(),
        dialect: "c++23".to_string(),
        mode: "debug".to_string(),
        status: "inventoried".to_string(),
        reason: None,
        translation_units: vec![tu_debug],
        functions: vec![fn_debug],
        records: Vec::new(),
        unobserved_source_files: Vec::new(),
        error_diagnostic_count: 0,
        input_fingerprint: sha256_bytes(b"p_debug"),
    };
    let p_release = ProfileInventory {
        id: "c++26-release".to_string(),
        dialect: "c++26".to_string(),
        mode: "release".to_string(),
        status: "inventoried".to_string(),
        reason: None,
        translation_units: vec![tu_release],
        functions: vec![fn_release],
        records: Vec::new(),
        unobserved_source_files: Vec::new(),
        error_diagnostic_count: 0,
        input_fingerprint: sha256_bytes(b"p_release"),
    };

    // 1. Verify cross-profile #229 disjoint variant merge
    let merged = merge_cross_profile_variants(&[p_debug.clone(), p_release.clone()]).unwrap();
    assert_eq!(merged.total_unique_function_ids, 1);
    assert_eq!(merged.multi_variant_function_ids.len(), 1);
    assert_eq!(merged.variants.len(), 2);
    assert_eq!(
        merged.variants[0].profile_visibility.get("c++23-debug").map(String::as_str),
        Some("visible")
    );
    assert_eq!(
        merged.variants[0].profile_visibility.get("c++26-release").map(String::as_str),
        Some("disjoint-variant")
    );

    // 2. Write & re-open compressed durable inventory + stream TU chunks
    let durable_dir = root.join("build/durable");
    let store =
        CombinedDurableInventory::write(&durable_dir, root, None, &[p_debug.clone(), p_release.clone()])
            .unwrap();
    store.verify_integrity().expect("fresh durable store intact");

    let reopened = CombinedDurableInventory::open(&durable_dir).unwrap();
    let streamed: Vec<TuExtractionResult> = reopened
        .stream_tu_chunks("c++23-debug")
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(streamed.len(), 1);
    assert_eq!(streamed[0].functions.len(), 1);

    // 3. Bootstrap, check, seal AnnotationSession & scaffold from initial-backlog.json!
    let session_dir = root.join("build/session");
    let session = AnnotationSession::bootstrap(&durable_dir, &session_dir, root, &[]).unwrap();
    let check_ok = session.check().unwrap();
    assert!(check_ok.intact);
    assert_eq!(check_ok.checked_sources, 1);
    assert_eq!(check_ok.checked_captures, 2);

    // Unsealed (`active`) receipt MUST fail closed on validate_session_receipt!
    assert!(validate_session_receipt(&session_dir, Some(root)).is_err());

    let sealed = session.seal().unwrap();
    assert_eq!(sealed.initial_annotation_status, AnnotationStatus::Pending);
    assert_eq!(sealed.proof_status, ProofStatus::Unproved);
    assert_eq!(sealed.diagnostic_errors, 0);
    assert_eq!(sealed.unobserved_source_files, 0);
    assert_eq!(sealed.unexamined_profiles, 0);
    validate_session_receipt(&session_dir, Some(root)).expect("sealed session validates");

    // Verify `initial-backlog.json` feeds directly into `contracts-sidecar::scaffold`
    // and generates #229 disjoint profile-scoped sidecar blocks!
    let backlog_path = session_dir.join(INITIAL_BACKLOG_FILENAME);
    let scaffold_rep =
        scaffold_from_inventory_file(root, &backlog_path, &ScaffoldOptions::default()).unwrap();
    assert_eq!(scaffold_rep.added_targets, 2);
    let sidecar_text = fs::read_to_string(root.join("include/demo/calc.hh.contracts.hpp")).unwrap();
    assert!(sidecar_text.contains("//@ profiles c++23-debug"));
    assert!(sidecar_text.contains("//@ profiles c++26-release"));

    // Negative A: mid-run source mutation caught by AnnotationSession::check AND seal!
    let session_dir2 = root.join("build/session2");
    let session2 = AnnotationSession::bootstrap(
        &durable_dir,
        &session_dir2,
        root,
        &["include/demo/calc.hh.contracts.hpp".to_string()],
    )
    .unwrap();
    fs::write(&hdr_path, b"namespace demo { int step(int x) noexcept { return x; } }\n").unwrap();
    assert!(session2.check().is_err(), "mid-run source edit must fail closed");
    assert!(session2.seal().is_err(), "sealing after source edit must fail closed");

    // Post-seal source mutation also rejected by validate_session_receipt!
    assert!(validate_session_receipt(&session_dir, Some(root)).is_err());

    // Restore source, then tamper with initial-backlog.json -> validate_session_receipt rejects!
    fs::write(&hdr_path, hdr_src).unwrap();
    validate_session_receipt(&session_dir, Some(root)).unwrap();
    fs::write(&backlog_path, "{}\n").unwrap();
    assert!(validate_session_receipt(&session_dir, Some(root)).is_err());

    // Negative B: tampering with a durable chunk causes verify_integrity to fail closed!
    let chunk_rel = &reopened.manifest().profiles[0].tu_chunks[0].rel_path;
    fs::write(durable_dir.join(chunk_rel), b"corrupted-gzip-bytes").unwrap();
    assert!(reopened.verify_integrity().is_err());

    // Negative C: bootstrap rejects inventory with unobserved_source_files > 0 or unexamined profiles!
    let mut p_unobs = p_debug.clone();
    p_unobs.unobserved_source_files = vec!["include/demo/missed.hh".to_string()];
    let durable_unobs = root.join("build/durable_unobs");
    CombinedDurableInventory::write(&durable_unobs, root, None, &[p_unobs]).unwrap();
    assert!(
        AnnotationSession::bootstrap(&durable_unobs, &root.join("build/s_unobs"), root, &[])
            .is_err()
    );

    let mut p_unexam = p_release;
    p_unexam.status = "unexamined".to_string();
    p_unexam.functions.clear();
    let durable_unexam = root.join("build/durable_unexam");
    CombinedDurableInventory::write(&durable_unexam, root, None, &[p_debug, p_unexam]).unwrap();
    assert!(
        AnnotationSession::bootstrap(&durable_unexam, &root.join("build/s_unexam"), root, &[])
            .is_err()
    );

    // Silence unused constant warning in case of refactor
    assert!(session_dir.join(SESSION_RECEIPT_FILENAME).is_file());
}

#[test]
fn cpp191_models_positive_and_negative_controls_and_shared_ir_integration() {
    // 1. Template specialization receipt positive + tamper negative
    let owner = SourceLoc {
        file: "include/demo/box.hh".to_string(),
        line: 5,
        column: 1,
        offset: 40,
    };
    let src_sha = sha256_bytes(b"template<typename T, int N> struct Box {};");
    let receipt = seal_template_receipt(
        SpecializationKind::ClassTemplateSpecialization,
        format!("clang-record:{}", sha256_bytes(b"Box<int,4>")),
        "c:@ST>2#T#NI@Box".to_string(),
        "demo::Box<int, 4>".to_string(),
        vec![
            TemplateArgument::Type {
                index: 0,
                canonical_type: "int".to_string(),
            },
            TemplateArgument::Integral {
                index: 1,
                value: 4,
            },
        ],
        owner.clone(),
        src_sha.clone(),
        Some(16),
        Some(4),
    )
    .unwrap();
    validate_template_receipt(&receipt).unwrap();
    let mut bad_receipt = receipt.clone();
    bad_receipt.arguments[1] = TemplateArgument::Integral {
        index: 1,
        value: 8,
    };
    assert!(validate_template_receipt(&bad_receipt).is_err());

    // 2. Subobjects (struct layout, std::optional, union) positive + negative
    let rec_struct = ExtractedRecord {
        id: format!("clang-record:{}", sha256_bytes(b"Holder")),
        usr: "c:@S@Holder".to_string(),
        kind: "StructDecl".to_string(),
        cpp: "demo::Holder".to_string(),
        qualified_name: "demo::Holder".to_string(),
        size_bytes: 16,
        align_bytes: 8,
        bases: Vec::new(),
        fields: vec![
            ExtractedField {
                name: "count".to_string(),
                cpp_type: "int".to_string(),
                canonical_type: "int".to_string(),
                offset_bits: 0,
                size_bytes: 4,
                align_bytes: 4,
                has_default_initializer: true,
            },
            ExtractedField {
                name: "maybe".to_string(),
                cpp_type: "std::optional<int>".to_string(),
                canonical_type: "std::optional<int>".to_string(),
                offset_bits: 64,
                size_bytes: 8,
                align_bytes: 4,
                has_default_initializer: false,
            },
        ],
        owner: owner.clone(),
        is_template_specialization: false,
        primary_template_usr: None,
        template_args: Vec::new(),
    };
    let sub_model = extract_subobject_model(&rec_struct).unwrap();
    assert_eq!(sub_model.optional_subobjects.len(), 1);
    assert_eq!(sub_model.optional_subobjects[0].storage_kind, "std::optional");

    // Negative: overlapping non-union fields fail closed!
    let mut bad_sub = sub_model.clone();
    bad_sub.fields[1].offset_bits = 16; // overlaps field 0 [0..32)
    assert!(validate_subobject_model(&bad_sub).is_err());

    // Negative: removing optional access guard fails closed!
    let mut bad_opt = sub_model.clone();
    bad_opt.optional_subobjects[0].access_guards.pop();
    assert!(validate_subobject_model(&bad_opt).is_err());

    // 3. Intrusive ownership (safe-link vs auto-unlink) positive + negative
    let rec_intrusive = ExtractedRecord {
        id: format!("clang-record:{}", sha256_bytes(b"Waiter")),
        usr: "c:@S@Waiter".to_string(),
        kind: "StructDecl".to_string(),
        cpp: "demo::Waiter".to_string(),
        qualified_name: "demo::Waiter".to_string(),
        size_bytes: 24,
        align_bytes: 8,
        bases: vec![ExtractedBase {
            cpp_type: "list_base_hook<auto_unlink>".to_string(),
            canonical_type: "demo::list_base_hook<demo::auto_unlink>".to_string(),
            usr: "c:@S@list_base_hook".to_string(),
        }],
        fields: Vec::new(),
        owner: owner.clone(),
        is_template_specialization: false,
        primary_template_usr: None,
        template_args: Vec::new(),
    };
    let intr_model = extract_intrusive_model(&rec_intrusive).unwrap().unwrap();
    assert_eq!(intr_model.link_mode, IntrusiveLinkMode::AutoUnlink);
    let mut bad_intr = intr_model.clone();
    bad_intr.link_mode = IntrusiveLinkMode::SafeLink; // now hook_destroy_guards disagree!
    assert!(validate_intrusive_model(&bad_intr).is_err());

    // 4. Virtual dispatch table & behavioral contract positive + negative
    let base_vm = synthetic_function(
        "task_run",
        "demo::task::run_and_dispose",
        "include/demo/task.hh",
        10,
        "void () noexcept",
        4,
        true,
    );
    let dispatch_table = extract_dispatch_table(&[], std::slice::from_ref(&base_vm)).unwrap();
    assert_eq!(dispatch_table.slots.len(), 1);
    let dc = &dispatch_table.slots[0].contract;
    assert!(!dc.override_set_closed);
    assert_eq!(dc.unresolved_assumptions.len(), 1);
    assert!(!dc.unresolved_assumptions[0].used_as_axiom);
    assert!(!dc.unresolved_assumptions[0].discharged_by_safety);

    // Negative: used_as_axiom=true or discharged_by_safety=true fails closed!
    let mut bad_dc = dc.clone();
    bad_dc.unresolved_assumptions[0].used_as_axiom = true;
    assert!(validate_dispatch_contract(&bad_dc).is_err());

    let mut bad_dc2 = dc.clone();
    bad_dc2.unresolved_assumptions[0].discharged_by_safety = true;
    assert!(validate_dispatch_contract(&bad_dc2).is_err());

    let closed_dc = build_virtual_dispatch_contract(
        base_vm.id.clone(),
        base_vm.usr.clone(),
        owner,
        true,
        true,
        vec![],
    )
    .unwrap();
    validate_dispatch_contract(&closed_dc).unwrap();

    // 5. Unwinding & RAII landingpad positive + negative
    let fn_noexcept = synthetic_function(
        "guarded",
        "demo::guarded",
        "include/demo/raii.hh",
        20,
        "int (int) noexcept",
        4,
        false,
    );
    let cleanups = vec![
        LandingPadCleanup {
            order: 1,
            resource_name: "inner_lock".to_string(),
            destructor_id: None,
            cleanup_may_throw: false,
        },
        LandingPadCleanup {
            order: 2,
            resource_name: "outer_hook".to_string(),
            destructor_id: None,
            cleanup_may_throw: true,
        },
    ];
    let uw = extract_unwinding_model(&fn_noexcept, true, cleanups).unwrap();
    assert_eq!(uw.exception_spec_kind, ExceptionSpecKind::BasicNoexcept);
    assert!(uw
        .edges
        .iter()
        .any(|e| e.kind == UnwindingEdgeKind::NoexceptTerminate));
    assert!(uw
        .edges
        .iter()
        .any(|e| e.kind == UnwindingEdgeKind::DoubleExceptionTerminate));

    // Negative: removing NoexceptTerminate on throwing noexcept function fails closed!
    let mut bad_uw = uw.clone();
    bad_uw
        .edges
        .retain(|e| e.kind != UnwindingEdgeKind::NoexceptTerminate);
    assert!(validate_unwinding_model(&bad_uw).is_err());

    // 6. Full integration into cross-language SharedVerificationUnit
    let bundle = Cpp191Bundle {
        template_receipts: vec![receipt],
        subobjects: vec![sub_model],
        intrusive: vec![intr_model],
        dispatch: Some(dispatch_table),
        unwinding: Some(uw),
    };
    let unit = to_shared_verification_unit(&fn_noexcept, "c++23-release", &src_sha, Some(&bundle))
        .unwrap();
    unit.validate().expect("integrated C++ SharedVerificationUnit must validate");
    assert!(unit.lifetime_extensions.contains_key("cpp191"));
    assert_eq!(unit.contract.annotation_status, AnnotationStatus::Pending);
    assert_eq!(unit.contract.proof_status, ProofStatus::Unproved);
}

/// Live Clang 22.1.8 (`libclang.so`) C++23 extraction integration test!
///
/// When `LIBCLANG_LIBRARY` is set (as inside pinned `podman` `7702c5d1fda9`),
/// this test MUST execute live extraction and NEVER skip. When running on a
/// minimal host without `libclang.so`, it prints a note and returns cleanly.
#[test]
fn live_libclang_cpp23_extraction_durable_multiprofile_cpp191_and_session() {
    let clang = match LibClang::load(None) {
        Ok(c) => c,
        Err(e) => {
            if std::env::var("LIBCLANG_LIBRARY").is_ok() {
                panic!("LIBCLANG_LIBRARY is set but LibClang::load failed: {e}");
            }
            eprintln!("skipping live libclang.so test on host without libclang: {e}");
            return;
        }
    };

    assert!(
        clang.identity().clang_version.contains("clang"),
        "unexpected clang version: {}",
        clang.identity().clang_version
    );

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();

    // Rich C++23 header exercising:
    // - templates + explicit instantiation
    // - noexcept EST {1, 4} vs {5, 6}
    // - const, static, virtual, pure virtual + derived override
    // - macro-generated function (macro_owners)
    // - struct layout offsets + union + intrusive hook
    // - RAII guard destructor
    // - #229 multi-profile divergence (#ifdef NDEBUG changes noexcept!)
    let demo_hh = r#"#pragma once

#define DEMO_DEFINE_HELPER(NAME) \
    inline int NAME(int v) noexcept { return v + 1; }

namespace demo {

void est_none(int x);
void est_throw_empty(int x) throw();
void est_basic_noexcept(int x) noexcept;
void est_computed_true(int x) noexcept(true);
void est_computed_false(int x) noexcept(false);

template <bool B>
void est_dependent(int x) noexcept(B) { (void)x; }

#ifdef NDEBUG
int profile_divergent(int x) noexcept { return x * 2; }
#else
int profile_divergent(int x) { return x * 2; }
#endif

DEMO_DEFINE_HELPER(macro_inc)

struct list_base_hook {
    list_base_hook* next = nullptr;
    list_base_hook* prev = nullptr;
};

struct waiter_node : public list_base_hook {
    int priority = 7;
    long payload = 0;
};

union payload_union {
    int as_int;
    long as_long;
};

struct unused_defaulted {
    int v = 0;
    unused_defaulted() = default;
};

struct raii_guard {
    int fd = -1;
    raii_guard() = default;
    ~raii_guard() noexcept {}
};

struct task {
    virtual void run_and_dispose() noexcept = 0;
    virtual int weight() const { return 1; }
    static int kind_tag() noexcept { return 42; }
    virtual ~task() = default;
};

struct concrete_task : public task {
    void run_and_dispose() noexcept override {}
    int weight() const override { return 5; }
};

template <typename T, int N>
struct fixed_box {
    T data[N];
    constexpr int capacity() const noexcept { return N; }
};

template struct fixed_box<int, 4>;

} // namespace demo
"#;
    fs::write(root.join("include/demo/core.hh"), demo_hh).unwrap();

    // An extra header that is NOT included by demo.cc -> must be flagged in unobserved_source_files!
    fs::write(
        root.join("include/demo/unobserved_header.hh"),
        "namespace demo { int unseen(); }\n",
    )
    .unwrap();

    let demo_cc = r#"#include "demo/core.hh"

namespace demo {

void est_none(int) {}
void est_throw_empty(int) throw() {}
void est_basic_noexcept(int) noexcept {}
void est_computed_true(int) noexcept(true) {}
void est_computed_false(int) noexcept(false) {}

int use_box() {
    fixed_box<int, 4> b{};
    est_dependent<true>(1);
    raii_guard g;
    concrete_task t;
    return b.capacity() + t.weight() + task::kind_tag() + macro_inc(3);
}

} // namespace demo
"#;
    fs::write(root.join("src/core.cc"), demo_cc).unwrap();

    let db_path = root.join("compile_commands.json");
    let db_json = json!([{
        "directory": root.to_str().unwrap(),
        "file": "src/core.cc",
        "arguments": [
            "/usr/local/bin/clang++",
            "-Iinclude",
            "-std=c++23",
            "-c",
            "src/core.cc",
            "-o",
            "core.o"
        ]
    }]);
    fs::write(&db_path, serde_json::to_string_pretty(&db_json).unwrap()).unwrap();

    let scope = ScopeFilter::new(
        root,
        vec!["include".to_string(), "src".to_string()],
        vec![],
    )
    .unwrap();
    let db = load_compile_commands(&db_path, &scope).unwrap();

    let prof_debug = ProfileSpec::new(
        "c++23-debug",
        "c++23",
        "debug",
        ProfileSpec::default_mode_flags("debug"),
    );
    let prof_release = ProfileSpec::new(
        "c++23-release",
        "c++23",
        "release",
        ProfileSpec::default_mode_flags("release"),
    );

    let inv_debug = clang
        .extract_profile_parallel(&db, &prof_debug, &scope, 2, true)
        .unwrap();
    let inv_release = clang
        .extract_profile_parallel(&db, &prof_release, &scope, 2, true)
        .unwrap();

    assert_eq!(inv_debug.status, "inventoried", "reason={:?}", inv_debug.reason);
    assert_eq!(inv_release.status, "inventoried", "reason={:?}", inv_release.reason);
    assert_eq!(inv_debug.error_diagnostic_count, 0);
    assert_eq!(inv_release.error_diagnostic_count, 0);

    // 1. Verify unobserved header detection
    assert_eq!(
        inv_debug.unobserved_source_files,
        vec!["include/demo/unobserved_header.hh".to_string()]
    );

    // 2. Verify noexcept EST {1, 4} vs {5, 6}
    fn find_fn<'a>(inv: &'a ProfileInventory, qname: &str) -> &'a ExtractedFunction {
        inv.functions
            .iter()
            .find(|f| f.qualified_name == qname)
            .unwrap_or_else(|| {
                panic!(
                    "function `{qname}` not found; available: {:?}",
                    inv.functions
                        .iter()
                        .map(|f| &f.qualified_name)
                        .collect::<Vec<_>>()
                )
            })
    }

    assert_eq!(find_fn(&inv_debug, "demo::est_none").qualifiers.exception_specification, 0);
    let f_throw_empty = find_fn(&inv_debug, "demo::est_throw_empty");
    assert_eq!(f_throw_empty.qualifiers.exception_specification, 1);
    assert!(f_throw_empty.qualifiers.is_unconditional_noexcept());

    let f_basic = find_fn(&inv_debug, "demo::est_basic_noexcept");
    assert_eq!(f_basic.qualifiers.exception_specification, 4);
    assert!(f_basic.qualifiers.is_unconditional_noexcept());

    let f_comp_true = find_fn(&inv_debug, "demo::est_computed_true");
    assert_eq!(f_comp_true.qualifiers.exception_specification, 5);
    assert!(f_comp_true.qualifiers.is_computed_or_unevaluated_noexcept());

    let f_comp_false = find_fn(&inv_debug, "demo::est_computed_false");
    assert_eq!(f_comp_false.qualifiers.exception_specification, 5);
    assert!(f_comp_false.qualifiers.is_computed_or_unevaluated_noexcept());

    let f_dep = find_fn(&inv_debug, "demo::est_dependent");
    assert_eq!(f_dep.qualifiers.exception_specification, 5);

    let f_unused_ctor = find_fn(&inv_debug, "demo::unused_defaulted::unused_defaulted");
    assert_eq!(f_unused_ctor.qualifiers.exception_specification, 6);
    assert!(f_unused_ctor.qualifiers.is_computed_or_unevaluated_noexcept());

    let f_guard_ctor = find_fn(&inv_debug, "demo::raii_guard::raii_guard");
    assert_eq!(f_guard_ctor.qualifiers.exception_specification, 4);
    assert!(f_guard_ctor.qualifiers.is_unconditional_noexcept());

    // 3. Verify const, static, virtual, pure_virtual qualifiers & macro_owners
    let f_weight = find_fn(&inv_debug, "demo::task::weight");
    assert!(f_weight.qualifiers.is_const);
    assert!(f_weight.qualifiers.is_virtual);
    assert!(!f_weight.qualifiers.is_pure_virtual);

    let f_run = find_fn(&inv_debug, "demo::task::run_and_dispose");
    assert!(f_run.qualifiers.is_virtual);
    assert!(f_run.qualifiers.is_pure_virtual);
    assert!(f_run.qualifiers.is_unconditional_noexcept());

    let f_static = find_fn(&inv_debug, "demo::task::kind_tag");
    assert!(f_static.qualifiers.is_static);

    let f_macro = find_fn(&inv_debug, "demo::macro_inc");
    assert!(
        f_macro.macro_owners.iter().any(|m| m.name == "DEMO_DEFINE_HELPER"),
        "expected macro owner DEMO_DEFINE_HELPER, got {:?}",
        f_macro.macro_owners
    );

    // 4. Verify #229 multi-profile divergence (`demo::profile_divergent` has EST=0 in debug vs EST=4 in release!)
    let div_dbg = find_fn(&inv_debug, "demo::profile_divergent");
    let div_rel = find_fn(&inv_release, "demo::profile_divergent");
    assert_eq!(div_dbg.qualifiers.exception_specification, 0);
    assert_eq!(div_rel.qualifiers.exception_specification, 4);
    assert_ne!(div_dbg.canonical_signature, div_rel.canonical_signature);

    // 5. Verify #191 models extracted directly from live Clang AST records & functions!
    let dispatch = extract_dispatch_table(&inv_debug.records, &inv_debug.functions).unwrap();
    let run_slot = dispatch
        .slots
        .iter()
        .find(|s| s.qualified_name == "demo::task::run_and_dispose")
        .expect("virtual slot for task::run_and_dispose");
    assert!(run_slot.is_pure_virtual);
    assert_eq!(run_slot.override_ids.len(), 1);

    let waiter_rec = inv_debug
        .records
        .iter()
        .find(|r| r.qualified_name == "demo::waiter_node")
        .expect("waiter_node record");
    let waiter_sub = extract_subobject_model(waiter_rec).unwrap();
    assert_eq!(waiter_sub.fields.len(), 2);
    assert!(waiter_sub.fields[0].offset_bits >= 0);
    assert!(waiter_sub.fields[1].offset_bits > waiter_sub.fields[0].offset_bits);
    let waiter_intr = extract_intrusive_model(waiter_rec)
        .unwrap()
        .expect("waiter_node inherits list_base_hook");
    assert_eq!(waiter_intr.link_mode, IntrusiveLinkMode::SafeLink);

    let union_rec = inv_debug
        .records
        .iter()
        .find(|r| r.qualified_name == "demo::payload_union")
        .expect("payload_union record");
    let union_sub = extract_subobject_model(union_rec).unwrap();
    assert!(union_sub.is_union);
    assert!(union_sub.union_payload.is_some());

    let src_digests = BTreeMap::from([(
        "include/demo/core.hh".to_string(),
        sha256_bytes(demo_hh.as_bytes()),
    )]);
    let tpl_receipts =
        extract_template_receipts(&inv_debug.records, &inv_debug.functions, &src_digests).unwrap();
    assert!(
        !tpl_receipts.is_empty(),
        "expected at least one template specialization receipt from fixed_box<int, 4>"
    );

    // 6. Remove unobserved header so session bootstrap has 0 diagnostics / 0 unobserved / 0 unexamined
    fs::remove_file(root.join("include/demo/unobserved_header.hh")).unwrap();
    let clean_dbg = clang
        .extract_profile_parallel(&db, &prof_debug, &scope, 2, true)
        .unwrap();
    let clean_rel = clang
        .extract_profile_parallel(&db, &prof_release, &scope, 2, true)
        .unwrap();
    assert!(clean_dbg.unobserved_source_files.is_empty());
    assert!(clean_rel.unobserved_source_files.is_empty());

    let durable_dir = root.join("build/durable");
    let _store = CombinedDurableInventory::write(
        &durable_dir,
        root,
        Some(clang.identity().clone()),
        &[clean_dbg, clean_rel],
    )
    .unwrap();

    let session_dir = root.join("build/session");
    let session = AnnotationSession::bootstrap(&durable_dir, &session_dir, root, &[]).unwrap();
    let sealed = session.seal().unwrap();
    assert_eq!(sealed.diagnostic_errors, 0);
    assert_eq!(sealed.unobserved_source_files, 0);
    assert_eq!(sealed.unexamined_profiles, 0);
    validate_session_receipt(&session_dir, Some(root)).unwrap();

    // Negative control: C++ syntax error MUST fail closed with 0 partial functions exposed!
    fs::write(root.join("src/broken.cc"), "int broken( { return ; }\n").unwrap();
    let broken_db_path = root.join("broken_cc.json");
    fs::write(
        &broken_db_path,
        serde_json::to_string(&json!([{
            "directory": root.to_str().unwrap(),
            "file": "src/broken.cc",
            "arguments": ["/usr/local/bin/clang++", "-std=c++23", "-c", "src/broken.cc"]
        }]))
        .unwrap(),
    )
    .unwrap();
    let broken_db = load_compile_commands(&broken_db_path, &scope).unwrap();
    let broken_inv = clang
        .extract_profile_parallel(&broken_db, &prof_debug, &scope, 1, true)
        .unwrap();
    assert_eq!(broken_inv.status, "unsupported");
    assert!(broken_inv.error_diagnostic_count > 0);
    assert!(
        broken_inv.functions.is_empty(),
        "failed profile must expose ZERO partial functions"
    );
}
