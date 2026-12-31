use contracts_boundaries::load_registry;
use contracts_schema::{sha256_file, AnnotationStatus, ProofStatus};
use contracts_sidecar::{
    lint_sidecars, parse_cpp_stub, parse_include_directives, parse_sidecar_str, render_lint_human,
    render_lint_json, render_lint_markdown, render_lint_sarif, scaffold_from_inventory_value,
    scan_repository, trace_transitive_includes, trace_transitive_includes_many,
    verify_structural_preservation, LintOptions, LintSeverity, ScanOptions, ScaffoldOptions,
    SidecarError,
};
use serde_json::{json, Value};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::time::Instant;
use tempfile::TempDir;

fn sample_bind_json(id: &str, file: &str, line: usize, sig: &str, is_const: bool, exc_spec: i64, profiles: &[&str]) -> String {
    let mut prof_map = serde_json::Map::new();
    for p in profiles {
        prof_map.insert(
            (*p).to_string(),
            json!({
                "dependency_fingerprint": "a".repeat(64),
                "input_fingerprint": "b".repeat(64),
                "source_fingerprint": "c".repeat(64),
            }),
        );
    }
    json!({
        "canonical_signature": sig,
        "id": id,
        "owner": {
            "column": 5,
            "file": file,
            "line": line,
            "offset": 100
        },
        "ownership": "definition",
        "profiles": prof_map,
        "qualifiers": {
            "const": is_const,
            "exception_specification": exc_spec,
            "ref": "none",
            "static": false
        },
        "template_context": [],
        "template_parameters": [],
        "toolchain": "d".repeat(64)
    })
    .to_string()
}

fn wrap_sidecar(aliases: &str, body: &str) -> String {
    format!(
        "// Adjacent source contract declarations. Implementations remain in the original source.\n#pragma once\nnamespace cpp_contract_sidecars {{\n{aliases}\n{body}\n}}\n"
    )
}

#[test]
fn parser_valid_single_and_multiprofile_disjoint_blocks_and_preservation() {
    let bind_dev = sample_bind_json(
        "clang:1111111111111111111111111111111111111111111111111111111111111111",
        "include/demo/gate.hh",
        42,
        "int () const noexcept",
        true,
        4,
        &["c++23-dev"],
    );
    let bind_rel = sample_bind_json(
        "clang:1111111111111111111111111111111111111111111111111111111111111111",
        "include/demo/gate.hh",
        42,
        "int () const noexcept",
        true,
        4,
        &["c++26-release"],
    );

    let text = wrap_sidecar(
        "// symbolic C++ type: demo::gate\nstruct type_0123456789abcdef;\n",
        &format!(
            "//@ type {{\"cpp\": \"demo::gate\", \"id\": \"abcd1234abcd1234abcd1234\", \"location\": {{\"column\": 7, \"file\": \"include/demo/gate.hh\", \"line\": 10, \"offset\": 20}}}}\n\
             //@ antt gate_valid(self) -> bool\n\
             //@ invariant gate_valid(self)\n\
             //@ ghost owns(self)\n\
             struct record_abcd1234abcd1234abcd;\n\n\
             //@ target demo::gate::count() const noexcept\n\
             //@ profiles c++23-dev\n\
             //@ bind {bind_dev}\n\
             //@ status ready\n\
             //@ pure\n\
             //@ requires gate_valid(self)\n\
             //@ ensures result >= 0\n\
             //@    && gate_valid(self)\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int contract_11111111111111111111(const type_0123456789abcdef& self) noexcept;\n\n\
             //@ target demo::gate::count() const noexcept\n\
             //@ profiles c++26-release\n\
             //@ bind {bind_rel}\n\
             //@ status pending\n\
             int contract_11111111111111111111(const type_0123456789abcdef& self) noexcept;"
        ),
    );

    let parsed = parse_sidecar_str(
        "include/demo/gate.hh.contracts.hpp",
        &text,
        Some("include/demo/gate.hh"),
    )
    .expect("valid disjoint multi-profile sidecar should parse");

    assert_eq!(parsed.preamble.aliases.len(), 1);
    assert_eq!(parsed.type_blocks.len(), 1);
    assert_eq!(parsed.target_blocks.len(), 2);
    assert_eq!(parsed.target_blocks[0].status, AnnotationStatus::Ready);
    assert_eq!(parsed.target_blocks[0].effective_profiles, vec!["c++23-dev"]);
    assert!(parsed.target_blocks[0].is_pure);
    assert_eq!(
        parsed.target_blocks[0].ensures()[0].text,
        "result >= 0 && gate_valid(self)"
    );
    assert_eq!(parsed.target_blocks[1].status, AnnotationStatus::Pending);
    assert_eq!(
        parsed.target_blocks[1].effective_profiles,
        vec!["c++26-release"]
    );

    let multiline = text.replacen(
        "(const type_0123456789abcdef& self)",
        "(  \n\n    const type_0123456789abcdef& self)",
        1,
    );
    let crlf = multiline.replace('\n', "\r\n");
    let parsed_crlf =
        parse_sidecar_str(&parsed.relpath, &crlf, Some(&parsed.source_relpath)).unwrap();
    let expected = multiline.split("\n\n//@ target").nth(1).unwrap();
    let raw = format!("//@ target{expected}");
    let first = &parsed_crlf.target_blocks[0];
    assert_eq!(first.raw_text, raw);
    assert_eq!(
        first.block_sha256,
        contracts_schema::sha256_bytes(raw.as_bytes())
    );
    assert_eq!(
        parsed_crlf.type_blocks[0].raw_text,
        parsed.type_blocks[0].raw_text
    );
    assert_eq!(
        parsed_crlf.target_blocks[1].raw_text,
        parsed.target_blocks[1].raw_text
    );

    // Roundtrip serialize -> re-parse & verify_structural_preservation
    let serialized = parsed.serialize();
    let reparsed = parse_sidecar_str(
        "include/demo/gate.hh.contracts.hpp",
        &serialized,
        Some("include/demo/gate.hh"),
    )
    .expect("re-parse serialized sidecar");
    assert_eq!(reparsed.target_blocks.len(), 2);
    verify_structural_preservation(&text, &serialized).expect("preservation on roundtrip");

    // Contract clause edit passes structural preservation
    let edited = text.replace("//@ ensures result >= 0", "//@ ensures result >= 1");
    verify_structural_preservation(&text, &edited).expect("clause edit preserves structure");

    let id = &parsed.target_blocks[0].bind.id;
    let review = |body: &str, profile: &str| {
        let sidecar = parse_sidecar_str(&parsed.relpath, body, Some(&parsed.source_relpath)).unwrap();
        let (_, digest) = sidecar.target_review(id, profile).unwrap();
        (digest, sidecar.sha256)
    };
    let dev = review(&text, "c++23-dev");
    let release = review(&text, "c++26-release");
    assert_ne!(dev.0, release.0);
    assert_ne!(dev.0, review(&edited, "c++23-dev").0);
    let other = review(&edited, "c++26-release");
    assert_eq!(release.0, other.0);
    assert_ne!(release.1, other.1);
    for changed in [
        text.replace("symbolic C++ type: demo::gate", "symbolic C++ type: demo::other"),
        text.replace("invariant gate_valid(self)", "invariant true"),
        text.replace("requires gate_valid(self)", "requires false"),
    ] {
        assert_ne!(dev.0, review(&changed, "c++23-dev").0);
    }
    assert!(parsed.target_review(id, "c++23-release").is_err());
    let mut ambiguous = parsed.clone();
    ambiguous.target_blocks.push(parsed.target_blocks[0].clone());
    assert!(ambiguous.target_review(id, "c++23-dev").is_err());

    // Mutating //@ bind, //@ target, symbolic alias, or C++ stub fails closed!
    let bad_bind = text.replace("\"line\":42", "\"line\":43");
    assert!(verify_structural_preservation(&text, &bad_bind).is_err());

    let bad_target = text.replace("demo::gate::count()", "demo::gate::size()");
    assert!(verify_structural_preservation(&text, &bad_target).is_err());

    let bad_stub = text.replace("int contract_11111111111111111111", "long contract_11111111111111111111");
    assert!(verify_structural_preservation(&text, &bad_stub).is_err());

    let bad_alias = text.replace("// symbolic C++ type: demo::gate", "// symbolic C++ type: demo::other");
    assert!(verify_structural_preservation(&text, &bad_alias).is_err());
}

#[test]
fn parser_rejects_all_adversarial_inputs_fail_closed() {
    let valid_bind = sample_bind_json(
        "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "include/demo/a.hh",
        10,
        "void ()",
        false,
        0,
        &["c++23-dev"],
    );

    // 1. //@ status proved is strictly forbidden!
    let status_proved = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::f()\n//@ bind {valid_bind}\n//@ status proved\nvoid contract_aaaaaaaaaaaaaaaaaaaa();"
        ),
    );
    let err = parse_sidecar_str("include/demo/a.hh.contracts.hpp", &status_proved, Some("include/demo/a.hh"))
        .unwrap_err();
    assert!(err.to_string().contains("proved"), "err={err}");

    // 2. Orphan //@ status outside //@ target
    let orphan_status = wrap_sidecar("", "//@ status ready\nvoid stray();");
    assert!(parse_sidecar_str("include/demo/a.hh.contracts.hpp", &orphan_status, Some("include/demo/a.hh")).is_err());

    // 3. Orphan //@ bind outside //@ target
    let orphan_bind = wrap_sidecar("", &format!("//@ bind {valid_bind}\nvoid stray();"));
    assert!(parse_sidecar_str("include/demo/a.hh.contracts.hpp", &orphan_bind, Some("include/demo/a.hh")).is_err());

    // 4. //@ status and //@ bind on //@ type block
    let status_on_type = wrap_sidecar(
        "",
        "//@ type {\"cpp\": \"demo::T\", \"id\": \"1234\", \"location\": {\"file\": \"include/demo/a.hh\", \"line\": 1}}\n//@ status ready\nstruct record_1234;",
    );
    assert!(parse_sidecar_str("include/demo/a.hh.contracts.hpp", &status_on_type, Some("include/demo/a.hh")).is_err());

    // 5. Missing //@ bind
    let missing_bind = wrap_sidecar("", "//@ target demo::f()\n//@ status pending\nvoid contract_x();");
    assert!(parse_sidecar_str("include/demo/a.hh.contracts.hpp", &missing_bind, Some("include/demo/a.hh")).is_err());

    // 6. Malformed JSON //@ bind
    let bad_json_bind = wrap_sidecar(
        "",
        "//@ target demo::f()\n//@ bind {not-json}\n//@ status pending\nvoid contract_x();",
    );
    assert!(parse_sidecar_str("include/demo/a.hh.contracts.hpp", &bad_json_bind, Some("include/demo/a.hh")).is_err());

    // 7. owner.file traversal (`../../etc/passwd`) and mismatch against adjacent source
    for bad_file in ["../../etc/passwd", "/etc/passwd", "include/demo/other.hh", "include\\demo\\a.hh"] {
        let traversal_bind = sample_bind_json(
            "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            bad_file,
            10,
            "void ()",
            false,
            0,
            &["c++23-dev"],
        );
        let text = wrap_sidecar(
            "",
            &format!("//@ target demo::f()\n//@ bind {traversal_bind}\n//@ status pending\nvoid contract_x();"),
        );
        assert!(
            parse_sidecar_str("include/demo/a.hh.contracts.hpp", &text, Some("include/demo/a.hh")).is_err(),
            "expected owner.file={bad_file:?} to be rejected"
        );
    }

    // 8. owner.line = 0, bool `true`, string `"5"`, negative `-1`
    for bad_line in [json!(0), json!(true), json!("5"), json!(-1), json!(null)] {
        let bad_bind = json!({
            "canonical_signature": "void ()",
            "id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "owner": { "file": "include/demo/a.hh", "line": bad_line },
            "profiles": { "c++23-dev": {} },
            "qualifiers": { "const": false, "exception_specification": 0, "ref": "none", "static": false }
        })
        .to_string();
        let text = wrap_sidecar(
            "",
            &format!("//@ target demo::f()\n//@ bind {bad_bind}\n//@ status pending\nvoid contract_x();"),
        );
        assert!(
            parse_sidecar_str("include/demo/a.hh.contracts.hpp", &text, Some("include/demo/a.hh")).is_err(),
            "expected owner.line={bad_line} to be rejected"
        );
    }

    // 9. Duplicate target ID with overlapping profiles fails closed!
    let dup_overlap = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::f()\n//@ bind {valid_bind}\n//@ status pending\nvoid contract_a();\n\n\
             //@ target demo::f()\n//@ bind {valid_bind}\n//@ status pending\nvoid contract_a();"
        ),
    );
    let err = parse_sidecar_str("include/demo/a.hh.contracts.hpp", &dup_overlap, Some("include/demo/a.hh"))
        .unwrap_err();
    assert!(err.to_string().contains("overlapping profiles"), "err={err}");

    // 10. //@ profiles contradicting bind.profiles fails closed!
    let mismatch_profiles = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::f()\n//@ profiles c++26-release\n//@ bind {valid_bind}\n//@ status pending\nvoid contract_a();"
        ),
    );
    assert!(
        parse_sidecar_str("include/demo/a.hh.contracts.hpp", &mismatch_profiles, Some("include/demo/a.hh")).is_err()
    );
}

#[test]
fn hygiene_handles_dtor_lambdas_dependent_noexcept_and_smart_ptr_callbacks_accurately() {
    let file = "include/demo/edge.hh";
    let sc_rel = "include/demo/edge.hh.contracts.hpp";

    // 1. Lambda defined INSIDE a destructor is NOT a destructor; dependent noexcept (spec=5) is NOT unconditional noexcept
    let b_lambda = sample_bind_json("clang:aa", file, 10, "void () const", true, 0, &["c++23-dev"]);
    let b_dep = sample_bind_json("clang:bb", file, 20, "void () noexcept(T::ok)", false, 5, &["c++23-dev"]);
    let b_fn = sample_bind_json(
        "clang:cc",
        file,
        30,
        "void (seastar::noncopyable_function<seastar::future<std::unique_ptr<int>> ()>)",
        false,
        0,
        &["c++23-dev"],
    );
    let b_uptr = sample_bind_json(
        "clang:dd",
        file,
        40,
        "void (std::unique_ptr<int, void (*)(int *)>)",
        false,
        0,
        &["c++23-dev"],
    );

    let text = wrap_sidecar(
        "// symbolic C++ type: demo::handle\nstruct type_h;\n\
         // symbolic C++ type: seastar::noncopyable_function<seastar::future<std::unique_ptr<int>> ()>\nstruct type_fn;\n\
         // symbolic C++ type: std::unique_ptr<int, void (*)(int *)>\nstruct type_uptr;\n",
        &format!(
            "//@ target demo::handle::~handle::(lambda at include/demo/edge.hh:10:5)::operator()() const\n\
             //@ bind {b_lambda}\n\
             //@ status ready\n\
             //@ antt lambda_done(self) -> bool\n\
             //@ requires true\n\
             //@ ensures lambda_done(self)\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void contract_aa(const type_h& self);\n\n\
             //@ target demo::dep_noexcept()\n\
             //@ bind {b_dep}\n\
             //@ status ready\n\
             //@ antt dep_done() -> bool\n\
             //@ requires true\n\
             //@ ensures dep_done()\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void contract_bb();\n\n\
             //@ target demo::with_fn(seastar::noncopyable_function<seastar::future<std::unique_ptr<int>> ()>)\n\
             //@ bind {b_fn}\n\
             //@ status ready\n\
             //@ antt callback_contract_217(fn) -> bool\n\
             //@ antt fn_invoked(fn) -> bool\n\
             //@ requires callback_contract_217(fn)\n\
             //@ ensures fn_invoked(fn)\n\
             //@ throws true\n\
             //@ modifies fn\n\
             void contract_cc(type_fn fn);\n\n\
             //@ target demo::with_uptr(std::unique_ptr<int, void (*)(int *)>)\n\
             //@ bind {b_uptr}\n\
             //@ status ready\n\
             //@ antt callback_contract_217(p) -> bool\n\
             //@ antt ptr_stored(p) -> bool\n\
             //@ requires callback_contract_217(p)\n\
             //@ ensures ptr_stored(p)\n\
             //@ throws true\n\
             //@ modifies p\n\
             void contract_dd(type_uptr p);"
        ),
    );

    let parsed = parse_sidecar_str(sc_rel, &text, Some(file)).unwrap();
    let rep = lint_sidecars(&[parsed], Vec::new(), None, &LintOptions::default());

    // Only contract_dd (std::unique_ptr with deleter) should be flagged!
    assert_eq!(rep.diagnostics.len(), 1, "diags={:?}", rep.diagnostics);
    assert_eq!(rep.diagnostics[0].rule_id, "hygiene/callback-on-non-callable");
    assert_eq!(rep.diagnostics[0].target_id.as_deref(), Some("clang:dd"));
}

#[test]
fn hygiene_rejects_every_soundness_and_boilerplate_violation_and_passes_clean_contracts() {
    let file = "include/demo/obj.hh";
    let sidecar_rel = "include/demo/obj.hh.contracts.hpp";

    let run_hygiene = |body: &str, aliases: &str, strict: bool| {
        let text = wrap_sidecar(aliases, body);
        let parsed = parse_sidecar_str(sidecar_rel, &text, Some(file)).expect("parse");
        lint_sidecars(
            &[parsed],
            Vec::new(),
            None,
            &LintOptions {
                strict_hygiene: strict,
                fail_on_pending: false,
            },
        )
    };

    // 1. Clean contract passes with zero diagnostics!
    let b_ok = sample_bind_json("clang:01", file, 10, "int (int) const noexcept", true, 4, &["c++23-dev"]);
    let clean = run_hygiene(
        &format!(
            "//@ target demo::obj::add(int) const noexcept\n\
             //@ bind {b_ok}\n\
             //@ status ready\n\
             //@ pure\n\
             //@ antt sum_matches(self, x, result) -> bool\n\
             //@ requires x >= 0\n\
             //@ ensures sum_matches(self, x, result)\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int contract_01(const type_obj& self, int x) noexcept;"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        true,
    );
    assert!(clean.passed(), "unexpected diags: {:?}", clean.diagnostics);
    assert_eq!(clean.proof_status, ProofStatus::Unproved);

    // 2. Boilerplate denylist (including `ensures true` on non-CTAD ready target)
    let b_plain = sample_bind_json("clang:02", file, 20, "void ()", false, 0, &["c++23-dev"]);
    for bad_pred in [
        "postcondition_holds(self)",
        "state_well_formed(self)",
        "result_well_formed(self)",
        "foo_updated(self)",
        "foo_observed(self)",
        "foo_future_scheduled(self)",
        "foo_ctor_established(self)",
        "foo_effect(self)",
        "foo_dtor_reclaimed(self)",
        "foo_continuation_step(self)",
        "foo_sink_step(self)",
    ] {
        let pred_name = bad_pred.split('(').next().unwrap();
        let rep = run_hygiene(
            &format!(
                "//@ target demo::obj::op()\n\
                 //@ bind {b_plain}\n\
                 //@ status ready\n\
                 //@ antt {pred_name}(self) -> bool\n\
                 //@ requires true\n\
                 //@ ensures {bad_pred}\n\
                 //@ throws true\n\
                 //@ modifies self\n\
                 void contract_02(type_obj& self);"
            ),
            "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
            false,
        );
        assert!(
            rep.diagnostics.iter().any(|d| d.rule_id == "hygiene/boilerplate-predicate"),
            "expected boilerplate rejection for {bad_pred}, got {:?}",
            rep.diagnostics
        );
    }

    // `ensures true` rejected on non-CTAD ready target
    let rep_true = run_hygiene(
        &format!(
            "//@ target demo::obj::op()\n\
             //@ bind {b_plain}\n\
             //@ status ready\n\
             //@ requires true\n\
             //@ ensures true\n\
             //@ throws true\n\
             //@ modifies self\n\
             void contract_02(type_obj& self);"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    assert!(rep_true
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/trivial-ensures-true"));

    // 3. Constructor //@ requires referencing uninitialized `self` rejected
    let b_ctor = sample_bind_json("clang:03", file, 30, "void (int)", false, 0, &["c++23-dev"]);
    let rep_ctor = run_hygiene(
        &format!(
            "//@ target demo::obj::obj(int)\n\
             //@ bind {b_ctor}\n\
             //@ status ready\n\
             //@ antt valid_state(self) -> bool\n\
             //@ requires valid_state(self)\n\
             //@ ensures valid_state(self)\n\
             //@ throws true\n\
             //@ modifies self\n\
             void contract_03(type_obj& self, int n);"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    assert!(rep_ctor
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/ctor-self-requires"));

    // 4. Destructor and noexcept with throws true rejected
    let b_dtor = sample_bind_json("clang:04", file, 40, "void () noexcept", false, 4, &["c++23-dev"]);
    let rep_dtor = run_hygiene(
        &format!(
            "//@ target demo::obj::~obj() noexcept\n\
             //@ bind {b_dtor}\n\
             //@ status ready\n\
             //@ antt released(self) -> bool\n\
             //@ requires true\n\
             //@ ensures released(self)\n\
             //@ throws true\n\
             //@ modifies self\n\
             void contract_04(type_obj& self) noexcept;"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    assert!(rep_dtor
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/dtor-noexcept-throws"));

    // 5. @pure with throws true or modifies self rejected
    let b_pure = sample_bind_json("clang:05", file, 50, "int ()", false, 0, &["c++23-dev"]);
    let rep_pure = run_hygiene(
        &format!(
            "//@ target demo::obj::compute()\n\
             //@ bind {b_pure}\n\
             //@ status ready\n\
             //@ pure\n\
             //@ requires true\n\
             //@ ensures result >= 0\n\
             //@ throws true\n\
             //@ modifies self\n\
             int contract_05(type_obj& self);"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    assert_eq!(
        rep_pure
            .diagnostics
            .iter()
            .filter(|d| d.rule_id == "hygiene/pure-contradiction")
            .count(),
        2
    );

    // 6. const method with modifies self rejected
    let b_const = sample_bind_json("clang:06", file, 60, "int () const", true, 0, &["c++23-dev"]);
    let rep_const = run_hygiene(
        &format!(
            "//@ target demo::obj::peek() const\n\
             //@ bind {b_const}\n\
             //@ status ready\n\
             //@ requires true\n\
             //@ ensures result >= 0\n\
             //@ throws false\n\
             //@ modifies self\n\
             int contract_06(const type_obj& self);"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    assert!(rep_const
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/const-modifies-self"));

    // 7. *& parameter and move-ctor && parameter with modifies nothing rejected
    let b_ptr_ref = sample_bind_json("clang:07", file, 70, "void (const char *&)", false, 0, &["c++23-dev"]);
    let rep_ptr_ref = run_hygiene(
        &format!(
            "//@ target demo::advance(const char *&)\n\
             //@ bind {b_ptr_ref}\n\
             //@ status ready\n\
             //@ antt cursor_advanced(p) -> bool\n\
             //@ requires true\n\
             //@ ensures cursor_advanced(p)\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             void contract_07(type_ptrref p);"
        ),
        "// symbolic C++ type: const char *&\nstruct type_ptrref;\n",
        false,
    );
    assert!(rep_ptr_ref
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/ptr-ref-modifies-nothing"));

    let b_move = sample_bind_json("clang:08", file, 80, "void (demo::obj &&) noexcept", false, 4, &["c++23-dev"]);
    let rep_move = run_hygiene(
        &format!(
            "//@ target demo::obj::obj(demo::obj &&) noexcept\n\
             //@ bind {b_move}\n\
             //@ status ready\n\
             //@ antt moved_from(self, other) -> bool\n\
             //@ requires true\n\
             //@ ensures moved_from(self, other)\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             void contract_08(type_obj& self, type_rref other) noexcept;"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n// symbolic C++ type: demo::obj &&\nstruct type_rref;\n",
        false,
    );
    assert!(rep_move
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/move-ctor-modifies-nothing"));

    // 8. @antt arity mismatch, undefined predicate, `result` in @requires, and `result` in void @ensures
    let b_void = sample_bind_json("clang:09", file, 90, "void (int)", false, 0, &["c++23-dev"]);
    let rep_arity = run_hygiene(
        &format!(
            "//@ target demo::obj::reset(int)\n\
             //@ bind {b_void}\n\
             //@ status ready\n\
             //@ antt pair_ok(self, x) -> bool\n\
             //@ requires pair_ok(self) && result == 0\n\
             //@ ensures unknown_pred(self) && result == 1\n\
             //@ throws false\n\
             //@ modifies self\n\
             void contract_09(type_obj& self, int x);"
        ),
        "// symbolic C++ type: demo::obj\nstruct type_obj;\n",
        false,
    );
    let rules: Vec<&str> = rep_arity
        .diagnostics
        .iter()
        .map(|d| d.rule_id.as_str())
        .collect();
    assert!(rules.contains(&"hygiene/antt-arity-mismatch"), "rules={rules:?}");
    assert!(rules.contains(&"hygiene/undefined-predicate"), "rules={rules:?}");
    assert!(rules.contains(&"hygiene/result-in-requires"), "rules={rules:?}");
    assert!(rules.contains(&"hygiene/void-result-ref"), "rules={rules:?}");

    // Verify all 4 output renderers including SARIF v2.1.0
    let human = render_lint_human(&rep_arity);
    assert!(human.contains("hygiene/antt-arity-mismatch"));
    let md = render_lint_markdown(&rep_arity);
    assert!(md.contains("hygiene/void-result-ref"));
    let json_str = render_lint_json(&rep_arity).unwrap();
    let jval: Value = serde_json::from_str(&json_str).unwrap();
    assert_eq!(jval["proof_status"], "unproved");
    let sarif_str = render_lint_sarif(&rep_arity).unwrap();
    let sarif: Value = serde_json::from_str(&sarif_str).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert!(sarif["runs"][0]["results"].as_array().unwrap().len() >= 4);
}

#[test]
fn hygiene_boundary_integration_flags_missing_boundary_predicate_and_passes_when_declared() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("contracts-boundaries/tests/fixtures/seastar-boundaries.toml");
    let (registry, _) = load_registry(&fixture, fixture.parent().unwrap(), false).unwrap();

    let src = "src/net/tls_openssl.cc";
    let sc_rel = "src/net/tls_openssl.cc.contracts.hpp";
    let bind = sample_bind_json("clang:ff", src, 15, "void ()", false, 0, &["c++23-dev"]);

    let missing_marker_text = wrap_sidecar(
        "",
        &format!(
            "//@ target seastar::tls::openssl_session::do_handshake()\n\
             //@ bind {bind}\n\
             //@ status ready\n\
             //@ antt handshake_state_advanced() -> bool\n\
             //@ requires true\n\
             //@ ensures handshake_state_advanced()\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void contract_ff();"
        ),
    );
    let parsed_missing = parse_sidecar_str(sc_rel, &missing_marker_text, Some(src)).unwrap();

    // Default mode: Warning
    let rep_warn = lint_sidecars(std::slice::from_ref(&parsed_missing), Vec::new(), Some(&registry), &LintOptions::default());
    assert!(rep_warn.diagnostics.iter().any(|d| {
        d.rule_id == "boundary/missing-boundary-predicate" && d.severity == LintSeverity::Warning
    }));

    let mut pending = parsed_missing.clone();
    pending.target_blocks[0].status = AnnotationStatus::Pending;
    let mixed = lint_sidecars(
        &[pending, parsed_missing.clone()],
        Vec::new(),
        Some(&registry),
        &LintOptions {
            fail_on_pending: true,
            ..LintOptions::default()
        },
    );
    let (pending_diags, others): (Vec<_>, Vec<_>) = mixed
        .diagnostics
        .into_iter()
        .partition(|d| d.rule_id == "readiness/pending-target");
    assert_eq!(pending_diags.len(), 1);
    assert_eq!(others, rep_warn.diagnostics);

    // Strict mode: Error!
    let rep_strict = lint_sidecars(
        &[parsed_missing],
        Vec::new(),
        Some(&registry),
        &LintOptions {
            strict_hygiene: true,
            fail_on_pending: false,
        },
    );
    assert!(!rep_strict.passed());
    assert!(rep_strict.diagnostics.iter().any(|d| {
        d.rule_id == "boundary/missing-boundary-predicate" && d.severity == LintSeverity::Error
    }));

    // With explicit boundary marker (`openssl_ffi_219`), passes strict mode!
    let with_marker_text = wrap_sidecar(
        "",
        &format!(
            "//@ target seastar::tls::openssl_session::do_handshake()\n\
             //@ bind {bind}\n\
             //@ status ready\n\
             //@ antt openssl_ffi_219() -> bool\n\
             //@ requires openssl_ffi_219()\n\
             //@ ensures openssl_ffi_219()\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void contract_ff();"
        ),
    );
    let parsed_ok = parse_sidecar_str(sc_rel, &with_marker_text, Some(src)).unwrap();
    let rep_ok = lint_sidecars(
        &[parsed_ok],
        Vec::new(),
        Some(&registry),
        &LintOptions {
            strict_hygiene: true,
            fail_on_pending: false,
        },
    );
    assert!(rep_ok.passed(), "diags={:?}", rep_ok.diagnostics);
}

#[test]
fn scanner_rejects_symlinks_and_orphan_sidecars_fail_closed() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::write(root.join("include/demo/ok.hh"), "int ok();\n").unwrap();
    let bind = sample_bind_json("clang:10", "include/demo/ok.hh", 1, "int ()", false, 0, &["c++23-dev"]);
    fs::write(
        root.join("include/demo/ok.hh.contracts.hpp"),
        wrap_sidecar(
            "",
            &format!("//@ target ok()\n//@ bind {bind}\n//@ status pending\nint contract_10();"),
        ),
    )
    .unwrap();

    // Baseline scan passes and reports proved=0, proof_status=unproved
    let rep = scan_repository(root, &ScanOptions::default()).unwrap();
    assert_eq!(rep.sidecar_files, 1);
    assert_eq!(rep.pending, 1);
    assert_eq!(rep.ready, 0);
    assert_eq!(rep.proved, 0);
    assert_eq!(rep.proof_status, ProofStatus::Unproved);

    // 1. Orphan sidecar (missing adjacent source file) fails closed!
    fs::write(
        root.join("include/demo/orphan.hh.contracts.hpp"),
        wrap_sidecar("", ""),
    )
    .unwrap();
    let err_orphan = scan_repository(root, &ScanOptions::default()).unwrap_err();
    assert!(
        err_orphan.to_string().contains("orphan"),
        "err={err_orphan}"
    );
    fs::remove_file(root.join("include/demo/orphan.hh.contracts.hpp")).unwrap();

    #[cfg(unix)]
    {
        // 2. Symlinked sidecar fails closed!
        fs::write(root.join("include/demo/linked.hh"), "int linked();\n").unwrap();
        symlink(
            root.join("include/demo/ok.hh.contracts.hpp"),
            root.join("include/demo/linked.hh.contracts.hpp"),
        )
        .unwrap();
        let err_sym = scan_repository(root, &ScanOptions::default()).unwrap_err();
        assert!(err_sym.to_string().contains("symlink"), "err={err_sym}");
        fs::remove_file(root.join("include/demo/linked.hh.contracts.hpp")).unwrap();
        fs::remove_file(root.join("include/demo/linked.hh")).unwrap();

        // 3. Symlinked adjacent source fails closed!
        symlink(
            root.join("include/demo/ok.hh"),
            root.join("include/demo/sym_src.hh"),
        )
        .unwrap();
        let bind_sym = sample_bind_json("clang:11", "include/demo/sym_src.hh", 1, "int ()", false, 0, &["c++23-dev"]);
        fs::write(
            root.join("include/demo/sym_src.hh.contracts.hpp"),
            wrap_sidecar(
                "",
                &format!("//@ target sym_src()\n//@ bind {bind_sym}\n//@ status pending\nint contract_11();"),
            ),
        )
        .unwrap();
        let err_src_sym = scan_repository(root, &ScanOptions::default()).unwrap_err();
        assert!(
            err_src_sym.to_string().contains("symlink")
                || err_src_sym.to_string().contains("Symlink"),
            "err={err_src_sym}"
        );
        fs::remove_file(root.join("include/demo/sym_src.hh.contracts.hpp")).unwrap();
        fs::remove_file(root.join("include/demo/sym_src.hh")).unwrap();

        // 4. Symlinked directory under include/ fails closed!
        let outside = TempDir::new().unwrap();
        symlink(outside.path(), root.join("include/evil_dir")).unwrap();
        let err_dir = scan_repository(root, &ScanOptions::default()).unwrap_err();
        assert!(err_dir.to_string().contains("symlink"), "err={err_dir}");
    }
}

#[test]
fn transitive_includes_handles_comments_strings_cycles_and_rejects_escapes_and_symlinks() {
    // 1. Lexer ignores commented and string-embedded #include directives
    let sample_cpp = r##"
        // #include <fake/line_comment.hh>
        /*
         * #include "fake/block_comment.hh"
         */
        const char* s = "#include <fake/string.hh>";
        const char* r = R"EOF(
        #include "fake/raw_string.hh"
        )EOF";
        #include <demo/b.hh>
        #include "c.hh"
    "##;
    let dirs = parse_include_directives(sample_cpp);
    assert_eq!(dirs.len(), 2);
    assert_eq!(dirs[0].target, "demo/b.hh");
    assert_eq!(dirs[1].target, "c.hh");

    // 2. Cycle handling + deterministic SHA-256
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::write(
        root.join("include/demo/a.hh"),
        "#pragma once\n#include <demo/b.hh>\n#include <vector>\n",
    )
    .unwrap();
    fs::write(
        root.join("include/demo/b.hh"),
        "#pragma once\n#include \"c.hh\"\n#include <demo/a.hh>\n",
    )
    .unwrap();
    fs::write(root.join("include/demo/c.hh"), "#pragma once\nint c();\n").unwrap();

    let inc_dirs = vec!["include".to_string()];
    let res1 = trace_transitive_includes(root, "include/demo/a.hh", &inc_dirs).unwrap();
    let paths: Vec<&str> = res1.external_headers.iter().map(|h| h.relpath.as_str()).collect();
    assert_eq!(paths, vec!["include/demo/b.hh", "include/demo/c.hh"]);
    assert_eq!(res1.transitive_headers_sha256.len(), 64);

    // Modifying transitive header c.hh changes transitive_headers_sha256!
    fs::write(root.join("include/demo/c.hh"), "#pragma once\nint c_v2();\n").unwrap();
    let res2 = trace_transitive_includes(root, "include/demo/a.hh", &inc_dirs).unwrap();
    assert_ne!(res1.transitive_headers_sha256, res2.transitive_headers_sha256);

    // 3. Path escape via `../../..` fails closed!
    fs::write(
        root.join("include/demo/escape.hh"),
        "#include \"../../../../etc/passwd\"\n",
    )
    .unwrap();
    let err_esc = trace_transitive_includes(root, "include/demo/escape.hh", &inc_dirs).unwrap_err();
    assert!(err_esc.to_string().contains("escapes"), "err={err_esc}");

    // 4. Symlinked transitive header fails closed!
    #[cfg(unix)]
    {
        let outside = TempDir::new().unwrap();
        let secret = outside.path().join("secret.hh");
        fs::write(&secret, "int secret();\n").unwrap();
        symlink(&secret, root.join("include/demo/sym.hh")).unwrap();
        fs::write(
            root.join("include/demo/uses_sym.hh"),
            "#include <demo/sym.hh>\n",
        )
        .unwrap();
        let err_sym =
            trace_transitive_includes(root, "include/demo/uses_sym.hh", &inc_dirs).unwrap_err();
        assert!(
            matches!(err_sym, SidecarError::Schema(_)) || err_sym.to_string().contains("symlink"),
            "err={err_sym}"
        );
    }
}

#[test]
fn repeated_include_checks_the_file_even_after_a_match() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let source = root.join("root.hh");
    fs::write(&source, "#include \"match.hh\"\n#include \"root.hh\"\n").unwrap();
    fs::write(root.join("match.hh"), "").unwrap();

    // The root has already been expanded. Its self-edge must still open a regular file.
    let err = contracts_sidecar::includes::any_transitive_include_matches(root, "root.hh", &[], |h| {
        assert_eq!(h, "match.hh");
        fs::remove_file(&source).unwrap();
        fs::create_dir(&source).unwrap();
        true
    })
    .unwrap_err();
    assert!(matches!(
        err,
        SidecarError::Schema(contracts_schema::SchemaError::NotRegularFile { path }) if path == source
    ));
}

#[test]
fn already_visited_roots_get_pinned_when_included_by_another_file() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::write(root.join("a.hh"), "#include \"b.hh\"\n#include \"b.hh\"\n").unwrap();
    fs::write(root.join("b.hh"), "#include \"b.hh\"\n").unwrap();
    let roots = ["a.hh".to_owned(), "b.hh".to_owned()];
    let trace = trace_transitive_includes_many(root, &roots, &[]).unwrap();
    assert_eq!(trace.headers.len(), 1);
    let header = &trace.headers[0];
    assert_eq!(header.relpath, "b.hh");
    assert_eq!(header.sha256, sha256_file(&root.join("b.hh")).unwrap());
    assert!(trace.external_headers.is_empty());
}

#[test]
fn scaffold_creates_merges_preserves_ready_byte_exact_and_never_touches_upstream_sources() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    let hdr_path = root.join("include/demo/math.hh");
    fs::write(&hdr_path, "namespace demo { int add(int a, int b); int sub(int a, int b); }\n").unwrap();
    let hdr_sha_before = sha256_file(&hdr_path).unwrap();

    let inv_v1 = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "f".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [{
            "id": "c++23-dev",
            "status": "inventoried",
            "input_fingerprint": "1".repeat(64),
            "functions": [{
                "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
                "qualified_name": "demo::add",
                "canonical_signature": "int (int, int) noexcept",
                "kind": "FunctionDecl",
                "result_type": "int",
                "contexts": [],
                "parameters": [
                    { "name": "a", "type": "int", "canonical_type": "int" },
                    { "name": "b", "type": "int", "canonical_type": "int" }
                ],
                "qualifiers": { "const": false, "static": false, "exception_specification": 4, "ref": "none" },
                "template_context": [],
                "template_parameters": [],
                "owner": { "file": "include/demo/math.hh", "line": 1, "column": 18, "offset": 17 },
                "ownership": "definition",
                "source_fingerprint": "2".repeat(64),
                "dependency_fingerprint": "3".repeat(64)
            }]
        }]
    });

    // 1. --check reports out_of_date without writing files
    let chk1 = scaffold_from_inventory_value(
        root,
        &inv_v1,
        &ScaffoldOptions {
            check_only: true,
            exclude_prefixes: vec![],
        },
    )
    .unwrap();
    assert!(chk1.out_of_date);
    assert_eq!(chk1.created_files, vec!["include/demo/math.hh.contracts.hpp"]);
    assert!(!root.join("include/demo/math.hh.contracts.hpp").exists());

    // 2. Apply creates sidecar
    let apply1 = scaffold_from_inventory_value(root, &inv_v1, &ScaffoldOptions::default()).unwrap();
    assert_eq!(apply1.created_files, vec!["include/demo/math.hh.contracts.hpp"]);
    assert_eq!(apply1.added_targets, 1);

    // 3. Hand-edit `demo::add` to `ready`
    let sc_path = root.join("include/demo/math.hh.contracts.hpp");
    let original_text = fs::read_to_string(&sc_path).unwrap();
    let ready_text = original_text.replace(
        "//@ status pending\n",
        "//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == a + b\n//@ throws false\n//@ modifies nothing\n",
    );
    fs::write(&sc_path, &ready_text).unwrap();
    let ready_block_snapshot = parse_sidecar_str(
        "include/demo/math.hh.contracts.hpp",
        &ready_text,
        Some("include/demo/math.hh"),
    )
    .unwrap()
    .target_blocks[0]
        .raw_text
        .clone();

    // 4. Inventory v2 adds `demo::sub` AND a disjoint `c++26-release` variant of `demo::add`!
    let inv_v2 = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "f".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [
            inv_v1["profiles"][0].clone(),
            {
                "id": "c++26-release",
                "status": "inventoried",
                "input_fingerprint": "9".repeat(64),
                "functions": [
                    {
                        "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
                        "qualified_name": "demo::add",
                        "canonical_signature": "int (int, int)",
                        "kind": "FunctionDecl",
                        "result_type": "int",
                        "contexts": [],
                        "parameters": [
                            { "name": "a", "type": "int", "canonical_type": "int" },
                            { "name": "b", "type": "int", "canonical_type": "int" }
                        ],
                        "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                        "template_context": [],
                        "template_parameters": [],
                        "owner": { "file": "include/demo/math.hh", "line": 1, "column": 18, "offset": 17 },
                        "ownership": "definition",
                        "source_fingerprint": "2".repeat(64),
                        "dependency_fingerprint": "3".repeat(64)
                    },
                    {
                        "id": "clang:2222222222222222222222222222222222222222222222222222222222222222",
                        "qualified_name": "demo::sub",
                        "canonical_signature": "int (int, int)",
                        "kind": "FunctionDecl",
                        "result_type": "int",
                        "contexts": [],
                        "parameters": [
                            { "name": "a", "type": "int", "canonical_type": "int" },
                            { "name": "b", "type": "int", "canonical_type": "int" }
                        ],
                        "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                        "template_context": [],
                        "template_parameters": [],
                        "owner": { "file": "include/demo/math.hh", "line": 1, "column": 42, "offset": 41 },
                        "ownership": "definition",
                        "source_fingerprint": "4".repeat(64),
                        "dependency_fingerprint": "5".repeat(64)
                    }
                ]
            }
        ]
    });

    // --check detects drift
    let chk2 = scaffold_from_inventory_value(
        root,
        &inv_v2,
        &ScaffoldOptions {
            check_only: true,
            exclude_prefixes: vec![],
        },
    )
    .unwrap();
    assert!(chk2.out_of_date);
    assert_eq!(chk2.added_targets, 2);
    assert_eq!(chk2.preserved_ready_targets, 1);

    // Apply merges non-destructively and preserves the existing `ready` block byte-exact!
    let apply2 = scaffold_from_inventory_value(root, &inv_v2, &ScaffoldOptions::default()).unwrap();
    assert_eq!(apply2.updated_files, vec!["include/demo/math.hh.contracts.hpp"]);
    assert_eq!(apply2.added_targets, 2);
    assert_eq!(apply2.preserved_ready_targets, 1);

    let merged_text = fs::read_to_string(&sc_path).unwrap();
    assert!(
        merged_text.contains(&ready_block_snapshot),
        "existing ready block must be preserved byte-exact"
    );
    let parsed_merged = parse_sidecar_str(
        "include/demo/math.hh.contracts.hpp",
        &merged_text,
        Some("include/demo/math.hh"),
    )
    .unwrap();
    assert_eq!(parsed_merged.target_blocks.len(), 3);

    // Second --check is now completely up to date!
    let chk3 = scaffold_from_inventory_value(
        root,
        &inv_v2,
        &ScaffoldOptions {
            check_only: true,
            exclude_prefixes: vec![],
        },
    )
    .unwrap();
    assert!(!chk3.out_of_date);

    // Upstream `.hh` file was NEVER touched!
    assert_eq!(sha256_file(&hdr_path).unwrap(), hdr_sha_before);
}

#[test]
fn live_seastar_scan_and_transitive_includes_when_present() {
    let seastar_root = PathBuf::from("/home/dkropachev/.local/state/cpp-contracts-split-P45hOPUE/gate");
    if !seastar_root.join("include/seastar/core/gate.hh.contracts.hpp").is_file() {
        return;
    }

    // 1. Parallel scan of all live Seastar sidecars (>=321 files, >=9,010 targets) must finish in < 1 second
    let t0 = Instant::now();
    let report = scan_repository(&seastar_root, &ScanOptions::default())
        .expect("live Seastar scan should succeed");
    let elapsed = t0.elapsed();

    assert!(
        report.sidecar_files >= 321,
        "expected >= 321 Seastar sidecars, got {}",
        report.sidecar_files
    );
    assert!(report.sidecars_with_targets >= 308);
    assert!(report.type_blocks >= 2568);
    assert!(
        report.total_targets >= 9010,
        "expected >= 9010 Seastar targets, got {}",
        report.total_targets
    );
    assert_eq!(report.ready, report.total_targets);
    assert_eq!(report.pending, 0);
    assert_eq!(report.proved, 0);
    assert_eq!(report.proof_status, ProofStatus::Unproved);
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "expected < 1.0s to scan {} Seastar sidecars, took {:.3}s",
        report.sidecar_files,
        elapsed.as_secs_f64()
    );

    // 2. Transitive #include closure across Seastar's 7 core headers must match all 56 external headers!
    let core_7: Vec<String> = [
        "include/seastar/core/gate.hh",
        "include/seastar/core/semaphore.hh",
        "include/seastar/core/condition-variable.hh",
        "include/seastar/core/abort_source.hh",
        "include/seastar/core/future.hh",
        "include/seastar/core/scheduling.hh",
        "include/seastar/core/sharded.hh",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();

    let inc_result = trace_transitive_includes_many(
        &seastar_root,
        &core_7,
        &["include".to_string(), "src".to_string()],
    )
    .expect("live Seastar transitive includes");

    assert_eq!(
        inc_result.external_headers.len(),
        56,
        "expected exactly 56 external transitive headers across Seastar's 7 core headers, got {}",
        inc_result.external_headers.len()
    );
    assert_eq!(inc_result.transitive_headers_sha256.len(), 64);
}

#[test]
fn review_cycle1_cpp_stub_qualifiers_params_and_pointer_returns() {
    // 1. Trailing `const` & `noexcept` variations strictly after balanced `(...)`
    let s1 = parse_cpp_stub("int foo(int x) const noexcept;", 1);
    assert!(s1.is_const_member);
    assert!(s1.is_noexcept);
    assert_eq!(s1.params.len(), 1);
    assert_eq!(s1.params[0].name, "x");

    let s2 = parse_cpp_stub("int foo(int x) const override;", 2);
    assert!(s2.is_const_member);
    assert!(!s2.is_noexcept);

    let s3 = parse_cpp_stub("int foo(int x) const & noexcept( true ) final;", 3);
    assert!(s3.is_const_member);
    assert!(s3.is_noexcept);
    assert_eq!(s3.params.len(), 1);
    assert_eq!(s3.params[0].name, "x");

    let s4 = parse_cpp_stub("int foo(int x) const && noexcept(false);", 4);
    assert!(s4.is_const_member);
    assert!(!s4.is_noexcept);

    let s5 = parse_cpp_stub("int foo(int x) noexcept(cond(x)) override;", 5);
    assert!(!s5.is_const_member);
    assert!(!s5.is_noexcept);
    assert_eq!(s5.params.len(), 1);
    assert_eq!(s5.params[0].name, "x");

    // 2. Negative control: `const T*` return type & `const T&` param do NOT set `is_const_member`!
    let s_ret = parse_cpp_stub("const int *foo(const int x);", 6);
    assert!(!s_ret.is_const_member);
    assert_eq!(s_ret.return_type, "const int *");
    assert_eq!(s_ret.function_name, "foo");

    // 3. East-const and attached `&` on `self` parameter
    let s_east = parse_cpp_stub("int f(Bar const& self, const Baz &other);", 7);
    assert_eq!(s_east.params.len(), 2);
    assert_eq!(s_east.params[0].name, "self");
    assert!(s_east.params[0].is_const);
    assert!(s_east.params[0].is_ref);
    assert_eq!(s_east.params[1].name, "other");
    assert!(s_east.params[1].is_const);
    assert!(s_east.params[1].is_ref);

    let s_attached = parse_cpp_stub("int g(const Bar &self);", 8);
    assert_eq!(s_attached.params.len(), 1);
    assert_eq!(s_attached.params[0].name, "self");
    assert!(s_attached.params[0].is_const);
    assert!(s_attached.params[0].is_ref);

    // 4. `void *foo(int x);` has return_type `"void *"`, NOT `"void"`!
    let s_vptr = parse_cpp_stub("void *alloc_mem(int x);", 9);
    assert_eq!(s_vptr.return_type, "void *");
    assert_eq!(s_vptr.function_name, "alloc_mem");

    // Verify `void *alloc_mem` allows `result` in //@ ensures without `hygiene/void-result-ref`!
    let file = "include/demo/mem.hh";
    let sc_rel = "include/demo/mem.hh.contracts.hpp";
    let bind = sample_bind_json("clang:v1", file, 9, "void *(int)", false, 0, &["c++23-dev"]);
    let text = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::alloc_mem(int)\n\
             //@ bind {bind}\n\
             //@ status ready\n\
             //@ antt non_null(result) -> bool\n\
             //@ requires x > 0\n\
             //@ ensures non_null(result)\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void *contract_v1(int x);"
        ),
    );
    let parsed = parse_sidecar_str(sc_rel, &text, Some(file)).unwrap();
    let rep = lint_sidecars(&[parsed], Vec::new(), None, &LintOptions::default());
    assert!(rep.passed(), "void * return must allow `result`: {:?}", rep.diagnostics);
}

#[test]
fn review_cycle1_soundness_bypasses_blank_lines_and_false_positives() {
    let file = "include/demo/sec.hh";
    let sc_rel = "include/demo/sec.hh.contracts.hpp";

    // 1. Blank line between //@ directives or before declaration fails closed!
    let bind = sample_bind_json("clang:b1", file, 10, "void ()", false, 0, &["c++23-dev"]);
    let orphan_blank = wrap_sidecar(
        "",
        &format!(
            "//@ status ready\n\n//@ target demo::f()\n//@ bind {bind}\n//@ status pending\nvoid contract_b1();"
        ),
    );
    let err_blank = parse_sidecar_str(sc_rel, &orphan_blank, Some(file)).unwrap_err();
    assert!(
        err_blank.to_string().contains("blank line") || err_blank.to_string().contains("detached"),
        "err={err_blank}"
    );

    // 2. `const` member modifies bypasses: `other, self`, `other, self._count`, `*self`, `(*self).x`,
    //    and trailing `const` / east-const `Bar const& self` / `const Bar &self`
    let b_const_stub = sample_bind_json("clang:c1", file, 20, "int (int &)", false, 0, &["c++23-dev"]);
    for (mod_clause, stub) in [
        ("other, self", "int contract_c1(Bar const& self, int &other);"),
        ("other, self._count", "int contract_c1(const Bar &self, int &other);"),
        ("*self", "int contract_c1(Bar& self, int &other) const;"),
        ("(*self).x", "int contract_c1(Bar& self, int &other) const noexcept( true );"),
    ] {
        let text = wrap_sidecar(
            "",
            &format!(
                "//@ target demo::Bar::op(int &) const\n\
                 //@ bind {b_const_stub}\n\
                 //@ status ready\n\
                 //@ requires true\n\
                 //@ ensures result >= 0\n\
                 //@ throws false\n\
                 //@ modifies {mod_clause}\n\
                 {stub}"
            ),
        );
        let parsed = parse_sidecar_str(sc_rel, &text, Some(file)).unwrap();
        let rep = lint_sidecars(&[parsed], Vec::new(), None, &LintOptions::default());
        assert!(
            rep.diagnostics.iter().any(|d| d.rule_id == "hygiene/const-modifies-self"),
            "expected const-modifies-self for modifies=`{mod_clause}` stub=`{stub}`, got {:?}",
            rep.diagnostics
        );
    }

    // 3. Duplicate `ensures true` and parenthesized `ensures (true)` rejected; `(true) && x > 0` allowed!
    let b_t = sample_bind_json("clang:t1", file, 30, "int (int)", false, 0, &["c++23-dev"]);
    for ensures_lines in [
        "//@ ensures true\n//@ ensures true",
        "//@ ensures (true)",
        "//@ ensures (( true ))",
    ] {
        let text = wrap_sidecar(
            "",
            &format!(
                "//@ target demo::f(int)\n\
                 //@ bind {b_t}\n\
                 //@ status ready\n\
                 //@ requires true\n\
                 {ensures_lines}\n\
                 //@ throws false\n\
                 //@ modifies nothing\n\
                 int contract_t1(int x);"
            ),
        );
        let parsed = parse_sidecar_str(sc_rel, &text, Some(file)).unwrap();
        let rep = lint_sidecars(&[parsed], Vec::new(), None, &LintOptions::default());
        assert!(
            rep.diagnostics.iter().any(|d| d.rule_id == "hygiene/trivial-ensures-true"),
            "expected trivial-ensures-true for `{ensures_lines}`, got {:?}",
            rep.diagnostics
        );
    }
    let non_trivial = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::f(int)\n\
             //@ bind {b_t}\n\
             //@ status ready\n\
             //@ requires true\n\
             //@ ensures (true) && result == x\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int contract_t1(int x);"
        ),
    );
    let parsed_nt = parse_sidecar_str(sc_rel, &non_trivial, Some(file)).unwrap();
    let rep_nt = lint_sidecars(&[parsed_nt], Vec::new(), None, &LintOptions::default());
    assert!(rep_nt.passed(), "non-trivial ensures should pass: {:?}", rep_nt.diagnostics);

    // 4. Unreachable deleted move constructor (`requires false`) NOT flagged as move-ctor-modifies-nothing!
    let b_del = sample_bind_json("clang:d1", file, 40, "void (demo::S &&) noexcept", false, 4, &["c++23-dev"]);
    let del_move = wrap_sidecar(
        "// symbolic C++ type: demo::S\nstruct type_s;\n// symbolic C++ type: demo::S &&\nstruct type_s_rr;\n",
        &format!(
            "//@ target demo::S::S(demo::S &&) noexcept\n\
             //@ bind {b_del}\n\
             //@ status ready\n\
             //@ requires false\n\
             //@ ensures false\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             void contract_d1(type_s& self, type_s_rr other) noexcept;"
        ),
    );
    let parsed_del = parse_sidecar_str(sc_rel, &del_move, Some(file)).unwrap();
    let rep_del = lint_sidecars(&[parsed_del], Vec::new(), None, &LintOptions::default());
    assert!(rep_del.passed(), "deleted move ctor must pass: {:?}", rep_del.diagnostics);

    // 5. Namespace-named free function (`namespace foo { int foo(int &&); }`) NOT misclassified as ctor!
    let b_ns = sample_bind_json("clang:n1", file, 50, "int (int &&)", false, 0, &["c++23-dev"]);
    let ns_fn = wrap_sidecar(
        "",
        &format!(
            "//@ target foo::foo(int &&)\n\
             //@ bind {b_ns}\n\
             //@ status ready\n\
             //@ requires x >= 0\n\
             //@ ensures result == x\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int contract_n1(int x);"
        ),
    );
    let parsed_ns = parse_sidecar_str(sc_rel, &ns_fn, Some(file)).unwrap();
    let rep_ns = lint_sidecars(&[parsed_ns], Vec::new(), None, &LintOptions::default());
    assert!(rep_ns.passed(), "namespace-named free function must not be treated as ctor: {:?}", rep_ns.diagnostics);

    // 6. Spaced pointer-reference `* &` with trailing `noexcept(expr)` in canonical_signature caught!
    let b_sp = sample_bind_json("clang:p1", file, 60, "void (const char * &) noexcept(is_ok())", false, 5, &["c++23-dev"]);
    let sp_ptr_ref = wrap_sidecar(
        "",
        &format!(
            "//@ target demo::step(const char * &)\n\
             //@ bind {b_sp}\n\
             //@ status ready\n\
             //@ antt stepped(p) -> bool\n\
             //@ requires true\n\
             //@ ensures stepped(p)\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             void contract_p1(type_p p);"
        ),
    );
    let parsed_sp = parse_sidecar_str(sc_rel, &sp_ptr_ref, Some(file)).unwrap();
    let rep_sp = lint_sidecars(&[parsed_sp], Vec::new(), None, &LintOptions::default());
    assert!(
        rep_sp.diagnostics.iter().any(|d| d.rule_id == "hygiene/ptr-ref-modifies-nothing"),
        "expected ptr-ref-modifies-nothing for `* &` + noexcept(expr): {:?}",
        rep_sp.diagnostics
    );
}

#[test]
fn review_cycle1_includes_digit_sep_quote_escape_and_broken_symlink() {
    // 1. C++14 digit separators (`1'000`, `0xFF'FF`) and unclosed quote newline reset
    let cpp = "int a = 1'000;\n#include <demo/one.hh>\nint b = 0xFF'FF;\n#include \"two.hh\"\nconst char* bad = \"unclosed\n#include <demo/three.hh>\n";
    let dirs = parse_include_directives(cpp);
    let targets: Vec<&str> = dirs.iter().map(|d| d.target.as_str()).collect();
    assert_eq!(targets, vec!["demo/one.hh", "two.hh", "demo/three.hh"]);

    // 2. Nested `Quote` fallback `..` escape fails closed!
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/a/b")).unwrap();
    // Relative to `include/a/b`, `../../missing.hh` normalizes to `include/missing.hh` (not found),
    // then fallback against `include_dir = "include"` tries `include/../../missing.hh` -> escapes repo!
    fs::write(
        root.join("include/a/b/c.hh"),
        "#include \"../../missing.hh\"\n",
    )
    .unwrap();
    let err = trace_transitive_includes(root, "include/a/b/c.hh", &["include".to_string()])
        .unwrap_err();
    assert!(err.to_string().contains("escapes"), "err={err}");

    // 3. Broken symlink under `include/` fails closed in `scan_repository`!
    #[cfg(unix)]
    {
        symlink("/nonexistent/dangling/target", root.join("include/a/dangling_link")).unwrap();
        let err_broken = scan_repository(root, &ScanOptions::default()).unwrap_err();
        assert!(
            err_broken.to_string().contains("broken") || err_broken.to_string().contains("symlink"),
            "err={err_broken}"
        );
    }
}

#[test]
fn review_cycle1_scaffold_utf8_injection_nonregular_source_and_crlf() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::write(root.join("include/demo/u.hh"), "int f();\n").unwrap();

    // 1. Multi-byte UTF-8 and C++ injection IDs produce safe ASCII stubs without panicking!
    let inv_utf8 = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "a".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [{
            "id": "c++23-dev",
            "status": "inventoried",
            "input_fingerprint": "b".repeat(64),
            "functions": [
                {
                    "id": "clang:日本語🔥🚀",
                    "qualified_name": "demo::utf8_fn",
                    "canonical_signature": "int ()",
                    "kind": "FunctionDecl",
                    "result_type": "int",
                    "contexts": [],
                    "parameters": [],
                    "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                    "template_context": [],
                    "template_parameters": [],
                    "owner": { "file": "include/demo/u.hh", "line": 1, "column": 1, "offset": 0 },
                    "ownership": "definition",
                    "source_fingerprint": "c".repeat(64),
                    "dependency_fingerprint": "d".repeat(64)
                },
                {
                    "id": "clang:foo(); evil(); //",
                    "qualified_name": "demo::inj_fn",
                    "canonical_signature": "int ()",
                    "kind": "FunctionDecl",
                    "result_type": "int",
                    "contexts": [],
                    "parameters": [],
                    "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                    "template_context": [],
                    "template_parameters": [],
                    "owner": { "file": "include/demo/u.hh", "line": 2, "column": 1, "offset": 10 },
                    "ownership": "definition",
                    "source_fingerprint": "c".repeat(64),
                    "dependency_fingerprint": "d".repeat(64)
                }
            ],
            "types": [{
                "id": "🔥; struct hacked;",
                "cpp": "demo::T",
                "location": { "file": "include/demo/u.hh", "line": 1, "column": 1, "offset": 0 }
            }]
        }]
    });
    let rep = scaffold_from_inventory_value(root, &inv_utf8, &ScaffoldOptions::default()).unwrap();
    assert_eq!(rep.added_targets, 2);
    assert_eq!(rep.added_types, 1);
    let generated = fs::read_to_string(root.join("include/demo/u.hh.contracts.hpp")).unwrap();
    let cpp_lines: Vec<&str> = generated
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with('#'))
        .collect();
    assert!(
        cpp_lines.iter().all(|l| l.matches(';').count() <= 1 && !l.contains("//")),
        "C++ stub lines must each be a single injection-free declaration: {cpp_lines:?}"
    );
    assert!(cpp_lines.contains(&"struct record_structhacked;"));
    assert!(cpp_lines.contains(&"int contract_fooevil();"));
    assert!(cpp_lines.iter().any(|l| l.starts_with("int contract_") && l.ends_with("();")));

    // 2. CRLF sidecar merges new symbolic type alias cleanly inside namespace!
    let crlf_hdr = root.join("include/demo/crlf.hh");
    fs::write(&crlf_hdr, "struct Box {}; void a(); void b(Box);\n").unwrap();
    let bind_a = sample_bind_json("clang:aaaa", "include/demo/crlf.hh", 1, "void ()", false, 0, &["c++23-dev"]);
    let crlf_sidecar = format!(
        "// Adjacent source contract declarations.\r\n#pragma once\r\nnamespace cpp_contract_sidecars {{\r\n\r\n//@ target demo::a()\r\n//@ bind {bind_a}\r\n//@ status ready\r\n//@ antt a_done() -> bool\r\n//@ requires true\r\n//@ ensures a_done()\r\n//@ throws false\r\n//@ modifies nothing\r\nvoid contract_aaaa();\r\n}}\r\n"
    );
    let crlf_sc_path = root.join("include/demo/crlf.hh.contracts.hpp");
    fs::write(&crlf_sc_path, &crlf_sidecar).unwrap();

    let inv_crlf = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "d".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [{
            "id": "c++23-dev",
            "status": "inventoried",
            "input_fingerprint": "b".repeat(64),
            "functions": [{
                "id": "clang:bbbb",
                "qualified_name": "demo::b",
                "canonical_signature": "void (Box)",
                "kind": "FunctionDecl",
                "result_type": "void",
                "contexts": [],
                "parameters": [{ "name": "box", "type": "Box", "canonical_type": "Box" }],
                "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                "template_context": [],
                "template_parameters": [],
                "owner": { "file": "include/demo/crlf.hh", "line": 1, "column": 25, "offset": 24 },
                "ownership": "definition",
                "source_fingerprint": "c".repeat(64),
                "dependency_fingerprint": "d".repeat(64)
            }]
        }]
    });
    let rep_crlf = scaffold_from_inventory_value(root, &inv_crlf, &ScaffoldOptions::default()).unwrap();
    assert_eq!(rep_crlf.updated_files, vec!["include/demo/crlf.hh.contracts.hpp"]);
    assert_eq!(rep_crlf.preserved_ready_targets, 1);
    let merged_crlf = fs::read_to_string(&crlf_sc_path).unwrap();
    let ns_pos = merged_crlf.find("namespace cpp_contract_sidecars {").unwrap();
    let alias_pos = merged_crlf.find("// symbolic C++ type: Box").unwrap();
    assert!(alias_pos > ns_pos, "alias must be inserted inside namespace, got:\n{merged_crlf}");

    // 3. Directory at adjacent source path fails closed!
    fs::create_dir_all(root.join("include/demo/is_a_dir")).unwrap();
    let inv_dir = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "a".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [{
            "id": "c++23-dev",
            "status": "inventoried",
            "input_fingerprint": "b".repeat(64),
            "functions": [{
                "id": "clang:dir1",
                "qualified_name": "demo::bad",
                "canonical_signature": "void ()",
                "kind": "FunctionDecl",
                "result_type": "void",
                "contexts": [],
                "parameters": [],
                "qualifiers": { "const": false, "static": false, "exception_specification": 0, "ref": "none" },
                "template_context": [],
                "template_parameters": [],
                "owner": { "file": "include/demo/is_a_dir", "line": 1, "column": 1, "offset": 0 },
                "ownership": "definition",
                "source_fingerprint": "c".repeat(64),
                "dependency_fingerprint": "d".repeat(64)
            }]
        }]
    });
    let err_dir = scaffold_from_inventory_value(root, &inv_dir, &ScaffoldOptions::default()).unwrap_err();
    assert!(
        err_dir.to_string().contains("not a regular file"),
        "err={err_dir}"
    );
}

#[test]
fn qualified_name_preserves_anonymous_namespace_and_nested_lambdas() {
    use contracts_sidecar::qualified_name_from_selector;
    assert_eq!(
        qualified_name_from_selector("(anonymous)::malloc(unsigned long) noexcept"),
        "(anonymous)::malloc"
    );
    assert_eq!(
        qualified_name_from_selector(
            "(anonymous)::operator delete(void *, std::align_val_t, const std::nothrow_t &) noexcept"
        ),
        "(anonymous)::operator delete"
    );
    assert_eq!(
        qualified_name_from_selector(
            "seastar::foo(int)::(lambda at include/seastar/core/gate.hh:358:62)::operator()(int) const"
        ),
        "seastar::foo(int)::(lambda at include/seastar/core/gate.hh:358:62)::operator()"
    );
    assert_eq!(
        qualified_name_from_selector("seastar::gate::try_enter() noexcept"),
        "seastar::gate::try_enter"
    );
}

#[test]
fn scoped_lint_uses_owner_predicates_without_counting_the_header() {
    use contracts_sidecar::{discover_lint_inputs, lint_with_context, ParsedSidecarOutcome};
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for path in ["include/demo/gate.hh", "src/demo/gate.cc"] {
        fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
        fs::write(root.join(path), "").unwrap();
    }
    let header = wrap_sidecar("", r#"//@ type {"cpp":"demo::gate","id":"abcd1234abcd1234abcd1234","location":{"column":7,"file":"include/demo/gate.hh","line":10,"offset":20}}
//@ antt gate_valid(self) -> bool
//@ invariant gate_valid(self)
struct record_abcd1234abcd1234abcd;"#);
    let bind = sample_bind_json(
        &format!("clang:{}", "1".repeat(64)), "src/demo/gate.cc", 4,
        "int () const noexcept", true, 4, &["c++23-dev"],
    );
    let body = wrap_sidecar(
        "// symbolic C++ type: demo::gate\nstruct type_0123456789abcdef;",
        &format!("//@ target demo::gate::count() const noexcept
//@ bind {bind}
//@ status ready
//@ requires gate_valid(self)
//@ ensures result >= 0
//@ throws false
//@ modifies nothing
int contract_11111111111111111111(const type_0123456789abcdef& self) noexcept;"),
    );
    fs::write(root.join("src/demo/gate.cc.contracts.hpp"), body).unwrap();
    let scan = ScanOptions {
        paths: vec!["src/demo/gate.cc".into()],
        source_roots: vec!["include".into(), "src".into()],
        ..ScanOptions::default()
    };
    let check = |definition: &str| {
        fs::write(root.join("include/demo/gate.hh.contracts.hpp"), definition).unwrap();
        let (mut files, context) = discover_lint_inputs(root, &scan).unwrap();
        assert!(context.iter().all(|sc| sc.target_blocks.capacity() == 0));
        assert_eq!(files.len(), 1);
        let ParsedSidecarOutcome::Parsed(sc) = files.remove(0) else { panic!("invalid fixture") };
        let report = lint_with_context(&[sc], &context, vec![], None, &LintOptions::default());
        assert_eq!((report.files_checked, report.targets_checked), (1, 1));
        report
    };
    let extra = sample_bind_json(
        "clang:bb",
        "include/demo/gate.hh",
        1,
        "int ()",
        false,
        0,
        &["dev"],
    );
    let mixed = format!(
        "{header}\n//@ target f()\n//@ bind {extra}\n//@ status pending\nint contract_bb();"
    );
    let good = check(&mixed);
    assert!(!check(&mixed.replace("status pending", "status invalid")).passed());
    assert!(good.passed(), "{:?}", good.diagnostics);
    for bad in [
        header.replace("demo::gate", "demo::other"),
        header.replace("gate_valid(self)", "gate_valid(self, x)"),
        header.replace("//@ antt gate_valid(self) -> bool", ""),
    ] {
        assert!(!check(&bad).passed());
    }
}

#[test]
fn repeated_scans_reuse_only_identical_inputs_and_preserve_error_order() {
    use contracts_sidecar::scanner::{scan_files, ScanCache};
    use std::sync::Arc;

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let opts = ScanOptions::default();
    let cache = ScanCache::default();
    let scan = || cache.scan_files(root, &opts);
    fs::create_dir(root.join("include")).unwrap();
    let a = root.join("include/a.hh.contracts.hpp");
    let b = root.join("include/b.hh.contracts.hpp");
    for name in ["a", "b"] {
        fs::write(root.join(format!("include/{name}.hh")), "").unwrap();
    }
    fs::write(&a, "// A\n").unwrap();
    let first = scan().unwrap();
    assert!(Arc::ptr_eq(&first, &scan().unwrap()));

    // The same text at a different path has a different expected source.
    fs::rename(&a, &b).unwrap();
    assert_eq!(scan().unwrap()[0].source_relpath, "include/b.hh");
    fs::rename(&b, &a).unwrap();
    fs::write(&a, "// B\n").unwrap();
    assert_ne!(first[0].sha256, scan().unwrap()[0].sha256);
    fs::write(&a, "// A\n").unwrap();
    fs::write(&b, "// A\n").unwrap();
    assert_eq!(scan().unwrap().len(), 2);
    fs::remove_file(&b).unwrap();
    assert!(Arc::ptr_eq(&first, &scan().unwrap()));

    fs::write(&a, "//@ target missing()\n").unwrap();
    for bad in [b"//@ target missing()\n".as_slice(), &[0xff]] {
        fs::write(&b, bad).unwrap();
        assert_eq!(
            scan().unwrap_err().to_string(),
            scan_files(root, &opts).unwrap_err().to_string()
        );
    }
    fs::remove_file(&b).unwrap();
    fs::write(&a, "// A\n").unwrap();
    fs::remove_file(root.join("include/a.hh")).unwrap();
    assert!(scan().unwrap_err().is_integrity_error());
}

#[test]
fn summary_scan_preserves_full_report_and_first_syntax_error() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let opts = ScanOptions::default();
    for (name, status) in [("z", "pending"), ("a", "pending"), ("m", "ready")] {
        let file = format!("include/demo/{name}.hh");
        fs::create_dir_all(root.join("include/demo")).unwrap();
        fs::write(root.join(&file), format!("int {name}();\n")).unwrap();
        let bind = sample_bind_json(
            &format!("clang:{name}"), &file, 1, "int ()", false, 0,
            &["c++23-dev", "c++26-dev"],
        );
        fs::write(
            root.join(format!("{file}.contracts.hpp")),
            wrap_sidecar("", &format!("//@ target {name}()\n//@ bind {bind}\n//@ status {status}\nint contract_{name}();")),
        ).unwrap();
    }
    let summary = scan_repository(root, &opts).unwrap();
    assert_eq!(summary, contracts_sidecar::scan_and_parse(root, &opts).unwrap().1);
    assert_eq!((summary.pending, summary.ready, summary.total_targets), (2, 1, 3));
    let inventory = json!({
        "sidecar_files": summary.sidecar_files,
        "sidecars_with_targets": summary.sidecars_with_targets,
        "type_blocks": summary.type_blocks,
        "total_targets": summary.total_targets,
        "ready": summary.ready,
        "pending": summary.pending,
        "proved": 0,
        "proof_status": ProofStatus::Unproved,
        "bound_profiles": summary.bound_profiles,
        "subsystems": summary.subsystems,
        "pending_targets": summary.pending_targets,
    });
    assert_eq!(
        summary.inventory_sha256,
        contracts_schema::canonical_json_sha256(&inventory).unwrap()
    );
    assert_eq!(summary.pending_targets[0].target_id, "clang:a");
    assert_eq!(summary.pending_targets[1].target_id, "clang:z");
    for name in ["z", "a"] {
        fs::write(
            root.join(format!("include/demo/{name}.hh.contracts.hpp")),
            "//@ target missing()\n",
        ).unwrap();
    }
    let error = scan_repository(root, &opts).unwrap_err();
    assert_eq!(error.to_string(), contracts_sidecar::scan_and_parse(root, &opts).unwrap_err().to_string());
    assert!(matches!(error, SidecarError::Parse { file, .. } if file == "include/demo/a.hh.contracts.hpp"));
}

#[test]
fn lint_predicates_use_the_visible_type_prefix_and_most_local_declaration() {
    let bind = sample_bind_json("clang:aa", "a.hh", 1, "int ()", false, 0, &["dev"]);
    let body = format!(
        r#"//@ type {{"cpp":"A","id":"a","location":{{"column":1,"file":"a.hh","line":1,"offset":0}}}}
//@ invariant previous() && later()
//@ antt previous() -> bool
struct A;

//@ type {{"cpp":"B","id":"b","location":{{"column":1,"file":"a.hh","line":2,"offset":5}}}}
//@ invariant previous() && later()
//@ model later() -> bool = true
//@ antt shared() -> bool
struct B;

//@ target A::read()
//@ bind {bind}
//@ status pending
//@ antt local(x) -> bool
//@ model local(x,y) -> bool = true
//@ requires later() && shared() && local(x)
int contract_aa();"#
    );
    let parsed = parse_sidecar_str("a.hh.contracts.hpp", &body, Some("a.hh")).unwrap();
    let owner = [("shared".into(), 1), ("local".into(), 1)].into();
    let diags = contracts_sidecar::lint_sidecar(
        &parsed,
        &[("A".into(), owner)].into(),
        None,
        &LintOptions::default(),
    );
    assert_eq!(diags.len(), 3, "{diags:?}");
    assert_eq!(diags[0].target_id.as_deref(), Some("a"));
    assert!(diags[0].message.contains("later/0"));
    assert!(diags[1].message.contains("shared` declared with arity 1"));
    assert!(diags[2].message.contains("local` declared with arity 2"));
}

#[test]
fn parser_and_lint_validate_c3_progress_clauses_fail_closed() {
    use contracts_sidecar::{ClauseKind, ContractClause, ProgressClauseSpec};

    let bind = sample_bind_json(
        "clang:9999999999999999999999999999999999999999999999999999999999999999",
        "src/core/smp.cc",
        101,
        "void () noexcept",
        false,
        4,
        &["c++23-dev"],
    );

    let make_doc = |progress_line: &str| {
        wrap_sidecar(
            "",
            &format!(
                "//@ target demo::smp::join_all() noexcept\n\
                 //@ bind {bind}\n\
                 //@ status ready\n\
                 //@ antt threads_joinable() -> bool\n\
                 //@ antt threads_joined() -> bool\n\
                 //@ requires threads_joinable()\n\
                 //@ ensures threads_joined()\n\
                 //@ modifies global_threads\n\
                 {progress_line}\n\
                 //@ throws false\n\
                 void contract_99999999999999999999() noexcept;"
            ),
        )
    };

    // 1. Valid single-premise C-3 progress clause
    let ok_single = parse_sidecar_str(
        "src/core/smp.cc.contracts.hpp",
        &make_doc("//@ progress assumes(peer_eventually_signals_or_drops) eventually(thread_joined)"),
        Some("src/core/smp.cc"),
    )
    .unwrap();
    let tgt = &ok_single.target_blocks[0];
    assert_eq!(tgt.progress_clauses().len(), 1);
    assert_eq!(tgt.progress_clauses()[0].kind, ClauseKind::Progress);
    assert_eq!(
        tgt.parsed_progress_clauses().unwrap(),
        vec![ProgressClauseSpec {
            assumes: vec!["peer_eventually_signals_or_drops".into()],
            eventually: "thread_joined".into(),
        }]
    );
    let lint_ok = lint_sidecars(
        std::slice::from_ref(&ok_single),
        Vec::new(),
        None,
        &LintOptions::default(),
    );
    assert!(lint_ok.passed(), "{:?}", lint_ok.diagnostics);

    // 2. Valid multi-premise C-3 progress clause (with optional comma between assumes and eventually)
    let ok_multi = parse_sidecar_str(
        "src/core/smp.cc.contracts.hpp",
        &make_doc("//@ progress assumes(runnable_eventually_polled, peer_eventually_signals_or_drops), eventually(barrier_released)"),
        Some("src/core/smp.cc"),
    )
    .unwrap();
    assert_eq!(
        ok_multi.target_blocks[0].parsed_progress_clauses().unwrap(),
        vec![ProgressClauseSpec {
            assumes: vec![
                "runnable_eventually_polled".into(),
                "peer_eventually_signals_or_drops".into(),
            ],
            eventually: "barrier_released".into(),
        }]
    );

    // 3. Reject unknown premises, empty assumes, empty eventually, tautologies, duplicates, and malformed syntax
    for bad in [
        "//@ progress",
        "//@ progress assumes() eventually(thread_joined)",
        "//@ progress assumes(peer_eventually_signals_or_drops) eventually()",
        "//@ progress assumes(fair_poll) eventually(thread_joined)",
        "//@ progress assumes(true) eventually(thread_joined)",
        "//@ progress assumes(peer_eventually_signals_or_drops) eventually(true)",
        "//@ progress assumes(peer_eventually_signals_or_drops) eventually(false)",
        "//@ progress assumes(peer_eventually_signals_or_drops, peer_eventually_signals_or_drops) eventually(thread_joined)",
        "//@ progress assumes(peer_eventually_signals_or_drops, ) eventually(thread_joined)",
        "//@ progress assumes(peer_eventually_signals_or_drops)",
        "//@ progress eventually(thread_joined)",
        "//@ progress assumes(peer_eventually_signals_or_drops) eventually(two words)",
        "//@ progress assumes(peer_eventually_signals_or_drops) eventually(thread_joined) trailing",
    ] {
        let res = parse_sidecar_str(
            "src/core/smp.cc.contracts.hpp",
            &make_doc(bad),
            Some("src/core/smp.cc"),
        );
        assert!(res.is_err(), "expected parser rejection for `{bad}`");
    }

    // 4. Reject //@ progress on //@ type blocks
    let bad_type = wrap_sidecar(
        "",
        "//@ type {\"cpp\": \"demo::smp\", \"id\": \"abcd1234abcd1234abcd1234\", \"location\": {\"column\": 1, \"file\": \"src/core/smp.cc\", \"line\": 10, \"offset\": 10}}\n\
         //@ progress assumes(peer_eventually_signals_or_drops) eventually(thread_joined)\n\
         struct record_abcd1234abcd1234abcd;",
    );
    assert!(parse_sidecar_str(
        "src/core/smp.cc.contracts.hpp",
        &bad_type,
        Some("src/core/smp.cc"),
    )
    .is_err());

    // 5. Lint also rejects programmatically constructed invalid ClauseKind::Progress fail-closed
    let mut mutated = ok_single.clone();
    mutated.target_blocks[0].clauses.push(ContractClause {
        kind: ClauseKind::Progress,
        text: "assumes(unknown_fairness) eventually(done)".into(),
        line: 99,
    });
    let rep = lint_sidecars(&[mutated], Vec::new(), None, &LintOptions::default());
    assert!(!rep.passed());
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/invalid-progress-clause" && d.severity == LintSeverity::Error));
}

#[test]
fn parse_lint_inputs_from_discovered_reuses_discovery_and_fails_on_missing() {
    use contracts_sidecar::{
        discover_lint_inputs, discover_sidecars, lint_with_context,
        parse_lint_inputs_from_discovered, ParsedSidecarOutcome,
    };
    use std::collections::BTreeSet;

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for path in ["include/demo/gate.hh", "src/demo/gate.cc"] {
        fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
        fs::write(root.join(path), "").unwrap();
    }
    let header = wrap_sidecar(
        "",
        r#"//@ type {"cpp":"demo::gate","id":"abcd1234abcd1234abcd1234","location":{"column":7,"file":"include/demo/gate.hh","line":10,"offset":20}}
//@ antt gate_valid(self) -> bool
//@ invariant gate_valid(self)
struct record_abcd1234abcd1234abcd;"#,
    );
    let bind = sample_bind_json(
        &format!("clang:{}", "2".repeat(64)),
        "src/demo/gate.cc",
        4,
        "int () const noexcept",
        true,
        4,
        &["c++23-dev"],
    );
    let body = wrap_sidecar(
        "// symbolic C++ type: demo::gate\nstruct type_0123456789abcdef;",
        &format!(
            "//@ target demo::gate::count() const noexcept\n\
             //@ bind {bind}\n\
             //@ status ready\n\
             //@ requires gate_valid(self)\n\
             //@ ensures result >= 0\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int contract_11111111111111111111(const type_0123456789abcdef& self) noexcept;"
        ),
    );
    fs::write(root.join("include/demo/gate.hh.contracts.hpp"), header).unwrap();
    fs::write(root.join("src/demo/gate.cc.contracts.hpp"), body).unwrap();

    let full_scan = ScanOptions {
        source_roots: vec!["include".into(), "src".into()],
        ..ScanOptions::default()
    };
    let discovered = discover_sidecars(root, &full_scan).unwrap();
    let selected: BTreeSet<String> = ["src/demo/gate.cc.contracts.hpp".to_string()]
        .into_iter()
        .collect();

    let (mut outcomes_fast, context_fast) =
        parse_lint_inputs_from_discovered(&discovered, &selected).unwrap();
    let (mut outcomes_walk, context_walk) = discover_lint_inputs(
        root,
        &ScanOptions {
            paths: vec!["src/demo/gate.cc.contracts.hpp".into()],
            ..full_scan
        },
    )
    .unwrap();

    assert_eq!(outcomes_fast.len(), 1);
    assert_eq!(outcomes_walk.len(), 1);
    assert_eq!(context_fast.len(), context_walk.len());
    assert_eq!(context_fast[0].relpath, context_walk[0].relpath);
    assert!(context_fast[0].target_blocks.is_empty());

    let ParsedSidecarOutcome::Parsed(sc_fast) = outcomes_fast.remove(0) else {
        panic!("expected parsed sidecar");
    };
    let ParsedSidecarOutcome::Parsed(sc_walk) = outcomes_walk.remove(0) else {
        panic!("expected parsed sidecar");
    };
    let rep_fast = lint_with_context(&[sc_fast], &context_fast, vec![], None, &LintOptions::default());
    let rep_walk = lint_with_context(&[sc_walk], &context_walk, vec![], None, &LintOptions::default());
    assert_eq!(rep_fast, rep_walk);
    assert!(rep_fast.passed());

    // Fail closed if a requested sidecar is missing from the pre-discovered list.
    let missing: BTreeSet<String> = ["src/demo/absent.cc.contracts.hpp".to_string()]
        .into_iter()
        .collect();
    assert!(parse_lint_inputs_from_discovered(&discovered, &missing).is_err());
}

#[test]
fn parses_valid_provenance_values_rejects_invalid_and_summarizes_independent_ratio() {
    use contracts_sidecar::{summarize_spec_richness, ClauseKind, SpecProvenance};

    let make_block = |id: &str, name: &str, prov_line: &str, extra_clause: &str| {
        format!(
            "//@ target demo::{name}()\n\
             //@ bind {{\"canonical_signature\": \"int ()\", \"id\": \"{id}\", \"owner\": {{\"column\": 1, \"file\": \"src/demo.cc\", \"line\": 10, \"offset\": 10}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 0, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": []}}\n\
             //@ status ready\n\
             {prov_line}\
             //@ requires true\n\
             //@ ensures result == self._v\n\
             {extra_clause}\
             //@ throws false\n\
             //@ modifies nothing\n\
             int c_{name}(const struct T& self);\n"
        )
    };

    // 1. All 4 valid provenance values parse cleanly and summarize independent_spec_ratio.
    let body = format!(
        "{}\n{}\n{}\n{}\n{}",
        make_block("clang:p1", "f_inferred", "//@ provenance inferred\n", ""),
        make_block("clang:p2", "f_independent", "//@ provenance independent\n", ""),
        make_block("clang:p3", "f_rfc", "//@ provenance rfc\n", ""),
        make_block(
            "clang:p4",
            "f_bug",
            "//@ provenance bug-regression\n",
            "//@ ensures_on_throw self._v == old(self._v)\n",
        ),
        make_block("clang:p5", "f_unspec", "", ""),
    );
    let doc = wrap_sidecar("", &body);
    let parsed =
        parse_sidecar_str("src/demo.cc.contracts.hpp", &doc, Some("src/demo.cc")).unwrap();
    assert_eq!(parsed.target_blocks.len(), 5);
    assert_eq!(parsed.target_blocks[0].provenance, Some(SpecProvenance::Inferred));
    assert_eq!(parsed.target_blocks[1].provenance, Some(SpecProvenance::Independent));
    assert_eq!(parsed.target_blocks[2].provenance, Some(SpecProvenance::Rfc));
    assert_eq!(parsed.target_blocks[3].provenance, Some(SpecProvenance::BugRegression));
    assert_eq!(parsed.target_blocks[4].provenance, None);
    assert_eq!(parsed.target_blocks[3].ensures_on_throw().len(), 1);
    assert_eq!(
        parsed.target_blocks[3].ensures_on_throw()[0].kind,
        ClauseKind::EnsuresOnThrow
    );

    let richness = summarize_spec_richness(std::slice::from_ref(&parsed));
    assert_eq!(richness.total_targets, 5);
    assert_eq!(richness.provenance.inferred, 1);
    assert_eq!(richness.provenance.independent, 1);
    assert_eq!(richness.provenance.rfc, 1);
    assert_eq!(richness.provenance.bug_regression, 1);
    assert_eq!(richness.provenance.unspecified, 1);
    assert_eq!(richness.provenance.independent_count(), 3);
    assert!((richness.independent_spec_ratio() - 0.6).abs() < 1e-9);

    // Valid sidecar lints cleanly.
    let rep = lint_sidecars(&[parsed], Vec::new(), None, &LintOptions::default());
    assert!(rep.passed(), "unexpected lint diagnostics: {:?}", rep.diagnostics);

    // 2. Invalid, empty, and duplicate //@ provenance fail closed!
    for bad in [
        "//@ provenance unknown\n",
        "//@ provenance ai-generated\n",
        "//@ provenance\n",
        "//@ provenance independent\n//@ provenance rfc\n",
    ] {
        let bad_doc = wrap_sidecar("", &make_block("clang:bad", "f_bad", bad, ""));
        assert!(
            parse_sidecar_str("src/demo.cc.contracts.hpp", &bad_doc, Some("src/demo.cc")).is_err(),
            "expected fail-closed parser rejection for `{bad}`"
        );
    }

    // 3. //@ provenance and //@ ensures_on_throw are forbidden on //@ type blocks!
    for bad_dir in [
        "//@ provenance independent",
        "//@ ensures_on_throw self._v == old(self._v)",
    ] {
        let bad_type = wrap_sidecar(
            "",
            &format!(
                "//@ type {{\"cpp\": \"demo::T\", \"id\": \"abcd1234abcd1234abcd1234\", \"location\": {{\"column\": 1, \"file\": \"src/demo.cc\", \"line\": 10, \"offset\": 10}}}}\n\
                 {bad_dir}\n\
                 struct record_abcd1234abcd1234abcd;"
            ),
        );
        assert!(parse_sidecar_str("src/demo.cc.contracts.hpp", &bad_type, Some("src/demo.cc")).is_err());
    }

    // 4. Hygiene linter rejects `result` inside `//@ ensures_on_throw`.
    let bad_eot_doc = wrap_sidecar(
        "",
        &make_block(
            "clang:eot",
            "f_eot",
            "//@ provenance bug-regression\n",
            "//@ ensures_on_throw result == 0\n",
        ),
    );
    let bad_eot =
        parse_sidecar_str("src/demo.cc.contracts.hpp", &bad_eot_doc, Some("src/demo.cc")).unwrap();
    let eot_rep = lint_sidecars(&[bad_eot], Vec::new(), None, &LintOptions::default());
    assert!(!eot_rep.passed());
    assert!(eot_rep
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "hygiene/result-in-ensures-on-throw" && d.severity == LintSeverity::Error));
}
