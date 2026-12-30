use contracts_boundaries::{
    build_compliant_template, diff_registries, evaluate_report, fnmatchcase, load_registry,
    parse_registry_toml, registry_digest, registry_to_toml_string, strip_template_args,
    validate_registry, BoundaryClass, BoundaryError,
};
use serde_json::json;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

fn fixture_seastar_toml_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/seastar-boundaries.toml")
}

const NATIVE_BOUNDARIES_TOML: &str = include_str!("fixtures/native-boundaries.toml");

#[test]
fn seastar_fixture_validates_all_27_entries_and_5_categories_and_roundtrips_toml() {
    let fixture_path = fixture_seastar_toml_path();
    let tmp = TempDir::new().unwrap();
    let (registry, summary) = load_registry(&fixture_path, tmp.path(), false).unwrap();

    assert_eq!(summary.status, "passed");
    assert_eq!(summary.category_count, 5);
    assert_eq!(summary.entry_count, 27);
    assert_eq!(summary.unverified_tcb_count(), 22);
    assert_eq!(summary.specification_premise_count(), 5);
    assert_eq!(registry.entries.len(), 27);
    assert_eq!(registry.unverified_tcb_count(), 22);
    assert_eq!(registry.specification_premise_count(), 5);

    // TOML serialization roundtrips with exact equality & identical digest
    let toml_text = registry_to_toml_string(&registry).unwrap();
    let from_toml = parse_registry_toml(&toml_text).unwrap();
    assert_eq!(registry, from_toml);
    assert_eq!(
        registry_digest(&registry).unwrap(),
        registry_digest(&from_toml).unwrap()
    );

    // Validate compliant templates (both conservative and conditional)
    let conservative = build_compliant_template(&registry, false);
    let eval1 = evaluate_report(&registry, &conservative, tmp.path(), false).unwrap();
    assert!(eval1.passed(), "violations: {:?}", eval1.violations);

    let conditional = build_compliant_template(&registry, true);
    let eval2 = evaluate_report(&registry, &conditional, tmp.path(), false).unwrap();
    assert!(eval2.passed(), "violations: {:?}", eval2.violations);
}

#[test]
fn live_seastar_repo_paths_validate_when_present() {
    let seastar_root = Path::new("/home/dkropachev/.local/state/cpp-contracts-split-P45hOPUE/gate");
    let toml_registry = seastar_root.join("contracts/boundaries.toml");
    if !seastar_root
        .join("include/seastar/core/gate.hh.contracts.hpp")
        .is_file()
        || !toml_registry.is_file()
    {
        // CI outside this host tests all 27 entries via the embedded fixture above.
        return;
    }
    let (registry, summary) = load_registry(&toml_registry, seastar_root, true).unwrap();
    assert_eq!(summary.entry_count, 27);
    assert_eq!(summary.category_count, 5);
    assert_eq!(registry.entries.len(), 27);
}

#[test]
fn native_toml_registry_validates_with_real_source_paths_and_rejects_symlinks() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/tls.cc"), "int tls_init() { return 0; }\n").unwrap();

    let reg_path = root.join("boundaries.toml");
    fs::write(&reg_path, NATIVE_BOUNDARIES_TOML).unwrap();

    let (reg, summary) = load_registry(&reg_path, root, true).unwrap();
    assert_eq!(summary.entry_count, 1);
    assert_eq!(summary.category_count, 5);
    assert_eq!(reg.entries[0].id, "ffi/openssl-tls");

    // Missing source path fails when validate_paths=true
    fs::remove_file(root.join("src/tls.cc")).unwrap();
    let err = load_registry(&reg_path, root, true).unwrap_err();
    assert!(err.violations().iter().any(|v| v.code == "missing_source_path"));

    #[cfg(unix)]
    {
        // Symlinked source file rejected
        let real_src = root.join("real_tls.cc");
        fs::write(&real_src, "int x;\n").unwrap();
        symlink(&real_src, root.join("src/tls.cc")).unwrap();
        let err = load_registry(&reg_path, root, true).unwrap_err();
        assert!(err
            .violations()
            .iter()
            .any(|v| v.code == "symlink_source_path"));

        // Symlinked registry file rejected
        let link_reg = root.join("link_boundaries.toml");
        symlink(&reg_path, &link_reg).unwrap();
        assert!(matches!(
            load_registry(&link_reg, root, false),
            Err(BoundaryError::Schema(
                contracts_schema::SchemaError::SymlinkRejected { .. }
            ))
        ));
    }
}

#[test]
fn adversarial_weakening_flags_and_promotions_fail_closed() {
    // Unknown weakening flags fail at parse time due to deny_unknown_fields
    for flag in [
        "enforced = false",
        "weakened = true",
        "active = false",
        "required = false",
        "waived = true",
        "unknown_key = 123",
    ] {
        let mutated = NATIVE_BOUNDARIES_TOML.replace(
            "forbidden_verdicts = [\"proved\"]",
            &format!("forbidden_verdicts = [\"proved\"]\n{flag}"),
        );
        assert!(
            parse_registry_toml(&mutated).is_err(),
            "expected parse failure for injected flag: {flag}"
        );
    }

    // Promoting allowed_verdicts to include "proved" fails closed
    let promoted = NATIVE_BOUNDARIES_TOML.replace(
        "allowed_verdicts = [\"conditional\", \"unsupported\"]",
        "allowed_verdicts = [\"proved\", \"conditional\"]",
    );
    let reg = parse_registry_toml(&promoted).unwrap();
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "proved_in_allowed_verdicts"));

    // Removing "proved" from forbidden_verdicts fails closed
    let unforbidden = NATIVE_BOUNDARIES_TOML.replace(
        "forbidden_verdicts = [\"proved\"]",
        "forbidden_verdicts = [\"violated\"]",
    );
    let reg = parse_registry_toml(&unforbidden).unwrap();
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "proved_not_forbidden"));

    // progress_policy.discharged_by_safety = true fails closed
    let bad_progress = NATIVE_BOUNDARIES_TOML.replace(
        "discharged_by_safety = false",
        "discharged_by_safety = true",
    );
    let reg = parse_registry_toml(&bad_progress).unwrap();
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "progress_discharged_by_safety_in_registry"));

    // Annotation readiness status in allowed_verdicts fails closed
    let conflated = NATIVE_BOUNDARIES_TOML.replace(
        "allowed_verdicts = [\"conditional\", \"unsupported\"]",
        "allowed_verdicts = [\"ready\"]",
    );
    let reg = parse_registry_toml(&conflated).unwrap();
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "annotation_status_in_allowed_verdicts"));

    // Traversal path and non-normalized interior `.` path in source fail closed
    for bad_src in ["../tls.cc", "src/./tls.cc", "C:tls.cc"] {
        let mutated =
            NATIVE_BOUNDARIES_TOML.replace("path = \"src/tls.cc\"", &format!("path = \"{bad_src}\""));
        let reg = parse_registry_toml(&mutated).unwrap();
        let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
        assert!(
            err.violations()
                .iter()
                .any(|v| v.code == "invalid_source_path"),
            "expected invalid_source_path for {bad_src:?}"
        );
    }

    // Unknown custom registry kind fails closed
    let bad_kind =
        NATIVE_BOUNDARIES_TOML.replace("kind = \"boundary-registry\"", "kind = \"custom-weak\"");
    let reg = parse_registry_toml(&bad_kind).unwrap();
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "invalid_registry_kind"));
}

#[test]
fn report_audit_rejects_unconditional_proved_missing_assumptions_weakening_and_progress_conflation()
{
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/tls.cc"), "int tls_init() { return 0; }\n").unwrap();

    let reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();

    // 1. Overall verdict 'proved' rejected
    let mut report = build_compliant_template(&reg, true);
    report["overall_verdict"] = json!("proved");
    let eval = evaluate_report(&reg, &report, root, true).unwrap();
    assert!(!eval.passed());
    assert!(eval
        .violations
        .iter()
        .any(|v| v.code == "unconditional_overall_proved"));

    // 2. Target matching whole-file source or regex claiming 'proved' rejected
    let mut report = build_compliant_template(&reg, true);
    report["targets"] = json!([
        {
            "target": "demo::tls::handshake<int, std::vector<char>>",
            "file": "src/tls.cc",
            "verdict": "proved"
        },
        {
            "target": "demo::ssl_connect",
            "verdict": "conditional",
            "assumptions": [
                {
                    "id": "openssl_abi_contract",
                    "category": "external_ffi_abi",
                    "description": "weakened",
                    "enforced": false
                }
            ],
            "progress": {
                "outcome": "unproved",
                "discharged_by_safety": true
            }
        }
    ]);
    let eval = evaluate_report(&reg, &report, root, true).unwrap();
    assert!(!eval.passed());
    let codes: Vec<&str> = eval.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"forbidden_verdict"), "codes={codes:?}");
    assert!(codes.contains(&"weakened_assumption"), "codes={codes:?}");
    assert!(
        codes.contains(&"progress_discharged_by_safety"),
        "codes={codes:?}"
    );

    // 3. Dropped boundary rejected
    let mut report = build_compliant_template(&reg, false);
    report["boundaries"] = json!([]);
    let eval = evaluate_report(&reg, &report, root, true).unwrap();
    assert!(!eval.passed());
    assert!(eval.violations.iter().any(|v| v.code == "dropped_boundary"));
}

#[test]
fn diff_registries_detects_all_regressions_and_allows_tightening() {
    let base = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();

    // Identical passes
    let diff = diff_registries(&base, &base);
    assert!(diff.passed());

    // Tightening (removing conditional from allowed_verdicts + adding a new source) passes
    let mut tightened = base.clone();
    tightened.entries[0].allowed_verdicts = vec!["unsupported".into()];
    tightened.entries[0].forbidden_verdicts.push("conditional".into());
    let diff = diff_registries(&base, &tightened);
    assert!(diff.passed(), "unexpected regressions: {:?}", diff.regressions);

    // Dropped boundary fails
    let mut dropped = base.clone();
    dropped.entries.clear();
    let diff = diff_registries(&base, &dropped);
    assert!(!diff.passed());
    assert!(diff.regressions.iter().any(|r| r.code == "dropped_boundary"));

    // Hollowed source / narrowed whole-file -> symbol-scoped fails
    let mut narrowed = base.clone();
    narrowed.entries[0].sources[0].scope = "symbol-scoped".into();
    let diff = diff_registries(&base, &narrowed);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "narrowed_source_scope"));

    // Hollowed target_patterns fails
    let mut hollowed_pat = base.clone();
    hollowed_pat.entries[0].target_patterns.pop();
    let diff = diff_registries(&base, &hollowed_pat);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "hollowed_target_patterns"));

    // Hollowed required_assumptions fails
    let mut hollowed_a = base.clone();
    hollowed_a.entries[0].required_assumptions.clear();
    let diff = diff_registries(&base, &hollowed_a);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "hollowed_required_assumptions"));

    // Loosened allowed_verdicts fails
    let mut loosened = tightened.clone();
    loosened.entries[0].allowed_verdicts.push("conditional".into());
    let diff = diff_registries(&tightened, &loosened);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "loosened_allowed_verdicts"));

    // Weakened progress_policy fails
    let mut weak_prog = base.clone();
    weak_prog.entries[0]
        .progress_policy
        .requires_separate_progress_premises = false;
    let diff = diff_registries(&base, &weak_prog);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "weakened_progress_policy"));

    // Registry kind downgrade fails (e.g. seastar-boundary-registry -> boundary-registry)
    let mut kind_changed = base.clone();
    kind_changed.kind = "seastar-boundary-registry".into();
    let diff = diff_registries(&kind_changed, &base);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "changed_registry_kind"));

    // Changing a real source from generated=false to generated=true fails
    let mut gen_weakened = base.clone();
    gen_weakened.entries[0].sources[0].generated = true;
    gen_weakened.entries[0].sources[0].generator = Some("fake".into());
    gen_weakened.entries[0].sources[0].generator_source = Some("src/tls.cc".into());
    let diff = diff_registries(&base, &gen_weakened);
    assert!(!diff.passed());
    assert!(diff
        .regressions
        .iter()
        .any(|r| r.code == "weakened_source_generated_flag"));
}

#[test]
fn template_stripping_and_fnmatch_preserve_cpp_operators_and_nested_templates() {
    assert_eq!(
        strip_template_args("seastar::future<int, std::vector<char>>::then"),
        "seastar::future::then"
    );
    assert_eq!(
        strip_template_args("seastar::operator<<"),
        "seastar::operator<<"
    );
    assert_eq!(
        strip_template_args("seastar::operator<=>"),
        "seastar::operator<=>"
    );
    assert_eq!(
        strip_template_args("ns::foo<(1 < 2), decltype([](int x) -> int { return x; })>::bar"),
        "ns::foo::bar"
    );
    assert!(fnmatchcase("seastar::net::tls::wrap", "seastar::net::tls::*"));
    assert!(!fnmatchcase("seastar::core::gate", "seastar::net::tls::*"));
    assert!(fnmatchcase("abc1", "abc[0-9]"));
    assert!(!fnmatchcase("abcz", "abc[0-9]"));
    assert!(fnmatchcase("abcz", "abc[!0-9]"));
}

#[test]
fn seastar_toml_rejects_unknown_weakening_field_and_json_extension() {
    let raw = fs::read_to_string(fixture_seastar_toml_path()).unwrap();
    let mutated = format!("{raw}\nweakened = true\n");
    assert!(parse_registry_toml(&mutated).is_err());

    // Roundtrip to TOML string works cleanly
    let valid = parse_registry_toml(&raw).unwrap();
    let toml_out = registry_to_toml_string(&valid).unwrap();
    assert!(toml_out.contains("seastar-boundary-registry"));

    // Legacy .json extension is rejected fail-closed
    let tmp = TempDir::new().unwrap();
    let json_path = tmp.path().join("legacy.json");
    fs::write(&json_path, "{}").unwrap();
    assert!(load_registry(&json_path, tmp.path(), false).is_err());
}

#[test]
fn prepared_registry_reuses_patterns_and_preserves_case_and_source_rules() {
    let dir = TempDir::new().unwrap();
    let registry = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let matcher = contracts_boundaries::BoundaryMatcher::new(&registry);
    for (name, expected) in [
        ("::DEMO :: TLS<int> :: send", true),
        ("demo::ssl_handshake", true),
        ("demo::SSL_handshake", false),
        ("ffi/OPENSSL-tls", true),
        ("demo::other", false),
    ] {
        let hits = matcher.match_target(&[name.into()], &[], None, dir.path());
        assert_eq!(!hits.is_empty(), expected, "{name}");
    }
    let files = ["src/tls.cc".into()];
    assert_eq!(matcher.match_target(&[], &files, None, dir.path()).len(), 1);
    let all = matcher.match_target(
        &["demo::tls::send".into()],
        &files,
        Some("ffi/openssl-tls"),
        dir.path(),
    );
    assert_eq!(all.len(), 1);
}

#[test]
fn candidate_and_glob_fast_paths_keep_raw_and_unicode_matches() {
    use contracts_boundaries::matcher::{entry_matches_target_name, target_name_candidates};
    assert_eq!(target_name_candidates("  naïve  "), ["naïve"]);
    assert_eq!(
        target_name_candidates(":: x :: y<int>"),
        [":: x :: y<int>", "x::y<int>", "x::y"]
    );
    let mut entry = parse_registry_toml(NATIVE_BOUNDARIES_TOML)
        .unwrap()
        .entries
        .remove(0);
    for (pattern, name, expected) in [
        ("[!A]", "a", true), // Raw match only.
        ("[A-C]", "b", true),
        ("[a-c]", "B", true),
        ("İ*", "i\u{307}x", true),
        ("i\u{307}*", "İx", true),
        ("*[!a-z]", "lower", false),
        ("re:^UPPER$", "upper", false),
    ] {
        entry.target_patterns = vec![pattern.into()];
        assert_eq!(
            entry_matches_target_name(&entry, name),
            expected,
            "{pattern} / {name}"
        );
    }
}

#[test]
fn whole_file_hits_keep_explicit_priority_registry_order_and_live_resolution() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let mut second = reg.entries[0].clone();
    second.id = "ffi/second".into();
    let mut symbol = second.clone();
    symbol.id = "ffi/symbol".into();
    symbol.sources[0].scope = "symbol-scoped".into();
    let mut explicit = symbol.clone();
    explicit.id = "ffi/z".into();
    reg.entries.extend([second, symbol, explicit]);
    let matcher = contracts_boundaries::BoundaryMatcher::new(&reg);
    let names = ["ffi/second".into()];
    let files = ["src/tls.cc".into(), "../bad".into(), "./src/tls.cc".into()];
    let hits = matcher.match_target(&names, &files, Some("ffi/z"), root);
    assert_eq!(
        hits,
        contracts_boundaries::match_target_boundaries(&reg, &names, &files, Some("ffi/z"), root)
    );
    assert_eq!(
        hits.iter().map(|e| e.id.as_str()).collect::<Vec<_>>(),
        ["ffi/z", "ffi/openssl-tls", "ffi/second"]
    );
    #[cfg(unix)]
    {
        fs::create_dir(root.join("src")).unwrap();
        fs::write(root.join("src/tls.cc"), "").unwrap();
        let alias = root.join("alias");
        symlink("src/tls.cc", &alias).unwrap();
        let files = ["alias".into()];
        assert_eq!(matcher.match_target(&[], &files, None, root).len(), 2);
        fs::remove_file(alias).unwrap();
        assert!(matcher.match_target(&[], &files, None, root).is_empty());
    }
}

#[test]
fn prepared_audit_revalidates_registry_and_checks_file_aliases_even_for_symbol_scope() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let source = &mut reg.entries[0].sources[0];
    source.generated = true;
    source.path = "gen/result.cc".into();
    source.generator = Some("build".into());
    source.generator_source = Some("build.cc".into());
    source.scope = "symbol-scoped".into();
    fs::write(root.join("build.cc"), "").unwrap();
    let matcher = contracts_boundaries::BoundaryMatcher::new(&reg);
    let mut report = build_compliant_template(&reg, false);
    report["targets"] = json!([
        {"file":"build/gen/result.cc","source_file":"gen/result.cc","verdict":"proved"},
        {"file":"../escape","verdict":"proved"}
    ]);
    let eval = matcher.evaluate_report(&report, root, true).unwrap();
    assert_eq!(eval, evaluate_report(&reg, &report, root, false).unwrap());
    assert_eq!(eval.registry_sha256, registry_digest(&reg).unwrap());
    assert_eq!(eval.violations.len(), 1);
    assert_eq!(eval.violations[0].code, "invalid_target_source_path");

    let mut whole_file = reg.clone();
    whole_file.entries[0].sources[0].scope = "whole-file".into();
    let files = ["build/gen/result.cc".into(), "gen/result.cc".into()];
    let hits = contracts_boundaries::match_target_boundaries(&whole_file, &[], &files, None, root);
    assert_eq!(hits, [&whole_file.entries[0]]);
    let prepared = contracts_boundaries::BoundaryMatcher::new(&whole_file);
    assert_eq!(hits, prepared.match_target(&[], &files, None, root));

    fs::remove_file(root.join("build.cc")).unwrap();
    let err = matcher
        .evaluate_report(&json!(null), root, true)
        .unwrap_err();
    assert_eq!(err.violations()[0].code, "missing_source_path");
    reg.entries[0].target_patterns.push("re:[".into());
    let empty = build_compliant_template(&reg, true);
    let err = evaluate_report(&reg, &empty, root, false).unwrap_err();
    assert_eq!(err.violations()[0].code, "invalid_target_patterns");
}

#[test]
fn conditional_targets_keep_per_boundary_assumption_errors_in_order() {
    let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let mut second = reg.entries[0].clone();
    second.id = "ffi/second".into();
    second.required_assumptions[0].id = "second".into();
    reg.entries.push(second);
    let mut report = build_compliant_template(&reg, true);
    let first = &report["boundaries"][0]["assumptions"][0];
    let second = &report["boundaries"][1]["assumptions"][0];
    let progress = &report["progress"];
    report["targets"] = json!([
        {"target":"demo::tls::a","verdict":"conditional","assumptions":[second],"progress":progress},
        {"target":"demo::tls::b","verdict":"conditional","assumptions":[first],"progress":progress},
        {"target":"demo::tls::c","verdict":"conditional","assumptions":[null,first,{"id":"openssl_abi_contract"}],"progress":progress}
    ]);
    let eval = evaluate_report(&reg, &report, Path::new("."), false).unwrap();
    let errors: Vec<_> = eval
        .violations
        .iter()
        .map(|v| {
            (
                v.target.as_deref().unwrap(),
                v.boundary_id.as_deref().unwrap(),
                v.code.as_str(),
            )
        })
        .collect();
    assert_eq!(
        errors,
        [
            (
                "demo::tls::a",
                "ffi/openssl-tls",
                "missing_required_assumption"
            ),
            ("demo::tls::b", "ffi/second", "missing_required_assumption"),
            (
                "demo::tls::c",
                "ffi/openssl-tls",
                "invalid_assumption_entry"
            ),
            (
                "demo::tls::c",
                "ffi/openssl-tls",
                "duplicate_reported_assumption"
            ),
            ("demo::tls::c", "ffi/openssl-tls", "weakened_assumption"),
            ("demo::tls::c", "ffi/openssl-tls", "weakened_assumption"),
            ("demo::tls::c", "ffi/second", "invalid_assumption_entry"),
            (
                "demo::tls::c",
                "ffi/second",
                "duplicate_reported_assumption"
            ),
            ("demo::tls::c", "ffi/second", "missing_required_assumption"),
        ]
    );
}

#[test]
fn order_checks_skip_invalid_values_and_keep_duplicate_diagnostics() {
    let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let mut invalid = reg.entries[0].clone();
    invalid.id = "!".into();
    let mut earlier = invalid.clone();
    earlier.id = "ffi/earlier".into();
    reg.entries.extend([invalid, earlier.clone(), earlier]);
    let sources = &mut reg.entries[0].sources;
    let mut source = sources[0].clone();
    source.path = "../bad".into();
    sources.push(source.clone());
    source.path = "a.cc".into();
    sources.extend([source.clone(), source]);
    let err = validate_registry(&reg, Path::new("."), false).unwrap_err();
    let codes: Vec<_> = err.violations().iter().map(|v| v.code.as_str()).collect();
    assert_eq!(
        codes,
        [
            "invalid_source_path",
            "duplicate_source_path",
            "unsorted_sources",
            "invalid_entry_id",
            "duplicate_entry_id",
            "unsorted_entries"
        ]
    );
}

#[test]
fn overlapping_files_match_once_and_keep_late_hits() {
    let tmp = TempDir::new().unwrap();
    let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let mut shared = reg.entries[0].clone();
    let mut other = shared.clone();
    other.id = "ffi/z".into();
    other.sources[0].path = "z.cc".into();
    let files = ["a.cc", "b.cc", "c.cc", "z.cc", "a.cc", "b.cc"].map(String::from);
    shared.sources = files[..3]
        .iter()
        .map(|file| {
            let mut source = shared.sources[0].clone();
            source.path.clone_from(file);
            source
        })
        .collect();
    reg.entries = (0..8)
        .map(|i| {
            let mut entry = shared.clone();
            entry.id = format!("ffi/{i}");
            entry
        })
        .collect();
    reg.entries.push(other);
    let matcher = contracts_boundaries::BoundaryMatcher::new(&reg);
    // Scan every source once, then skip early indexed positions by ID and name.
    assert!(matcher
        .match_target(&[], &["unlisted.cc".into()], None, tmp.path())
        .is_empty());
    let first = matcher.match_target(&[], &files[..1], None, tmp.path());
    assert_eq!(first.len(), 8);
    let indexed = matcher.match_target(&["ffi/1".into()], &files[..1], Some("ffi/0"), tmp.path());
    assert_eq!(indexed, first);
    let hits = matcher.match_target(&[], &files, None, tmp.path());
    assert_eq!(hits, reg.entries.iter().collect::<Vec<_>>());
    assert_eq!(
        matcher
            .match_target(&[], &files[..3], None, tmp.path())
            .len(),
        8
    );
}

#[test]
fn declaration_verdicts_validate_on_boundaries_and_forbid_unregistered_or_unconditional_proved() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/tls.cc"), "extern \"C\" int ssl_init();\n").unwrap();

    let reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();

    // 1. Positive: non-callable, interface-contract, and #219-backed assumed-boundary pass audit.
    let mut ok_report = build_compliant_template(&reg, true);
    ok_report["unconditional_proved"] = json!(false);
    ok_report["targets"] = json!([
        {
            "target": "demo::tls::session::session",
            "file": "src/tls.cc",
            "verdict": "non-callable"
        },
        {
            "target": "demo::tls::iface::handshake",
            "file": "src/tls.cc",
            "verdict": "interface-contract"
        },
        {
            "target": "demo::ssl_init",
            "file": "src/tls.cc",
            "verdict": "assumed-boundary",
            "assumptions": [
                {
                    "id": "openssl_abi_contract",
                    "category": "external_ffi_abi",
                    "description": "OpenSSL obeys documented buffer bounds and error codes."
                }
            ],
            "progress": {
                "outcome": "unproved",
                "discharged_by_safety": false,
                "premises": ["peer network liveness"]
            }
        }
    ]);
    let eval_ok = evaluate_report(&reg, &ok_report, root, true).unwrap();
    assert!(eval_ok.passed(), "violations: {:?}", eval_ok.violations);

    // 2. Negative: assumed-boundary without required assumptions fails closed.
    let mut missing_assump = build_compliant_template(&reg, true);
    missing_assump["targets"] = json!([
        {
            "target": "demo::ssl_init",
            "file": "src/tls.cc",
            "verdict": "assumed-boundary",
            "assumptions": []
        }
    ]);
    let eval_miss = evaluate_report(&reg, &missing_assump, root, true).unwrap();
    assert!(!eval_miss.passed());
    assert!(eval_miss
        .violations
        .iter()
        .any(|v| v.code == "missing_required_assumption"));

    // 3. Negative: unregistered target claiming assumed-boundary fails closed.
    let mut unreg = build_compliant_template(&reg, true);
    unreg["targets"] = json!([
        {
            "target": "demo::unrelated_extern",
            "verdict": "assumed-boundary"
        }
    ]);
    let eval_unreg = evaluate_report(&reg, &unreg, root, true).unwrap();
    assert!(!eval_unreg.passed());
    assert!(eval_unreg
        .violations
        .iter()
        .any(|v| v.code == "unregistered_assumed_boundary"));

    // 4. Negative: unconditional_proved=true fails closed under #219 boundaries / assumed-boundary.
    let mut bad_uncond = ok_report.clone();
    bad_uncond["unconditional_proved"] = json!(true);
    let eval_uncond = evaluate_report(&reg, &bad_uncond, root, true).unwrap();
    assert!(!eval_uncond.passed());
    assert!(eval_uncond
        .violations
        .iter()
        .any(|v| v.code == "unconditional_proved_forbidden"));

    // 5. Negative: ordinary_clang_seastar_executable still forbids all declaration verdicts.
    let (seastar_reg, _) = load_registry(&fixture_seastar_toml_path(), root, false).unwrap();
    let mut bad_clang = build_compliant_template(&seastar_reg, true);
    bad_clang["targets"] = json!([
        {
            "target": "ordinary_clang_seastar_executable",
            "verdict": "assumed-boundary"
        },
        {
            "target": "ordinary_clang_seastar_executable",
            "verdict": "non-callable"
        }
    ]);
    let eval_clang = evaluate_report(&seastar_reg, &bad_clang, root, false).unwrap();
    assert!(!eval_clang.passed());
    assert!(eval_clang
        .violations
        .iter()
        .any(|v| v.code == "disallowed_verdict"));
}

#[test]
fn boundary_class_validation_audit_and_diff_fail_closed() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    // 1. Explicit boundary_class on Seastar fixture (22 unverified-tcb, 5 specification-premise)
    //    validates, round-trips TOML, and passes diff against implicit base with 0 regressions.
    let (base_seastar, base_summary) =
        load_registry(&fixture_seastar_toml_path(), root, false).unwrap();
    assert_eq!(base_summary.unverified_tcb_count, 22);
    assert_eq!(base_summary.specification_premise_count, 5);

    let mut tagged = base_seastar.clone();
    for entry in &mut tagged.entries {
        entry.boundary_class = Some(BoundaryClass::default_for_kind(&entry.boundary_kind));
    }
    let tagged_toml = registry_to_toml_string(&tagged).unwrap();
    let reparsed = parse_registry_toml(&tagged_toml).unwrap();
    let tagged_summary = validate_registry(&reparsed, root, false).unwrap();
    assert_eq!(tagged_summary.unverified_tcb_count(), 22);
    assert_eq!(tagged_summary.specification_premise_count(), 5);
    let no_reg_diff = diff_registries(&base_seastar, &reparsed);
    assert!(
        no_reg_diff.passed(),
        "explicit tagging matching defaults must not regress: {:?}",
        no_reg_diff.regressions
    );

    // 2. Negative: classifying non-impossible boundary kinds as `specification-premise` fails closed.
    for kind in [
        "external-trusted-component",
        "unverified-toolchain",
        "generated-code-boundary",
        "unexamined-configuration-dimension",
    ] {
        let mut reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
        reg.entries[0].boundary_kind = kind.to_string();
        reg.entries[0].boundary_class = Some(BoundaryClass::SpecificationPremise);
        let err = validate_registry(&reg, root, false).unwrap_err();
        assert!(
            err.violations()
                .iter()
                .any(|v| v.code == "invalid_boundary_class"),
            "kind {kind} should reject specification-premise: {:?}",
            err.violations()
        );
    }

    // 3. Negative: unknown boundary_class value fails at parse time.
    let bad_class_toml = NATIVE_BOUNDARIES_TOML.replace(
        "boundary_kind = \"external-trusted-component\"",
        "boundary_kind = \"external-trusted-component\"\nboundary_class = \"trusted-magic\"",
    );
    assert!(parse_registry_toml(&bad_class_toml).is_err());

    // 4. Positive: conservative override (`impossible-unconditional-guarantee` -> `unverified-tcb`) validates,
    //    and downgrading it back (`unverified-tcb` -> `specification-premise`) fails closed in `diff_registries`.
    let mut base_strict = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    base_strict.entries[0].boundary_kind = "impossible-unconditional-guarantee".to_string();
    base_strict.entries[0].boundary_class = Some(BoundaryClass::UnverifiedTcb);
    let strict_sum = validate_registry(&base_strict, root, false).unwrap();
    assert_eq!(strict_sum.unverified_tcb_count(), 1);
    assert_eq!(strict_sum.specification_premise_count(), 0);

    let mut head_downgraded = base_strict.clone();
    head_downgraded.entries[0].boundary_class = Some(BoundaryClass::SpecificationPremise);
    let down_sum = validate_registry(&head_downgraded, root, false).unwrap();
    assert_eq!(down_sum.unverified_tcb_count(), 0);
    assert_eq!(down_sum.specification_premise_count(), 1);

    let diff_down = diff_registries(&base_strict, &head_downgraded);
    assert!(!diff_down.passed());
    assert!(diff_down
        .regressions
        .iter()
        .any(|r| r.code == "downgraded_boundary_class"));

    // Upgrading specification-premise -> unverified-tcb is tightening and MUST pass diff.
    let diff_up = diff_registries(&head_downgraded, &base_strict);
    assert!(diff_up.passed(), "tightening failed: {:?}", diff_up.regressions);

    // 5. Negative: report audit rejects mismatched boundary_class in report.boundaries.
    let reg = parse_registry_toml(NATIVE_BOUNDARIES_TOML).unwrap();
    let mut bad_class_report = build_compliant_template(&reg, true);
    assert_eq!(
        bad_class_report["boundaries"][0]["boundary_class"],
        json!("unverified-tcb")
    );
    bad_class_report["boundaries"][0]["boundary_class"] = json!("specification-premise");
    let eval = evaluate_report(&reg, &bad_class_report, root, false).unwrap();
    assert!(!eval.passed());
    assert_eq!(eval.unverified_tcb_count(), 1);
    assert_eq!(eval.specification_premise_count(), 0);
    assert!(eval
        .violations
        .iter()
        .any(|v| v.code == "mismatched_boundary_class"));
}
