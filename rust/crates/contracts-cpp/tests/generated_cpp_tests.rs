//! Generic unit & integration tests for WS-1 (`#594`):
//! - `[[generated_sources]]` config loading & dual-SHA resolution
//! - Dual-SHA incremental cache key invalidation (`generator_input_sha256` + `generated_output_sha256`)
//! - Real Clang AST + CFG FSM pointer-bounds & termination verification (positive + negative controls)
//! - Fail-closed replay rejection when either generator input OR generated C++ output is tampered with.
//!
//! Uses strictly generic synthetic C++ fixtures (no target-repository files).

use contracts_cpp::{
    build_generated_cache_key, replay_profile_report, resolve_generated_sources,
    run_generated_verification, CppProjectConfig, GeneratedSourceSpec,
};
use contracts_incremental::{CacheKeyInputs, ProofScope};
use contracts_schema::sha256_bytes;
use std::fs;
use std::path::Path;

const SYNTHETIC_CONTRACTS_TOML: &str = r#"schema_version = 1

[project]
name = "demo-gen"
language = "cpp"
source_roots = ["include", "src"]
exclude_prefixes = ["build"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned"
lock_file = "contracts/verifier.rev"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = false

[profiles."c++23-dev"]
std = "c++23"
mode = "dev"
target_triple = "x86_64-unknown-linux-gnu"

[progress]
discharged_by_safety = false
"#;

const SYNTHETIC_BOUNDARIES_TOML: &str = r#"schema_version = 1
kind = "boundary-registry"
repository = "demo/gen"

[scope]
declared_profiles = ["c++23-dev"]
policy_statement = "Synthetic generated C++ verifier test registry."

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler boundary"
description = "Ordinary optimizing compiler boundary."

[[entries]]
id = "compiler/unchecked-codegen"
category = "compiler_and_toolchain"
title = "Ordinary C++ compiler codegen"
boundary_kind = "unverified-toolchain"
target_patterns = ["demo::*"]
rationale = "Ordinary optimizing compiler codegen requires M2 preservation evidence."
strongest_achievable_guarantee = "Conditional on checked M2 LLVM IR + ELF64 preservation."
issues = ["dkropachev/cpp-contracts#594"]
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/driver.cc"
generated = false
scope = "whole-file"

[[entries.required_assumptions]]
id = "ordinary_compiler_codegen"
category = "compiler_translation"
description = "Pinned Clang compiles verified C++ to x86-64 ELF64 preserving source semantics."
discharge_path = "Verify via M2 executable preservation."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = false
note = "Codegen safety does not discharge liveness."
"#;

const SYNTHETIC_CPP_PROJECT_TOML: &str = r#"schema_version = 1

[boundaries]
compiler_boundary_id = "compiler/unchecked-codegen"
require_canonical_registry = false

[coverage]
declared_profiles = ["c++23-dev"]

[profile_flags]
common = ["-O1"]
std_flag_prefix = "-std=c++"

[profile_flags.mode_flags]
dev = ["-O1"]

[probes]
primary_namespace_filter = "demo::"

[[probes.generated_build_dirs]]
subdir = "gen/include"
required_files = ["demo/parser.hh"]

[[generated_sources]]
generator = "ragel"
generator_input = "src/parser.rl"
generated_path = "gen/include/demo/parser.hh"
sidecar_path = "contracts/generated/parser.hh.contracts.hpp"
translation_unit_anchor = "src/driver.cc"
"#;

const SYNTHETIC_RL_INPUT: &str = r#"// Synthetic Ragel-style grammar specification
machine hex_token_parser;
main := [0-9a-fA-F]+ '\n';
"#;

const SYNTHETIC_DRIVER_CC: &str = r#"#include <demo/parser.hh>

namespace demo {
char* run_parser(hex_parser& parser, char* p, char* pe, char* eof) {
    parser.init();
    return parser.parse(p, pe, eof);
}
}
"#;

const SYNTHETIC_GOOD_PARSER_HH: &str = r#"#pragma once

namespace demo {
class hex_parser {
public:
    int _fsm_cs = 0;
    bool _done = false;
    bool _failed = false;

    void init() noexcept {
        _fsm_cs = 1;
        _done = false;
        _failed = false;
    }

    char* parse(char* p, char* pe, char* eof) noexcept {
        (void)eof;
        {
            switch (_fsm_cs) {
                case 1: goto st_case_1;
                case 2: goto st_case_2;
                case 0: goto st_case_0;
            }
            p += 1;
            st_case_1:
            if (p == pe)
                goto _out1;
            if (((unsigned char)(*p)) >= 48u && ((unsigned char)(*p)) <= 57u) {
                goto _st2;
            }
            goto _st0;
            _st0:
            st_case_0:
            _failed = true;
            goto _out0;
            _st2:
            p += 1;
            st_case_2:
            if (p == pe)
                goto _out2;
            if (((unsigned char)(*p)) == 10u) {
                _done = true;
                { p += 1; _fsm_cs = 2; goto _out; }
            }
            if (((unsigned char)(*p)) >= 48u && ((unsigned char)(*p)) <= 57u) {
                goto _st2;
            }
            goto _st0;
            _out1: _fsm_cs = 1; goto _out;
            _out2: _fsm_cs = 2; goto _out;
            _out0: _fsm_cs = 0; goto _out;
            _out: {}
        }
        if (!_done) {
            p = nullptr;
        }
        return p;
    }

    bool done() const noexcept {
        return _done;
    }
};
}
"#;

const SYNTHETIC_SIDECAR: &str = r#"#pragma once
namespace cpp_contract_sidecars {

//@ target demo::hex_parser::init()
//@ bind {"canonical_signature":"void () noexcept","id":"clang:1111111111111111111111111111111111111111111111111111111111111111","owner":{"column":10,"file":"gen/include/demo/parser.hh","line":10},"ownership":"definition","profiles":{"c++23-dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ ensures self._fsm_cs == 1 && self._done == false && self._failed == false
//@ throws false
//@ modifies self._fsm_cs, self._done, self._failed
void c_init();

//@ target demo::hex_parser::parse(char*, char*, char*)
//@ bind {"canonical_signature":"char *(char *, char *, char *) noexcept","id":"clang:2222222222222222222222222222222222222222222222222222222222222222","owner":{"column":11,"file":"gen/include/demo/parser.hh","line":16},"ownership":"definition","profiles":{"c++23-dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires p <= pe
//@ ensures result == nullptr || (p <= result && result <= pe)
//@ throws false
//@ modifies self._fsm_cs, self._done, self._failed
char* c_parse(char* p, char* pe, char* eof);

//@ target demo::hex_parser::done()
//@ bind {"canonical_signature":"bool () const noexcept","id":"clang:3333333333333333333333333333333333333333333333333333333333333333","owner":{"column":10,"file":"gen/include/demo/parser.hh","line":60},"ownership":"definition","profiles":{"c++23-dev":{}},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ ensures result == self._done
//@ throws false
//@ modifies nothing
bool c_done();

}
"#;

fn stage_synthetic_repo(repo_root: &Path, build_dir: &Path, parser_hh: &str) {
    fs::create_dir_all(repo_root.join("contracts/generated")).unwrap();
    fs::create_dir_all(repo_root.join("include")).unwrap();
    fs::create_dir_all(repo_root.join("src")).unwrap();
    fs::create_dir_all(build_dir.join("c++23-dev/gen/include/demo")).unwrap();

    fs::write(repo_root.join("contracts.toml"), SYNTHETIC_CONTRACTS_TOML).unwrap();
    fs::write(
        repo_root.join("contracts/verifier.rev"),
        "0123456789abcdef0123456789abcdef01234567\n",
    )
    .unwrap();
    fs::write(
        repo_root.join("contracts/boundaries.toml"),
        SYNTHETIC_BOUNDARIES_TOML,
    )
    .unwrap();
    fs::write(
        repo_root.join("contracts/cpp-project.toml"),
        SYNTHETIC_CPP_PROJECT_TOML,
    )
    .unwrap();
    fs::write(repo_root.join("src/parser.rl"), SYNTHETIC_RL_INPUT).unwrap();
    fs::write(repo_root.join("src/driver.cc"), SYNTHETIC_DRIVER_CC).unwrap();
    fs::write(
        repo_root.join("contracts/generated/parser.hh.contracts.hpp"),
        SYNTHETIC_SIDECAR,
    )
    .unwrap();
    fs::write(
        build_dir.join("c++23-dev/gen/include/demo/parser.hh"),
        parser_hh,
    )
    .unwrap();
}

#[test]
fn dual_sha_resolution_and_cache_keys_fail_closed_on_missing_or_tampered_files() {
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    stage_synthetic_repo(&repo, &build, SYNTHETIC_GOOD_PARSER_HH);

    let project = CppProjectConfig::load(&repo).unwrap();
    assert_eq!(project.generated_sources.len(), 1);
    assert_eq!(
        project.generated_sources[0],
        GeneratedSourceSpec {
            generator: "ragel".into(),
            generator_input: "src/parser.rl".into(),
            generated_path: "gen/include/demo/parser.hh".into(),
            sidecar_path: "contracts/generated/parser.hh.contracts.hpp".into(),
            translation_unit_anchor: Some("src/driver.cc".into()),
        }
    );

    let resolved_1 = resolve_generated_sources(&repo, &project, "c++23-dev", &build).unwrap();
    assert_eq!(resolved_1.len(), 1);
    assert_eq!(
        resolved_1[0].generator_input_sha256,
        sha256_bytes(SYNTHETIC_RL_INPUT.as_bytes())
    );
    assert_eq!(
        resolved_1[0].generated_output_sha256,
        sha256_bytes(SYNTHETIC_GOOD_PARSER_HH.as_bytes())
    );

    let sidecar = contracts_sidecar::parse_sidecar_str(
        "contracts/generated/parser.hh.contracts.hpp",
        SYNTHETIC_SIDECAR,
        Some("gen/include/demo/parser.hh"),
    )
    .unwrap();
    let parse_target = &sidecar.target_blocks[1];
    let dummy_sha = "a".repeat(64);
    let key_1 = build_generated_cache_key(
        &resolved_1[0],
        parse_target,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &[],
        &[],
    )
    .unwrap();
    assert_eq!(
        key_1.inputs().generator_input_sha256.as_deref(),
        Some(resolved_1[0].generator_input_sha256.as_str())
    );
    assert_eq!(
        key_1.inputs().generated_output_sha256.as_deref(),
        Some(resolved_1[0].generated_output_sha256.as_str())
    );

    // 1. Mutating generator_input (.rl) MUST change dual_binding_sha256 AND incremental cache key!
    fs::write(
        repo.join("src/parser.rl"),
        format!("{SYNTHETIC_RL_INPUT}// mutated grammar\n"),
    )
    .unwrap();
    let resolved_mut_rl = resolve_generated_sources(&repo, &project, "c++23-dev", &build).unwrap();
    assert_ne!(
        resolved_mut_rl[0].generator_input_sha256,
        resolved_1[0].generator_input_sha256
    );
    assert_ne!(
        resolved_mut_rl[0].dual_binding_sha256,
        resolved_1[0].dual_binding_sha256
    );
    let key_mut_rl = build_generated_cache_key(
        &resolved_mut_rl[0],
        parse_target,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &[],
        &[],
    )
    .unwrap();
    assert_ne!(key_mut_rl.key(), key_1.key());

    // Restore .rl and mutate generated output (.hh) -> MUST ALSO change dual_binding_sha256 AND cache key!
    fs::write(repo.join("src/parser.rl"), SYNTHETIC_RL_INPUT).unwrap();
    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        format!("{SYNTHETIC_GOOD_PARSER_HH}\n// mutated generated header\n"),
    )
    .unwrap();
    let resolved_mut_hh = resolve_generated_sources(&repo, &project, "c++23-dev", &build).unwrap();
    assert_ne!(
        resolved_mut_hh[0].generated_output_sha256,
        resolved_1[0].generated_output_sha256
    );
    assert_ne!(
        resolved_mut_hh[0].dual_binding_sha256,
        resolved_1[0].dual_binding_sha256
    );
    let key_mut_hh = build_generated_cache_key(
        &resolved_mut_hh[0],
        parse_target,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &dummy_sha,
        &[],
        &[],
    )
    .unwrap();
    assert_ne!(key_mut_hh.key(), key_1.key());

    // Missing generated file MUST fail closed.
    fs::remove_file(build.join("c++23-dev/gen/include/demo/parser.hh")).unwrap();
    assert!(resolve_generated_sources(&repo, &project, "c++23-dev", &build).is_err());

    // Missing generator_input MUST fail closed.
    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        SYNTHETIC_GOOD_PARSER_HH,
    )
    .unwrap();
    fs::remove_file(repo.join("src/parser.rl")).unwrap();
    assert!(resolve_generated_sources(&repo, &project, "c++23-dev", &build).is_err());

    // Half-bound CacheKeyInputs (missing one of the two SHAs) MUST fail closed.
    let half = CacheKeyInputs {
        profile_id: "c++23-dev".into(),
        profile_configuration_fingerprint: dummy_sha.clone(),
        target_id: parse_target.bind.id.clone(),
        qualified_name: parse_target.qualified_name.clone(),
        strategy: "modular".into(),
        proof_scope: ProofScope::Full,
        source_sha256: dummy_sha.clone(),
        sidecar_sha256: dummy_sha.clone(),
        transitive_headers_sha256: dummy_sha.clone(),
        dependency_fingerprint: dummy_sha.clone(),
        boundary_registry_sha256: dummy_sha.clone(),
        toolchain_digest: dummy_sha.clone(),
        theorem_digest: dummy_sha.clone(),
        assumptions: Vec::new(),
        progress_premises: Vec::new(),
        generator_input_sha256: Some(dummy_sha),
        generated_output_sha256: None,
    };
    assert!(half.prepare().is_err());
}

#[test]
fn real_clang_and_dual_kernel_generated_fsm_verification_and_negative_controls() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    let cache = tmp.path().join("cache");
    stage_synthetic_repo(&repo, &build, SYNTHETIC_GOOD_PARSER_HH);

    let runner = contracts_antt::AnTTRunner::discover().unwrap();

    // 1. Cold run: all 3 targets pass L1 + FSM + Progress; `init()` and `done()` have
    //    fully lowered functional clauses (L3 semantic VCs + L4 M2), while `parse()`
    //    honestly fails closed on its unlowered `requires p <= pe` and disjunction `ensures`
    //    clauses (zero silent drops, not cached as discharged).
    let cold = run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
        .unwrap();
    assert_eq!(cold.total_generated_sources, 1);
    assert_eq!(cold.total_verified_targets, 3);
    assert_eq!(cold.total_fsm_verified, 1);
    assert_eq!(cold.total_cache_hits, 0);
    assert_eq!(cold.total_cache_misses, 3);
    assert!(!cold.progress_discharged_by_safety);
    let prof_report = &cold.profiles["c++23-dev"];
    assert_eq!(prof_report["evidence"]["fsm_verified_count"], 1);
    assert_eq!(prof_report["evidence"]["functional_verified_count"], 2);
    assert_eq!(
        prof_report["evidence"]["functional_structural_ast_audit_count"],
        0
    );
    assert_eq!(
        prof_report["evidence"]["functional_semantic_vc_proved_count"],
        2
    );
    assert_eq!(prof_report["evidence"]["functional_unverified_count"], 1);
    assert_eq!(prof_report["evidence"]["unlowered_clause_count"], 2);
    assert_eq!(prof_report["evidence"]["m2_verified_count"], 2);
    assert_eq!(prof_report["progress"]["discharged_by_safety"], false);

    // 2. Warm run (untouched inputs): the 2 fully-discharged targets hit cache; the 1
    //    unverified/unsupported target (`parse`) is NEVER cached as discharged.
    let warm = run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
        .unwrap();
    assert_eq!(warm.total_cache_hits, 2);
    assert_eq!(warm.total_cache_misses, 1);

    // 3. Tamper test A: mutate generator_input (.rl) -> replay fails closed AND cache invalidates!
    let project = CppProjectConfig::load(&repo).unwrap();
    let canonical_repo = repo.canonicalize().unwrap();
    // Intact replay passes first.
    replay_profile_report(
        &canonical_repo,
        &project,
        "c++23-dev",
        Some(&build),
        Some(prof_report),
    )
    .unwrap();
    let reject = |report| {
        assert!(replay_profile_report(
            &canonical_repo,
            &project,
            "c++23-dev",
            Some(&build),
            Some(&report),
        )
        .is_err());
    };
    let mut missing = prof_report.clone();
    missing["antt_functional_receipts"] = serde_json::json!([]);
    reject(missing);
    let mut duplicate = prof_report.clone();
    let first = duplicate["antt_functional_receipts"][0].clone();
    duplicate["antt_functional_receipts"]
        .as_array_mut()
        .unwrap()
        .push(first);
    reject(duplicate);
    let mut wrong_count = prof_report.clone();
    wrong_count["evidence"]["functional_structural_ast_audit_count"] = 1.into();
    reject(wrong_count);
    let mut wrong_strength = prof_report.clone();
    wrong_strength["evidence"]["targets"][0]["theorem_strength"] = "structural-ast-audit".into();
    reject(wrong_strength);
    fs::write(
        repo.join("src/parser.rl"),
        format!("{SYNTHETIC_RL_INPUT}// grammar edited\n"),
    )
    .unwrap();
    assert!(
        replay_profile_report(
            &canonical_repo,
            &project,
            "c++23-dev",
            Some(&build),
            Some(prof_report),
        )
        .is_err(),
        "replay must fail closed when generator_input (.rl) is mutated"
    );
    let after_rl_edit =
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
            .unwrap();
    assert_eq!(after_rl_edit.total_cache_hits, 0);
    assert_eq!(after_rl_edit.total_cache_misses, 3);

    // 4. Tamper test B: mutate generated C++ output (.hh) benignly -> replay fails closed AND cache invalidates!
    let after_rl_report = &after_rl_edit.profiles["c++23-dev"];
    // Both receipts are genuine proofs of the same number of targets with
    // the same strengths. The old one belongs to a different generator input.
    let mut substituted = after_rl_report.clone();
    substituted["antt_functional_receipts"] = prof_report["antt_functional_receipts"].clone();
    reject(substituted);
    let mut substituted = after_rl_report.clone();
    substituted["antt_functional_receipts"] = prof_report["antt_functional_receipts"].clone();
    substituted["evidence"]["targets"] = prof_report["evidence"]["targets"].clone();
    reject(substituted);
    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        format!("{SYNTHETIC_GOOD_PARSER_HH}\n// benign edit\n"),
    )
    .unwrap();
    assert!(
        replay_profile_report(
            &canonical_repo,
            &project,
            "c++23-dev",
            Some(&build),
            Some(after_rl_report),
        )
        .is_err(),
        "replay must fail closed when generated C++ output (.hh) is mutated"
    );
    let after_hh_edit =
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
            .unwrap();
    assert_eq!(after_hh_edit.total_cache_hits, 0);
    assert_eq!(after_hh_edit.total_cache_misses, 3);

    // 5. Negative control 1: remove `if (p == pe) goto _out1;` -> unguarded `*p` FAILS CLOSED!
    let unguarded = SYNTHETIC_GOOD_PARSER_HH.replace(
        "if (p == pe)\n                goto _out1;",
        "/* bounds guard removed! */\n                /* line preserved */",
    );
    fs::write(build.join("c++23-dev/gen/include/demo/parser.hh"), unguarded).unwrap();
    let err_unguarded =
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
            .unwrap_err()
            .to_string();
    assert!(
        err_unguarded.contains("unguarded cursor dereference"),
        "expected unguarded dereference failure, got: {err_unguarded}"
    );

    // 6. Negative control 2: remove `p += 1;` inside `_st2` loop -> non-advancing goto cycle FAILS CLOSED!
    let non_terminating = SYNTHETIC_GOOD_PARSER_HH.replace(
        "_st2:\n            p += 1;",
        "_st2:\n            /* p += 1 removed! */",
    );
    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        non_terminating,
    )
    .unwrap();
    let err_non_term =
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
            .unwrap_err()
            .to_string();
    assert!(
        err_non_term.contains("non-advancing goto cycle"),
        "expected non-advancing cycle failure, got: {err_non_term}"
    );

    // 7. Negative control 3: change `p += 1;` to `p += 2;` -> unsafe stride FAILS CLOSED!
    let bad_stride = SYNTHETIC_GOOD_PARSER_HH.replace(
        "_st2:\n            p += 1;",
        "_st2:\n            p += 2;",
    );
    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        bad_stride,
    )
    .unwrap();
    let err_stride =
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache))
            .unwrap_err()
            .to_string();
    assert!(
        err_stride.contains("unsafe non-unit cursor stride"),
        "expected unsafe stride failure, got: {err_stride}"
    );
}

#[test]
fn generated_batch_cache_refreshes_when_one_units_dependencies_change() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    let cache = tmp.path().join("cache");
    stage_synthetic_repo(&repo, &build, SYNTHETIC_GOOD_PARSER_HH);
    // Keep one discharged target per TU. Only the second TU depends on extra.hh.
    let first = SYNTHETIC_SIDECAR
        .split("//@ target demo::hex_parser::parse")
        .next()
        .unwrap();
    fs::write(
        repo.join("contracts/generated/parser.hh.contracts.hpp"),
        format!("{first}}}\n"),
    )
    .unwrap();
    let second = format!("{first}}}\n")
        .replace("hex_parser", "alt_parser")
        .replace("c_init()", "c_alt_init()")
        .replace("demo/parser.hh", "demo/alt.hh")
        .replace(&"1".repeat(64), &"4".repeat(64));
    fs::write(
        repo.join("contracts/generated/alt.hh.contracts.hpp"),
        second,
    )
    .unwrap();
    fs::write(
        build.join("c++23-dev/gen/include/demo/alt.hh"),
        SYNTHETIC_GOOD_PARSER_HH.replace("hex_parser", "alt_parser"),
    )
    .unwrap();
    fs::write(repo.join("src/alt.rl"), SYNTHETIC_RL_INPUT).unwrap();
    fs::write(
        repo.join("src/alt.cc"),
        format!(
            "#include \"extra.hh\"\n{}",
            SYNTHETIC_DRIVER_CC
                .replace("parser.hh", "alt.hh")
                .replace("hex_parser", "alt_parser")
        ),
    )
    .unwrap();
    fs::write(repo.join("src/extra.hh"), "// first revision\n").unwrap();
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        format!(
            r#"{SYNTHETIC_CPP_PROJECT_TOML}
[[generated_sources]]
generator = "ragel"
generator_input = "src/alt.rl"
generated_path = "gen/include/demo/alt.hh"
sidecar_path = "contracts/generated/alt.hh.contracts.hpp"
translation_unit_anchor = "src/alt.cc"
"#
        ),
    )
    .unwrap();

    let runner = contracts_antt::AnTTRunner::discover().unwrap();
    let run = || {
        run_generated_verification(&repo, &runner, &build, Some("c++23-dev"), Some(&cache)).unwrap()
    };
    let cold = run();
    assert_eq!(cold.total_cache_misses, 2);
    let warm = run();
    assert_eq!(warm.total_cache_hits, 2);
    let profile = "c++23-dev";
    assert_eq!(
        warm.profiles[profile]["antt_functional_receipts"],
        cold.profiles[profile]["antt_functional_receipts"]
    );
    let project = CppProjectConfig::load(&repo).unwrap();
    replay_profile_report(
        &repo,
        &project,
        profile,
        Some(&build),
        Some(&warm.profiles[profile]),
    )
    .unwrap();
    fs::write(repo.join("src/extra.hh"), "// second revision\n").unwrap();
    let refreshed = run();
    assert_eq!(refreshed.total_cache_misses, 2);
    let old = &cold.profiles[profile]["evidence"]["targets"];
    let new = &refreshed.profiles[profile]["evidence"]["targets"];
    let keys: Vec<_> = old
        .as_array()
        .unwrap()
        .iter()
        .zip(new.as_array().unwrap())
        .map(|(a, b)| a["proof_input_key"] == b["proof_input_key"])
        .collect();
    assert_eq!(keys.iter().filter(|same| **same).count(), 1);
    assert_eq!(run().total_cache_hits, 2);
}

#[test]
fn generated_replay_binds_flags_and_reports_checked_counterexamples() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    let cache = tmp.path().join("cache");
    stage_synthetic_repo(&repo, &build, SYNTHETIC_GOOD_PARSER_HH);
    let runner = contracts_antt::AnTTRunner::discover().unwrap();
    let profile = "c++23-dev";
    let run =
        || run_generated_verification(&repo, &runner, &build, Some(profile), Some(&cache)).unwrap();
    let first = run();
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        SYNTHETIC_CPP_PROJECT_TOML.replace(
            r#"common = ["-O1"]"#,
            r#"common = ["-O1", "-DNEW_PROFILE=1"]"#,
        ),
    )
    .unwrap();
    let second = run();
    let project = CppProjectConfig::load(&repo).unwrap();
    let mut changed = second.profiles[profile].clone();
    changed["antt_functional_receipts"] =
        first.profiles[profile]["antt_functional_receipts"].clone();
    changed["evidence"]["targets"] = first.profiles[profile]["evidence"]["targets"].clone();
    let error = replay_profile_report(&repo, &project, profile, Some(&build), Some(&changed))
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("functional batch identity mismatch"),
        "{error}"
    );

    fs::write(
        build.join("c++23-dev/gen/include/demo/parser.hh"),
        SYNTHETIC_GOOD_PARSER_HH.replace("_fsm_cs = 1;", "_fsm_cs = 2;"),
    )
    .unwrap();
    let refuted = run();
    assert_eq!(refuted.total_functional_refutations, 1);
    let report = &refuted.profiles[profile];
    assert_eq!(report["status"], "violated");
    let evidence = &report["evidence"];
    assert_eq!(evidence["functional_verified_count"], 1);
    let target = &evidence["targets"][0];
    assert_eq!(target["outcome"], "violated");
    assert_eq!(target["cache_hit"], false);
    assert!(target["theorem_strength"].is_null());
    let model = &evidence["counterexamples"][target["target_id"].as_str().unwrap()];
    assert!(model["vc_id"].is_string());
    assert!(model["violated_clause"].is_string());
    assert_eq!(
        evidence["unverified_functional_targets"][0]["proof_status"],
        "violated"
    );
    let replay = |saved| replay_profile_report(&repo, &project, profile, Some(&build), Some(saved));
    replay(report).unwrap();

    let id = target["target_id"].as_str().unwrap();
    let mut rewritten = report.clone();
    rewritten["evidence"]["counterexamples"][id]["violated_clause"] = "result == 0".into();
    assert!(replay(&rewritten).is_err());

    // Keep every recorded total internally consistent while downgrading a
    // real violation to unsupported. Only fresh source evaluation can tell.
    let mut omitted = report.clone();
    omitted["status"] = "conditional".into();
    let saved = &mut omitted["evidence"];
    saved["counterexamples"] = serde_json::json!({});
    saved["functional_refuted_count"] = 0.into();
    saved["targets"][0]["outcome"] = "unsupported".into();
    saved["targets"][0]["functional_diagnostic"] = "unsupported".into();
    saved["unverified_functional_targets"][0]["proof_status"] = "unsupported".into();
    saved["unverified_functional_targets"][0]["diagnostic"] = "unsupported".into();
    assert!(replay(&omitted).is_err());

    let mut omitted = report.clone();
    omitted["status"] = "conditional".into();
    let saved = &mut omitted["evidence"];
    saved["counterexamples"] = serde_json::json!({});
    saved["functional_refuted_count"] = 0.into();
    saved["unverified_functional_targets"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    saved["functional_unverified_count"] = 1.into();
    saved["targets"][0]["outcome"] = "unproved".into();
    saved["targets"][0]["functional_diagnostic"] = serde_json::Value::Null;
    assert!(replay(&omitted).is_err());

    let mut altered_proof = report.clone();
    altered_proof["antt_functional_receipts"][0]["obligations"][0]["other_proof"] =
        "unbound".into();
    assert!(replay(&altered_proof).is_err());

    let mut wrong_contract = report.clone();
    wrong_contract["evidence"]["targets"][0]["contract_sha256"] = "b".repeat(64).into();
    assert!(replay(&wrong_contract).is_err());
}

#[test]
fn streamed_abi_guards_only_block_dependent_declarations() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    stage_synthetic_repo(
        &repo,
        &build,
        &SYNTHETIC_GOOD_PARSER_HH.replace("_fsm_cs = 1;", "_fsm_cs = static_cast<char>(1);"),
    );
    fs::write(
        repo.join("contracts/cpp-project.toml"),
        SYNTHETIC_CPP_PROJECT_TOML.replace(
            r#"common = ["-O1"]"#,
            r#"common = ["-O1", "-funsigned-char"]"#,
        ),
    )
    .unwrap();
    let runner = contracts_antt::AnTTRunner::discover().unwrap();
    let profile = "c++23-dev";
    let result = run_generated_verification(&repo, &runner, &build, Some(profile), None).unwrap();
    let report = &result.profiles[profile];
    let targets = &report["evidence"]["targets"];
    assert_ne!(targets[0]["theorem_strength"], "semantic-vc-proved");
    assert_eq!(targets[2]["theorem_strength"], "semantic-vc-proved");
    assert!(report.to_string().contains("ABI-dependent type"));
}

#[test]
fn generated_anchor_uses_the_profile_command_and_replays_its_digest() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let build = tmp.path().join("build");
    let cache = tmp.path().join("cache");
    let profile = "c++23-dev";
    let dir = build.join(profile);
    stage_synthetic_repo(&repo, &build, SYNTHETIC_GOOD_PARSER_HH);
    let driver = repo.join("src/driver.cc");
    fs::write(
        &driver,
        format!(
            "#ifndef FROM_DATABASE\n#error Missing database define\n#endif\n{SYNTHETIC_DRIVER_CC}"
        ),
    )
    .unwrap();
    let db = dir.join("compile_commands.json");
    let command = |value| {
        serde_json::json!({
            "directory": dir,
            "file": driver,
            "arguments": ["clang++", format!("-DFROM_DATABASE={value}"), "-I", dir.join("gen/include"), "-c", driver],
        })
    };
    let write = |entries| fs::write(&db, serde_json::to_vec(&entries).unwrap()).unwrap();
    let runner = contracts_antt::AnTTRunner::discover().unwrap();
    let run = || run_generated_verification(&repo, &runner, &build, Some(profile), Some(&cache));
    write(vec![command(1)]);
    let first = run().unwrap();
    let report = &first.profiles[profile];
    assert_eq!(report["evidence"]["functional_semantic_vc_proved_count"], 2);
    assert_eq!(
        report["evidence"]["compile_commands_sha256"],
        sha256_bytes(&fs::read(&db).unwrap())
    );
    let project = CppProjectConfig::load(&repo).unwrap();
    let replay = || replay_profile_report(&repo, &project, profile, Some(&build), Some(report));
    replay().unwrap();
    write(vec![command(2)]);
    assert!(replay().is_err());
    assert_eq!(run().unwrap().total_cache_hits, 0);

    write(vec![command(1), command(2)]);
    assert!(run()
        .unwrap_err()
        .to_string()
        .contains("ambiguous generated compilation command"));
    let other = repo.join("src/other.cc");
    fs::write(&other, "int other;\n").unwrap();
    write(vec![serde_json::json!({
        "directory": dir, "file": other, "arguments": ["clang++", "-c", other],
    })]);
    assert!(run()
        .unwrap_err()
        .to_string()
        .contains("missing or ambiguous generated compilation command"));
}
