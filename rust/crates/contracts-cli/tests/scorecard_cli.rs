//! End-to-end CLI tests for `contracts scorecard` (`docs/verification-metrics.md`).

use contracts_cli::run_with_io;
use contracts_schema::ExitCode;
use serde_json::{json, Value};
use std::fs;
use tempfile::TempDir;

fn write_sample_repo_and_reports(dir: &TempDir) -> (std::path::PathBuf, std::path::PathBuf) {
    let root = dir.path();
    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::write(
        root.join("contracts.toml"),
        r#"schema_version = 1

[project]
name = "demo_lib"
language = "cpp"
source_roots = ["include"]
exclude_prefixes = ["build"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "contracts/verifier.rev"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles."c++23-dev"]
std = "c++23"
mode = "dev"
target_triple = "x86_64-unknown-linux-gnu"
"#,
    )
    .unwrap();
    fs::write(
        root.join("include/demo/foo.hh"),
        "struct Foo { int x; int get() const noexcept { return x; } void work(); };\n",
    )
    .unwrap();
    let bind1 = json!({
        "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
        "canonical_signature": "int Foo::get() const noexcept",
        "owner": { "file": "include/demo/foo.hh", "line": 1 },
        "qualifiers": { "is_const": true, "is_static": false, "exception_specification": 1, "ref_qualifier": "" },
        "template_context": [],
        "template_parameters": [],
        "profiles": { "c++23-dev": {} }
    });
    let bind2 = json!({
        "id": "clang:2222222222222222222222222222222222222222222222222222222222222222",
        "canonical_signature": "void Foo::work()",
        "owner": { "file": "include/demo/foo.hh", "line": 1 },
        "qualifiers": { "is_const": false, "is_static": false, "exception_specification": 0, "ref_qualifier": "" },
        "template_context": [],
        "template_parameters": [],
        "profiles": { "c++23-dev": {} }
    });
    let sidecar = format!(
        "#pragma once\n\n\
         //@ target Foo::get\n\
         //@ status ready\n\
         //@ bind {bind1}\n\
         //@ ensures result == self.x\n\
         //@ throws false\n\
         int get() const noexcept;\n\n\
         //@ target Foo::work\n\
         //@ status ready\n\
         //@ bind {bind2}\n\
         //@ antt work_post(self) -> bool\n\
         //@ ensures work_post(self)\n\
         void work();\n"
    );
    fs::write(root.join("include/demo/foo.hh.contracts.hpp"), sidecar).unwrap();

    let verify_path = root.join("verify-summary.json");
    let verify = json!({
        "schema_version": 10,
        "kind": "cpp-full-verification-report",
        "source_revision": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "overall_verdict": "unproved",
        "unconditional_proved": false,
        "whole_project_complete": false,
        "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": ["p"] },
        "clean_elapsed_ms": 1200.0,
        "warm_elapsed_ms": 800.0,
        "equivalence": { "equivalent": true, "mismatches": [] },
        "production_projections": [{}],
        "scoped_obligations": {
            "checked_targets": 200,
            "missing_targets": 10,
            "evidence_coverage": {
                "declaration_only": 10,
                "no_scoped_evidence": 10,
                "partial": 150,
                "preservation_only": 0,
                "source_and_preservation": 5,
                "source_only": 35
            },
            "by_kind": {
                "declaration": 10,
                "exit": 180,
                "finite-decision": 2,
                "member-equation": 40,
                "ownership": 4,
                "progress": 90,
                "source-contract": 40,
                "source-safety": 2
            }
        },
        "exit_reports": {
            "c++23-dev": {
                "evidence": {
                    "verified_count": 180,
                    "closure_summary": { "closed_acyclic_count": 60 },
                    "progress_summary": {
                        "discharged_by_safety": false,
                        "tier0_count": 80,
                        "tier1_count": 10
                    }
                }
            }
        },
        "protocol_progress": {
            "progress_discharged_by_safety": false,
            "protocol_count": 5,
            "omission_counterexample_total": 9,
            "antt_receipt": {
                "allow_axioms_used": false,
                "allow_holes_used": false,
                "dual_kernel": { "axioms_none_count": 10 }
            }
        },
        "gate_report": {
            "declared_profiles": ["c++23-dev"],
            "unexamined_profiles": [],
            "proved_pure_targets": 12,
            "conditional_tcb_targets": 4,
            "boundary_audit": {
                "entry_count": 3,
                "unverified_tcb_boundaries": 2,
                "specification_premises": 1,
                "violation_count": 0
            },
            "budget": {
                "summary": { "warm_cache_hit_rate": 0.25 },
                "checks": [
                    { "phase": "cold", "metric": "elapsed_ms", "observed": "1200.0", "passed": true },
                    { "phase": "cold", "metric": "peak_memory_kib", "observed": "1048576", "passed": true },
                    { "phase": "warm", "metric": "elapsed_ms", "observed": "800.0", "passed": true },
                    { "phase": "warm", "metric": "peak_memory_kib", "observed": "1048576", "passed": true }
                ]
            }
        }
    });
    fs::write(&verify_path, serde_json::to_string_pretty(&verify).unwrap()).unwrap();

    let matrix_path = root.join("matrix-summary.json");
    let matrix = json!({
        "schema_version": 6,
        "pilot_runs": [{}, {}],
        "replayed_receipts": ["r1", "r2"],
        "bitops_and_byteorder_checks": { "c++23-dev": {} }
    });
    fs::write(&matrix_path, serde_json::to_string_pretty(&matrix).unwrap()).unwrap();

    (verify_path, matrix_path)
}

#[test]
fn scorecard_cli_renders_json_markdown_and_enforces_baseline_regression_gate() {
    let dir = TempDir::new().unwrap();
    let (verify_path, matrix_path) = write_sample_repo_and_reports(&dir);
    let baseline_path = dir.path().join("baseline.json");

    // 1. Emit JSON baseline with live L2 sidecar scan (1 concrete, 1 opaque -> 50%).
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            dir.path().to_str().unwrap(),
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--matrix",
            matrix_path.to_str().unwrap(),
            "--format",
            "json",
            "--output",
            baseline_path.to_str().unwrap(),
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
    let card: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(card["project_name"], "demo_lib");
    assert_eq!(card["language"], "cpp");
    assert_eq!(card["breadth"]["checked_targets"], 200);
    assert_eq!(card["depth"]["l2_spec_richness"]["total_targets"], 2);
    assert_eq!(card["depth"]["l2_spec_richness"]["concrete_functional"], 1);
    assert_eq!(card["depth"]["l2_spec_richness"]["opaque_placeholder"], 1);
    assert_eq!(card["depth"]["l4_matrix_pilots"], 2);
    assert_eq!(card["trust"]["unverified_tcb_boundaries"], 2);
    assert_eq!(card["trust"]["specification_premises"], 1);
    assert_eq!(card["trust"]["proved_pure_targets"], 12);
    assert_eq!(card["trust"]["conditional_tcb_targets"], 4);

    // 2. Emit Markdown table against identical baseline -> passes --fail-on-regression.
    out.clear();
    err.clear();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            dir.path().to_str().unwrap(),
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--matrix",
            matrix_path.to_str().unwrap(),
            "--baseline",
            baseline_path.to_str().unwrap(),
            "--fail-on-regression",
            "--format",
            "markdown",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass);
    let md = String::from_utf8(out).unwrap();
    assert!(md.contains("Five-Axis Verification Coverage Scorecard (`demo_lib`, `cpp`)"));
    assert!(md.contains("2. Depth (L2)"));
    assert!(md.contains("**50.0%** (`1 / 2` concrete"));
    assert!(md.contains("`2` `unverified-tcb`, `1` `specification-premise`"));
    assert!(md.contains("`12` `proved` (pure)"));
    assert!(md.contains("`4` `conditional` (TCB/assumptions)"));

    // 3. Regress L3 source-contract count and verify --fail-on-regression returns GateFailed (exit 1).
    let mut regressed: Value =
        serde_json::from_str(&fs::read_to_string(&verify_path).unwrap()).unwrap();
    regressed["scoped_obligations"]["by_kind"]["source-contract"] = json!(30);
    let reg_path = dir.path().join("verify-regressed.json");
    fs::write(&reg_path, serde_json::to_string_pretty(&regressed).unwrap()).unwrap();

    // A prior comparison wraps the actual baseline in a scorecard field.
    fs::write(
        &baseline_path,
        json!({"scorecard": card, "comparison": {}}).to_string(),
    )
    .unwrap();
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let code2 = run_with_io(
        [
            "contracts",
            "--root",
            dir.path().to_str().unwrap(),
            "scorecard",
            "--verify",
            reg_path.to_str().unwrap(),
            "--baseline",
            baseline_path.to_str().unwrap(),
            "--fail-on-regression",
            "--format",
            "table",
        ],
        &mut out2,
        &mut err2,
    );
    assert_eq!(code2, ExitCode::GateFailed);
    let table = String::from_utf8(out2).unwrap();
    assert!(table.contains("REGRESSION: depth.l3_source_contracts regressed by -10"));
    assert!(table.contains("unverified-tcb=2, spec-premises=1"));
    assert!(table.contains("targets: proved=12, conditional=4"));

    // 4. Negative control: unconditional_proved=true with unverified_tcb_boundaries > 0 fails closed!
    let mut bad_uncond: Value =
        serde_json::from_str(&fs::read_to_string(&verify_path).unwrap()).unwrap();
    bad_uncond["unconditional_proved"] = json!(true);
    let bad_path = dir.path().join("verify-bad-uncond.json");
    fs::write(&bad_path, serde_json::to_string_pretty(&bad_uncond).unwrap()).unwrap();
    let mut out3 = Vec::new();
    let mut err3 = Vec::new();
    let code3 = run_with_io(
        [
            "contracts",
            "--root",
            dir.path().to_str().unwrap(),
            "scorecard",
            "--verify",
            bad_path.to_str().unwrap(),
        ],
        &mut out3,
        &mut err3,
    );
    assert_eq!(code3, ExitCode::ToolOrIntegrityError);
    assert!(String::from_utf8_lossy(&err3).contains("unconditional_proved == true"));
}

#[test]
fn scorecard_reports_invalid_wrapped_baselines_and_sidecar_syntax() {
    let dir = TempDir::new().unwrap();
    let (verify, _) = write_sample_repo_and_reports(&dir);
    let baseline = dir.path().join("baseline.json");
    fs::write(&baseline, r#"{"scorecard": null}"#).unwrap();
    let check = |expected: &str| {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_with_io(
            [
                "contracts",
                "--root",
                dir.path().to_str().unwrap(),
                "scorecard",
                "--verify",
                verify.to_str().unwrap(),
                "--baseline",
                baseline.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, ExitCode::ToolOrIntegrityError);
        assert!(out.is_empty());
        let message = String::from_utf8(err).unwrap();
        assert!(message.contains(expected), "{message}");
    };
    check("invalid baseline scorecard JSON: invalid type: null");
    fs::write(
        dir.path().join("include/demo/foo.hh.contracts.hpp"),
        "//@ target missing()\n",
    )
    .unwrap();
    check("failed to scan sidecars for L2 spec richness");
}

#[test]
fn scorecard_cli_surfaces_unlowered_clause_count_theorem_strength_and_independent_spec_ratio() {
    let dir = TempDir::new().unwrap();
    let (verify_path, _matrix_path) = write_sample_repo_and_reports(&dir);
    let root = dir.path();

    // Rewrite sidecar with explicit provenance directives: 1 independent, 1 inferred -> 50.0% ratio.
    let bind1 = json!({
        "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
        "canonical_signature": "int Foo::get() const noexcept",
        "owner": { "file": "include/demo/foo.hh", "line": 1 },
        "qualifiers": { "is_const": true, "is_static": false, "exception_specification": 1, "ref_qualifier": "" },
        "template_context": [],
        "template_parameters": [],
        "profiles": { "c++23-dev": {} }
    });
    let bind2 = json!({
        "id": "clang:2222222222222222222222222222222222222222222222222222222222222222",
        "canonical_signature": "void Foo::work()",
        "owner": { "file": "include/demo/foo.hh", "line": 1 },
        "qualifiers": { "is_const": false, "is_static": false, "exception_specification": 0, "ref_qualifier": "" },
        "template_context": [],
        "template_parameters": [],
        "profiles": { "c++23-dev": {} }
    });
    let sidecar = format!(
        "#pragma once\n\n\
         //@ target Foo::get\n\
         //@ status ready\n\
         //@ provenance independent\n\
         //@ bind {bind1}\n\
         //@ ensures result == self.x\n\
         //@ throws false\n\
         int get() const noexcept;\n\n\
         //@ target Foo::work\n\
         //@ status ready\n\
         //@ provenance inferred\n\
         //@ bind {bind2}\n\
         //@ ensures self == old(self)\n\
         //@ throws false\n\
         void work();\n"
    );
    fs::write(root.join("include/demo/foo.hh.contracts.hpp"), sidecar).unwrap();

    // Populate functional_summary with honest theorem-strength and unlowered_clause_count.
    let mut verify: Value = serde_json::from_str(&fs::read_to_string(&verify_path).unwrap()).unwrap();
    verify["exit_reports"]["c++23-dev"]["evidence"]["functional_summary"] = json!({
        "verified_count": 38,
        "structural_ast_audit_count": 38,
        "semantic_vc_proved_count": 0,
        "unverified_target_count": 2,
        "unlowered_clause_count": 3,
        "family_counts": {},
        "unverified_targets": []
    });
    fs::write(&verify_path, serde_json::to_string_pretty(&verify).unwrap()).unwrap();

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--format",
            "json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
    let card: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(card["depth"]["unlowered_clause_count"], 3);
    assert_eq!(card["depth"]["l3_structural_ast_audits"], 38);
    assert_eq!(card["depth"]["l3_semantic_vc_proved"], 0);
    assert_eq!(card["depth"]["independent_spec_ratio"], 0.5);
    assert_eq!(card["depth"]["l2_provenance"]["independent"], 1);
    assert_eq!(card["depth"]["l2_provenance"]["inferred"], 1);

    // Markdown output must display both independent_spec_ratio and unlowered_clause_count.
    out.clear();
    err.clear();
    let code_md = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--format",
            "markdown",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code_md, ExitCode::Pass);
    let md = String::from_utf8(out).unwrap();
    assert!(md.contains("independent_spec_ratio"), "{md}");
    assert!(md.contains("unlowered_clause_count=3"), "{md}");
    assert!(md.contains("structural-ast-audit=38"), "{md}");
}
