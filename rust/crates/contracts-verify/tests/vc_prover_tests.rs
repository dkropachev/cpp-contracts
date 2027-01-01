//! End-to-end real-Clang + real-AnTT tests for Issue #633 (VC-4):
//! Weakest-precondition / symbolic VC generator, pure-Rust decision procedure,
//! verified concrete counterexamples, constructive dual-kernel AnTT discharge
//! (0/0 axioms/holes), and retirement of metadata-only `refl` for semantic VCs.

use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_cpp::{
    lower_cpp_file_to_cfg, CalleeContractSpec, CfgLowerOptions, CfgLoweredFunction, LoopAnnotation,
};
use contracts_ir::{CfgContract, CfgFunction, ModifiesTarget, SharedType};
use contracts_schema::{sha256_bytes, ProofStatus, TheoremStrength};
use contracts_sidecar::{
    parse_contract_expr, parse_modifies_clause, ClausePhase, ContractEnv,
};
use contracts_verify::cpp_functional::{
    build_cpp_functional_project, verify_cpp_functional_with_cfg, CppFunctionalAuditOutcome,
    CppFunctionalViolation,
};
use contracts_verify::vc::{
    build_contract_env_from_cfg, eval_vc_under_model, verify_cfg_function,
    verify_cfg_function_with_antt, AnTTDischargeTier, ConcreteModel, ConcreteValue,
    ModelEvalOutcome, VcKind, VcOutcome, VcVerifyOptions,
};
use contracts_verify::VerificationReceipt;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use tempfile::TempDir;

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
    panic!("clang++ is required for VC-4 end-to-end tests");
}

fn lower_cpp_snippet(cpp_source: &str, options: CfgLowerOptions) -> Vec<CfgLoweredFunction> {
    let tmp = TempDir::new().expect("tempdir");
    let src_path = tmp.path().join("src/sample.cpp");
    fs::create_dir_all(src_path.parent().unwrap()).expect("mkdir");
    fs::write(&src_path, cpp_source).expect("write cpp");

    let sha = sha256_bytes(cpp_source.as_bytes());
    let opts = options
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("vc4-test-cpp20");

    let clang = find_clang_driver();
    lower_cpp_file_to_cfg(
        &clang,
        tmp.path(),
        &src_path,
        &["-std=c++20".to_string()],
        None,
        &opts,
        Duration::from_secs(30),
    )
    .expect("lower_cpp_file_to_cfg succeeded")
}

fn find_cfg(lowered: &[CfgLoweredFunction], symbol: &str) -> CfgFunction {
    lowered
        .iter()
        .find(|f| f.cfg.symbol == symbol)
        .unwrap_or_else(|| {
            let avail: Vec<&str> = lowered.iter().map(|f| f.cfg.symbol.as_str()).collect();
            panic!("function `{symbol}` not found; available: {avail:?}")
        })
        .cfg
        .clone()
}

fn attach_clauses(
    cfg: &mut CfgFunction,
    requires: &[&str],
    ensures: &[&str],
    ensures_on_throw: &[&str],
    modifies: &[&str],
    extra_self_fields: &[(&str, SharedType)],
) {
    let mut env = build_contract_env_from_cfg(cfg);
    if !extra_self_fields.is_empty() {
        for rec in env.records.values_mut() {
            for (fname, fty) in extra_self_fields {
                rec.fields.entry((*fname).to_string()).or_insert_with(|| fty.clone());
            }
        }
    }
    for r in requires {
        cfg.contract.requires.push(
            parse_contract_expr(r, ClausePhase::Requires, &env)
                .unwrap_or_else(|e| panic!("failed to parse requires `{r}`: {e}")),
        );
    }
    for e in ensures {
        cfg.contract.ensures.push(
            parse_contract_expr(e, ClausePhase::Ensures, &env)
                .unwrap_or_else(|e| panic!("failed to parse ensures `{e}`: {e}")),
        );
    }
    for eot in ensures_on_throw {
        cfg.contract.ensures_on_throw.push(
            parse_contract_expr(eot, ClausePhase::EnsuresOnThrow, &env)
                .unwrap_or_else(|e| panic!("failed to parse ensures_on_throw `{eot}`: {e}")),
        );
    }
    for m in modifies {
        cfg.contract.modifies.extend(
            parse_modifies_clause(m, &env)
                .unwrap_or_else(|e| panic!("failed to parse modifies `{m}`: {e}")),
        );
    }
    *cfg = cfg.clone().seal().expect("cfg seal succeeded");
}

#[test]
fn vcgen_limits_inlined_ssa_growth_on_a_single_path() {
    let source = format!(
        "unsigned twice(unsigned x) {{ unsigned v = x; {} return v; }}\n",
        "v = v + v; ".repeat(24)
    );
    let lowered = lower_cpp_snippet(&source, CfgLowerOptions::new());
    let mut cfg = find_cfg(&lowered, "twice");
    attach_clauses(&mut cfg, &[], &["result == x"], &[], &[], &[]);
    let options = VcVerifyOptions::default();
    let generated = contracts_verify::vc::generate_vcs(&cfg, &options.vcgen).unwrap();
    assert!(generated.vcs.is_empty());
    assert!(generated
        .unsupported
        .iter()
        .any(|u| u.construct == "symbolic_binding_budget_exceeded"));
    let report = verify_cfg_function(&cfg, &options).unwrap();
    assert_eq!(report.overall_status, ProofStatus::Unsupported);
    assert!(report.antt_project.is_none());
    assert!(report.counterexamples.is_empty());

    // The same CFG shape with small values still verifies normally.
    let small = source.replace("v = v + v;", "v = v;");
    let lowered = lower_cpp_snippet(&small, CfgLowerOptions::new());
    let mut cfg = find_cfg(&lowered, "twice");
    attach_clauses(&mut cfg, &[], &["result == x"], &[], &[], &[]);
    let report = verify_cfg_function(&cfg, &options).unwrap();
    assert_eq!(report.overall_status, ProofStatus::Proved, "{report:?}");
}

fn verify_and_optionally_check_antt(
    cfg: &CfgFunction,
    project_name: &str,
) -> contracts_verify::vc::FunctionVcReport {
    let opts = VcVerifyOptions {
        antt_project_name: project_name.to_string(),
        ..Default::default()
    };
    if let Ok(runner) = AnTTRunner::discover() {
        let rep = verify_cfg_function_with_antt(cfg, &opts, &runner)
            .expect("verify_cfg_function_with_antt");
        if rep.overall_status == ProofStatus::Proved {
            let receipt = rep
                .antt_receipt
                .as_ref()
                .expect("dual-kernel AnTT receipt must exist when Proved");
            receipt.verify_integrity().expect("AnTT receipt integrity");
            assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
            assert!(!receipt.allow_axioms_used);
            assert!(!receipt.allow_holes_used);
            assert_eq!(
                receipt.dual_kernel.axioms_none_count,
                rep.antt_project.as_ref().unwrap().shown_theorems.len()
            );
            // Verify metadata-only `subrange`/`downcast` stub is completely retired!
            let lib = &rep.antt_project.as_ref().unwrap().files["src/Lib.antt"];
            assert!(
                !lib.contains("downcast") && !lib.contains("subrange"),
                "semantic VC AnTT proof must NOT use legacy metadata-only subrange/downcast stub:\n{lib}"
            );
        }
        rep
    } else {
        verify_cfg_function(cfg, &opts).expect("verify_cfg_function")
    }
}

// ============================================================================
// 1. VALID C++ FUNCTIONS -> PROVED (`SemanticVcProved` + 0/0 Dual-Kernel AnTT)
// ============================================================================

#[test]
fn vc4_proves_branching_arithmetic_switch_and_clamp_with_real_clang_and_antt() {
    let cpp = r#"
#include <cstdint>

int32_t clamp_i32(int32_t x, int32_t lo, int32_t hi) {
    if (x < lo) {
        return lo;
    } else if (x > hi) {
        return hi;
    } else {
        return x;
    }
}

int32_t classify_switch(int32_t mode) {
    switch (mode) {
        case 1:
            return 10;
        case 2:
        case 3:
            return 20;
        default:
            return 0;
    }
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. `clamp_i32`: requires lo <= hi, ensures lo <= result && result <= hi.
    let mut clamp_cfg = find_cfg(&lowered, "clamp_i32");
    attach_clauses(
        &mut clamp_cfg,
        &["lo <= hi"],
        &["lo <= result && result <= hi"],
        &[],
        &[],
        &[],
    );
    let rep = verify_and_optionally_check_antt(&clamp_cfg, "vc4_clamp");
    assert_eq!(
        rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        rep.diagnostic
    );
    assert_eq!(
        rep.theorem_strength,
        rep.antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    assert!(rep.counterexamples.is_empty());
    assert!(
        rep.antt_theorem_tiers
            .values()
            .all(|t| *t == AnTTDischargeTier::KernelInteger),
        "clamp VCs require a kernel-checked integer proof: {:?}",
        rep.antt_theorem_tiers
    );

    // 1b. `classify_switch`: ensures result >= 0 && result <= 20.
    let mut sw_cfg = find_cfg(&lowered, "classify_switch");
    attach_clauses(
        &mut sw_cfg,
        &[],
        &["result >= 0 && result <= 20"],
        &[],
        &[],
        &[],
    );
    let sw_rep = verify_and_optionally_check_antt(&sw_cfg, "vc4_switch");
    assert_eq!(
        sw_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        sw_rep.diagnostic
    );
    assert_eq!(
        sw_rep.theorem_strength,
        sw_rep
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
}

#[test]
fn vc4_proves_stateful_field_mutation_with_old_and_modifies_frame() {
    let cpp = r#"
#include <cstdint>

struct Counter {
    int32_t count;
    int32_t tag;

    int32_t increment(int32_t delta) {
        this->count = this->count + delta;
        return this->count;
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let mut cfg = find_cfg(&lowered, "Counter::increment");
    let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
    attach_clauses(
        &mut cfg,
        &["self.count >= 0 && self.count <= 1000 && delta >= 0 && delta <= 100"],
        &[
            "self.count == old(self.count) + delta",
            "result == self.count",
            "self.tag == old(self.tag)",
        ],
        &[],
        &["self.count"],
        &[("tag", i32_ty)],
    );

    let rep = verify_and_optionally_check_antt(&cfg, "vc4_counter_inc");
    assert_eq!(
        rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        rep.diagnostic
    );
    assert_eq!(
        rep.theorem_strength,
        rep.antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    // Must discharge both signed-add overflow assertion AND postconditions!
    assert!(rep.vc_results.iter().any(|r| r.vc.kind == VcKind::Assertion));
    assert!(rep.vc_results.iter().any(|r| r.vc.kind == VcKind::Postcondition));
}

#[test]
fn vc4_proves_loop_with_invariant_and_decreases_ranking() {
    let cpp = r#"
#include <cstdint>

int32_t count_up(int32_t n) {
    int32_t i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
"#;

    let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
    let loop_env = ContractEnv::new()
        .with_var("i", i32_ty.clone())
        .with_var("n", i32_ty.clone());
    let inv = parse_contract_expr("0 <= i && i <= n", ClausePhase::Invariant, &loop_env).unwrap();
    let dec = parse_contract_expr("n - i", ClausePhase::Decreases, &loop_env).unwrap();

    let opts = CfgLowerOptions::new().with_loop_annotation(LoopAnnotation {
        line: None,
        loop_index: Some(0),
        invariants: vec![inv],
        decreases: Some(dec),
    });

    let lowered = lower_cpp_snippet(cpp, opts);
    let mut cfg = find_cfg(&lowered, "count_up");
    attach_clauses(
        &mut cfg,
        &["n >= 0 && n <= 10000"],
        &["result == n"],
        &[],
        &[],
        &[],
    );

    let rep = verify_and_optionally_check_antt(&cfg, "vc4_loop_valid");
    assert_eq!(
        rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        rep.diagnostic
    );
    assert_eq!(
        rep.theorem_strength,
        rep.antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    assert!(rep
        .vc_results
        .iter()
        .any(|r| r.vc.kind == VcKind::LoopInvariantEntry));
    assert!(rep
        .vc_results
        .iter()
        .any(|r| r.vc.kind == VcKind::LoopInvariantPreservation));
    assert!(rep.vc_results.iter().any(|r| r.vc.kind == VcKind::LoopDecreases));
    assert!(rep.vc_results.iter().any(|r| r.vc.kind == VcKind::Postcondition));
}

#[test]
fn vc4_proves_strong_exception_safety_and_modular_callee_composition() {
    let cpp = r#"
#include <cstdint>

int32_t checked_double(int32_t x);

struct Account {
    int32_t balance;
    int32_t version;

    int32_t deposit_safe(int32_t amount) {
        int32_t doubled = checked_double(amount);
        this->balance = this->balance + doubled;
        return this->balance;
    }
};
"#;

    let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
    let callee_env = ContractEnv::new()
        .with_var("x", i32_ty.clone())
        .with_return_type(i32_ty.clone());
    let callee_req = parse_contract_expr("x >= 0 && x <= 1000", ClausePhase::Requires, &callee_env).unwrap();
    let callee_ens = parse_contract_expr("result == x + x", ClausePhase::Ensures, &callee_env).unwrap();

    let mut callee_contract = CfgContract::default();
    callee_contract.requires.push(callee_req);
    callee_contract.ensures.push(callee_ens);
    callee_contract.modifies.push(ModifiesTarget::Nothing);

    let opts = CfgLowerOptions::new().with_callee_contract(
        "checked_double",
        CalleeContractSpec {
            callee_id: Some("clang:checked_double".into()),
            contract: callee_contract,
            is_noexcept: Some(false),
        },
    );

    let lowered = lower_cpp_snippet(cpp, opts);
    let mut cfg = find_cfg(&lowered, "Account::deposit_safe");
    attach_clauses(
        &mut cfg,
        &["self.balance >= 0 && self.balance <= 10000 && amount >= 0 && amount <= 500"],
        &[
            "self.balance == old(self.balance) + amount + amount",
            "result == self.balance",
            "self.version == old(self.version)",
        ],
        &[
            "self.balance == old(self.balance)",
            "self.version == old(self.version)",
        ],
        &["self.balance"],
        &[("version", i32_ty)],
    );

    let rep = verify_and_optionally_check_antt(&cfg, "vc4_exn_safe_call");
    assert_eq!(
        rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        rep.diagnostic
    );
    assert_eq!(
        rep.theorem_strength,
        rep.antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    assert!(rep
        .vc_results
        .iter()
        .any(|r| r.vc.kind == VcKind::CallPrecondition));
    assert!(rep
        .vc_results
        .iter()
        .any(|r| r.vc.kind == VcKind::ExceptionalPostcondition));
    assert!(rep.vc_results.iter().any(|r| r.vc.kind == VcKind::Postcondition));
}

#[test]
fn vc4_proves_constant_bound_unannotated_loop_and_array_store_select() {
    let cpp = r#"
#include <cstdint>

int32_t sum_four() {
    int32_t acc = 0;
    for (int32_t i = 0; i < 4; ++i) {
        acc = acc + 2;
    }
    return acc;
}

int32_t array_roundtrip(int32_t* buf, int32_t v) {
    buf[0] = v;
    buf[1] = 7;
    return buf[0];
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    let mut sum_cfg = find_cfg(&lowered, "sum_four");
    attach_clauses(&mut sum_cfg, &[], &["result == 8"], &[], &[], &[]);
    let sum_rep = verify_and_optionally_check_antt(&sum_cfg, "vc4_unroll_4");
    assert_eq!(
        sum_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        sum_rep.diagnostic
    );

    let mut arr_cfg = find_cfg(&lowered, "array_roundtrip");
    attach_clauses(&mut arr_cfg, &[], &["result == v"], &[], &[], &[]);
    let arr_rep = verify_and_optionally_check_antt(&arr_cfg, "vc4_array_rw");
    assert_eq!(
        arr_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        arr_rep.diagnostic
    );
}

// ============================================================================
// 2. BROKEN C++ FUNCTIONS -> ALL REFUTED WITH VERIFIED CONCRETE COUNTEREXAMPLES
// ============================================================================

#[test]
fn vc4_refutes_wrong_branch_boundary_and_one_char_mutation_flips_verdict() {
    // Valid version: `if (x <= 10)` keeps `result <= 10`.
    let cpp_valid = r#"
#include <cstdint>
int32_t cap_ten(int32_t x) {
    if (x <= 10) {
        return x;
    }
    return 10;
}
"#;
    // 1-character bug: `<` instead of `<=` is actually equivalent here, so flip `10` -> `11`
    // or `<` in `if (x < 10) return 10; else return x;` -> `x = 11` violates `result <= 10`!
    // Even crisper 1-char bug: `if (x <= 10) return x; return 10;` vs `if (x <= 11) return x; return 10;`
    // (Wait: let's test BOTH `<` vs `<=` boundary bug AND 1-char flip!)
    let cpp_buggy = r#"
#include <cstdint>
int32_t cap_ten(int32_t x) {
    if (x < 10) {
        return x;
    }
    return 11;
}
"#;

    let lowered_ok = lower_cpp_snippet(cpp_valid, CfgLowerOptions::new());
    let mut cfg_ok = find_cfg(&lowered_ok, "cap_ten");
    attach_clauses(&mut cfg_ok, &["x >= 0"], &["result <= 10"], &[], &[], &[]);
    let rep_ok = verify_and_optionally_check_antt(&cfg_ok, "vc4_cap_ok");
    assert_eq!(rep_ok.overall_status, ProofStatus::Proved);
    assert_eq!(
        rep_ok.theorem_strength,
        rep_ok
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );

    let lowered_bug = lower_cpp_snippet(cpp_buggy, CfgLowerOptions::new());
    let mut cfg_bug = find_cfg(&lowered_bug, "cap_ten");
    attach_clauses(&mut cfg_bug, &["x >= 0"], &["result <= 10"], &[], &[], &[]);
    let rep_bug = verify_cfg_function(&cfg_bug, &VcVerifyOptions::default()).unwrap();
    assert_eq!(rep_bug.overall_status, ProofStatus::Violated);
    assert!(rep_bug.theorem_strength.is_none());
    assert!(!rep_bug.counterexamples.is_empty());

    let cex = &rep_bug.counterexamples[0];
    assert_eq!(cex.vc_kind, VcKind::Postcondition);
    assert!(!cex.cfg_path.is_empty());
    let x_val = cex.inputs.get("x").and_then(ConcreteValue::as_int).expect("x in counterexample");
    assert!(x_val >= 10, "expected counterexample x >= 10, got {x_val}");
    assert_eq!(
        cex.intermediate_bindings.get("result").and_then(ConcreteValue::as_int),
        Some(11)
    );

    // Surface counterexample cleanly in TargetVerdict + VerificationReceipt JSON / text / SARIF!
    let tv = rep_bug.to_target_verdict();
    assert_eq!(tv.proof_status, ProofStatus::Violated);
    assert_eq!(tv.counterexamples.len(), 1);
    let receipt = VerificationReceipt::build("vc4-suite", "c++20", vec![tv]).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.violated_count, 1);
    assert!(receipt.to_human_text().contains("counterexample:"));
    let sarif = receipt.to_sarif();
    assert_eq!(
        sarif["runs"][0]["results"][0]["properties"]["counterexamples"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn vc4_refutes_signed_overflow_unsigned_underflow_and_div_by_zero() {
    let cpp = r#"
#include <cstdint>

int32_t unguarded_add(int32_t a, int32_t b) {
    return a + b;
}

uint32_t unguarded_sub(uint32_t a, uint32_t b) {
    return a - b;
}

int32_t unguarded_div(int32_t a, int32_t b) {
    return a / b;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 2a. Signed overflow (`BinaryFits` assertion) with no precondition guard.
    let mut add_cfg = find_cfg(&lowered, "unguarded_add");
    attach_clauses(&mut add_cfg, &[], &["result == a + b"], &[], &[], &[]);
    let add_rep = verify_cfg_function(&add_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(add_rep.overall_status, ProofStatus::Violated);
    let add_cex = add_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::Assertion)
        .expect("expected signed-overflow assertion counterexample");
    let a = add_cex.inputs["a"].as_int().unwrap();
    let b = add_cex.inputs["b"].as_int().unwrap();
    assert!(
        i32::try_from(a + b).is_err(),
        "counterexample (a={a}, b={b}) must genuinely overflow int32_t"
    );

    // 2b. Unsigned underflow: `a - b` wraps modulo 2^32 when `a < b`, violating `result <= a`!
    let mut sub_cfg = find_cfg(&lowered, "unguarded_sub");
    attach_clauses(&mut sub_cfg, &[], &["result <= a"], &[], &[], &[]);
    let sub_rep = verify_cfg_function(&sub_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(sub_rep.overall_status, ProofStatus::Violated);
    let sub_cex = &sub_rep.counterexamples[0];
    let ua = sub_cex.inputs["a"].as_int().unwrap() as u32;
    let ub = sub_cex.inputs["b"].as_int().unwrap() as u32;
    assert!(
        ua < ub && ua.wrapping_sub(ub) > ua,
        "counterexample (a={ua}, b={ub}) must genuinely underflow uint32_t"
    );

    // 2c. Division by zero (`b == 0` violates non-zero divisor assertion).
    let mut div_cfg = find_cfg(&lowered, "unguarded_div");
    attach_clauses(&mut div_cfg, &["a >= 0"], &["result >= 0"], &[], &[], &[]);
    let div_rep = verify_cfg_function(&div_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(div_rep.overall_status, ProofStatus::Violated);
    let div_cex = div_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::Assertion)
        .expect("expected div-by-zero assertion counterexample");
    assert_eq!(div_cex.inputs["b"].as_int(), Some(0));
}

#[test]
fn vc4_refutes_corrupted_field_on_exception_throw_and_modifies_violation() {
    let cpp = r#"
#include <cstdint>

void may_throw();

struct Ledger {
    int32_t balance;
    int32_t shadow;

    void deposit_unsafe(int32_t amount) {
        this->balance = this->balance + amount;
        may_throw();
    }

    void clobber_shadow(int32_t v) {
        this->balance = v;
        this->shadow = v;
    }
};
"#;

    let mut opts = CfgLowerOptions::new();
    let mut mt_contract = CfgContract::default();
    mt_contract.modifies.push(ModifiesTarget::Nothing);
    opts = opts.with_callee_contract(
        "may_throw",
        CalleeContractSpec {
            callee_id: Some("clang:may_throw".into()),
            contract: mt_contract,
            is_noexcept: Some(false),
        },
    );

    let lowered = lower_cpp_snippet(cpp, opts);

    // 2d. Corrupted field before throwing call violates `ensures_on_throw self.balance == old(self.balance)`.
    let mut unsafe_cfg = find_cfg(&lowered, "Ledger::deposit_unsafe");
    attach_clauses(
        &mut unsafe_cfg,
        &["self.balance >= 0 && self.balance <= 1000 && amount >= 1 && amount <= 100"],
        &["self.balance == old(self.balance) + amount"],
        &["self.balance == old(self.balance)"],
        &["self.balance"],
        &[],
    );
    let rep = verify_cfg_function(&unsafe_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(rep.overall_status, ProofStatus::Violated);
    let cex = rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::ExceptionalPostcondition)
        .expect("expected ExceptionalPostcondition counterexample");
    assert!(
        cex.field_inputs.contains_key("self.balance"),
        "counterexample must report pre-state self.balance: {cex:?}"
    );
    let amt = cex.inputs["amount"].as_int().unwrap();
    assert!(amt >= 1, "counterexample must satisfy requires amount >= 1");

    // 2e. Function declares `modifies self.balance` but also writes `self.shadow` -> ModifiesFrame refuted!
    let mut clobber_cfg = find_cfg(&lowered, "Ledger::clobber_shadow");
    attach_clauses(
        &mut clobber_cfg,
        &[],
        &["self.balance == v"],
        &[],
        &["self.balance"],
        &[],
    );
    let clob_rep = verify_cfg_function(&clobber_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(clob_rep.overall_status, ProofStatus::Violated);
    let mod_cex = clob_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::ModifiesFrame)
        .expect("expected ModifiesFrame counterexample");
    let v_val = mod_cex.inputs["v"].as_int().unwrap();
    let old_shadow = mod_cex.field_inputs["self.shadow"].as_int().unwrap();
    assert_ne!(
        v_val, old_shadow,
        "counterexample must witness self.shadow changing (v={v_val} != old={old_shadow})"
    );
}

#[test]
fn vc4_refutes_broken_loop_invariant_non_decreasing_rank_and_callee_precondition() {
    let cpp = r#"
#include <cstdint>

int32_t broken_loop(int32_t n) {
    int32_t i = 0;
    while (i < n) {
        i = i + 2;
    }
    return i;
}

int32_t need_positive(int32_t x);

int32_t bad_caller(int32_t a) {
    return need_positive(a);
}
"#;

    let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
    let loop_env = ContractEnv::new()
        .with_var("i", i32_ty.clone())
        .with_var("n", i32_ty.clone());
    // Invariant `0 <= i && i <= n` is BROKEN because `i = i + 2` overshoots `n` when `i == n - 1`!
    let bad_inv =
        parse_contract_expr("0 <= i && i <= n", ClausePhase::Invariant, &loop_env).unwrap();
    // Ranking `i` INCREASES instead of decreasing!
    let bad_dec = parse_contract_expr("i", ClausePhase::Decreases, &loop_env).unwrap();

    let callee_env = ContractEnv::new()
        .with_var("x", i32_ty.clone())
        .with_return_type(i32_ty);
    let mut callee_contract = CfgContract::default();
    callee_contract
        .requires
        .push(parse_contract_expr("x > 0", ClausePhase::Requires, &callee_env).unwrap());
    callee_contract
        .ensures
        .push(parse_contract_expr("result == x", ClausePhase::Ensures, &callee_env).unwrap());
    callee_contract.modifies.push(ModifiesTarget::Nothing);

    let opts = CfgLowerOptions::new()
        .with_loop_annotation(LoopAnnotation {
            line: None,
            loop_index: Some(0),
            invariants: vec![bad_inv],
            decreases: Some(bad_dec),
        })
        .with_callee_contract(
            "need_positive",
            CalleeContractSpec {
                callee_id: Some("clang:need_positive".into()),
                contract: callee_contract,
                is_noexcept: Some(true),
            },
        );

    let lowered = lower_cpp_snippet(cpp, opts);

    // 2f. Broken loop invariant & non-decreasing ranking function both refuted with counterexamples!
    let mut loop_cfg = find_cfg(&lowered, "broken_loop");
    attach_clauses(&mut loop_cfg, &["n >= 0 && n <= 100"], &["result >= 0"], &[], &[], &[]);
    let loop_rep = verify_cfg_function(&loop_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(loop_rep.overall_status, ProofStatus::Violated);
    assert!(
        loop_rep
            .counterexamples
            .iter()
            .any(|c| c.vc_kind == VcKind::LoopInvariantPreservation),
        "expected LoopInvariantPreservation counterexample: {:?}",
        loop_rep.counterexamples
    );
    assert!(
        loop_rep
            .counterexamples
            .iter()
            .any(|c| c.vc_kind == VcKind::LoopDecreases),
        "expected LoopDecreases counterexample: {:?}",
        loop_rep.counterexamples
    );

    // 2g. Violated callee precondition (`bad_caller` doesn't require `a > 0`).
    let mut caller_cfg = find_cfg(&lowered, "bad_caller");
    attach_clauses(&mut caller_cfg, &[], &["result == a"], &[], &[], &[]);
    let caller_rep = verify_cfg_function(&caller_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(caller_rep.overall_status, ProofStatus::Violated);
    let call_cex = caller_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::CallPrecondition)
        .expect("expected CallPrecondition counterexample");
    let a_val = call_cex.inputs["a"].as_int().unwrap();
    assert!(a_val <= 0, "expected a <= 0 violating x > 0, got {a_val}");
}

#[test]
fn vc4_refutes_broken_old_field_postcondition() {
    let cpp = r#"
#include <cstdint>

struct Seq {
    int32_t count;

    void bump() {
        this->count = this->count + 2;
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let mut cfg = find_cfg(&lowered, "Seq::bump");
    attach_clauses(
        &mut cfg,
        &["self.count >= 0 && self.count <= 1000"],
        &["self.count == old(self.count) + 1"],
        &[],
        &["self.count"],
        &[],
    );

    let rep = verify_cfg_function(&cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(rep.overall_status, ProofStatus::Violated);
    let cex = rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::Postcondition)
        .expect("expected Postcondition counterexample");
    let pre = cex.field_inputs["self.count"].as_int().unwrap();
    let post = cex.intermediate_bindings["self.count"].as_int().unwrap();
    assert_eq!(post, pre + 2);
}

// ============================================================================
// 3. NEGATIVE CONTROLS: FAIL-CLOSED ON UNSUPPORTED IR CONSTRUCT & UNANNOTATED LOOP
// ============================================================================

#[test]
fn vc4_fails_closed_on_unsupported_ir_construct_and_symbolic_unannotated_loop() {
    let cpp = r#"
#include <cstdint>

int32_t uses_inline_asm(int32_t x) {
    asm volatile("" ::: "memory");
    return x;
}

int32_t unannotated_symbolic_loop(int32_t n) {
    int32_t i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 3a. Inline asm -> UnsupportedIrConstruct -> MUST fail closed as Unsupported (NEVER Proved!).
    let mut asm_cfg = find_cfg(&lowered, "uses_inline_asm");
    attach_clauses(&mut asm_cfg, &[], &["result == x"], &[], &[], &[]);
    let asm_rep = verify_cfg_function(&asm_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(asm_rep.overall_status, ProofStatus::Unsupported);
    assert!(asm_rep.theorem_strength.is_none());
    assert!(!asm_rep.unsupported_constructs.is_empty());
    assert!(
        asm_rep
            .vc_results
            .iter()
            .any(|r| matches!(r.outcome, VcOutcome::Unsupported { .. })),
        "must emit explicit VcOutcome::Unsupported"
    );

    // 3b. Unannotated symbolic loop -> MUST fail closed as Unsupported (NEVER Proved!).
    let mut loop_cfg = find_cfg(&lowered, "unannotated_symbolic_loop");
    attach_clauses(&mut loop_cfg, &["n >= 0 && n <= 100"], &["result == n"], &[], &[], &[]);
    let loop_rep = verify_cfg_function(&loop_cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(loop_rep.overall_status, ProofStatus::Unsupported);
    assert!(loop_rep.theorem_strength.is_none());
    assert!(
        loop_rep
            .unsupported_constructs
            .iter()
            .any(|u| u.construct == "unannotated_loop"),
        "expected unannotated_loop fail-closed diagnostic: {:?}",
        loop_rep.unsupported_constructs
    );
}

// ============================================================================
// 4. END-TO-END SIDECAR + CFG INTEGRATION IN `cpp_functional` (VC-2 + VC-3 + VC-4)
// ============================================================================

#[test]
fn vc4_cpp_functional_with_cfg_discharges_semantic_vc_and_retires_refl_stub() {
    let cpp_valid = r#"
#include <cstdint>

struct Wallet {
    int32_t coins;

    int32_t add_coins(int32_t k) {
        this->coins = this->coins + k;
        return this->coins;
    }
};
"#;
    let cpp_broken = r#"
#include <cstdint>

struct Wallet {
    int32_t coins;

    int32_t add_coins(int32_t k) {
        this->coins = this->coins - k;
        return this->coins;
    }
};
"#;

    let sidecar = r#"
//@ target Wallet::add_coins(int32_t)
//@ bind {"canonical_signature":"int (int)","id":"clang:wallet_add","owner":{"column":1,"file":"src/sample.cpp","line":7,"offset":0},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires self.coins >= 0 && self.coins <= 1000 && k >= 1 && k <= 100
//@ ensures self.coins == old(self.coins) + k && result == self.coins
//@ modifies self.coins
//@ throws false
int32_t c_add_coins(struct Wallet& self, int32_t k);
"#;
    let target = contracts_sidecar::parse_sidecar_str(
        "src/sample.cpp.contracts.hpp",
        sidecar,
        Some("src/sample.cpp"),
    )
    .expect("sidecar parses")
    .target_blocks
    .remove(0);

    // 4a. Valid C++ + sidecar -> SemanticVcProved + genuine constructive AnTT project (no downcast/subrange!).
    let lowered_ok = lower_cpp_snippet(cpp_valid, CfgLowerOptions::new());
    let cfg_ok = find_cfg(&lowered_ok, "Wallet::add_coins");
    let extra_env = build_contract_env_from_cfg(&cfg_ok);
    let obl = match verify_cpp_functional_with_cfg(
        &target,
        &cfg_ok,
        true,
        &BTreeSet::new(),
        Some(extra_env),
        &VcVerifyOptions::default(),
    )
    .expect("valid wallet should not violate")
    {
        CppFunctionalAuditOutcome::Audited(o) => o,
        other => panic!("expected Audited(SemanticVcProved), got {other:?}"),
    };
    assert_eq!(obl.theorem_strength, TheoremStrength::SemanticVcProved);
    assert_eq!(obl.unlowered_clause_count, 0);
    assert!(obl.vc_cfg.is_some());
    assert!(!obl.vc_results.is_empty());

    let proj = build_cpp_functional_project(
        "vc4_wallet_func",
        &serde_json::json!({"profile": "vc4-test"}),
        &[obl],
    )
    .expect("build_cpp_functional_project");
    let lib = &proj.files["src/Lib.antt"];
    assert!(
        lib.contains("semantic-vc-proved") && lib.contains("omega linear"),
        "expected genuine constructive omega linear proof, got:\n{lib}"
    );
    assert!(
        !lib.contains("downcast") && !lib.contains("subrange"),
        "metadata-only refl stub must NOT appear in SemanticVcProved module:\n{lib}"
    );

    if let Ok(runner) = AnTTRunner::discover() {
        let receipt = runner.verify_project(&proj).expect("dual-kernel AnTT verify");
        receipt.verify_integrity().expect("receipt integrity");
        assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(
            receipt.dual_kernel.axioms_none_count,
            proj.shown_theorems.len()
        );
    }

    // 4b. 1-character bug (`+` -> `-`) in C++ body -> Err(VcRefuted) with verified concrete counterexample!
    let lowered_bug = lower_cpp_snippet(cpp_broken, CfgLowerOptions::new());
    let cfg_bug = find_cfg(&lowered_bug, "Wallet::add_coins");
    let err = verify_cpp_functional_with_cfg(
        &target,
        &cfg_bug,
        true,
        &BTreeSet::new(),
        None,
        &VcVerifyOptions::default(),
    )
    .expect_err("1-char bug MUST refute with concrete counterexample");
    match err {
        CppFunctionalViolation::VcRefuted {
            target_id,
            qualified_name,
            counterexample,
        } => {
            assert_eq!(target_id, "clang:wallet_add");
            assert_eq!(qualified_name, "Wallet::add_coins");
            let k_val = counterexample.inputs["k"].as_int().unwrap();
            let old_coins = counterexample.field_inputs["self.coins"].as_int().unwrap();
            assert!(k_val >= 1 && old_coins >= 0);
        }
        other => panic!("expected VcRefuted, got {other:?}"),
    }
}

#[test]
fn vc4_counterexample_evaluator_zero_false_positive_invariant() {
    // Directly confirm that every counterexample returned by `solve_vc` satisfies
    // `eval_vc_under_model == ModelEvalOutcome::ViolatesGoal` on the original VC.
    let cpp = r#"
#include <cstdint>
int32_t buggy_max(int32_t a, int32_t b) {
    if (a > b) {
        return b;
    }
    return a;
}
"#;
    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let mut cfg = find_cfg(&lowered, "buggy_max");
    attach_clauses(&mut cfg, &[], &["result >= a && result >= b"], &[], &[], &[]);
    let rep = verify_cfg_function(&cfg, &VcVerifyOptions::default()).unwrap();
    assert_eq!(rep.overall_status, ProofStatus::Violated);

    for res in &rep.vc_results {
        if let VcOutcome::Refuted(cex) = &res.outcome {
            let mut model = ConcreteModel::new();
            for (k, v) in &cex.inputs {
                model.values.insert(k.clone(), v.clone());
            }
            for (k, v) in &cex.field_inputs {
                let raw = format!("field::{}", k.replace('.', "::"));
                model.values.insert(raw, v.clone());
            }
            assert_eq!(
                eval_vc_under_model(&res.vc.premises, &res.vc.goal, &res.vc.free_vars, &model),
                ModelEvalOutcome::ViolatesGoal,
                "counterexample MUST literally satisfy premises and violate goal: {cex:?}"
            );
        }
    }

    // Ensure SMT-LIB2 rendering is also well-formed when enabled.
    let mut smt_opts = VcVerifyOptions::default();
    smt_opts.solver.include_smt2 = true;
    let rep_smt = verify_cfg_function(&cfg, &smt_opts).unwrap();
    assert_eq!(rep_smt.overall_status, ProofStatus::Violated);
}

#[test]
fn vc4_proves_bitwise_mask_and_narrowing_cast_safety_and_refutes_unguarded_narrowing() {
    let cpp = r#"
#include <cstdint>

uint32_t mask_low_nibble(uint32_t x) {
    return x & 15u;
}

int32_t narrow_i64(int64_t x) {
    int32_t y = x;
    return y;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1. Bitwise mask bound `x & 15u <= 15` -> Proved (0/0 dual-kernel AnTT, zero downcast/subrange!).
    let mut mask_cfg = find_cfg(&lowered, "mask_low_nibble");
    attach_clauses(&mut mask_cfg, &[], &["result <= 15"], &[], &[], &[]);
    let mask_rep = verify_and_optionally_check_antt(&mask_cfg, "vc4_bitmask");
    assert_eq!(
        mask_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        mask_rep.diagnostic
    );
    assert_eq!(
        mask_rep.theorem_strength,
        mask_rep
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );

    // 2. Unguarded narrowing `int64_t -> int32_t` -> Refuted with concrete out-of-i32-range counterexample!
    let mut narrow_bad = find_cfg(&lowered, "narrow_i64");
    attach_clauses(&mut narrow_bad, &[], &["result == x"], &[], &[], &[]);
    let narrow_bad_rep = verify_cfg_function(&narrow_bad, &VcVerifyOptions::default()).unwrap();
    assert_eq!(narrow_bad_rep.overall_status, ProofStatus::Violated);
    let cex = narrow_bad_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::Assertion)
        .expect("expected Fits narrowing assertion counterexample");
    let x_val = cex.inputs["x"].as_int().unwrap();
    assert!(
        i32::try_from(x_val).is_err(),
        "narrowing counterexample x={x_val} must genuinely lie outside int32_t"
    );

    // 3. Guarded narrowing `requires -1000 <= x && x <= 1000` -> Proved via kernel-checked `omega linear`!
    let mut narrow_ok = find_cfg(&lowered, "narrow_i64");
    attach_clauses(
        &mut narrow_ok,
        &["-1000 <= x && x <= 1000"],
        &["result == x"],
        &[],
        &[],
        &[],
    );
    let narrow_ok_rep = verify_and_optionally_check_antt(&narrow_ok, "vc4_narrow_ok");
    assert_eq!(
        narrow_ok_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        narrow_ok_rep.diagnostic
    );
    assert_eq!(
        narrow_ok_rep.theorem_strength,
        narrow_ok_rep
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
}

#[test]
fn a_kernel_receipt_only_credits_the_original_obligations() {
    use contracts_verify::vc::{build_vc_antt_project, VcExpr, VcType};
    let lowered = lower_cpp_snippet("int ident(int x) { return x; }", Default::default());
    let mut cfg = find_cfg(&lowered, "ident");
    attach_clauses(&mut cfg, &[], &["result == x"], &[], &[], &[]);
    let original = verify_and_optionally_check_antt(&cfg, "identity");
    let mut unsupported = original.vc_results.clone();
    unsupported[0].vc.goal = VcExpr::UninterpretedCall {
        name: "unknown".into(),
        args: vec![],
        ty: VcType::Bool,
    };
    assert!(build_vc_antt_project("identity", &cfg, &unsupported).is_err());
    if original.antt_receipt.is_none() {
        assert_eq!(
            original.to_target_verdict().proof_status,
            ProofStatus::Unproved
        );
        return;
    }
    assert_eq!(
        original.to_target_verdict().proof_status,
        ProofStatus::Proved
    );
    let mut changed = original.clone();
    changed.vc_results[0].vc.goal = VcExpr::BoolLit(false);
    assert_eq!(
        changed.to_target_verdict().proof_status,
        ProofStatus::Unproved
    );
    let mut unrelated = original.clone();
    unrelated.antt_receipt = verify_and_optionally_check_antt(&cfg, "different").antt_receipt;
    assert_eq!(
        unrelated.to_target_verdict().proof_status,
        ProofStatus::Unproved
    );
    let mut incomplete = original.clone();
    incomplete.unknown_reasons.push("unresolved path".into());
    let verdict = incomplete.to_target_verdict();
    assert_eq!(verdict.proof_status, ProofStatus::Unproved);
    assert!(verdict.antt_receipt.is_none() && verdict.theorem_strength.is_none());

    let mut extra_input = original.clone();
    let mut extended = original.antt_project.clone().unwrap();
    extended.files.get_mut("src/Lib.antt").unwrap().insert_str(0, "mod Unused\n");
    extended.add_file("src/Unused.antt", "-- unrelated input\n".to_owned());
    let runner = contracts_antt::AnTTRunner::discover().unwrap();
    extra_input.antt_receipt = Some(runner.verify_project(&extended).unwrap());
    assert_eq!(extra_input.to_target_verdict().proof_status, ProofStatus::Unproved);
    let mut stale = original;
    stale.cfg_fingerprint.push('0');
    assert_eq!(
        stale.to_target_verdict().proof_status,
        ProofStatus::Unproved
    );
}

#[test]
fn kernel_discharge_cannot_reuse_a_solver_certificate_for_another_goal() {
    use contracts_verify::vc::{
        build_batched_vc_antt_project, build_vc_antt_project, CmpOp, VcExpr, VcType,
    };
    let lowered = lower_cpp_snippet(
        "unsigned low_bits(unsigned x) { return x & 15u; }",
        CfgLowerOptions::new(),
    );
    let mut cfg = find_cfg(&lowered, "low_bits");
    attach_clauses(&mut cfg, &[], &["result <= 15"], &[], &[], &[]);
    let mut results = verify_cfg_function(&cfg, &VcVerifyOptions::default())
        .unwrap()
        .vc_results;
    let original = build_vc_antt_project("mask", &cfg, &results).unwrap();
    use contracts_verify::vc::antt_discharge::build_obligation_project;
    assert!(build_obligation_project("mask", "low_bits", "missing", &results).is_err());
    let changed_input = build_obligation_project(
        "mask",
        "low_bits",
        &sha256_bytes(b"another source revision"),
        &results,
    )
    .unwrap();
    assert_ne!(original.vc_bundle_sha256, changed_input.vc_bundle_sha256);
    assert!(original
        .theorem_tiers
        .values()
        .all(|t| *t == AnTTDischargeTier::KernelInteger));
    let batch =
        build_batched_vc_antt_project("masks", &original.vc_bundle_sha256, &[(&cfg, &results)])
            .unwrap();
    for p in [&original.project, &batch] {
        let lib = &p.files["src/Lib.antt"];
        assert_eq!(lib.matches("-- obligation SHA-256:").count(), results.len());
        assert!(!lib.contains("check_vc_cert"));
    }

    // Keep every piece of solver metadata and the original clause text.
    // Both emitters must still inspect the changed expression.
    let i = results
        .iter()
        .position(|r| matches!(r.vc.goal, VcExpr::Cmp { op: CmpOp::Le, .. }))
        .unwrap();
    let VcExpr::Cmp { rhs, .. } = &mut results[i].vc.goal else {
        unreachable!()
    };
    **rhs = VcExpr::int_lit(14);
    let false_claim = build_vc_antt_project("mask", &cfg, &results).unwrap();
    assert_ne!(original.vc_bundle_sha256, false_claim.vc_bundle_sha256);
    if let Ok(runner) = AnTTRunner::discover() {
        runner.verify_project(&original.project).unwrap();
        runner.verify_project(&batch).unwrap();
        assert!(matches!(
            runner.verify_project(&false_claim.project),
            Err(contracts_antt::AnTTError::ElaborationFailed { .. })
        ));
    }
    results[i].vc.goal = VcExpr::UninterpretedCall {
        name: "unsupported".to_owned(),
        args: vec![],
        ty: VcType::Bool,
    };
    assert!(build_vc_antt_project("mask", &cfg, &results).is_err());
    assert!(build_batched_vc_antt_project(
        "masks",
        &original.vc_bundle_sha256,
        &[(&cfg, &results)]
    )
    .is_err());
}
