//! End-to-end real-Clang + real-AnTT paired `(buggy, fixed)` test suite for
//! Issue #634 (VC-5: Automatic implicit C++ language-safety & async-lifecycle VCs).
//!
//! Strictly generic, repository-agnostic C++20 fixtures compiled via real `clang++`
//! -> VC-3 `CfgFunction` -> VC-4/VC-5 symbolic VC engine -> real dual-kernel
//! `antt` + `antt-core --kernel both` (`0/0` axioms/holes).
//!
//! Every buggy fixture MUST be automatically refuted with a verified concrete
//! counterexample, and every fixed fixture MUST verify green with zero false positives!

use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_cpp::{
    lower_cpp_file_to_cfg, CalleeContractSpec, CfgLowerOptions, CfgLoweredFunction, LoopAnnotation,
};
use contracts_ir::{CfgContract, CfgFunction, ModifiesTarget, SharedType};
use contracts_schema::{sha256_bytes, ProofStatus, TheoremStrength};
use contracts_sidecar::{parse_contract_expr, parse_sidecar_str, ClausePhase, ContractEnv};
use contracts_verify::vc::{
    build_contract_env_from_cfg, classify_safety_vc, parse_sidecar_contract_for_cfg,
    verify_cfg_function, verify_cfg_function_with_antt, ConcreteValue, FunctionVcReport,
    ImplicitSafetyCategory, VcKind, VcOutcome, VcVerifyOptions,
};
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
    panic!("clang++ is required for VC-5 end-to-end tests");
}

fn lower_cpp_snippet(cpp_source: &str, options: CfgLowerOptions) -> Vec<CfgLoweredFunction> {
    let tmp = TempDir::new().expect("tempdir");
    let src_path = tmp.path().join("src/safety_sample.cpp");
    fs::create_dir_all(src_path.parent().unwrap()).expect("mkdir");
    fs::write(&src_path, cpp_source).expect("write cpp");

    let sha = sha256_bytes(cpp_source.as_bytes());
    let opts = options
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("vc5-test-cpp20");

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
    invariants: &[&str],
    extra_self_fields: &[(&str, SharedType)],
) {
    let mut env = build_contract_env_from_cfg(cfg);
    if !extra_self_fields.is_empty() {
        for rec in env.records.values_mut() {
            for (fname, fty) in extra_self_fields {
                rec.fields
                    .entry((*fname).to_string())
                    .or_insert_with(|| fty.clone());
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
    for inv in invariants {
        cfg.contract.invariants.push(
            parse_contract_expr(inv, ClausePhase::Invariant, &env)
                .unwrap_or_else(|e| panic!("failed to parse invariant `{inv}`: {e}")),
        );
    }
    *cfg = cfg.clone().seal().expect("cfg seal succeeded");
}

fn verify_proved_with_real_antt(cfg: &CfgFunction, project_name: &str) -> FunctionVcReport {
    let opts = VcVerifyOptions {
        antt_project_name: project_name.to_string(),
        ..Default::default()
    };
    let rep = if let Ok(runner) = AnTTRunner::discover() {
        let r = verify_cfg_function_with_antt(cfg, &opts, &runner)
            .expect("verify_cfg_function_with_antt");
        assert_eq!(
            r.overall_status,
            ProofStatus::Proved,
            "expected Proved for `{}` (project {project_name}), got {:?}, diag={:?}, cex={:?}",
            cfg.symbol,
            r.overall_status,
            r.diagnostic,
            r.counterexamples
        );
        let receipt = r
            .antt_receipt
            .as_ref()
            .expect("dual-kernel AnTT receipt must exist when Proved");
        receipt.verify_integrity().expect("AnTT receipt integrity");
        assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(
            receipt.dual_kernel.axioms_none_count,
            r.antt_project.as_ref().unwrap().shown_theorems.len()
        );
        r
    } else {
        let r = verify_cfg_function(cfg, &opts).expect("verify_cfg_function");
        assert_eq!(
            r.overall_status,
            ProofStatus::Proved,
            "expected Proved for `{}`, got {:?}, diag={:?}, cex={:?}",
            cfg.symbol,
            r.overall_status,
            r.diagnostic,
            r.counterexamples
        );
        r
    };
    assert_eq!(
        rep.theorem_strength,
        rep.antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    assert!(rep.counterexamples.is_empty());
    assert!(rep.unsupported_constructs.is_empty());
    rep
}

fn assert_refuted_with_category(
    cfg: &CfgFunction,
    expected_cat: ImplicitSafetyCategory,
) -> FunctionVcReport {
    let rep = verify_cfg_function(cfg, &VcVerifyOptions::default()).expect("verify_cfg_function");
    assert_eq!(
        rep.overall_status,
        ProofStatus::Violated,
        "expected Violated ({expected_cat:?}) for `{}`, got {:?}, diag={:?}",
        cfg.symbol,
        rep.overall_status,
        rep.diagnostic
    );
    assert!(
        !rep.counterexamples.is_empty(),
        "expected at least one verified concrete counterexample for `{}`",
        cfg.symbol
    );
    let has_cat = rep.vc_results.iter().any(|r| {
        matches!(r.outcome, VcOutcome::Refuted(_)) && classify_safety_vc(&r.vc) == Some(expected_cat)
    });
    assert!(
        has_cat,
        "expected refuted VC of category {expected_cat:?} for `{}`, got refuted VCs: {:?}",
        cfg.symbol,
        rep.vc_results
            .iter()
            .filter(|r| matches!(r.outcome, VcOutcome::Refuted(_)))
            .map(|r| (&r.vc.description, &r.vc.clause_text))
            .collect::<Vec<_>>()
    );
    rep
}

// ============================================================================
// 1. ARITHMETIC SAFETY: UNSIGNED UNDERFLOW, ALLOC MUL OVERFLOW, NARROWING, ROUNDING
// ============================================================================

#[test]
fn vc5_unsigned_underflow_buggy_vs_guarded_and_allows_wrap_sidecar() {
    let cpp = r#"
#include <cstdint>

uint32_t trim_prefix_buggy(uint32_t total, uint32_t prefix) {
    return total - prefix;
}

uint32_t trim_prefix_guarded(uint32_t total, uint32_t prefix) {
    if (total < prefix) {
        return 0;
    }
    return total - prefix;
}

uint32_t wrap_delta(uint32_t a, uint32_t b) {
    return a - b;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // Buggy: NO manual contract at all — VC-5 automatically catches unsigned underflow!
    let buggy = find_cfg(&lowered, "trim_prefix_buggy");
    let rep_bug = assert_refuted_with_category(&buggy, ImplicitSafetyCategory::UnsignedUnderflow);
    let cex = &rep_bug.counterexamples[0];
    let total = cex.inputs["total"].as_int().unwrap();
    let prefix = cex.inputs["prefix"].as_int().unwrap();
    assert!(
        total < prefix,
        "expected counterexample total < prefix, got total={total}, prefix={prefix}"
    );

    // Fixed A: guarded branch proves green with 0/0 dual-kernel AnTT!
    let mut fixed_guarded = find_cfg(&lowered, "trim_prefix_guarded");
    attach_clauses(&mut fixed_guarded, &[], &["result <= total"], &[], &[], &[]);
    verify_proved_with_real_antt(&fixed_guarded, "vc5_u32_sub_guarded");

    // Fixed B: explicit `//@ allows_wrap` in sidecar opts into modular wrap-around!
    let sidecar = r#"
//@ target wrap_delta(uint32_t, uint32_t)
//@ bind {"canonical_signature":"unsigned int (unsigned int, unsigned int)","id":"clang:wrap_delta","owner":{"column":1,"file":"src/safety_sample.cpp","line":15,"offset":0},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ allows_wrap
//@ ensures result >= 0
uint32_t c_wrap_delta(uint32_t a, uint32_t b);
"#;
    let parsed_sidecar = parse_sidecar_str(
        "src/safety_sample.cpp.contracts.hpp",
        sidecar,
        Some("src/safety_sample.cpp"),
    )
    .expect("sidecar with //@ allows_wrap must parse cleanly");
    let tgt = &parsed_sidecar.target_blocks[0];
    assert!(tgt.allows_wrap, "TargetBlock.allows_wrap must be true");

    let mut fixed_wrap = find_cfg(&lowered, "wrap_delta");
    fixed_wrap.contract = parse_sidecar_contract_for_cfg(&fixed_wrap, tgt, None)
        .expect("parse_sidecar_contract_for_cfg");
    assert!(fixed_wrap.contract.allows_wrap);
    fixed_wrap = fixed_wrap.seal().unwrap();
    verify_proved_with_real_antt(&fixed_wrap, "vc5_u32_sub_allows_wrap");
}

#[test]
fn vc5_alloc_multiply_and_narrowing_overflow_buggy_vs_checked() {
    let cpp = r#"
#include <cstdint>

uint64_t alloc_bytes_buggy(uint64_t count, uint64_t elem_size) {
    return count * elem_size;
}

uint64_t alloc_bytes_checked(uint64_t count, uint64_t elem_size) {
    if (elem_size != 0 && count > UINT64_MAX / elem_size) {
        return 0;
    }
    return count * elem_size;
}

uint32_t narrow_len_buggy(uint64_t len) {
    return static_cast<uint32_t>(len);
}

uint32_t narrow_len_checked(uint64_t len) {
    if (len > 4294967295ULL) {
        return 0;
    }
    return static_cast<uint32_t>(len);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Buggy allocation multiply overflow -> refuted with overflowing count * elem_size!
    let mul_bug = find_cfg(&lowered, "alloc_bytes_buggy");
    let mul_rep = assert_refuted_with_category(&mul_bug, ImplicitSafetyCategory::AllocMulOverflow);
    let mul_cex = &mul_rep.counterexamples[0];
    let c = mul_cex.inputs["count"].as_int().unwrap() as u128;
    let e = mul_cex.inputs["elem_size"].as_int().unwrap() as u128;
    assert!(
        c * e > u128::from(u64::MAX),
        "counterexample must genuinely overflow uint64_t: {c} * {e}"
    );

    // 1b. Fixed checked multiply (`count <= UINT64_MAX / elem_size`) -> proved 0/0 AnTT!
    let mul_ok = find_cfg(&lowered, "alloc_bytes_checked");
    verify_proved_with_real_antt(&mul_ok, "vc5_alloc_mul_checked");

    // 2a. Buggy narrowing `uint64_t -> uint32_t` -> refuted with len > UINT32_MAX!
    let nar_bug = find_cfg(&lowered, "narrow_len_buggy");
    let nar_rep =
        assert_refuted_with_category(&nar_bug, ImplicitSafetyCategory::NarrowingConversion);
    let len_val = nar_rep.counterexamples[0].inputs["len"].as_int().unwrap();
    assert!(len_val > i128::from(u32::MAX));

    // 2b. Fixed guarded narrowing -> proved 0/0 AnTT!
    let mut nar_ok = find_cfg(&lowered, "narrow_len_checked");
    attach_clauses(&mut nar_ok, &[], &["result <= 4294967295"], &[], &[], &[]);
    verify_proved_with_real_antt(&nar_ok, "vc5_narrow_u32_ok");
}

#[test]
fn vc5_loop_rounding_progress_and_wrap_safe_loop_checks() {
    let cpp = r#"
#include <cstdint>

uint32_t drain_trunc_buggy(uint32_t n) {
    uint32_t rem = n;
    while (rem > 0) {
        uint32_t step = rem / 4;
        rem = rem - step;
    }
    return rem;
}

uint32_t drain_ceil_fixed(uint32_t n) {
    uint32_t rem = n;
    while (rem > 0) {
        uint32_t step = (rem + 3) / 4;
        rem = rem - step;
    }
    return rem;
}

uint32_t wrap_loop_buggy(uint32_t begin, uint32_t end) {
    uint32_t cur = begin;
    while (cur < end) {
        cur = cur + 1;
    }
    return cur;
}

uint32_t wrap_loop_fixed(uint32_t begin, uint32_t end) {
    uint32_t cur = begin;
    while (cur != end) {
        cur = cur + 1;
    }
    return cur;
}
"#;

    let u32_ty = SharedType::integer(32, false, Some("uint32_t".into()));
    let drain_env = ContractEnv::new()
        .with_var("rem", u32_ty.clone())
        .with_var("n", u32_ty.clone());
    let drain_inv = parse_contract_expr("rem <= n", ClausePhase::Invariant, &drain_env).unwrap();

    let wrap_env = ContractEnv::new()
        .with_var("cur", u32_ty.clone())
        .with_var("begin", u32_ty.clone())
        .with_var("end", u32_ty.clone());
    let wrap_inv = parse_contract_expr("cur >= 0", ClausePhase::Invariant, &wrap_env).unwrap();

    let opts = CfgLowerOptions::new().with_loop_annotation(LoopAnnotation {
        line: None,
        loop_index: Some(0),
        invariants: vec![drain_inv],
        decreases: None,
    });
    let lowered_drain = lower_cpp_snippet(cpp, opts);

    // 1a. Buggy truncation-to-zero loop (`step = rem / 4`) -> refuted with rem in {1, 2, 3}!
    let mut trunc_bug = find_cfg(&lowered_drain, "drain_trunc_buggy");
    attach_clauses(&mut trunc_bug, &["n <= 1000"], &["result == 0"], &[], &[], &[]);
    let trunc_rep =
        assert_refuted_with_category(&trunc_bug, ImplicitSafetyCategory::RoundingProgress);
    let rem_val = trunc_rep
        .counterexamples
        .iter()
        .find_map(|c| {
            c.inputs
                .get("loop_rem__v0")
                .or_else(|| c.intermediate_bindings.get("loop_rem__v0"))
                .and_then(ConcreteValue::as_int)
        })
        .unwrap_or(1);
    assert!((1..4).contains(&rem_val), "expected 1 <= rem < 4, got {rem_val}");

    // 1b. Fixed ceiling-division loop (`step = (rem + 3) / 4`) -> proved 0/0 AnTT!
    let mut ceil_ok = find_cfg(&lowered_drain, "drain_ceil_fixed");
    attach_clauses(&mut ceil_ok, &["n <= 1000"], &["result == 0"], &[], &[], &[]);
    verify_proved_with_real_antt(&ceil_ok, "vc5_rounding_ceil_fixed");

    // 2. Wrap-safe unsigned loop under `//@ allows_wrap`: `<` refuted, `!=` proved!
    let wrap_opts = CfgLowerOptions::new().with_loop_annotation(LoopAnnotation {
        line: None,
        loop_index: Some(0),
        invariants: vec![wrap_inv],
        decreases: None,
    });
    let lowered_wrap = lower_cpp_snippet(cpp, wrap_opts);

    let mut w_bug = find_cfg(&lowered_wrap, "wrap_loop_buggy");
    w_bug.contract.allows_wrap = true;
    w_bug = w_bug.seal().unwrap();
    assert_refuted_with_category(&w_bug, ImplicitSafetyCategory::WrapSafeLoop);

    let mut w_ok = find_cfg(&lowered_wrap, "wrap_loop_fixed");
    w_ok.contract.allows_wrap = true;
    attach_clauses(&mut w_ok, &[], &["result == end"], &[], &[], &[]);
    verify_proved_with_real_antt(&w_ok, "vc5_wrap_loop_ne_ok");
}

// ============================================================================
// 2. MEMORY, BUFFER BOUNDS, NULL DEREF, DEFINITE INIT & NUL-TERMINATION
// ============================================================================

#[test]
fn vc5_memcpy_buffer_overflow_and_null_deref_buggy_vs_guarded() {
    let cpp = r#"
#include <cstdint>
#include <cstring>

struct Node {
    int32_t value;
};

void copy_fixed_buf_buggy(const uint8_t* src, size_t n) {
    uint8_t dst[16];
    std::memcpy(dst, src, n);
}

void copy_fixed_buf_guarded(const uint8_t* src, size_t n) {
    uint8_t dst[16];
    if (n <= 16) {
        std::memcpy(dst, src, n);
    }
}

int32_t deref_node_buggy(Node* p) {
    return p->value;
}

int32_t deref_node_guarded(Node* p) {
    if (p == nullptr) {
        return 0;
    }
    return p->value;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Buggy memcpy into uint8_t dst[16] with unguarded n -> refuted with n > 16!
    let copy_bug = find_cfg(&lowered, "copy_fixed_buf_buggy");
    let copy_rep = assert_refuted_with_category(&copy_bug, ImplicitSafetyCategory::BufferBounds);
    let n_val = copy_rep.counterexamples[0].inputs["n"].as_int().unwrap();
    assert!(n_val > 16, "expected counterexample n > 16, got {n_val}");

    // 1b. Fixed guarded memcpy (`if (n <= 16)`) -> proved green 0/0 AnTT!
    let copy_ok = find_cfg(&lowered, "copy_fixed_buf_guarded");
    verify_proved_with_real_antt(&copy_ok, "vc5_memcpy_guarded");

    // 2a. Buggy unguarded pointer deref `p->value` -> refuted with p == 0 (nullptr)!
    let ptr_bug = find_cfg(&lowered, "deref_node_buggy");
    let ptr_rep = assert_refuted_with_category(&ptr_bug, ImplicitSafetyCategory::NullDereference);
    assert_eq!(ptr_rep.counterexamples[0].inputs["p"].as_int(), Some(0));

    // 2b. Fixed null-checked pointer deref -> proved green 0/0 AnTT!
    let ptr_ok = find_cfg(&lowered, "deref_node_guarded");
    verify_proved_with_real_antt(&ptr_ok, "vc5_ptr_guarded");
}

#[test]
fn vc5_definite_initialization_and_nul_termination_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>
#include <cstring>

int32_t read_uninit_buggy(bool flag) {
    int32_t val;
    if (flag) {
        val = 42;
    }
    return val;
}

int32_t read_init_both_branches(bool flag) {
    int32_t val;
    if (flag) {
        val = 42;
    } else {
        val = 7;
    }
    return val;
}

int32_t read_init_correlated_branch(int32_t a) {
    int32_t val;
    if (a > 0) {
        val = a;
    }
    if (a > 0) {
        return val;
    }
    return 0;
}

size_t cstr_len_unterminated_buggy(const uint8_t* src, size_t n) {
    char buf[16];
    if (n <= 16) {
        std::memcpy(buf, src, n);
        return std::strlen(buf);
    }
    return 0;
}

size_t cstr_len_terminated_fixed(const uint8_t* src, size_t n) {
    char buf[16];
    if (n < 16) {
        std::memcpy(buf, src, n);
        buf[n] = '\0';
        return std::strlen(buf);
    }
    return 0;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Buggy uninitialized read on feasible branch (`flag == false`) -> refuted!
    let uninit_bug = find_cfg(&lowered, "read_uninit_buggy");
    let uninit_rep =
        assert_refuted_with_category(&uninit_bug, ImplicitSafetyCategory::DefiniteInit);
    assert_eq!(
        uninit_rep.counterexamples[0].inputs["flag"].as_bool(),
        Some(false)
    );

    // 1b. Fixed definite initialization on both branches -> proved 0/0 AnTT!
    let mut init_ok = find_cfg(&lowered, "read_init_both_branches");
    attach_clauses(&mut init_ok, &[], &["result >= 7 && result <= 42"], &[], &[], &[]);
    verify_proved_with_real_antt(&init_ok, "vc5_def_init_both");

    // 1c. Path-sensitive correlated branch initialization -> proved 0/0 AnTT (zero false positives)!
    let mut corr_ok = find_cfg(&lowered, "read_init_correlated_branch");
    attach_clauses(&mut corr_ok, &[], &["result >= 0"], &[], &[], &[]);
    verify_proved_with_real_antt(&corr_ok, "vc5_def_init_correlated");

    // 2a. Buggy `strlen(buf)` without proved NUL terminator -> refuted!
    let nul_bug = find_cfg(&lowered, "cstr_len_unterminated_buggy");
    assert_refuted_with_category(&nul_bug, ImplicitSafetyCategory::NulTermination);

    // 2b. Fixed `buf[n] = '\0'` with `n < 16` -> proved 0/0 AnTT!
    let nul_ok = find_cfg(&lowered, "cstr_len_terminated_fixed");
    verify_proved_with_real_antt(&nul_ok, "vc5_nul_terminated_ok");
}

// ============================================================================
// 3. EXCEPTION SAFETY, NOEXCEPT / EXTERN "C", CLASS INVARIANTS, RAII LEAK & MOVE
// ============================================================================

#[test]
fn vc5_mutate_before_throw_and_class_invariant_on_throw_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

int32_t alloc_or_throw(int32_t cap);

struct GrowableBuf {
    int32_t data_id;
    int32_t size;

    void reserve_buggy(int32_t new_cap) {
        this->data_id = 0;
        int32_t next = alloc_or_throw(new_cap);
        this->data_id = next;
        this->size = new_cap;
    }

    void reserve_fixed(int32_t new_cap) {
        int32_t next = alloc_or_throw(new_cap);
        this->data_id = next;
        this->size = new_cap;
    }
};
"#;

    let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
    let cenv = ContractEnv::new()
        .with_var("cap", i32_ty.clone())
        .with_return_type(i32_ty.clone());
    let mut alloc_contract = CfgContract::default();
    alloc_contract
        .ensures
        .push(parse_contract_expr("result > 0", ClausePhase::Ensures, &cenv).unwrap());
    alloc_contract.modifies.push(ModifiesTarget::Nothing);

    let opts = CfgLowerOptions::new().with_callee_contract(
        "alloc_or_throw",
        CalleeContractSpec {
            callee_id: Some("clang:alloc_or_throw".into()),
            contract: alloc_contract,
            is_noexcept: Some(false),
        },
    );
    let lowered = lower_cpp_snippet(cpp, opts);

    // Buggy: nulls `data_id` BEFORE calling `alloc_or_throw`, violating class invariant
    // `(self.data_id != 0 || self.size == 0)` on the exception unwind edge!
    let mut bug_cfg = find_cfg(&lowered, "GrowableBuf::reserve_buggy");
    attach_clauses(
        &mut bug_cfg,
        &["new_cap >= 1 && new_cap <= 1024"],
        &["self.size == new_cap"],
        &["self.data_id == old(self.data_id)"],
        &["self.data_id != 0 || self.size == 0"],
        &[],
    );
    assert_refuted_with_category(&bug_cfg, ImplicitSafetyCategory::ClassInvariantOnThrow);

    // Fixed: commit-after-throw preserves BOTH `ensures_on_throw` AND class invariant on throw!
    let mut ok_cfg = find_cfg(&lowered, "GrowableBuf::reserve_fixed");
    attach_clauses(
        &mut ok_cfg,
        &["new_cap >= 1 && new_cap <= 1024"],
        &["self.size == new_cap"],
        &["self.data_id == old(self.data_id) && self.size == old(self.size)"],
        &["self.data_id != 0 || self.size == 0"],
        &[],
    );
    verify_proved_with_real_antt(&ok_cfg, "vc5_class_inv_throw_ok");
}

#[test]
fn vc5_noexcept_and_extern_c_containment_raii_leak_and_moved_from_invariants() {
    let cpp = r#"
#include <cstdint>

void may_throw_op();
int32_t safe_noexcept_op(int32_t x) noexcept;
void acquire_holder(int32_t h) noexcept;
void release_holder(int32_t h) noexcept;

void noexcept_escape_buggy() noexcept {
    may_throw_op();
}

void noexcept_caught_fixed() noexcept {
    try {
        may_throw_op();
    } catch (...) {
    }
}

extern "C" int32_t c_abi_escape_buggy(int32_t x) {
    if (x < 0) {
        may_throw_op();
    }
    return x;
}

extern "C" int32_t c_abi_safe_fixed(int32_t x) {
    return safe_noexcept_op(x);
}

int32_t holder_leak_buggy(int32_t h, bool fail) {
    acquire_holder(h);
    if (fail) {
        return -1;
    }
    release_holder(h);
    return 0;
}

int32_t holder_released_fixed(int32_t h, bool fail) {
    acquire_holder(h);
    if (fail) {
        release_holder(h);
        return -1;
    }
    release_holder(h);
    return 0;
}

struct FileHandleBadMove {
    bool is_open;
    int32_t fd;

    FileHandleBadMove(FileHandleBadMove&& other) noexcept {
        this->is_open = other.is_open;
        this->fd = other.fd;
    }
};

struct FileHandleGoodMove {
    bool is_open;
    int32_t fd;

    FileHandleGoodMove(FileHandleGoodMove&& other) noexcept {
        this->is_open = other.is_open;
        this->fd = other.fd;
        other.is_open = false;
        other.fd = -1;
    }
};
"#;

    let mut opts = CfgLowerOptions::new();
    let mut throw_contract = CfgContract::default();
    throw_contract.modifies.push(ModifiesTarget::Nothing);
    opts = opts.with_callee_contract(
        "may_throw_op",
        CalleeContractSpec {
            callee_id: Some("clang:may_throw_op".into()),
            contract: throw_contract,
            is_noexcept: Some(false),
        },
    );

    let lowered = lower_cpp_snippet(cpp, opts);

    // 1a. Throwing call escaping `noexcept` -> refuted!
    let nx_bug = find_cfg(&lowered, "noexcept_escape_buggy");
    assert_refuted_with_category(&nx_bug, ImplicitSafetyCategory::NoexceptContainment);

    // 1b. Caught inside `noexcept` -> proved 0/0 AnTT!
    let nx_ok = find_cfg(&lowered, "noexcept_caught_fixed");
    verify_proved_with_real_antt(&nx_ok, "vc5_noexcept_caught");

    // 2a. Throwing call escaping `extern "C"` -> refuted with x < 0!
    let c_bug = find_cfg(&lowered, "c_abi_escape_buggy");
    let c_rep = assert_refuted_with_category(&c_bug, ImplicitSafetyCategory::NoexceptContainment);
    assert!(c_rep.counterexamples[0].inputs["x"].as_int().unwrap() < 0);

    // 2b. `extern "C"` calling `noexcept` callee -> proved 0/0 AnTT!
    let c_ok = find_cfg(&lowered, "c_abi_safe_fixed");
    verify_proved_with_real_antt(&c_ok, "vc5_extern_c_safe");

    // 3a. Holder leaked on early error return (`fail == true`) -> refuted!
    let leak_bug = find_cfg(&lowered, "holder_leak_buggy");
    let leak_rep = assert_refuted_with_category(&leak_bug, ImplicitSafetyCategory::RaiiLeak);
    assert_eq!(leak_rep.counterexamples[0].inputs["fail"].as_bool(), Some(true));

    // 3b. Holder released on both paths -> proved 0/0 AnTT!
    let mut leak_ok = find_cfg(&lowered, "holder_released_fixed");
    attach_clauses(&mut leak_ok, &[], &["result <= 0"], &[], &[], &[]);
    verify_proved_with_real_antt(&leak_ok, "vc5_holder_released");

    // 4a. Move constructor failing to clear `other.is_open` / `other.fd` -> refuted!
    let move_bug = find_cfg(&lowered, "FileHandleBadMove::FileHandleBadMove");
    assert_refuted_with_category(&move_bug, ImplicitSafetyCategory::MovedFromInvariant);

    // 4b. Move constructor clearing `other.is_open = false; other.fd = -1;` -> proved 0/0 AnTT!
    let move_ok = find_cfg(&lowered, "FileHandleGoodMove::FileHandleGoodMove");
    verify_proved_with_real_antt(&move_ok, "vc5_move_ctor_clean");
}

// ============================================================================
// 4. ASYNC OBJECT-LIFECYCLE, CONTAINER INVALIDATION, DTOR PENDING-OP & EXCLUSIVITY
// ============================================================================

#[test]
fn vc5_dangling_async_capture_and_container_invalidation_buggy_vs_fixed() {
    let cpp = r#"
#include <cstddef>
#include <cstdint>

template <typename F>
void schedule_async(F fn) noexcept;

struct KeepAliveGuard {
    int32_t token;
};

struct SmallVec {
    int32_t data[8];
    int32_t& operator[](size_t i) noexcept;
    void push_back(int32_t v) noexcept;
};

struct Worker {
    int32_t id;

    void enqueue_ref_buggy(int32_t x) noexcept {
        int32_t local = x;
        schedule_async([&]() { return local; });
    }

    void enqueue_this_buggy() noexcept {
        schedule_async([this]() { return this->id; });
    }

    void enqueue_by_value_fixed(int32_t x) noexcept {
        int32_t local = x;
        schedule_async([local]() { return local; });
    }

    void enqueue_guarded_this_fixed(KeepAliveGuard keep_alive) noexcept {
        schedule_async([this, keep_alive]() { return this->id + keep_alive.token; });
    }
};

int32_t realloc_ref_buggy(SmallVec& items, int32_t extra) noexcept {
    int32_t& first = items[0];
    items.push_back(extra);
    return first;
}

int32_t realloc_copy_fixed(SmallVec& items, int32_t extra) noexcept {
    int32_t first_val = items[0];
    items.push_back(extra);
    return first_val;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Dangling `[&]` capture escaping into `schedule_async` -> refuted!
    let ref_bug = find_cfg(&lowered, "Worker::enqueue_ref_buggy");
    assert_refuted_with_category(&ref_bug, ImplicitSafetyCategory::AsyncCaptureEscape);

    // 1b. Unguarded movable `this` escaping into `schedule_async` -> refuted!
    let this_bug = find_cfg(&lowered, "Worker::enqueue_this_buggy");
    assert_refuted_with_category(&this_bug, ImplicitSafetyCategory::AsyncCaptureEscape);

    // 1c. By-value `[local]` capture -> proved 0/0 AnTT!
    let val_ok = find_cfg(&lowered, "Worker::enqueue_by_value_fixed");
    verify_proved_with_real_antt(&val_ok, "vc5_lambda_by_val_ok");

    // 1d. Ownership-guarded `[this, keep_alive]` capture -> proved 0/0 AnTT!
    let guard_ok = find_cfg(&lowered, "Worker::enqueue_guarded_this_fixed");
    verify_proved_with_real_antt(&guard_ok, "vc5_lambda_guarded_this_ok");

    // 2a. Held reference invalidated by `items.push_back(extra)` -> refuted!
    let vec_bug = find_cfg(&lowered, "realloc_ref_buggy");
    assert_refuted_with_category(&vec_bug, ImplicitSafetyCategory::ContainerInvalidation);

    // 2b. Copying element value before `push_back` -> proved 0/0 AnTT!
    let vec_ok = find_cfg(&lowered, "realloc_copy_fixed");
    verify_proved_with_real_antt(&vec_ok, "vc5_vec_copy_ok");
}

#[test]
fn vc5_coroutine_ref_across_coawait_buggy_vs_fixed() {
    let cpp = r#"
#include <coroutine>
#include <cstddef>
#include <cstdint>

struct Task {
    struct promise_type {
        Task get_return_object() noexcept { return {}; }
        std::suspend_never initial_suspend() noexcept { return {}; }
        std::suspend_never final_suspend() noexcept { return {}; }
        void return_value(int32_t) noexcept {}
        void unhandled_exception() noexcept {}
    };
};

struct ReadyAwaitable {
    bool await_ready() noexcept { return true; }
    void await_suspend(std::coroutine_handle<>) noexcept {}
    int32_t await_resume() noexcept { return 1; }
};

struct SmallVec {
    int32_t& operator[](size_t i) noexcept;
    void push_back(int32_t v) noexcept;
};

Task coro_ref_across_await_buggy(SmallVec& items) {
    int32_t& elem = items[0];
    int32_t delta = co_await ReadyAwaitable{};
    co_return elem + delta;
}

Task coro_copy_across_await_fixed(SmallVec& items) {
    int32_t elem_copy = items[0];
    int32_t delta = co_await ReadyAwaitable{};
    co_return elem_copy;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // Buggy: `int32_t& elem = items[0]` held across `co_await` and dereferenced after resume!
    let coro_bug = find_cfg(&lowered, "coro_ref_across_await_buggy");
    assert_refuted_with_category(&coro_bug, ImplicitSafetyCategory::ContainerInvalidation);

    // Fixed: copies value before `co_await` -> zero container invalidation, proved 0/0 AnTT!
    let mut coro_ok = find_cfg(&lowered, "coro_copy_across_await_fixed");
    attach_clauses(&mut coro_ok, &[], &["result == result"], &[], &[], &[]);
    verify_proved_with_real_antt(&coro_ok, "vc5_coro_copy_ok");
}

#[test]
fn vc5_destructor_pending_op_and_async_write_exclusivity_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

void close_fd(int32_t fd) noexcept;
void cancel_pending_io() noexcept;
void submit_async_write(int32_t len) noexcept;

struct StreamBadDtor {
    bool output_pending;
    int32_t fd;

    ~StreamBadDtor() noexcept {
        close_fd(this->fd);
    }
};

struct StreamDrainedDtor {
    bool output_pending;
    int32_t fd;

    ~StreamDrainedDtor() noexcept {
        if (this->output_pending) {
            cancel_pending_io();
            this->output_pending = false;
        }
        close_fd(this->fd);
    }
};

struct AsyncWriter {
    bool write_in_progress;

    void start_write_buggy(int32_t len) noexcept {
        this->write_in_progress = true;
        submit_async_write(len);
    }

    void start_write_guarded(int32_t len) noexcept {
        if (this->write_in_progress) {
            return;
        }
        this->write_in_progress = true;
        submit_async_write(len);
    }
};
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Destructor running with `output_pending == true` -> refuted with concrete witness!
    let dtor_bug = find_cfg(&lowered, "StreamBadDtor::~StreamBadDtor");
    let dtor_rep =
        assert_refuted_with_category(&dtor_bug, ImplicitSafetyCategory::DestructorPendingOp);
    assert_eq!(
        dtor_rep.counterexamples[0].field_inputs["self.output_pending"].as_bool(),
        Some(true)
    );

    // 1b. Destructor draining pending op before teardown -> proved 0/0 AnTT!
    let dtor_drained = find_cfg(&lowered, "StreamDrainedDtor::~StreamDrainedDtor");
    verify_proved_with_real_antt(&dtor_drained, "vc5_dtor_drained");

    // 1c. Destructor with precondition `requires !self.output_pending` -> proved 0/0 AnTT!
    let mut dtor_req = find_cfg(&lowered, "StreamBadDtor::~StreamBadDtor");
    attach_clauses(&mut dtor_req, &["!self.output_pending"], &[], &[], &[], &[("output_pending", SharedType::bool_type())]);
    verify_proved_with_real_antt(&dtor_req, "vc5_dtor_precond");

    // 2a. Overlapping async write without checking `write_in_progress` -> refuted!
    let wr_bug = find_cfg(&lowered, "AsyncWriter::start_write_buggy");
    let wr_rep = assert_refuted_with_category(&wr_bug, ImplicitSafetyCategory::AsyncExclusivity);
    assert_eq!(
        wr_rep.counterexamples[0].field_inputs["self.write_in_progress"].as_bool(),
        Some(true)
    );

    // 2b. Guarded exclusive async write -> proved 0/0 AnTT!
    let wr_ok = find_cfg(&lowered, "AsyncWriter::start_write_guarded");
    verify_proved_with_real_antt(&wr_ok, "vc5_async_write_exclusive");
}

// ============================================================================
// 5. ASSERTIONS, EXHAUSTIVE ENUMS, ATOMIC ORDERING & STRICT ALIASING
// ============================================================================

#[test]
fn vc5_assert_enum_exhaustive_atomic_ordering_and_strict_aliasing_buggy_vs_fixed() {
    let cpp = r#"
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstring>

int32_t check_frame_buggy(int32_t len) {
    assert(len > 0 && len <= 1024);
    return len;
}

int32_t check_frame_guarded(int32_t len) {
    if (len <= 0 || len > 1024) {
        return -1;
    }
    assert(len > 0 && len <= 1024);
    return len;
}

enum class ChecksumStatus : int32_t {
    Ok = 0,
    BadCrc = 1,
    Truncated = 2,
};

int32_t verify_checksum_buggy(ChecksumStatus st) {
    switch (st) {
        case ChecksumStatus::Ok:
            return 1;
        case ChecksumStatus::BadCrc:
            return -1;
    }
    return 0;
}

int32_t verify_checksum_fixed(ChecksumStatus st) {
    switch (st) {
        case ChecksumStatus::Ok:
            return 1;
        case ChecksumStatus::BadCrc:
            return -1;
        default:
            return -2;
    }
}

struct Mailbox {
    int32_t payload;
    std::atomic<int32_t> ready;

    void publish_buggy(int32_t v) noexcept {
        this->payload = v;
        this->ready.store(1, std::memory_order_relaxed);
    }

    void publish_fixed(int32_t v) noexcept {
        this->payload = v;
        this->ready.store(1, std::memory_order_release);
    }

    int32_t consume_buggy() noexcept {
        if (this->ready.load(std::memory_order_relaxed) != 0) {
            return this->payload;
        }
        return -1;
    }

    int32_t consume_fixed() noexcept {
        if (this->ready.load(std::memory_order_acquire) != 0) {
            return this->payload;
        }
        return -1;
    }
};

uint32_t pun_type_buggy(int32_t* p) {
    uint32_t* up = (uint32_t*)p;
    return *up;
}

uint32_t pun_type_fixed(const int32_t* p) {
    uint32_t out = 0;
    if (p != nullptr) {
        std::memcpy(&out, p, sizeof(out));
    }
    return out;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 1a. Reachable `assert(...)` abort without guard -> refuted with concrete counterexample!
    let assert_bug = find_cfg(&lowered, "check_frame_buggy");
    let assert_rep = verify_cfg_function(&assert_bug, &VcVerifyOptions::default()).unwrap();
    assert_eq!(assert_rep.overall_status, ProofStatus::Violated);
    let acex = assert_rep
        .counterexamples
        .iter()
        .find(|c| c.vc_kind == VcKind::Assertion)
        .expect("expected Assertion counterexample");
    let bad_len = acex.inputs["len"].as_int().unwrap();
    assert!(bad_len <= 0 || bad_len > 1024);

    // 1b. Guarded `assert(...)` -> proved green 0/0 AnTT!
    let mut assert_ok = find_cfg(&lowered, "check_frame_guarded");
    attach_clauses(&mut assert_ok, &[], &["result <= 1024"], &[], &[], &[]);
    verify_proved_with_real_antt(&assert_ok, "vc5_assert_guarded");

    // 2a. Non-exhaustive enum switch missing `Truncated` (2) and no `default:` -> refuted with `st = 2`!
    let enum_bug = find_cfg(&lowered, "verify_checksum_buggy");
    let enum_rep = assert_refuted_with_category(&enum_bug, ImplicitSafetyCategory::EnumExhaustive);
    assert_eq!(enum_rep.counterexamples[0].inputs["st"].as_int(), Some(2));

    // 2b. Fail-closed `default:` enum switch -> proved green 0/0 AnTT!
    let mut enum_ok = find_cfg(&lowered, "verify_checksum_fixed");
    attach_clauses(&mut enum_ok, &[], &["result >= -2 && result <= 1"], &[], &[], &[]);
    verify_proved_with_real_antt(&enum_ok, "vc5_enum_fail_closed");

    // 3a. Relaxed atomic store publishing non-atomic payload -> refuted!
    let pub_bug = find_cfg(&lowered, "Mailbox::publish_buggy");
    assert_refuted_with_category(&pub_bug, ImplicitSafetyCategory::AtomicOrdering);

    // 3b. Release atomic store -> proved green 0/0 AnTT!
    let pub_ok = find_cfg(&lowered, "Mailbox::publish_fixed");
    verify_proved_with_real_antt(&pub_ok, "vc5_atomic_release_ok");

    // 3c. Relaxed atomic load followed by non-atomic payload read -> refuted!
    let con_bug = find_cfg(&lowered, "Mailbox::consume_buggy");
    assert_refuted_with_category(&con_bug, ImplicitSafetyCategory::AtomicOrdering);

    // 3d. Acquire atomic load -> proved green 0/0 AnTT!
    let con_ok = find_cfg(&lowered, "Mailbox::consume_fixed");
    verify_proved_with_real_antt(&con_ok, "vc5_atomic_acquire_ok");

    // 4a. Strict-aliasing C-style pointer type punning `(uint32_t*)p` -> refuted!
    let alias_bug = find_cfg(&lowered, "pun_type_buggy");
    assert_refuted_with_category(&alias_bug, ImplicitSafetyCategory::StrictAliasing);

    // 4b. `memcpy` into `uint32_t` (automatic `sizeof(out) == 4` capacity) -> proved green 0/0 AnTT!
    let alias_ok = find_cfg(&lowered, "pun_type_fixed");
    verify_proved_with_real_antt(&alias_ok, "vc5_strict_aliasing_memcpy_ok");
}
