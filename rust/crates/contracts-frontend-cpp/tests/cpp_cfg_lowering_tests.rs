//! Real Clang integration tests for VC-3 C++ function body lowering
//! (`Clang AST JSON` -> `contracts_ir::CfgFunction`).
//!
//! Every test invokes a real `clang++` driver on genuine C++20 source files
//! (zero mock ASTs or synthetic body summaries) and verifies canonical
//! validation (`cfg.validate()`), sealing (`cfg.seal()`), deterministic SHA-256
//! fingerprinting, strict `#[serde(deny_unknown_fields)]` JSON round-trips,
//! and fail-closed `CfgStmt::UnsupportedIrConstruct` handling.

use contracts_frontend_cpp::{
    collect_unsupported_constructs, lower_cpp_file_to_cfg, CalleeContractSpec, CfgLowerOptions,
    CfgLoweredFunction, LoopAnnotation,
};
use contracts_ir::{
    ArithmeticDomain, CfgContract, CfgFunction, CfgStmt, CfgTerminator, ModifiesTarget,
    OutcomeKind, OverflowMode, SharedExpr, SharedType,
};
use contracts_schema::{is_valid_sha256_hex, sha256_bytes};
use contracts_sidecar::{parse_contract_expr, parse_modifies_clause, ClausePhase, ContractEnv};
use serde_json::json;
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
    panic!("clang++ is required for VC-3 C++ CFG lowering tests");
}

fn lower_snippet(
    rel_name: &str,
    cpp_source: &str,
    extra_args: &[&str],
    options: CfgLowerOptions,
) -> Vec<CfgLoweredFunction> {
    let tmp = TempDir::new().expect("tempdir");
    let src_path = tmp.path().join(rel_name);
    if let Some(parent) = src_path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(&src_path, cpp_source).expect("write cpp source");

    let sha = sha256_bytes(cpp_source.as_bytes());
    let opts = options
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("test-cpp20");

    let mut args = vec!["-std=c++20".to_string()];
    args.extend(extra_args.iter().map(|s| s.to_string()));

    let clang = find_clang_driver();
    lower_cpp_file_to_cfg(
        &clang,
        tmp.path(),
        &src_path,
        &args,
        None,
        &opts,
        Duration::from_secs(30),
    )
    .expect("lower_cpp_file_to_cfg succeeded")
}

fn find_fn<'a>(lowered: &'a [CfgLoweredFunction], symbol: &str) -> &'a CfgLoweredFunction {
    lowered
        .iter()
        .find(|f| f.cfg.symbol == symbol)
        .unwrap_or_else(|| {
            let syms: Vec<&str> = lowered.iter().map(|f| f.cfg.symbol.as_str()).collect();
            panic!("function `{symbol}` not found; available: {syms:?}")
        })
}

fn all_stmts(cfg: &CfgFunction) -> Vec<&CfgStmt> {
    cfg.blocks
        .iter()
        .flat_map(|bb| bb.statements.iter())
        .collect()
}

// ============================================================================
// 1. Branching arithmetic, widths/signedness, overflow modes & narrowing casts
// ============================================================================

#[test]
fn vc3_branching_switch_ternary_short_circuit_and_narrowing_casts() {
    let cpp = r#"
#include <cstdint>

enum class Mode : uint8_t { Add = 1, Sub = 2, Wrap = 3 };

int32_t branch_arith(int64_t big, uint32_t u1, uint32_t u2, int32_t a, int32_t b, Mode m) {
    int32_t narrowed = big;
    uint32_t wrapped = u1 + u2;
    int32_t res = 0;

    if (a > 0 && b > 0) {
        res = a + b;
    } else if (a < 0 || b < 0) {
        res = (a > b) ? (a - b) : (b - a);
    } else {
        res = (int32_t)wrapped;
    }

    switch (m) {
        case Mode::Add:
            return res + narrowed;
        case Mode::Sub:
        case Mode::Wrap:
            return (int32_t)(wrapped + (uint32_t)res);
        default:
            return 0;
    }
}
"#;

    let lowered = lower_snippet("src/arith.cpp", cpp, &[], CfgLowerOptions::new());
    let f = find_fn(&lowered, "branch_arith");
    let cfg = &f.cfg;

    assert!(!f.has_unsupported_constructs(), "unexpected unsupported: {:?}", f.unsupported);
    cfg.validate().expect("CFG validates");

    // Verify exact parameter widths & signedness (including enum class Mode : uint8_t).
    assert_eq!(cfg.params.len(), 6);
    assert_eq!(
        cfg.params[0].ty,
        SharedType::integer(64, true, Some("int64_t".into()))
    );
    assert_eq!(
        cfg.params[1].ty,
        SharedType::integer(32, false, Some("uint32_t".into()))
    );
    assert_eq!(
        cfg.params[5].ty,
        SharedType::integer(8, false, Some("Mode".into()))
    );
    assert_eq!(
        cfg.return_type,
        SharedType::integer(32, true, Some("int32_t".into()))
    );

    // Verify switch terminator with enum constant values 1, 2, 3.
    let switch_term = cfg.blocks.iter().find_map(|bb| match &bb.terminator {
        CfgTerminator::Switch { cases, .. } => Some(cases),
        _ => None,
    });
    let cases = switch_term.expect("expected CfgTerminator::Switch");
    let case_vals: Vec<i128> = cases.iter().map(|c| c.value).collect();
    assert!(case_vals.contains(&1));
    assert!(case_vals.contains(&2));
    assert!(case_vals.contains(&3));
    // Stacked cases 2 and 3 share the same target block.
    let t2 = cases.iter().find(|c| c.value == 2).unwrap().target;
    let t3 = cases.iter().find(|c| c.value == 3).unwrap().target;
    assert_eq!(t2, t3);

    // Verify SSA phi nodes were emitted for short-circuit `&&`/`||`, ternary `?:`, and `if`/`else`.
    let phi_count: usize = cfg.blocks.iter().map(|bb| bb.phis.len()).sum();
    assert!(
        phi_count >= 3,
        "expected >= 3 SSA phi nodes across short-circuit/ternary/if merges, got {phi_count}"
    );

    // Verify signed arithmetic has `OverflowMode::Undefined` + `BinaryFits` assert,
    // unsigned addition has `OverflowMode::Modulo2Bits`, and implicit narrowing has `Fits` + `Convert`.
    let stmts = all_stmts(cfg);
    let has_binary_fits = stmts.iter().any(|s| {
        matches!(
            s,
            CfgStmt::Assert { condition, .. }
                if matches!(condition.as_ref(), SharedExpr::BinaryFits { operator, .. } if operator == "+")
        )
    });
    assert!(has_binary_fits, "expected BinaryFits overflow check for signed addition");

    let has_narrowing_fits = stmts.iter().any(|s| {
        matches!(
            s,
            CfgStmt::Assert { condition, .. }
                if matches!(condition.as_ref(), SharedExpr::Fits { .. })
        )
    });
    assert!(has_narrowing_fits, "expected Fits check for implicit int64_t -> int32_t narrowing");

    let has_unsigned_wrap = stmts.iter().any(|s| {
        matches!(
            s,
            CfgStmt::Assign { value, .. }
                if matches!(
                    value.as_ref(),
                    SharedExpr::Binary {
                        operator,
                        domain,
                        outcomes,
                        ..
                    } if operator == "+"
                        && domain.arithmetic == ArithmeticDomain::Machine
                        && domain.overflow == OverflowMode::Modulo2Bits
                        && outcomes == &vec![OutcomeKind::Normal]
                )
        )
    });
    assert!(has_unsigned_wrap, "expected Modulo2Bits wrapping domain on uint32_t addition");

    let has_convert = stmts.iter().any(|s| {
        matches!(
            s,
            CfgStmt::Assign { value, .. } if matches!(value.as_ref(), SharedExpr::Convert { .. })
        )
    });
    assert!(has_convert, "expected explicit SharedExpr::Convert for narrowing cast");
}

// ============================================================================
// 2. Loops (`for`, `while`, `do`) with LoopHeader, phis, break/continue
// ============================================================================

#[test]
fn vc3_loops_for_while_do_with_headers_invariants_phis_and_break_continue() {
    let cpp = r#"
#include <cstddef>
#include <cstdint>

int32_t sum_loops(const int32_t* arr, size_t n, int32_t limit) {
    int32_t acc = 0;
    for (size_t i = 0; i < n; ++i) {
        if (arr[i] < 0) {
            continue;
        }
        if (arr[i] > limit) {
            break;
        }
        acc += arr[i];
    }

    int32_t j = 0;
    while (j < limit) {
        acc += 1;
        j++;
    }

    do {
        limit--;
    } while (limit > 0);

    return acc;
}
"#;

    let env = ContractEnv::new()
        .with_var("n", SharedType::integer(64, false, Some("size_t".into())))
        .with_var("acc", SharedType::integer(32, true, Some("int32_t".into())));
    let inv_expr = parse_contract_expr("n >= 0", ClausePhase::Invariant, &env).expect("invariant");
    let dec_expr = parse_contract_expr("n", ClausePhase::Decreases, &env).expect("decreases");

    let opts = CfgLowerOptions::new().with_loop_annotation(LoopAnnotation {
        line: None,
        loop_index: Some(0),
        invariants: vec![inv_expr.clone()],
        decreases: Some(dec_expr.clone()),
    });

    let lowered = lower_snippet("src/loops.cpp", cpp, &[], opts);
    let f = find_fn(&lowered, "sum_loops");
    let cfg = &f.cfg;

    assert!(!f.has_unsupported_constructs(), "unexpected unsupported: {:?}", f.unsupported);
    cfg.validate().expect("CFG with 3 loops validates");

    let headers: Vec<_> = cfg
        .blocks
        .iter()
        .filter_map(|bb| bb.loop_header.as_ref().map(|lh| (bb, lh)))
        .collect();
    assert_eq!(headers.len(), 3, "expected 3 LoopHeaders (for, while, do)");

    // First loop (`for`) has our attached invariant & decreases ranking term.
    let (for_bb, for_lh) = headers[0];
    assert_eq!(for_lh.invariants, vec![inv_expr]);
    assert_eq!(for_lh.decreases, Some(dec_expr));
    assert!(!for_lh.body_blocks.is_empty());
    assert!(!for_lh.back_edges.is_empty());
    // Loop header must carry SSA phis for mutated loop variables (`i`, `acc`).
    assert!(
        for_bb.phis.len() >= 2,
        "expected >= 2 loop header phis (i, acc), got {}",
        for_bb.phis.len()
    );
    for phi in &for_bb.phis {
        assert!(
            phi.incoming.len() >= 2,
            "loop header phi `{}` must merge entry + back-edge",
            phi.target.name
        );
    }

    // All 3 loop headers have non-empty back_edges and body_blocks.
    for (_, lh) in &headers {
        assert!(!lh.body_blocks.is_empty());
        assert!(!lh.back_edges.is_empty());
    }
}

// ============================================================================
// 3. Struct/class member field ops, ctor initializers, indexing & SliceCopy
// ============================================================================

#[test]
fn vc3_fields_ctors_indexing_and_memcpy_memmove_slice_copy() {
    let cpp = r#"
#include <cstddef>
#include <cstdint>
#include <cstring>

struct Buffer {
    uint8_t* data;
    size_t len;

    Buffer(uint8_t* p, size_t n) : data(p), len(n) {}

    uint8_t read_and_patch(size_t idx, uint8_t v) {
        uint8_t prev = this->data[idx];
        this->data[idx] = v;
        this->len = this->len + 1;
        return prev;
    }
};

void copy_regions(Buffer* dst_buf, Buffer src_buf, size_t off, size_t n) {
    size_t total = dst_buf->len + src_buf.len;
    if (total > 0) {
        std::memcpy(dst_buf->data + off, src_buf.data, n);
        std::memmove(dst_buf->data, src_buf.data + off, n);
    }
}
"#;

    let lowered = lower_snippet("src/buffer.cpp", cpp, &[], CfgLowerOptions::new());

    // Verify constructor lowers member initializers to FieldStore on `this`.
    let ctor = find_fn(&lowered, "Buffer::Buffer");
    assert!(!ctor.has_unsupported_constructs());
    assert_eq!(ctor.cfg.params[0].name, "this");
    let ctor_stores: Vec<&str> = all_stmts(&ctor.cfg)
        .into_iter()
        .filter_map(|s| match s {
            CfgStmt::FieldStore { field, .. } => Some(field.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(ctor_stores, vec!["data", "len"]);

    // Verify method lowers `this->data[idx]` -> FieldLoad + IndexLoad + IndexStore + FieldStore.
    let method = find_fn(&lowered, "Buffer::read_and_patch");
    assert!(!method.has_unsupported_constructs());
    let mstmts = all_stmts(&method.cfg);
    assert!(mstmts.iter().any(|s| matches!(s, CfgStmt::FieldLoad { field, .. } if field == "data")));
    assert!(mstmts.iter().any(|s| matches!(s, CfgStmt::IndexLoad { .. })));
    assert!(mstmts.iter().any(|s| matches!(s, CfgStmt::IndexStore { .. })));
    assert!(mstmts.iter().any(|s| matches!(s, CfgStmt::FieldStore { field, .. } if field == "len")));

    // Verify `ptr->len`, `obj.len`, and `memcpy`/`memmove` -> `CfgStmt::SliceCopy`.
    let copy_fn = find_fn(&lowered, "copy_regions");
    assert!(!copy_fn.has_unsupported_constructs());
    let cstmts = all_stmts(&copy_fn.cfg);
    let field_loads: Vec<&str> = cstmts
        .iter()
        .filter_map(|s| match s {
            CfgStmt::FieldLoad { field, .. } => Some(field.as_str()),
            _ => None,
        })
        .collect();
    assert!(field_loads.contains(&"len"));
    assert!(field_loads.contains(&"data"));

    let slice_copies: Vec<_> = cstmts
        .iter()
        .filter(|s| matches!(s, CfgStmt::SliceCopy { .. }))
        .collect();
    assert_eq!(
        slice_copies.len(),
        2,
        "expected 2 SliceCopy nodes (memcpy + memmove)"
    );
}

// ============================================================================
// 4. Exception handling: throw, try/catch, throwing calls & RAII unwind blocks
// ============================================================================

#[test]
fn vc3_exceptions_try_catch_throwing_calls_and_raii_destructor_unwind() {
    let cpp = r#"
struct ScopedLock {
    int* state;
    ~ScopedLock() noexcept { *state = 0; }
};

void may_fail(int x);

int guarded_work(int* lock_state, int x) {
    ScopedLock lock{lock_state};
    try {
        may_fail(x);
        if (x < 0) {
            throw x;
        }
        return x;
    } catch (int err) {
        return err;
    } catch (...) {
        throw;
    }
}
"#;

    let env = ContractEnv::new().with_var("x", SharedType::integer(32, true, Some("int".into())));
    let eot = parse_contract_expr("x >= 0 || x < 0", ClausePhase::EnsuresOnThrow, &env)
        .expect("ensures_on_throw");
    let fn_contract = CfgContract {
        ensures_on_throw: vec![eot.clone()],
        ..Default::default()
    };
    let callee_contract = CalleeContractSpec {
        callee_id: Some("clang:may_fail".into()),
        contract: CfgContract {
            ensures_on_throw: vec![eot],
            ..Default::default()
        },
        is_noexcept: Some(false),
    };

    let opts = CfgLowerOptions::new()
        .with_function_contract("guarded_work", fn_contract)
        .with_callee_contract("may_fail", callee_contract);

    let lowered = lower_snippet("src/eh.cpp", cpp, &[], opts);
    let f = find_fn(&lowered, "guarded_work");
    let cfg = &f.cfg;

    assert!(!f.has_unsupported_constructs(), "unexpected unsupported: {:?}", f.unsupported);
    cfg.validate().expect("exception CFG validates");

    // 1. Potentially-throwing `may_fail(x)` has explicit `unwind` edge carrying `ensures_on_throw`.
    let call_unwind = all_stmts(cfg).into_iter().find_map(|s| match s {
        CfgStmt::Call {
            callee_symbol,
            unwind,
            ..
        } if callee_symbol == "may_fail" => unwind.as_ref(),
        _ => None,
    });
    let call_edge = call_unwind.expect("expected UnwindEdge on non-noexcept call `may_fail`");
    assert_eq!(call_edge.ensures_on_throw.len(), 1);

    // 2. Explicit `throw x;` and rethrow `throw;` lowered to `CfgTerminator::Throw`.
    let throw_terms: Vec<_> = cfg
        .blocks
        .iter()
        .filter(|bb| matches!(bb.terminator, CfgTerminator::Throw { .. }))
        .collect();
    assert!(
        throw_terms.len() >= 2,
        "expected >= 2 Throw terminators (`throw x` and `throw;`), got {}",
        throw_terms.len()
    );

    // 3. Unwind path from rethrow (`catch (...) { throw; }`) runs `ScopedLock::~ScopedLock`
    // in a cleanup block terminating with `CfgTerminator::Unwind`.
    let has_raii_unwind_cleanup = cfg.blocks.iter().any(|bb| {
        matches!(bb.terminator, CfgTerminator::Unwind { .. })
            && bb.statements.iter().any(|s| {
                matches!(
                    s,
                    CfgStmt::Call { callee_symbol, .. }
                        if callee_symbol == "ScopedLock::~ScopedLock"
                )
            })
    });
    assert!(
        has_raii_unwind_cleanup,
        "expected RAII unwind cleanup block invoking ScopedLock::~ScopedLock before Unwind"
    );
}

// ============================================================================
// 5. Modular callee contract resolution & sidecar CfgContract attachment
// ============================================================================

#[test]
fn vc3_callee_contract_resolution_and_sidecar_contract_attachment() {
    let cpp = r#"
#include <cstdint>

uint64_t checked_step(uint64_t x) noexcept;

uint64_t run_pipeline(uint64_t n) {
    uint64_t a = checked_step(n);
    return a + 1;
}
"#;

    let env = ContractEnv::new()
        .with_var("n", SharedType::integer(64, false, Some("uint64_t".into())))
        .with_var("x", SharedType::integer(64, false, Some("uint64_t".into())))
        .with_return_type(SharedType::integer(64, false, Some("uint64_t".into())));

    let callee_req = parse_contract_expr("x < 1000", ClausePhase::Requires, &env).unwrap();
    let callee_ens = parse_contract_expr("result >= x", ClausePhase::Ensures, &env).unwrap();
    let callee_mod = parse_modifies_clause("nothing", &env).unwrap();

    let fn_req = parse_contract_expr("n < 500", ClausePhase::Requires, &env).unwrap();
    let fn_ens = parse_contract_expr("result > n", ClausePhase::Ensures, &env).unwrap();

    let opts = CfgLowerOptions::new()
        .with_callee_contract(
            "checked_step",
            CalleeContractSpec {
                callee_id: Some("clang:checked_step".into()),
                contract: CfgContract {
                    requires: vec![callee_req.clone()],
                    ensures: vec![callee_ens.clone()],
                    modifies: callee_mod.clone(),
                    ..Default::default()
                },
                is_noexcept: Some(true),
            },
        )
        .with_function_contract(
            "run_pipeline",
            CfgContract {
                requires: vec![fn_req.clone()],
                ensures: vec![fn_ens.clone()],
                modifies: vec![ModifiesTarget::Nothing],
                ..Default::default()
            },
        );

    let lowered = lower_snippet("src/pipeline.cpp", cpp, &[], opts);
    let f = find_fn(&lowered, "run_pipeline");
    let cfg = &f.cfg;

    assert!(!f.has_unsupported_constructs());
    cfg.validate().expect("CFG with contracts validates");
    assert_eq!(cfg.contract.requires, vec![fn_req]);
    assert_eq!(cfg.contract.ensures, vec![fn_ens]);
    assert_eq!(cfg.contract.modifies, vec![ModifiesTarget::Nothing]);

    let call = all_stmts(cfg)
        .into_iter()
        .find(|s| matches!(s, CfgStmt::Call { callee_symbol, .. } if callee_symbol == "checked_step"))
        .expect("expected resolved checked_step call");
    match call {
        CfgStmt::Call {
            callee_id,
            callee_requires,
            callee_ensures,
            callee_modifies,
            unwind,
            result_binding,
            ..
        } => {
            assert_eq!(callee_id.as_deref(), Some("clang:checked_step"));
            assert_eq!(callee_requires, &vec![callee_req]);
            assert_eq!(callee_ensures, &vec![callee_ens]);
            assert_eq!(callee_modifies, &callee_mod);
            assert!(unwind.is_none(), "noexcept callee must not emit unwind edge");
            assert!(result_binding.is_some());
        }
        _ => unreachable!(),
    }
}

// ============================================================================
// 6. assert(...), std::atomic orderings, lambda [&]/this captures & co_await
// ============================================================================

#[test]
fn vc3_assert_atomic_orderings_lambda_captures_and_coawait_sites() {
    let cpp = r#"
#include <atomic>
#include <cassert>
#include <coroutine>
#include <cstdint>

struct Task {
    struct promise_type {
        Task get_return_object() { return {}; }
        std::suspend_never initial_suspend() noexcept { return {}; }
        std::suspend_never final_suspend() noexcept { return {}; }
        void return_value(int) {}
        void unhandled_exception() {}
    };
};

struct ReadyInt {
    bool await_ready() noexcept { return true; }
    void await_suspend(std::coroutine_handle<>) noexcept {}
    int await_resume() noexcept { return 42; }
};

struct Worker {
    int base;

    Task async_step(int& ext_ref) {
        auto cb = [this, &ext_ref](int x) { return this->base + ext_ref + x; };
        int v = co_await ReadyInt{};
        co_return cb(v);
    }
};

uint64_t atomic_ops_fn(std::atomic<uint64_t>* counter, uint64_t delta) {
    assert(delta > 0);
    uint64_t cur = counter->load(std::memory_order_acquire);
    counter->store(cur + delta, std::memory_order_release);
    uint64_t prev = counter->fetch_add(1, std::memory_order_acq_rel);
    return prev + counter->load();
}
"#;

    let lowered = lower_snippet("src/async_atomic.cpp", cpp, &[], CfgLowerOptions::new());

    // 1. Verify `assert(delta > 0)` and `std::atomic` orderings.
    let af = find_fn(&lowered, "atomic_ops_fn");
    assert!(!af.has_unsupported_constructs(), "unexpected unsupported: {:?}", af.unsupported);
    af.cfg.validate().expect("atomic CFG validates");

    let has_assert = all_stmts(&af.cfg).into_iter().any(|s| {
        matches!(s, CfgStmt::Assert { message, .. } if message.contains("delta > 0"))
    });
    assert!(has_assert, "expected CfgStmt::Assert for `assert(delta > 0)`");

    assert_eq!(af.atomic_ops.len(), 4, "expected 4 atomic ops (load, store, fetch_add, load)");
    assert_eq!(af.atomic_ops[0].op, "load");
    assert_eq!(af.atomic_ops[0].ordering, "memory_order_acquire");
    assert_eq!(af.atomic_ops[1].op, "store");
    assert_eq!(af.atomic_ops[1].ordering, "memory_order_release");
    assert_eq!(af.atomic_ops[2].op, "fetch_add");
    assert_eq!(af.atomic_ops[2].ordering, "memory_order_acq_rel");
    assert_eq!(af.atomic_ops[3].op, "load");
    assert_eq!(af.atomic_ops[3].ordering, "memory_order_seq_cst");
    assert!(af.cfg.metadata.attributes.contains_key("cpp.atomic_ops"));

    // 2. Verify coroutine `Worker::async_step` records lambda `[this, &ext_ref]` and `co_await`.
    let cf = find_fn(&lowered, "Worker::async_step");
    assert!(!cf.has_unsupported_constructs(), "unexpected unsupported: {:?}", cf.unsupported);
    cf.cfg.validate().expect("coroutine CFG validates");

    assert_eq!(cf.cfg.metadata.attributes.get("cpp.is_coroutine").map(String::as_str), Some("true"));
    assert_eq!(cf.lambda_captures.len(), 1);
    assert!(cf.lambda_captures[0].captures_this, "must record `this` capture");
    assert!(cf.lambda_captures[0].captures_by_ref, "must record `&ext_ref` capture");
    assert!(cf.lambda_captures[0]
        .captures
        .iter()
        .any(|c| c.name == "ext_ref" && c.mode == "by-ref"));

    assert_eq!(cf.coawait_sites.len(), 1);
    assert!(cf.coawait_sites[0].active_ref_captures.contains(&"this".to_string()));
    assert!(cf.coawait_sites[0].active_ref_captures.contains(&"ext_ref".to_string()));
    assert!(cf.cfg.metadata.attributes.contains_key("cpp.lambda_captures"));
    assert!(cf.cfg.metadata.attributes.contains_key("cpp.coawait_sites"));
}

// ============================================================================
// 7. Negative controls: fail-closed UnsupportedIrConstruct (never silently dropped)
// ============================================================================

#[test]
fn vc3_fail_closed_emits_unsupported_ir_construct_for_asm_goto_va_arg_and_reinterpret_cast() {
    let cpp = r#"
#include <cstdarg>
#include <cstdint>

int unsafe_ops(int x, ...) {
    asm volatile("" : "+r"(x));
    va_list ap;
    va_start(ap, x);
    int extra = va_arg(ap, int);
    va_end(ap);
    uintptr_t raw = reinterpret_cast<uintptr_t>(&x);
    if (raw == 0) {
        goto done;
    }
    x += extra;
done:
    return x;
}
"#;

    let lowered = lower_snippet("src/unsafe.cpp", cpp, &[], CfgLowerOptions::new());
    let f = find_fn(&lowered, "unsafe_ops");
    let cfg = &f.cfg;

    // Must still produce a structurally valid, sealed CFG that explicitly fails closed.
    cfg.validate().expect("fail-closed CFG must still validate");
    assert!(cfg.has_unsupported_constructs());
    assert!(f.has_unsupported_constructs());

    let diags = collect_unsupported_constructs(cfg);
    assert_eq!(diags.len(), f.unsupported.len());
    let constructs: Vec<&str> = diags.iter().map(|d| d.construct.as_str()).collect();
    assert!(constructs.contains(&"inline_asm"), "expected inline_asm in {constructs:?}");
    assert!(constructs.contains(&"va_arg"), "expected va_arg in {constructs:?}");
    assert!(
        constructs.contains(&"reinterpret_cast"),
        "expected reinterpret_cast in {constructs:?}"
    );
    assert!(constructs.contains(&"goto"), "expected goto in {constructs:?}");
}

// ============================================================================
// 8. Canonical sealing, deterministic SHA-256 fingerprinting & deny_unknown_fields
// ============================================================================

#[test]
fn vc3_deterministic_fingerprint_and_strict_json_roundtrip() {
    let cpp = r#"
int clamp_positive(int x, int hi) {
    if (x < 0) {
        return 0;
    }
    return (x > hi) ? hi : x;
}
"#;

    let run1 = lower_snippet("src/clamp.cpp", cpp, &[], CfgLowerOptions::new());
    let run2 = lower_snippet("src/clamp.cpp", cpp, &[], CfgLowerOptions::new());
    let f1 = find_fn(&run1, "clamp_positive");
    let f2 = find_fn(&run2, "clamp_positive");

    let fp1 = f1.cfg.fingerprint.as_deref().expect("sealed fingerprint");
    let fp2 = f2.cfg.fingerprint.as_deref().expect("sealed fingerprint");
    assert!(is_valid_sha256_hex(fp1));
    assert_eq!(fp1, fp2, "fingerprints must be deterministic across repeated Clang runs");

    // Re-sealing preserves identical fingerprint.
    let resealed = f1.cfg.clone().seal().expect("re-seal succeeds");
    assert_eq!(resealed.fingerprint.as_deref(), Some(fp1));

    // JSON round-trip preserves exact equality.
    let json_str = serde_json::to_string_pretty(&f1.cfg).expect("serialize CfgFunction");
    let decoded: CfgFunction = serde_json::from_str(&json_str).expect("deserialize CfgFunction");
    assert_eq!(f1.cfg, decoded);

    // Unknown field injection fails closed (`#[serde(deny_unknown_fields)]`).
    let mut injected = serde_json::to_value(&f1.cfg).expect("to_value");
    injected
        .as_object_mut()
        .unwrap()
        .insert("extra_untrusted".into(), json!(123));
    let err = serde_json::from_value::<CfgFunction>(injected).unwrap_err();
    assert!(err.to_string().contains("unknown field"));

    // Tampered fingerprint fails closed on deserialization.
    let mut tampered = serde_json::to_value(&f1.cfg).expect("to_value");
    tampered
        .as_object_mut()
        .unwrap()
        .insert("fingerprint".into(), json!("0".repeat(64)));
    let err = serde_json::from_value::<CfgFunction>(tampered).unwrap_err();
    assert!(err.to_string().contains("fingerprint mismatch"));
}

// ============================================================================
// 9. Extra coverage: std::span, trapping overflow mode, multi-RAII reverse order,
//    dual-ordering CAS, instantiated vs uninstantiated templates
// ============================================================================

#[test]
fn vc3_span_trapping_overflow_multi_raii_cas_and_templates() {
    let cpp = r#"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <span>

struct OuterGuard {
    int* p;
    ~OuterGuard() noexcept { *p = 1; }
};

struct InnerGuard {
    int* p;
    ~InnerGuard() noexcept { *p = 2; }
};

void throw_with_two_guards(int* a, int* b) {
    OuterGuard g1{a};
    InnerGuard g2{b};
    throw 7;
}

uint8_t touch_span(std::span<uint8_t> s, size_t i) {
    if (i < s.size()) {
        s[i] = 9;
        return s[i];
    }
    return 0;
}

bool cas_dual_order(std::atomic<uint64_t>* cell, uint64_t expected, uint64_t desired) {
    return cell->compare_exchange_strong(
        expected, desired, std::memory_order_acq_rel, std::memory_order_acquire);
}

int32_t trap_signed_add(int32_t a, int32_t b) {
    return a + b;
}

template<typename T>
T instantiated_add(T a, T b) {
    return a + b;
}

int call_instantiated(int x, int y) {
    return instantiated_add(x, y);
}

template<typename T>
T uninstantiated_tpl(T a, T b) {
    return a.compute(b);
}
"#;

    let opts = CfgLowerOptions::new().with_signed_overflow_mode(OverflowMode::Trap);
    let lowered = lower_snippet("src/extra.cpp", cpp, &[], opts);

    // 1. Multi-RAII reverse destruction order on unwind (`~InnerGuard` BEFORE `~OuterGuard`).
    let raii = find_fn(&lowered, "throw_with_two_guards");
    assert!(!raii.has_unsupported_constructs());
    let unwind_calls: Vec<&str> = raii
        .cfg
        .blocks
        .iter()
        .filter(|bb| matches!(bb.terminator, CfgTerminator::Unwind { .. }))
        .flat_map(|bb| bb.statements.iter())
        .filter_map(|s| match s {
            CfgStmt::Call { callee_symbol, .. } => Some(callee_symbol.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(
        unwind_calls,
        vec!["InnerGuard::~InnerGuard", "OuterGuard::~OuterGuard"]
    );

    // 2. `std::span<uint8_t>` -> Collection, `.size()` -> SliceLen, `s[i]` -> IndexStore + IndexLoad.
    let span_fn = find_fn(&lowered, "touch_span");
    assert!(!span_fn.has_unsupported_constructs());
    assert!(matches!(
        &span_fn.cfg.params[0].ty,
        SharedType::Collection { kind_tag, .. } if kind_tag == "span"
    ));
    let span_stmts = all_stmts(&span_fn.cfg);
    assert!(span_stmts.iter().any(|s| matches!(s, CfgStmt::IndexStore { .. })));
    assert!(span_stmts.iter().any(|s| matches!(s, CfgStmt::IndexLoad { .. })));

    // 3. `compare_exchange_strong` extracts both success & failure memory orderings.
    let cas = find_fn(&lowered, "cas_dual_order");
    assert!(!cas.has_unsupported_constructs());
    assert_eq!(cas.atomic_ops.len(), 1);
    assert_eq!(cas.atomic_ops[0].op, "compare_exchange_strong");
    assert_eq!(cas.atomic_ops[0].ordering, "memory_order_acq_rel");
    assert_eq!(
        cas.atomic_ops[0].failure_ordering.as_deref(),
        Some("memory_order_acquire")
    );

    // 4. Trapping signed overflow mode produces `OverflowMode::Trap` + `OutcomeKind::OverflowTrap`.
    let trap_fn = find_fn(&lowered, "trap_signed_add");
    assert!(!trap_fn.has_unsupported_constructs());
    let has_trap_add = trap_fn.cfg.blocks.iter().any(|bb| {
        matches!(
            &bb.terminator,
            CfgTerminator::Return { value: Some(v), .. }
                if matches!(
                    v.as_ref(),
                    SharedExpr::Binary { domain, outcomes, .. }
                        if domain.overflow == OverflowMode::Trap
                            && outcomes.contains(&OutcomeKind::OverflowTrap)
                )
        )
    });
    assert!(has_trap_add, "expected OverflowMode::Trap + OverflowTrap outcome");

    // 5. Instantiated template lowers cleanly; uninstantiated template fails closed.
    let inst = find_fn(&lowered, "instantiated_add");
    assert!(!inst.has_unsupported_constructs());
    assert_eq!(inst.cfg.return_type, SharedType::integer(32, true, Some("int".into())));

    let uninst = find_fn(&lowered, "uninstantiated_tpl");
    assert!(uninst.has_unsupported_constructs());
    assert!(uninst
        .unsupported
        .iter()
        .any(|d| d.construct == "dependent_template_ast"));
}
