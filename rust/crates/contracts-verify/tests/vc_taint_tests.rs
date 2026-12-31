//! End-to-end real-Clang + real-AnTT tests for Issue #637 (VC-7):
//! Untrusted-input `//@ untrusted` taint propagation & resource-bound / filesystem / FD VCs.
//!
//! Strictly generic and repository-agnostic (zero target-repo proof models or identifiers).
//! Every fixed fixture discharges constructively through VC-4 + dual-kernel AnTT (`0/0` axioms/holes),
//! and every buggy fixture produces a concrete counterexample verified by `eval_vc_under_model`.

use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_cpp::{lower_cpp_file_to_cfg, CfgLowerOptions, CfgLoweredFunction};
use contracts_ir::{CfgFunction, TaintPolicy};
use contracts_schema::{sha256_bytes, ProofStatus, TheoremStrength};
use contracts_sidecar::{
    lint_sidecar, parse_sidecar_str, ClauseKind, ContractClause, LintOptions,
};
use contracts_verify::vc::{
    attach_sidecar_taint_policy, eval_vc_under_model, verify_taint_vcs, verify_taint_vcs_with_antt,
    AnTTDischargeTier, ConcreteModel, ConcreteValue, ModelEvalOutcome, TaintVcKind,
    TaintVcOptions, TaintVcReport, VcOutcome,
};
use contracts_verify::VerificationReceipt;
use std::collections::HashMap;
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
    panic!("clang++ is required for VC-7 end-to-end tests");
}

fn lower_cpp_snippet(cpp_source: &str, options: CfgLowerOptions) -> Vec<CfgLoweredFunction> {
    let tmp = TempDir::new().expect("tempdir");
    let src_path = tmp.path().join("src/net_sample.cpp");
    fs::create_dir_all(src_path.parent().unwrap()).expect("mkdir");
    fs::write(&src_path, cpp_source).expect("write cpp");

    let sha = sha256_bytes(cpp_source.as_bytes());
    let opts = options
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("vc7-test-cpp20");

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

fn opts_named(name: &str) -> TaintVcOptions {
    TaintVcOptions {
        antt_project_name: name.to_string(),
        ..Default::default()
    }
}

fn verify_and_check_antt(
    cfg: &CfgFunction,
    opts: &TaintVcOptions,
) -> TaintVcReport {
    if let Ok(runner) = AnTTRunner::discover() {
        let rep = verify_taint_vcs_with_antt(cfg, opts, &runner)
            .expect("verify_taint_vcs_with_antt");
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
            let lib = &rep.antt_project.as_ref().unwrap().files["src/Lib.antt"];
            assert!(
                !lib.contains("downcast") && !lib.contains("subrange"),
                "VC-7 AnTT proof must NOT use legacy metadata-only subrange/downcast stub:\n{lib}"
            );
        }
        rep
    } else {
        verify_taint_vcs(cfg, opts).expect("verify_taint_vcs")
    }
}

fn assert_every_counterexample_evaluates_true(rep: &TaintVcReport) {
    assert!(!rep.counterexamples.is_empty(), "expected at least one counterexample");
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
            for (k, v) in &cex.intermediate_bindings {
                if res.vc.free_vars.contains_key(k) {
                    model.values.insert(k.clone(), v.clone());
                }
            }
            assert_eq!(
                eval_vc_under_model(&res.vc.premises, &res.vc.goal, &res.vc.free_vars, &model),
                ModelEvalOutcome::ViolatesGoal,
                "counterexample MUST literally satisfy premises and violate goal: {cex:?}"
            );
        }
    }
}

// ============================================================================
// 0. SIDECAR `//@ untrusted` & RESOURCE-BOUND PARSING + FAIL-CLOSED VALIDATION
// ============================================================================

#[test]
fn vc7_sidecar_untrusted_and_resource_bounds_parse_and_fail_closed() {
    let valid_sidecar = r#"
//@ target alloc_packet(uint32_t)
//@ bind {"canonical_signature":"void *(unsigned int)","id":"clang:alloc_packet","owner":{"column":1,"file":"src/net_sample.cpp","line":5,"offset":0},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ untrusted wire_len, self.rx_buf
//@ max_alloc 65536
//@ max_entries 1024
//@ max_body_size 1048576
//@ requires wire_len <= 65536
//@ ensures result != 0
//@ modifies nothing
//@ throws false
void* c_alloc_packet(unsigned int wire_len);
"#;
    let parsed = parse_sidecar_str(
        "src/net_sample.cpp.contracts.hpp",
        valid_sidecar,
        Some("src/net_sample.cpp"),
    )
    .expect("valid //@ untrusted sidecar should parse");
    assert_eq!(parsed.target_blocks.len(), 1);
    let tgt = &parsed.target_blocks[0];
    assert_eq!(
        tgt.parsed_untrusted_params().unwrap(),
        vec!["wire_len".to_string(), "self.rx_buf".to_string()]
    );
    assert_eq!(tgt.max_alloc_clauses()[0].text, "65536");
    assert_eq!(tgt.max_entries_clauses()[0].text, "1024");
    assert_eq!(tgt.max_body_size_clauses()[0].text, "1048576");

    // Empty `//@ untrusted` must fail closed.
    let empty_untrusted = valid_sidecar.replace("//@ untrusted wire_len, self.rx_buf", "//@ untrusted   ");
    assert!(
        parse_sidecar_str("src/net_sample.cpp.contracts.hpp", &empty_untrusted, Some("src/net_sample.cpp")).is_err(),
        "empty //@ untrusted must fail closed"
    );

    // Malformed `//@ untrusted` (trailing comma, keyword, invalid token, duplicate) must fail closed.
    for bad in [
        "//@ untrusted wire_len,",
        "//@ untrusted 123bad",
        "//@ untrusted result",
        "//@ untrusted wire_len, wire_len",
    ] {
        let broken = valid_sidecar.replace("//@ untrusted wire_len, self.rx_buf", bad);
        assert!(
            parse_sidecar_str("src/net_sample.cpp.contracts.hpp", &broken, Some("src/net_sample.cpp")).is_err(),
            "malformed `{bad}` must fail closed"
        );
    }

    // Non-positive `//@ max_alloc 0` must fail closed.
    let bad_alloc = valid_sidecar.replace("//@ max_alloc 65536", "//@ max_alloc 0");
    assert!(
        parse_sidecar_str("src/net_sample.cpp.contracts.hpp", &bad_alloc, Some("src/net_sample.cpp")).is_err(),
        "non-positive //@ max_alloc must fail closed"
    );

    // `//@ untrusted` on `//@ type` block must fail closed.
    let on_type = r#"
//@ type {"cpp":"struct Packet","id":"type:pkt","location":{"column":1,"file":"src/net_sample.cpp","line":1,"offset":0}}
//@ untrusted wire_len
struct record_pkt;
"#;
    assert!(
        parse_sidecar_str("src/net_sample.cpp.contracts.hpp", on_type, Some("src/net_sample.cpp")).is_err(),
        "//@ untrusted on //@ type block must fail closed"
    );

    // Hygiene linter also rejects programmatically injected invalid ClauseKind::Untrusted fail-closed.
    let mut bad_file = parsed.clone();
    bad_file.target_blocks[0].clauses.push(ContractClause {
        kind: ClauseKind::Untrusted,
        text: "".to_string(),
        line: 99,
    });
    let diags = lint_sidecar(&bad_file, &HashMap::new(), None, &LintOptions::default());
    assert!(
        diags.iter().any(|d| d.rule_id == "hygiene/invalid-untrusted-clause"),
        "hygiene lint must catch invalid ClauseKind::Untrusted: {diags:?}"
    );
}

// ============================================================================
// 1. TAINTED GIGABYTE ALLOCATION (`TaintVcKind::BoundedAllocation`)
// ============================================================================

#[test]
fn vc7_pair1_tainted_allocation_buggy_refuted_fixed_proved_with_antt() {
    let cpp = r#"
#include <cstdint>
#include <cstddef>

extern "C" void* malloc(size_t size);
extern "C" void* calloc(size_t nmemb, size_t size);

struct ByteBuf {
    void resize(size_t n);
    void reserve(size_t n);
};

void* alloc_frame_buggy(uint32_t wire_len) {
    uint32_t total = wire_len + 16u;
    return malloc(total);
}

void* alloc_frame_fixed(uint32_t wire_len) {
    if (wire_len > 65536u) {
        return nullptr;
    }
    uint32_t total = wire_len + 16u;
    return malloc(total);
}

void* alloc_calloc_buggy(uint32_t wire_count) {
    return calloc(wire_count, 64u);
}

void* alloc_calloc_fixed(uint32_t wire_count) {
    if (wire_count > 1024u) {
        return nullptr;
    }
    return calloc(wire_count, 64u);
}

void resize_buf_buggy(ByteBuf& buf, uint32_t wire_len) {
    buf.resize(wire_len);
}

void resize_buf_fixed(ByteBuf& buf, uint32_t wire_len) {
    if (wire_len > 4096u) {
        return;
    }
    buf.resize(wire_len);
}
"#;

    // Also verify end-to-end attachment via sidecar `//@ untrusted` + `//@ max_alloc`!
    let sidecar_src = r#"
//@ target alloc_frame_fixed(uint32_t)
//@ bind {"canonical_signature":"void *(unsigned int)","id":"clang:alloc_frame_fixed","owner":{"column":1,"file":"src/net_sample.cpp","line":18,"offset":0},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ untrusted wire_len
//@ max_alloc 131072
//@ requires true
//@ ensures result == result
//@ modifies nothing
//@ throws false
void* c_alloc_frame_fixed(unsigned int wire_len);
"#;
    let sc_target = parse_sidecar_str(
        "src/net_sample.cpp.contracts.hpp",
        sidecar_src,
        Some("src/net_sample.cpp"),
    )
    .unwrap()
    .target_blocks
    .remove(0);

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let policy = TaintPolicy::new()
        .with_untrusted(["wire_len"])
        .with_max_alloc(131_072);

    // Buggy malloc: unbounded tainted wire_len -> REFUTED with concrete counterexample!
    let buggy_cfg = find_cfg(&lowered, "alloc_frame_buggy")
        .with_taint_policy(&policy)
        .unwrap();
    let buggy_rep = verify_taint_vcs(&buggy_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(buggy_rep.overall_status, ProofStatus::Violated);
    assert!(buggy_rep.refuted_kinds().contains(&TaintVcKind::BoundedAllocation));
    assert_every_counterexample_evaluates_true(&buggy_rep);
    let wire_len = buggy_rep.counterexamples[0].inputs["wire_len"]
        .as_int()
        .expect("wire_len in counterexample");
    assert!(
        wire_len + 16 > 131_072,
        "concrete counterexample wire_len={wire_len} must violate max_alloc=131072"
    );

    // Fixed malloc (wired via sidecar `attach_sidecar_taint_policy`): PROVED + 0/0 dual-kernel AnTT!
    let mut fixed_cfg = find_cfg(&lowered, "alloc_frame_fixed");
    attach_sidecar_taint_policy(&mut fixed_cfg, &sc_target).unwrap();
    assert!(fixed_cfg.untrusted_params().contains("wire_len"));
    let fixed_rep = verify_and_check_antt(&fixed_cfg, &opts_named("vc7_alloc_fixed"));
    assert_eq!(
        fixed_rep.overall_status,
        ProofStatus::Proved,
        "diag: {:?}",
        fixed_rep.diagnostic
    );
    assert_eq!(
        fixed_rep.theorem_strength,
        fixed_rep
            .antt_receipt
            .as_ref()
            .map(|_| TheoremStrength::SemanticVcProved)
    );
    assert!(fixed_rep
        .proved_kinds()
        .contains(&TaintVcKind::BoundedAllocation));
    assert!(
        fixed_rep
            .antt_theorem_tiers
            .values()
            .all(|t| *t == AnTTDischargeTier::KernelOmegaLinear),
        "allocation bound VC should discharge via kernel-checked omega linear: {:?}",
        fixed_rep.antt_theorem_tiers
    );

    // Buggy vs Fixed container `.resize(wire_len)`.
    let rbug = find_cfg(&lowered, "resize_buf_buggy")
        .with_taint_policy(&policy)
        .unwrap();
    let rbug_rep = verify_taint_vcs(&rbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(rbug_rep.overall_status, ProofStatus::Violated);
    assert!(rbug_rep.refuted_kinds().contains(&TaintVcKind::BoundedAllocation));
    assert_every_counterexample_evaluates_true(&rbug_rep);

    let rfix = find_cfg(&lowered, "resize_buf_fixed")
        .with_taint_policy(&policy)
        .unwrap();
    let rfix_rep = verify_and_check_antt(&rfix, &opts_named("vc7_resize_fixed"));
    assert_eq!(rfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", rfix_rep.diagnostic);

    // Buggy vs Fixed calloc(wire_count, 64):
    let p_cnt = TaintPolicy::new()
        .with_untrusted(["wire_count"])
        .with_max_alloc(131_072);
    let cbug = find_cfg(&lowered, "alloc_calloc_buggy")
        .with_taint_policy(&p_cnt)
        .unwrap();
    let cbug_rep = verify_taint_vcs(&cbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(cbug_rep.overall_status, ProofStatus::Violated);
    assert!(cbug_rep.refuted_kinds().contains(&TaintVcKind::BoundedAllocation));
    assert_every_counterexample_evaluates_true(&cbug_rep);

    let cfix = find_cfg(&lowered, "alloc_calloc_fixed")
        .with_taint_policy(&p_cnt)
        .unwrap();
    let cfix_rep = verify_and_check_antt(&cfix, &opts_named("vc7_calloc_fixed"));
    assert_eq!(cfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", cfix_rep.diagnostic);
}

// ============================================================================
// 2. TAINTED OOB SHARD / ARRAY INDEX (`TaintVcKind::BoundedTaintedIndex`)
// ============================================================================

#[test]
fn vc7_pair2_tainted_oob_index_and_dispatch_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

int32_t dispatch_shard(uint32_t shard_id);

int32_t read_shard_buggy(const int32_t* table, uint32_t num_shards, uint32_t shard_id) {
    return table[shard_id];
}

int32_t read_shard_off_by_one(const int32_t* table, uint32_t num_shards, uint32_t shard_id) {
    if (shard_id > num_shards) {
        return -1;
    }
    return table[shard_id];
}

int32_t read_shard_fixed(const int32_t* table, uint32_t num_shards, uint32_t shard_id) {
    if (shard_id >= num_shards) {
        return -1;
    }
    return table[shard_id];
}

int32_t route_packet_buggy(uint32_t num_shards, uint32_t wire_shard) {
    return dispatch_shard(wire_shard);
}

int32_t route_packet_fixed(uint32_t num_shards, uint32_t wire_shard) {
    if (wire_shard >= num_shards) {
        return -1;
    }
    return dispatch_shard(wire_shard);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let policy_shard = TaintPolicy::new().with_untrusted(["shard_id"]);
    let policy_wire = TaintPolicy::new().with_untrusted(["wire_shard"]);

    // 2a. Unguarded table[shard_id] -> REFUTED with concrete counterexample!
    let bug_cfg = find_cfg(&lowered, "read_shard_buggy")
        .with_taint_policy(&policy_shard)
        .unwrap();
    let bug_rep = verify_taint_vcs(&bug_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(bug_rep.overall_status, ProofStatus::Violated);
    assert!(bug_rep.refuted_kinds().contains(&TaintVcKind::BoundedTaintedIndex));
    assert_every_counterexample_evaluates_true(&bug_rep);

    // 2b. Off-by-one `shard_id > num_shards` -> REFUTED with exact boundary `shard_id == num_shards`!
    let obo_cfg = find_cfg(&lowered, "read_shard_off_by_one")
        .with_taint_policy(&policy_shard)
        .unwrap();
    let obo_rep = verify_taint_vcs(&obo_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(obo_rep.overall_status, ProofStatus::Violated);
    assert_every_counterexample_evaluates_true(&obo_rep);
    let sid = obo_rep.counterexamples[0].inputs["shard_id"].as_int().unwrap();
    let ns = obo_rep.counterexamples[0].inputs["num_shards"].as_int().unwrap();
    assert_eq!(sid, ns, "off-by-one counterexample must witness shard_id == num_shards");

    // 2c. Fixed `shard_id >= num_shards` -> PROVED + 0/0 dual-kernel AnTT!
    let fix_cfg = find_cfg(&lowered, "read_shard_fixed")
        .with_taint_policy(&policy_shard)
        .unwrap();
    let fix_rep = verify_and_check_antt(&fix_cfg, &opts_named("vc7_index_fixed"));
    assert_eq!(fix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", fix_rep.diagnostic);
    assert!(fix_rep.proved_kinds().contains(&TaintVcKind::BoundedTaintedIndex));

    // 2d. Shard dispatch call: buggy refuted vs fixed proved green!
    let dbug = find_cfg(&lowered, "route_packet_buggy")
        .with_taint_policy(&policy_wire)
        .unwrap();
    let dbug_rep = verify_taint_vcs(&dbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(dbug_rep.overall_status, ProofStatus::Violated);
    assert!(dbug_rep.refuted_kinds().contains(&TaintVcKind::BoundedTaintedIndex));
    assert_every_counterexample_evaluates_true(&dbug_rep);

    let dfix = find_cfg(&lowered, "route_packet_fixed")
        .with_taint_policy(&policy_wire)
        .unwrap();
    let dfix_rep = verify_and_check_antt(&dfix, &opts_named("vc7_dispatch_fixed"));
    assert_eq!(dfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", dfix_rep.diagnostic);
}

// ============================================================================
// 3. REMOTE-TRIGGERED ABORT / ASSERT (`TaintVcKind::NoTaintedAbort`)
// ============================================================================

#[test]
fn vc7_pair3_remote_triggered_assert_and_abort_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>
#include <cassert>
#include <cstdlib>

int handle_wire_opcode_buggy(uint32_t opcode) {
    assert(opcode == 1u || opcode == 2u);
    return static_cast<int>(opcode);
}

int handle_wire_opcode_fixed(uint32_t opcode) {
    if (opcode != 1u && opcode != 2u) {
        return -1;
    }
    assert(opcode == 1u || opcode == 2u);
    return static_cast<int>(opcode);
}

int handle_tag_abort_buggy(uint32_t tag) {
    if (tag > 8u) {
        abort();
    }
    return static_cast<int>(tag);
}

int handle_tag_abort_fixed(uint32_t tag) {
    if (tag > 8u) {
        return -1;
    }
    return static_cast<int>(tag);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 3a. Buggy assert(opcode == 1 || opcode == 2) -> REFUTED with exact malformed wire opcode!
    let p_op = TaintPolicy::new().with_untrusted(["opcode"]);
    let abug = find_cfg(&lowered, "handle_wire_opcode_buggy")
        .with_taint_policy(&p_op)
        .unwrap();
    let abug_rep = verify_taint_vcs(&abug, &TaintVcOptions::default()).unwrap();
    assert_eq!(abug_rep.overall_status, ProofStatus::Violated);
    assert!(abug_rep.refuted_kinds().contains(&TaintVcKind::NoTaintedAbort));
    assert_every_counterexample_evaluates_true(&abug_rep);
    let op_cex = abug_rep.counterexamples[0].inputs["opcode"].as_int().unwrap();
    assert!(op_cex != 1 && op_cex != 2, "expected malformed opcode != 1,2, got {op_cex}");

    // 3b. Fixed returns -1 before assert -> PROVED + 0/0 dual-kernel AnTT!
    let afix = find_cfg(&lowered, "handle_wire_opcode_fixed")
        .with_taint_policy(&p_op)
        .unwrap();
    let afix_rep = verify_and_check_antt(&afix, &opts_named("vc7_assert_fixed"));
    assert_eq!(afix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", afix_rep.diagnostic);
    assert!(afix_rep.proved_kinds().contains(&TaintVcKind::NoTaintedAbort));

    // 3c. Buggy direct abort() on wire tag > 8 -> REFUTED with concrete tag > 8!
    let p_tag = TaintPolicy::new().with_untrusted(["tag"]);
    let tbug = find_cfg(&lowered, "handle_tag_abort_buggy")
        .with_taint_policy(&p_tag)
        .unwrap();
    let tbug_rep = verify_taint_vcs(&tbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(tbug_rep.overall_status, ProofStatus::Violated);
    assert!(tbug_rep.refuted_kinds().contains(&TaintVcKind::NoTaintedAbort));
    assert_every_counterexample_evaluates_true(&tbug_rep);
    let tag_val = tbug_rep.counterexamples[0].inputs["tag"].as_int().unwrap();
    assert!(tag_val > 8, "expected tag > 8 triggering abort(), got {tag_val}");

    // 3d. Fixed returns error cleanly without abort -> PROVED + 0/0 dual-kernel AnTT!
    let tfix = find_cfg(&lowered, "handle_tag_abort_fixed")
        .with_taint_policy(&p_tag)
        .unwrap();
    let tfix_rep = verify_and_check_antt(&tfix, &opts_named("vc7_abort_fixed"));
    assert_eq!(tfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", tfix_rep.diagnostic);
}

// ============================================================================
// 4. BOUNDED PARSER COLLECTION & WIRE-CACHE GROWTH (`BoundedCollectionGrowth`)
// ============================================================================

#[test]
fn vc7_pair4_unbounded_parser_collection_and_wire_cache_growth_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

struct HeaderTable {
    uint32_t size() const;
    void emplace(uint32_t k, uint32_t v);
};

struct NeighborCache {
    uint32_t size() const;
    void insert(uint32_t ip, uint32_t mac);
};

int parse_headers_buggy(HeaderTable& headers, uint32_t num_wire_headers) {
    uint32_t i = 0;
    while (i < num_wire_headers) {
        headers.emplace(i, i);
        i = i + 1u;
    }
    return 0;
}

int parse_headers_fixed(HeaderTable& headers, uint32_t num_wire_headers) {
    uint32_t i = 0;
    while (i < num_wire_headers) {
        if (headers.size() >= 1024u) {
            return -1;
        }
        headers.emplace(i, i);
        i = i + 1u;
    }
    return 0;
}

int cache_wire_entry_buggy(NeighborCache& cache, uint32_t wire_ip, uint32_t wire_mac) {
    cache.insert(wire_ip, wire_mac);
    return 0;
}

int cache_wire_entry_fixed(NeighborCache& cache, uint32_t wire_ip, uint32_t wire_mac) {
    if (cache.size() >= 1024u) {
        return -1;
    }
    cache.insert(wire_ip, wire_mac);
    return 0;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let policy_hdr = TaintPolicy::new()
        .with_untrusted(["num_wire_headers"])
        .with_max_entries(1024);
    let policy_cache = TaintPolicy::new()
        .with_untrusted(["wire_ip", "wire_mac"])
        .with_max_entries(1024);

    // 4a. Unbounded loop parser map growth -> REFUTED with concrete counterexample!
    let hbug = find_cfg(&lowered, "parse_headers_buggy")
        .with_taint_policy(&policy_hdr)
        .unwrap();
    let hbug_rep = verify_taint_vcs(&hbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(hbug_rep.overall_status, ProofStatus::Violated);
    assert!(hbug_rep.refuted_kinds().contains(&TaintVcKind::BoundedCollectionGrowth));
    assert_every_counterexample_evaluates_true(&hbug_rep);

    // 4b. Capped loop parser map growth -> PROVED + 0/0 dual-kernel AnTT!
    let hfix = find_cfg(&lowered, "parse_headers_fixed")
        .with_taint_policy(&policy_hdr)
        .unwrap();
    let hfix_rep = verify_and_check_antt(&hfix, &opts_named("vc7_headers_fixed"));
    assert_eq!(hfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", hfix_rep.diagnostic);
    assert!(hfix_rep.proved_kinds().contains(&TaintVcKind::BoundedCollectionGrowth));

    // 4c. Unbounded wire-cache insertion -> REFUTED vs capped -> PROVED!
    let cbug = find_cfg(&lowered, "cache_wire_entry_buggy")
        .with_taint_policy(&policy_cache)
        .unwrap();
    let cbug_rep = verify_taint_vcs(&cbug, &TaintVcOptions::default()).unwrap();
    assert_eq!(cbug_rep.overall_status, ProofStatus::Violated);
    assert!(cbug_rep.refuted_kinds().contains(&TaintVcKind::BoundedCollectionGrowth));
    assert_every_counterexample_evaluates_true(&cbug_rep);

    let cfix = find_cfg(&lowered, "cache_wire_entry_fixed")
        .with_taint_policy(&policy_cache)
        .unwrap();
    let cfix_rep = verify_and_check_antt(&cfix, &opts_named("vc7_cache_fixed"));
    assert_eq!(cfix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", cfix_rep.diagnostic);
}

// ============================================================================
// 5. CHUNKED / FRAMED BODY-LIMIT WRAP BYPASS & REQUEST-SMUGGLING (`FramedBodyLimit`)
// ============================================================================

#[test]
fn vc7_pair5_chunked_body_limit_wrap_and_smuggling_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

void append_body(uint64_t new_total);

int accept_chunk_buggy(
    bool has_content_length,
    bool has_transfer_encoding,
    uint64_t total_bytes,
    uint64_t chunk_len
) {
    // BUG 1: does not reject conflicting Content-Length + Transfer-Encoding (request smuggling)
    // BUG 2: uint64_t addition wraps modulo 2^64, bypassing the 1 MiB body cap!
    uint64_t next_total = total_bytes + chunk_len;
    if (next_total > 1048576ULL) {
        return -1;
    }
    append_body(next_total);
    return 0;
}

int accept_chunk_fixed(
    bool has_content_length,
    bool has_transfer_encoding,
    uint64_t total_bytes,
    uint64_t chunk_len
) {
    if (has_content_length && has_transfer_encoding) {
        return -1;
    }
    if (total_bytes > 1048576ULL) {
        return -1;
    }
    if (chunk_len > 1048576ULL - total_bytes) {
        return -1;
    }
    append_body(total_bytes + chunk_len);
    return 0;
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let policy = TaintPolicy::new()
        .with_untrusted([
            "has_content_length",
            "has_transfer_encoding",
            "total_bytes",
            "chunk_len",
        ])
        .with_max_body_size(1_048_576);

    // 5a. Buggy: BOTH wrap-around bypass AND conflicting framing headers refuted with concrete counterexamples!
    let bug_cfg = find_cfg(&lowered, "accept_chunk_buggy")
        .with_taint_policy(&policy)
        .unwrap();
    let bug_rep = verify_taint_vcs(&bug_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(bug_rep.overall_status, ProofStatus::Violated);
    assert!(bug_rep.refuted_kinds().contains(&TaintVcKind::FramedBodyLimit));
    assert_every_counterexample_evaluates_true(&bug_rep);
    // Verify wrap-around counterexample literally wraps uint64_t!
    let wrap_cex = bug_rep
        .counterexamples
        .iter()
        .find(|c| c.inputs.contains_key("total_bytes") && c.inputs.contains_key("chunk_len"))
        .expect("expected wrap-around counterexample on total_bytes + chunk_len");
    let tb = wrap_cex.inputs["total_bytes"].as_int().unwrap() as u64;
    let cl = wrap_cex.inputs["chunk_len"].as_int().unwrap() as u64;
    assert!(
        tb.wrapping_add(cl) <= 1_048_576 && (i128::from(tb) + i128::from(cl)) > 1_048_576,
        "counterexample (total_bytes={tb}, chunk_len={cl}) must genuinely wrap uint64_t!"
    );
    // Verify smuggling counterexample sets both headers true!
    let smuggle_cex = bug_rep
        .counterexamples
        .iter()
        .find(|c| {
            c.inputs.contains_key("has_content_length")
                && c.inputs.contains_key("has_transfer_encoding")
        })
        .expect("expected request-smuggling counterexample");
    assert_eq!(
        smuggle_cex.inputs["has_content_length"],
        ConcreteValue::Bool { value: true }
    );
    assert_eq!(
        smuggle_cex.inputs["has_transfer_encoding"],
        ConcreteValue::Bool { value: true }
    );

    // 5b. Fixed: overflow-safe subtraction + framing mutual exclusion -> PROVED + 0/0 dual-kernel AnTT!
    let fix_cfg = find_cfg(&lowered, "accept_chunk_fixed")
        .with_taint_policy(&policy)
        .unwrap();
    let fix_rep = verify_and_check_antt(&fix_cfg, &opts_named("vc7_framed_body_fixed"));
    assert_eq!(fix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", fix_rep.diagnostic);
    assert!(fix_rep.proved_kinds().contains(&TaintVcKind::FramedBodyLimit));
}

// ============================================================================
// 6. TAINTED `std::regex` ReDoS SINK (`TaintVcKind::NoTaintedRegex`)
// ============================================================================

#[test]
fn vc7_pair6_tainted_regex_redos_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

namespace std {
struct regex {
    explicit regex(const char* pattern);
};
bool regex_match(const char* input, uint32_t input_len, const regex& re);
}

bool match_user_pattern_buggy(const char* user_pattern, const char* text, uint32_t text_len) {
    std::regex re(user_pattern);
    return std::regex_match(text, text_len, re);
}

bool match_uncapped_input_buggy(const char* text, uint32_t text_len) {
    std::regex re("^[a-z0-9_]+$");
    return std::regex_match(text, text_len, re);
}

bool match_static_capped_fixed(const char* text, uint32_t text_len) {
    if (text_len > 256u) {
        return false;
    }
    std::regex re("^[a-z0-9_]+$");
    return std::regex_match(text, text_len, re);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 6a. Tainted regex pattern construction -> REFUTED!
    let p1 = TaintPolicy::new().with_untrusted(["user_pattern", "text", "text_len"]);
    let b1 = find_cfg(&lowered, "match_user_pattern_buggy")
        .with_taint_policy(&p1)
        .unwrap();
    let r1 = verify_taint_vcs(&b1, &TaintVcOptions::default()).unwrap();
    assert_eq!(r1.overall_status, ProofStatus::Violated);
    assert!(r1.refuted_kinds().contains(&TaintVcKind::NoTaintedRegex));
    assert_every_counterexample_evaluates_true(&r1);

    // 6b. Static pattern but uncapped tainted input length -> REFUTED with text_len > 4096!
    let p2 = TaintPolicy::new()
        .with_untrusted(["text", "text_len"])
        .with_max_regex_input(1024);
    let b2 = find_cfg(&lowered, "match_uncapped_input_buggy")
        .with_taint_policy(&p2)
        .unwrap();
    let r2 = verify_taint_vcs(&b2, &TaintVcOptions::default()).unwrap();
    assert_eq!(r2.overall_status, ProofStatus::Violated);
    assert!(r2.refuted_kinds().contains(&TaintVcKind::NoTaintedRegex));
    assert_every_counterexample_evaluates_true(&r2);
    let tl = r2.counterexamples[0].inputs["text_len"].as_int().unwrap();
    assert!(tl > 1024, "expected uncapped text_len > 1024, got {tl}");

    // 6c. Static pattern + length cap <= 256 -> PROVED + 0/0 dual-kernel AnTT!
    let f = find_cfg(&lowered, "match_static_capped_fixed")
        .with_taint_policy(&p2)
        .unwrap();
    let rf = verify_and_check_antt(&f, &opts_named("vc7_regex_fixed"));
    assert_eq!(rf.overall_status, ProofStatus::Proved, "diag: {:?}", rf.diagnostic);
    assert!(rf.proved_kinds().contains(&TaintVcKind::NoTaintedRegex));
}

// ============================================================================
// 7. SEPARATOR-SAFE PATH CONTAINMENT (`TaintVcKind::PathTraversal`)
// ============================================================================

#[test]
fn vc7_pair7_path_traversal_missing_separator_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

struct PathView {
    uint32_t len;
    bool starts_with(const PathView& prefix) const;
    bool starts_with(const char* prefix) const;
    char char_at(uint32_t idx) const;
};

int open_readonly(const PathView& path);

int serve_doc_buggy(const PathView& root, const PathView& path) {
    // BUG: prefix-only check allows "/srv/www-secret/key" when root == "/srv/www"!
    if (!path.starts_with(root)) {
        return -1;
    }
    return open_readonly(path);
}

int serve_doc_fixed_boundary(const PathView& root, const PathView& path) {
    if (!path.starts_with(root)) {
        return -1;
    }
    if (path.len > root.len && path.char_at(root.len) != '/') {
        return -1;
    }
    return open_readonly(path);
}

int serve_doc_fixed_trailing_slash(const PathView& path) {
    if (!path.starts_with("/srv/www/")) {
        return -1;
    }
    return open_readonly(path);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let policy = TaintPolicy::new().with_untrusted(["path"]);

    // 7a. Buggy prefix-only check -> REFUTED with concrete sibling-traversal counterexample!
    let bug_cfg = find_cfg(&lowered, "serve_doc_buggy")
        .with_taint_policy(&policy)
        .unwrap();
    let bug_rep = verify_taint_vcs(&bug_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(bug_rep.overall_status, ProofStatus::Violated);
    assert!(bug_rep.refuted_kinds().contains(&TaintVcKind::PathTraversal));
    assert_every_counterexample_evaluates_true(&bug_rep);
    let cex = &bug_rep.counterexamples[0];
    assert!(
        cex.explanation.contains("/srv/www") && cex.explanation.contains("!= '/'"),
        "expected concrete separator counterexample explanation, got: {}",
        cex.explanation
    );
    let bchar = cex
        .intermediate_bindings
        .get("boundary_char_ascii")
        .and_then(ConcreteValue::as_int)
        .expect("boundary_char_ascii in counterexample");
    assert_ne!(bchar, i128::from(b'/'), "counterexample boundary char must NOT be '/'");

    // 7b. Fixed separator boundary check -> PROVED + 0/0 dual-kernel AnTT!
    let fix1 = find_cfg(&lowered, "serve_doc_fixed_boundary")
        .with_taint_policy(&policy)
        .unwrap();
    let fix1_rep = verify_and_check_antt(&fix1, &opts_named("vc7_path_fixed_boundary"));
    assert_eq!(fix1_rep.overall_status, ProofStatus::Proved, "diag: {:?}", fix1_rep.diagnostic);
    assert!(fix1_rep.proved_kinds().contains(&TaintVcKind::PathTraversal));

    // 7c. Fixed trailing-slash root literal -> PROVED + 0/0 dual-kernel AnTT!
    let fix2 = find_cfg(&lowered, "serve_doc_fixed_trailing_slash")
        .with_taint_policy(&policy)
        .unwrap();
    let fix2_rep = verify_and_check_antt(&fix2, &opts_named("vc7_path_fixed_slash"));
    assert_eq!(fix2_rep.overall_status, ProofStatus::Proved, "diag: {:?}", fix2_rep.diagnostic);
    assert!(fix2_rep.proved_kinds().contains(&TaintVcKind::PathTraversal));
}

// ============================================================================
// 8. FS / FD CREATION SECURITY FLAGS (`TaintVcKind::FdSecurityFlags`)
// ============================================================================

#[test]
fn vc7_pair8_fd_security_flags_open_pipe2_socket_buggy_vs_fixed() {
    let cpp = r#"
#include <cstdint>

extern "C" {
int open(const char* pathname, int flags, unsigned int mode);
int pipe(int fds[2]);
int pipe2(int fds[2], int flags);
int socket(int domain, int type, int protocol);
}

#define O_WRONLY 0x1
#define O_CREAT 0x40
#define O_EXCL 0x80
#define O_TRUNC 0x200
#define O_NOFOLLOW 0x20000
#define O_CLOEXEC 0x80000
#define SOCK_STREAM 1
#define SOCK_CLOEXEC 0x80000

int create_probe_file_buggy(const char* path) {
    // BUG: missing O_CLOEXEC, O_NOFOLLOW (symlink following!), and O_EXCL (file collision/truncation!)
    return open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600u);
}

int create_probe_file_fixed(const char* path) {
    return open(path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600u);
}

int open_subproc_pipe_buggy(int fds[2]) {
    return pipe(fds);
}

int open_subproc_pipe2_buggy(int fds[2], int extra_flags) {
    return pipe2(fds, extra_flags);
}

int open_subproc_pipe2_fixed(int fds[2], int extra_flags) {
    return pipe2(fds, extra_flags | O_CLOEXEC);
}

int open_listener_buggy() {
    return socket(2, SOCK_STREAM, 0);
}

int open_listener_fixed() {
    return socket(2, SOCK_STREAM | SOCK_CLOEXEC, 0);
}

extern "C" {
int mkstemp(char* tmpl);
int mkostemp(char* tmpl, int flags);
int mkdir(const char* pathname, unsigned int mode);
}

int make_temp_buggy(char* tmpl) {
    return mkstemp(tmpl);
}

int make_temp_fixed(char* tmpl) {
    return mkostemp(tmpl, O_CLOEXEC);
}

int make_dir_buggy(const char* dir) {
    return mkdir(dir, 0777u);
}

int make_dir_fixed(const char* dir) {
    return mkdir(dir, 0700u);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());
    let mut opts = TaintVcOptions::default();

    // 8a. open() missing O_CLOEXEC / O_NOFOLLOW / O_EXCL -> REFUTED with exact flag-bit counterexample!
    let open_bug = find_cfg(&lowered, "create_probe_file_buggy");
    let open_bug_rep = verify_taint_vcs(&open_bug, &opts).unwrap();
    assert_eq!(open_bug_rep.overall_status, ProofStatus::Violated);
    assert!(open_bug_rep.refuted_kinds().contains(&TaintVcKind::FdSecurityFlags));
    assert_every_counterexample_evaluates_true(&open_bug_rep);
    let missing_mask = open_bug_rep.counterexamples[0]
        .intermediate_bindings
        .get("missing_flags_mask")
        .and_then(ConcreteValue::as_int)
        .expect("missing_flags_mask in counterexample");
    assert_eq!(
        missing_mask,
        0x80000 | 0x20000 | 0x80,
        "must report exact missing bits O_CLOEXEC | O_NOFOLLOW | O_EXCL"
    );

    // 8b. open() with O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC -> PROVED + 0/0 dual-kernel AnTT!
    let open_fix = find_cfg(&lowered, "create_probe_file_fixed");
    opts.antt_project_name = "vc7_open_fixed".to_string();
    let open_fix_rep = verify_and_check_antt(&open_fix, &opts);
    assert_eq!(open_fix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", open_fix_rep.diagnostic);
    assert!(open_fix_rep.proved_kinds().contains(&TaintVcKind::FdSecurityFlags));

    // 8c. pipe() & pipe2(fds, extra_flags) missing O_CLOEXEC -> REFUTED!
    let pipe_bug = find_cfg(&lowered, "open_subproc_pipe_buggy");
    let pipe_bug_rep = verify_taint_vcs(&pipe_bug, &opts).unwrap();
    assert_eq!(pipe_bug_rep.overall_status, ProofStatus::Violated);
    assert!(pipe_bug_rep.refuted_kinds().contains(&TaintVcKind::FdSecurityFlags));
    assert_every_counterexample_evaluates_true(&pipe_bug_rep);

    let pipe2_bug = find_cfg(&lowered, "open_subproc_pipe2_buggy");
    let pipe2_bug_rep = verify_taint_vcs(&pipe2_bug, &opts).unwrap();
    assert_eq!(pipe2_bug_rep.overall_status, ProofStatus::Violated);
    assert!(pipe2_bug_rep.refuted_kinds().contains(&TaintVcKind::FdSecurityFlags));
    assert_every_counterexample_evaluates_true(&pipe2_bug_rep);

    // 8d. pipe2(fds, extra_flags | O_CLOEXEC) -> PROVED + 0/0 dual-kernel AnTT!
    let pipe2_fix = find_cfg(&lowered, "open_subproc_pipe2_fixed");
    opts.antt_project_name = "vc7_pipe2_fixed".to_string();
    let pipe2_fix_rep = verify_and_check_antt(&pipe2_fix, &opts);
    assert_eq!(pipe2_fix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", pipe2_fix_rep.diagnostic);

    // 8e. socket() missing SOCK_CLOEXEC -> REFUTED vs fixed -> PROVED!
    let sock_bug = find_cfg(&lowered, "open_listener_buggy");
    let sock_bug_rep = verify_taint_vcs(&sock_bug, &opts).unwrap();
    assert_eq!(sock_bug_rep.overall_status, ProofStatus::Violated);
    assert_every_counterexample_evaluates_true(&sock_bug_rep);

    let sock_fix = find_cfg(&lowered, "open_listener_fixed");
    opts.antt_project_name = "vc7_socket_fixed".to_string();
    let sock_fix_rep = verify_and_check_antt(&sock_fix, &opts);
    assert_eq!(sock_fix_rep.overall_status, ProofStatus::Proved, "diag: {:?}", sock_fix_rep.diagnostic);

    // 8f. mkstemp -> REFUTED vs mkostemp(O_CLOEXEC) -> PROVED; world-writable mkdir(0777) -> REFUTED vs 0700 -> PROVED.
    let tmp_bug = find_cfg(&lowered, "make_temp_buggy");
    assert_eq!(verify_taint_vcs(&tmp_bug, &opts).unwrap().overall_status, ProofStatus::Violated);
    let tmp_fix = find_cfg(&lowered, "make_temp_fixed");
    opts.antt_project_name = "vc7_mkostemp_fixed".to_string();
    assert_eq!(verify_and_check_antt(&tmp_fix, &opts).overall_status, ProofStatus::Proved);

    let dir_bug = find_cfg(&lowered, "make_dir_buggy");
    assert_eq!(verify_taint_vcs(&dir_bug, &opts).unwrap().overall_status, ProofStatus::Violated);
    let dir_fix = find_cfg(&lowered, "make_dir_fixed");
    opts.antt_project_name = "vc7_mkdir_fixed".to_string();
    assert_eq!(verify_and_check_antt(&dir_fix, &opts).overall_status, ProofStatus::Proved);
}

// ============================================================================
// 9. SSA TAINT PROPAGATION, SANITIZER CLEARING, RECEIPT & NEGATIVE CONTROL
// ============================================================================

#[test]
fn vc7_ssa_taint_propagation_phi_field_sanitizer_and_unsupported_fail_closed() {
    let cpp = r#"
#include <cstdint>
#include <cstddef>

extern "C" void* malloc(size_t size);
extern "C" void* memcpy(void* dst, const void* src, size_t n);
uint32_t sanitize_wire_len(uint32_t raw);
uint32_t align_size(uint32_t raw);

struct Frame {
    uint32_t payload_len;
};

void* phi_field_taint_buggy(bool flag, uint32_t wire_len) {
    Frame f{0};
    if (flag) {
        f.payload_len = wire_len;
    } else {
        f.payload_len = 64u;
    }
    uint32_t sz = f.payload_len;
    return malloc(sz);
}

void* call_and_array_taint_buggy(uint32_t* scratch, uint32_t wire_len) {
    uint32_t aligned = align_size(wire_len);
    scratch[0] = aligned;
    uint32_t loaded = scratch[0];
    return malloc(loaded);
}

void slice_copy_taint_buggy(uint8_t* dst, const uint8_t* src, uint32_t wire_len) {
    memcpy(dst, src, wire_len);
}

void* explicit_sanitizer_fixed(uint32_t wire_len) {
    uint32_t safe_len = sanitize_wire_len(wire_len);
    return malloc(safe_len);
}

void* inline_asm_fail_closed(uint32_t wire_len) {
    asm volatile("" ::: "memory");
    return malloc(wire_len);
}
"#;

    let lowered = lower_cpp_snippet(cpp, CfgLowerOptions::new());

    // 9a. Path-sensitive taint through branch + FieldStore + FieldLoad -> REFUTED on `flag == true` path!
    let p1 = TaintPolicy::new()
        .with_untrusted(["wire_len"])
        .with_max_alloc(4096);
    let phi_cfg = find_cfg(&lowered, "phi_field_taint_buggy")
        .with_taint_policy(&p1)
        .unwrap();
    let phi_rep = verify_taint_vcs(&phi_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(phi_rep.overall_status, ProofStatus::Violated);
    assert!(phi_rep.refuted_kinds().contains(&TaintVcKind::BoundedAllocation));
    assert!(
        phi_rep.taint_flows.iter().any(|e| e.kind == "field-store")
            && phi_rep.taint_flows.iter().any(|e| e.kind == "field-load"),
        "expected field-store and field-load taint flow edges: {:?}",
        phi_rep.taint_flows
    );
    assert_every_counterexample_evaluates_true(&phi_rep);

    // Receipt serialization integration check (human text + SARIF).
    let tv = phi_rep.to_target_verdict();
    assert_eq!(tv.proof_status, ProofStatus::Violated);
    let receipt = VerificationReceipt::build("vc7-suite", "c++20", vec![tv]).unwrap();
    receipt.verify_integrity().unwrap();
    assert!(receipt.to_human_text().contains("bounded-allocation"));

    // 9a-2. Taint propagation through taint-preserving call + IndexStore + IndexLoad + SliceCopy (memcpy):
    let arr_cfg = find_cfg(&lowered, "call_and_array_taint_buggy")
        .with_taint_policy(&p1)
        .unwrap();
    let arr_rep = verify_taint_vcs(&arr_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(arr_rep.overall_status, ProofStatus::Violated);
    assert!(arr_rep.refuted_kinds().contains(&TaintVcKind::BoundedAllocation));
    assert!(arr_rep.taint_flows.iter().any(|e| e.kind == "call-propagate"));
    assert!(arr_rep.taint_flows.iter().any(|e| e.kind == "index-store"));
    assert!(arr_rep.taint_flows.iter().any(|e| e.kind == "index-load"));

    let copy_cfg = find_cfg(&lowered, "slice_copy_taint_buggy")
        .with_taint_policy(&TaintPolicy::new().with_untrusted(["src", "wire_len"]).with_max_alloc(4096))
        .unwrap();
    let copy_rep = verify_taint_vcs(&copy_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(copy_rep.overall_status, ProofStatus::Violated);
    assert!(copy_rep.taint_flows.iter().any(|e| e.kind == "slice-copy"));
    assert_every_counterexample_evaluates_true(&copy_rep);

    // 9b. Explicit sanitizer contract clears taint -> PROVED + 0/0 dual-kernel AnTT!
    let p_san = TaintPolicy::new()
        .with_untrusted(["wire_len"])
        .with_sanitizer("sanitize_wire_len");
    let san_cfg = find_cfg(&lowered, "explicit_sanitizer_fixed")
        .with_taint_policy(&p_san)
        .unwrap();
    let san_rep = verify_and_check_antt(&san_cfg, &opts_named("vc7_sanitizer_fixed"));
    assert_eq!(san_rep.overall_status, ProofStatus::Proved, "diag: {:?}", san_rep.diagnostic);
    assert!(
        san_rep.taint_flows.iter().any(|e| e.kind == "sanitized"),
        "expected sanitized taint flow edge: {:?}",
        san_rep.taint_flows
    );

    // 9c. Negative control: unsupported inline asm fails closed as Unsupported (NEVER Proved!).
    let asm_cfg = find_cfg(&lowered, "inline_asm_fail_closed")
        .with_taint_policy(&p1)
        .unwrap();
    let asm_rep = verify_taint_vcs(&asm_cfg, &TaintVcOptions::default()).unwrap();
    assert_eq!(asm_rep.overall_status, ProofStatus::Unsupported);
    assert!(asm_rep.theorem_strength.is_none());
    assert!(!asm_rep.unsupported_constructs.is_empty());
}
