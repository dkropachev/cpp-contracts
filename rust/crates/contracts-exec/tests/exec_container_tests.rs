//! Real toolchain container integration tests for `contracts-exec` (#297).
//!
//! Executes REAL `clang++`, REAL `rustc`, REAL `antt check`, and REAL
//! `antt-core --kernel both` (ZERO `--allow-axioms`, ZERO `--allow-holes`)
//! across all 5 M2 subsystems:
//!   1. LLVM IR extraction, symbolic CFG, & `LlvmCorrespondence.antt`
//!   2. x86-64 ELF64 `ET_REL` decoding, ABI refinement, & `TargetX86_64.antt`
//!   3. Concurrency TSO, HALO, coroutine RAII, & `ConcurrencyLowering.antt`
//!   4. Declarative 4-stage axiom-clean pilot + ALL 10 invalidation axes
//!   5. 5-stage executable coverage matrix & `ExecutableMatrix.antt`
//!
//! When `ANTT_REQUIRE_REAL_TOOLS=1` is set (inside pinned container `7702c5d1fda9`),
//! missing tools FAIL HARD; otherwise tests skip cleanly on hosts without AnTT.

use contracts_antt::{AnTTRunner, AnTTToolchain, DualKernelVerdict};
use contracts_exec::concurrency_lowering::run_concurrency_lowering_pipeline;
use contracts_exec::llvm_ir::{
    extract_validation_fixture, verify_llvm_correspondence_dual_kernel, SourceFunctionSpec,
};
use contracts_exec::matrix::{
    build_canonical_matrix_fixture, verify_matrix_dual_kernel, MatrixRepoKind, MatrixVerdict,
};
use contracts_exec::pilot::{
    run_declarative_pilot, verify_pilot_receipt, InvalidationAxis, PilotRunOptions,
};
use contracts_exec::target_x86_64::{
    extract_x86_64_validation_fixture, verify_x86_64_dual_kernel,
};
use contracts_schema::{
    atomic_write_text, parse_config_str, ProofStatus, ProjectLanguage,
};
use std::fs;
use std::path::Path;
use tempfile::TempDir;

fn discover_real_runner() -> Option<AnTTRunner> {
    let require = std::env::var("ANTT_REQUIRE_REAL_TOOLS")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    match AnTTToolchain::discover() {
        Ok(tc) => Some(AnTTRunner::new(tc)),
        Err(err) if require => {
            panic!("ANTT_REQUIRE_REAL_TOOLS=1 set, but AnTT toolchain discovery failed: {err}")
        }
        Err(_) => None,
    }
}

#[test]
fn container_real_llvm_ir_cpp_and_rust_dual_kernel() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();

    for (lang, profile, opt) in [
        (ProjectLanguage::Cpp, "dev", 0u8),
        (ProjectLanguage::Cpp, "release", 2u8),
        (ProjectLanguage::Rust, "dev", 0u8),
        (ProjectLanguage::Rust, "release", 2u8),
    ] {
        let out = extract_validation_fixture(tmp.path(), lang, profile, None)
            .expect("real compiler LLVM IR extraction must succeed");
        out.receipt.verify_integrity().unwrap();

        for spec in [
            SourceFunctionSpec::scalar_convert_add(lang, profile, opt),
            SourceFunctionSpec::slice_lookup(lang, profile, opt),
            SourceFunctionSpec::buf_append(lang, profile, opt),
        ] {
            let ev = verify_llvm_correspondence_dual_kernel(
                &runner,
                &out.module,
                &spec,
                Some(&out.receipt),
            )
            .unwrap_or_else(|e| {
                panic!(
                    "LLVM IR dual-kernel verification failed for {lang}/{profile}/{}: {e}",
                    spec.function_name
                )
            });
            ev.verify_integrity().unwrap();
            assert_eq!(ev.correspondence.overall_outcome, ProofStatus::Proved);
            assert_eq!(ev.antt_receipt.verdict, DualKernelVerdict::Passed);
            assert!(!ev.antt_receipt.allow_axioms_used);
            assert!(!ev.antt_receipt.allow_holes_used);
            assert!(!ev.progress.discharged_by_safety);
        }
    }
}

#[test]
fn container_real_x86_64_cpp_and_rust_dual_kernel() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let declared = vec!["x86-64".to_string(), "cmov".to_string(), "ibt".to_string()];

    for (lang, profile, opt) in [
        (ProjectLanguage::Cpp, "dev", 0u8),
        (ProjectLanguage::Cpp, "release", 2u8),
        (ProjectLanguage::Rust, "dev", 0u8),
        (ProjectLanguage::Rust, "release", 2u8),
    ] {
        let obj_out = extract_x86_64_validation_fixture(tmp.path(), lang, profile, None)
            .expect("real compiler ELF64 object compilation must succeed");

        for spec in [
            SourceFunctionSpec::scalar_convert_add(lang, profile, opt),
            SourceFunctionSpec::slice_lookup(lang, profile, opt),
            SourceFunctionSpec::buf_append(lang, profile, opt),
        ] {
            let ev = verify_x86_64_dual_kernel(&runner, &obj_out.object, &spec, &declared, None)
                .unwrap_or_else(|e| {
                    panic!(
                        "x86-64 dual-kernel refinement failed for {lang}/{profile}/{}: {e}",
                        spec.function_name
                    )
                });
            ev.verify_integrity().unwrap();
            assert_eq!(ev.overall_outcome, ProofStatus::Proved);
            assert_eq!(ev.antt_receipt.verdict, DualKernelVerdict::Passed);
            assert!(!ev.antt_receipt.allow_axioms_used);
            assert!(!ev.antt_receipt.allow_holes_used);
            assert!(!ev.progress.discharged_by_safety);
        }
    }
}

#[test]
fn container_real_concurrency_lowering_cpp_and_rust_dual_kernel() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();

    for (lang, profile) in [
        (ProjectLanguage::Cpp, "release"),
        (ProjectLanguage::Rust, "release"),
    ] {
        let work = tmp.path().join(format!("conc-{lang}-{profile}"));
        let receipt = run_concurrency_lowering_pipeline(&runner, &work, lang, profile, None)
            .unwrap_or_else(|e| panic!("concurrency lowering failed for {lang}/{profile}: {e}"));
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.safety_status, ProofStatus::Proved);
        assert_eq!(receipt.progress.outcome, ProofStatus::Conditional);
        assert!(!receipt.progress.discharged_by_safety);
        assert_eq!(receipt.antt_receipt.verdict, DualKernelVerdict::Passed);
        assert!(!receipt.antt_receipt.allow_axioms_used);
        assert!(!receipt.antt_receipt.allow_holes_used);
    }
}

fn create_gate_style_declarative_pilot(root: &Path) -> contracts_schema::ContractsConfig {
    let header_rel = "include/demo/gate.hh";
    let helper_rel = "include/demo/gate_detail.hh";
    let sidecar_rel = "include/demo/gate.hh.contracts.hpp";
    let harness_rel = "contracts/pilot/gate-harness.cc";
    let models_rel = "contracts/pilot/models";
    let boundaries_rel = "contracts/boundaries.toml";
    let lock_rel = "environment/toolchain.lock.json";

    atomic_write_text(
        &root.join(helper_rel),
        "#pragma once\ninline constexpr size_t DEMO_GATE_INIT = 0;\n",
    )
    .unwrap();

    atomic_write_text(
        &root.join(header_rel),
        r#"#pragma once
#include <cstddef>
#include <cstdint>
#include "gate_detail.hh"

namespace demo {
class gate {
    size_t _count = DEMO_GATE_INIT;
    bool _closed = false;
public:
    size_t get_count() const noexcept { return _count; }
    bool is_closed() const noexcept { return _closed; }
    bool try_enter() noexcept {
        if (_closed) {
            return false;
        }
        ++_count;
        return true;
    }
    void leave() noexcept {
        if (_count > 0) {
            --_count;
        }
    }
    void close() noexcept { _closed = true; }
};
}
"#,
    )
    .unwrap();

    atomic_write_text(
        &root.join(sidecar_rel),
        r#"//@ bind {"id":"clang:demo_gate_try_enter","owner":{"file":"include/demo/gate.hh","line":12}}
//@ status ready
//@ bind {"id":"clang:demo_gate_leave","owner":{"file":"include/demo/gate.hh","line":19}}
//@ status ready
//@ bind {"id":"clang:demo_gate_close","owner":{"file":"include/demo/gate.hh","line":24}}
//@ status pending
"#,
    )
    .unwrap();

    atomic_write_text(
        &root.join(harness_rel),
        r#"#include "include/demo/gate.hh"

extern "C" bool pilot_gate_try_enter(demo::gate* g) noexcept {
    return g->try_enter();
}

extern "C" size_t pilot_gate_get_count(const demo::gate* g) noexcept {
    return g->get_count();
}

int main() {
    demo::gate g;
    if (!pilot_gate_try_enter(&g)) {
        return 1;
    }
    g.leave();
    g.close();
    return pilot_gate_get_count(&g) == 0 && g.is_closed() ? 0 : 2;
}
"#,
    )
    .unwrap();

    atomic_write_text(
        &root.join(models_rel).join("GateModel.antt"),
        r#"-- Pure constructive gate model (zero axioms, zero holes)
from Prim.Native.Nat use ℕ
from std.Path use ◌≡◌, refl

pub gate_open_step : (n : ℕ) → n ≡ n
gate_open_step _ = refl
"#,
    )
    .unwrap();

    atomic_write_text(
        &root.join(boundaries_rel),
        r#"schema_version = 1
kind = "boundary-registry"
repository = "demo-gate-pilot"

[scope]
policy_statement = "Catalogs explicit trust and impossibility boundaries. Entries never permit unconditional proved verdicts, and safety never discharges progress."

[[categories]]
id = "impossibility"
title = "Impossible unconditional guarantees"
description = "Environment-dependent or undecidable properties requiring explicit external premises."

[[categories]]
id = "ffi"
title = "External FFI and third-party libraries"
description = "Foreign libraries outside first-party source verification."

[[categories]]
id = "syscall_and_kernel"
title = "OS kernel, syscalls, and hardware"
description = "Kernel syscalls, DMA, and hardware memory-ordering boundaries."

[[categories]]
id = "compiler_and_toolchain"
title = "Optimizing compiler and toolchain"
description = "Unverified compiler lowering and optimization pipelines."

[[categories]]
id = "callback_and_policy"
title = "Arbitrary caller callbacks and policy hooks"
description = "Caller-supplied callbacks or dynamic extension points."

[[entries]]
id = "compiler/ordinary-clang-seastar-executable"
category = "compiler_and_toolchain"
title = "Ordinary optimizing Clang C++23 pipeline"
boundary_kind = "unverified-toolchain"
target_patterns = ["ordinary_clang_seastar_executable"]
rationale = "Clang C++23 backend beyond checked IR/x86 edges remains an explicit #219 boundary."
strongest_achievable_guarantee = "Conditional under explicit compiler translation and runtime assumptions."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "include/demo/gate.hh"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "compiler_translation_soundness"
category = "compiler_translation"
description = "Clang 22 backend preserves unchecked linking and CRT startup invariants."
discharge_path = "Run M2 executable assurance pipeline (contracts exec)."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety proofs never discharge gate drain progress."
"#,
    )
    .unwrap();

    atomic_write_text(
        &root.join(lock_rel),
        "{\"toolchain_image\":\"7702c5d1fda9\",\"clang\":\"22.1.8\"}\n",
    )
    .unwrap();

    let toml_text = r#"schema_version = 1

[project]
name = "demo-gate-pilot"
language = "cpp"
source_roots = ["include"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles."c++23-dev"]
std = "c++23"
mode = "dev"

[profiles."c++23-o3"]
std = "c++23"
mode = "o3"

[exec.pilots.gate]
header = "include/demo/gate.hh"
sidecar = "include/demo/gate.hh.contracts.hpp"
harness = "contracts/pilot/gate-harness.cc"
models_dir = "contracts/pilot/models"
profiles = ["c++23-dev", "c++23-o3"]
"#;
    atomic_write_text(&root.join("contracts.toml"), toml_text).unwrap();
    parse_config_str(toml_text).unwrap()
}

#[test]
fn container_real_four_stage_pilot_and_all_ten_invalidation_axes() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let repo_root = tmp.path().join("repo");
    fs::create_dir_all(&repo_root).unwrap();
    let cfg = create_gate_style_declarative_pilot(&repo_root);

    let work_dir = tmp.path().join("pilot-out");
    let opts = PilotRunOptions {
        pilot_name: "gate".to_string(),
        profile_id: "c++23-o3".to_string(),
        work_dir: work_dir.clone(),
        clang_bin: None,
        extra_include_dirs: Vec::new(),
        extra_cxx_flags: Vec::new(),
        link_pie_executable: true,
    };

    let receipt = run_declarative_pilot(&repo_root, &cfg, &runner, &opts)
        .expect("4-stage declarative pilot must succeed");
    assert_eq!(receipt.executable_outcome, ProofStatus::Conditional);
    assert!(!receipt.unconditional_proved);
    assert!(!receipt.progress.discharged_by_safety);
    assert_eq!(
        receipt.stage4_concurrency.antt_receipt.verdict,
        DualKernelVerdict::Passed
    );
    assert!(!receipt.stage4_concurrency.antt_receipt.allow_axioms_used);
    assert!(!receipt.stage4_concurrency.antt_receipt.allow_holes_used);
    assert!(receipt.stage3_x86_64.executable_inspection.is_some());
    assert!(
        receipt
            .stage3_x86_64
            .executable_inspection
            .as_ref()
            .unwrap()
            .is_pie
    );

    // Baseline verification must PASS cleanly across all 10 axes!
    let base_rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
    assert!(
        base_rep.valid,
        "unmodified pilot receipt must verify valid: {:?}",
        base_rep.diagnostics
    );

    // Axis 1: Source mutation
    {
        let p = repo_root.join("include/demo/gate.hh");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, &format!("{orig}\n// mutated source\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::Source));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 2: Sidecar mutation
    {
        let p = repo_root.join("include/demo/gate.hh.contracts.hpp");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, &format!("{orig}\n// mutated sidecar\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::Sidecar));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 3: CompilerFlags mutation
    {
        let wrong_flags = vec!["-std=c++23".to_string(), "-O0".to_string()];
        let rep = verify_pilot_receipt(
            &receipt,
            &repo_root,
            &cfg,
            Some("c++23-o3"),
            Some(&wrong_flags),
        );
        assert!(!rep.valid);
        assert!(rep
            .invalidated_axes
            .contains(&InvalidationAxis::CompilerFlags));
    }

    // Axis 4: Profile mismatch (cross-profile replay c++23-o3 -> c++23-dev)
    {
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-dev"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::Profile));
    }

    // Axis 5: AnTTLibrary / pilot model mutation
    {
        let p = repo_root.join("contracts/pilot/models/GateModel.antt");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, &format!("{orig}\n-- mutated model\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::AnTTLibrary));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 6: BoundaryRegistry (#219) mutation
    {
        let p = repo_root.join("contracts/boundaries.toml");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, &format!("{orig}\n# mutated boundary\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep
            .invalidated_axes
            .contains(&InvalidationAxis::BoundaryRegistry));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 7: LlvmIr mutation on disk
    {
        let p = Path::new(&receipt.stage2_llvm_ir.llvm_ir_path);
        let orig = fs::read_to_string(p).unwrap();
        atomic_write_text(p, &format!("{orig}\n; mutated ir\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::LlvmIr));
        atomic_write_text(p, &orig).unwrap();
    }

    // Axis 8: ObjectAsm (single-byte flip on compiled PIE executable bytes)
    {
        let exe_path = Path::new(
            &receipt
                .stage3_x86_64
                .executable_inspection
                .as_ref()
                .unwrap()
                .file_path,
        );
        let orig = fs::read(exe_path).unwrap();
        let mut flipped = orig.clone();
        let last = flipped.len() - 1;
        flipped[last] ^= 0x01;
        fs::write(exe_path, &flipped).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::ObjectAsm));
        fs::write(exe_path, &orig).unwrap();
    }

    // Axis 9: ToolchainDigest mutation (`toolchain.lock.json`)
    {
        let p = repo_root.join("environment/toolchain.lock.json");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, "{\"toolchain_image\":\"mutated\"}\n").unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep
            .invalidated_axes
            .contains(&InvalidationAxis::ToolchainDigest));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 1b: Transitive header dependency mutation (`gate_detail.hh`)
    {
        let p = repo_root.join("include/demo/gate_detail.hh");
        let orig = fs::read_to_string(&p).unwrap();
        atomic_write_text(&p, &format!("{orig}\n// mutated transitive dep\n")).unwrap();
        let rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::Source));
        atomic_write_text(&p, &orig).unwrap();
    }

    // Axis 9b: Missing toolchain binary MUST fail closed (NOT silently skip!)
    {
        let mut missing_tc = receipt.clone();
        missing_tc.toolchain.antt_bin_path = "/nonexistent/deleted/antt".to_string();
        missing_tc.receipt_sha256 = missing_tc.compute_sha256().unwrap();
        let rep = verify_pilot_receipt(&missing_tc, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep
            .invalidated_axes
            .contains(&InvalidationAxis::ToolchainDigest));
    }

    // Axis 10: Receipt tampering (stage handoff, violated outcome, and re-sealed inner stage digest!)
    {
        let mut tampered = receipt.clone();
        tampered.stage2_llvm_ir.stage_in_digest = "0".repeat(64);
        let rep = verify_pilot_receipt(&tampered, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep.valid);
        assert!(rep.invalidated_axes.contains(&InvalidationAxis::Receipt));

        let mut violated_rcpt = receipt.clone();
        violated_rcpt.executable_outcome = ProofStatus::Violated;
        violated_rcpt.receipt_sha256 = violated_rcpt.compute_sha256().unwrap();
        let rep_v = verify_pilot_receipt(&violated_rcpt, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep_v.valid, "violated pilot receipt MUST NEVER verify valid");
        assert!(rep_v.invalidated_axes.contains(&InvalidationAxis::Receipt));

        let mut bad_stage_digest = receipt.clone();
        bad_stage_digest.stage1_source.stage_out_digest = "a".repeat(64);
        bad_stage_digest.stage2_llvm_ir.stage_in_digest = "a".repeat(64);
        bad_stage_digest.stage2_llvm_ir.stage_out_digest =
            bad_stage_digest.stage2_llvm_ir.compute_stage_out_digest().unwrap();
        bad_stage_digest.stage3_x86_64.stage_in_digest =
            bad_stage_digest.stage2_llvm_ir.stage_out_digest.clone();
        bad_stage_digest.stage3_x86_64.stage_out_digest =
            bad_stage_digest.stage3_x86_64.compute_stage_out_digest().unwrap();
        bad_stage_digest.stage4_concurrency.stage_in_digest =
            bad_stage_digest.stage3_x86_64.stage_out_digest.clone();
        bad_stage_digest.stage4_concurrency.stage_out_digest =
            bad_stage_digest.stage4_concurrency.compute_stage_out_digest().unwrap();
        bad_stage_digest.receipt_sha256 = bad_stage_digest.compute_sha256().unwrap();
        let rep_sd =
            verify_pilot_receipt(&bad_stage_digest, &repo_root, &cfg, Some("c++23-o3"), None);
        assert!(!rep_sd.valid);
        assert!(rep_sd.invalidated_axes.contains(&InvalidationAxis::Receipt));
    }

    // Confirm restored tree passes cleanly again!
    let restored_rep = verify_pilot_receipt(&receipt, &repo_root, &cfg, Some("c++23-o3"), None);
    assert!(restored_rep.valid, "restored pilot tree must verify valid");
}

#[test]
fn container_real_five_stage_matrix_dual_kernel_seastar_and_rust() {
    let Some(runner) = discover_real_runner() else {
        return;
    };

    for repo_kind in [MatrixRepoKind::Seastar, MatrixRepoKind::RustDriver] {
        let spec = build_canonical_matrix_fixture(repo_kind, true);
        let ev = verify_matrix_dual_kernel(&runner, &spec, Some(&spec)).unwrap_or_else(|e| {
            panic!("ExecutableMatrix.antt dual-kernel replay failed for {repo_kind:?}: {e}")
        });
        ev.verify_integrity().unwrap();
        assert_eq!(ev.report.overall_verdict, MatrixVerdict::CompleteConditional);
        assert!(ev.report.clean_equals_incremental);
        assert!(!ev.report.progress.discharged_by_safety);
        assert_eq!(ev.antt_receipt.verdict, DualKernelVerdict::Passed);
        assert!(!ev.antt_receipt.allow_axioms_used);
        assert!(!ev.antt_receipt.allow_holes_used);
    }
}

#[test]
fn container_real_negative_controls_for_review1_findings() {
    let Some(runner) = discover_real_runner() else {
        return;
    };
    let tmp = TempDir::new().unwrap();

    // 1. Real compiled broken C++ functions (`slice_lookup` returning 0 on OOB, `buf_append` += 2)
    //    MUST fail closed in BOTH LLVM IR and x86-64 dual-kernel verification!
    let broken_cpp = tmp.path().join("broken.cpp");
    atomic_write_text(
        &broken_cpp,
        r#"#include <cstddef>
#include <cstdint>

struct ByteBuf {
    uint8_t* data;
    size_t len;
    size_t cap;
};

extern "C" int32_t slice_lookup(const uint8_t* data, size_t len, size_t idx) {
    if (idx >= len) {
        return 0; // BUG: should be -1
    }
    return static_cast<int32_t>(static_cast<int8_t>(data[idx])); // BUG: sign-extends!
}

extern "C" bool buf_append(ByteBuf* b, uint8_t val) {
    if (b->len < b->cap) {
        b->data[b->len] = val;
        b->len += 2; // BUG: should be += 1
        return true;
    }
    return false;
}
"#,
    )
    .unwrap();

    let bp = contracts_exec::llvm_ir::BuildProfile::standard(ProjectLanguage::Cpp, "release", None)
        .unwrap();
    let ir_out = contracts_exec::llvm_ir::extract_llvm_ir(
        &broken_cpp,
        &tmp.path().join("broken.ll"),
        &bp,
        &[],
    )
    .unwrap();
    let obj_out = contracts_exec::target_x86_64::extract_x86_64_object(
        &broken_cpp,
        &tmp.path().join("broken.o"),
        ProjectLanguage::Cpp,
        "release",
        None,
    )
    .unwrap();
    let declared = vec!["x86-64".to_string(), "cmov".to_string(), "ibt".to_string()];

    for spec in [
        SourceFunctionSpec::slice_lookup(ProjectLanguage::Cpp, "release", 2),
        SourceFunctionSpec::buf_append(ProjectLanguage::Cpp, "release", 2),
    ] {
        assert!(
            verify_llvm_correspondence_dual_kernel(&runner, &ir_out.module, &spec, Some(&ir_out.receipt))
                .is_err(),
            "broken `{}` must fail LLVM IR dual-kernel check",
            spec.function_name
        );
        assert!(
            verify_x86_64_dual_kernel(&runner, &obj_out.object, &spec, &declared, None).is_err(),
            "broken `{}` must fail x86-64 dual-kernel check",
            spec.function_name
        );
    }

    // 2. Finding #9: verify_integrity() catches tampered schema_version, inner fingerprint,
    //    and missing required shown_theorems even when outer evidence_sha256 is re-sealed!
    let good_ir = extract_validation_fixture(tmp.path(), ProjectLanguage::Cpp, "release", None).unwrap();
    let good_spec = SourceFunctionSpec::scalar_convert_add(ProjectLanguage::Cpp, "release", 2);
    let llvm_ev = verify_llvm_correspondence_dual_kernel(
        &runner,
        &good_ir.module,
        &good_spec,
        Some(&good_ir.receipt),
    )
    .unwrap();
    llvm_ev.verify_integrity().unwrap();

    let mut bad_schema = llvm_ev.clone();
    bad_schema.schema_version = 99;
    bad_schema.evidence_sha256 = bad_schema.compute_sha256().unwrap();
    assert!(bad_schema.verify_integrity().is_err());

    let mut bad_inner = llvm_ev.clone();
    bad_inner.correspondence.correspondence_fingerprint = "0".repeat(64);
    bad_inner.evidence_sha256 = bad_inner.compute_sha256().unwrap();
    assert!(bad_inner.verify_integrity().is_err());

    let good_obj =
        extract_x86_64_validation_fixture(tmp.path(), ProjectLanguage::Cpp, "release", None)
            .unwrap();
    let x86_ev = verify_x86_64_dual_kernel(&runner, &good_obj.object, &good_spec, &declared, None)
        .unwrap();
    x86_ev.verify_integrity().unwrap();
    let mut bad_x86_inner = x86_ev.clone();
    bad_x86_inner.refinement.refinement_fingerprint = "0".repeat(64);
    bad_x86_inner.evidence_sha256 = bad_x86_inner.compute_sha256().unwrap();
    assert!(bad_x86_inner.verify_integrity().is_err());
}

#[test]
fn readonly_seastar_gate_pilot_fixture_anchors_and_constructive_models() {
    let candidates = [
        Path::new("/seastar-gate"),
        Path::new("/home/dkropachev/.local/state/cpp-contracts-split-P45hOPUE/gate"),
    ];
    let Some(seastar_root) = candidates.into_iter().find(|p| p.join("include/seastar/core/gate.hh").is_file()) else {
        return;
    };

    let sidecar_path = seastar_root.join("include/seastar/core/gate.hh.contracts.hpp");
    let sidecar_text = fs::read_to_string(&sidecar_path).expect("read real Seastar gate sidecar");
    let ready_count = sidecar_text
        .lines()
        .filter(|l| l.trim() == "//@ status ready")
        .count();
    assert!(
        ready_count >= 5,
        "expected >= 5 ready gate methods in real Seastar sidecar, found {ready_count}"
    );

    // Verify key tracked Seastar gate .antt models are constructively axiom-free
    let pilot_dir = seastar_root.join("contracts/executable-pilot");
    for model in [
        "GateMethods.antt",
        "GateMachine.antt",
        "GateClose.antt",
        "GateRelease.antt",
        "GateCapacity.antt",
        "GateIncrement.antt",
        "Observe.antt",
        "Accounting.antt",
    ] {
        let p = pilot_dir.join(model);
        if p.is_file() {
            let content = fs::read_to_string(&p).unwrap();
            contracts_antt::require_constructive_source(model, &content)
                .unwrap_or_else(|e| panic!("Seastar pilot model `{model}` failed constructive audit: {e}"));
        }
    }
}
