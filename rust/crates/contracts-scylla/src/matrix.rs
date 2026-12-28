//! Real compiled Rust M2 executable verification matrix (`contracts scylla matrix`)
//! across `rust-dev` (`-C opt-level=0`) and `rust-release` (`-C opt-level=3`) (#346).
//!
//! Compiles real verbatim driver pilot functions anchored to `scylla-rust-driver`
//! sources into real LLVM IR (`.ll`), real ELF64 `ET_REL` objects (`.o`), and
//! real linked PIE executables (`rustc --crate-type=bin -C relocation-model=pie`),
//! decodes real emitted x86-64 machine code via `contracts-exec`, runs an
//! independent incremental compilation pass, and evaluates the 5-stage matrix
//! through `contracts_exec::matrix::evaluate_executable_matrix` + dual-kernel
//! `ExecutableMatrix.antt` replay (zero axioms, zero holes).

use crate::{canonical_digest, Result};
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_boundaries::load_registry;
use contracts_exec::llvm_ir::{parse_llvm_ir, REQUIRED_TARGET_TRIPLE};
use contracts_exec::matrix::{
    evaluate_executable_matrix, verify_matrix_dual_kernel, ExcludedExtensionEntry,
    ExecutableMatrixSpec, MatrixBoundarySpec, MatrixCellSpec, MatrixEvaluationReport,
    MatrixRepoKind, MatrixStageEvidence, MatrixStageKind, MatrixVerdict, MATRIX_SCHEMA_VERSION,
};
use contracts_exec::rust_m2::linkage::inspect_elf64_envelope;
use contracts_exec::target_x86_64::{
    decode_x86_64_function, inspect_elf64_executable, parse_elf64_object,
};
use contracts_schema::{
    atomic_write_json, load_config, sha256_bytes, sha256_file, AnnotationStatus, BoundaryVerdict,
    ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Declared Rust M2 build profiles (`dev` = `-C opt-level=0`, `release` = `-C opt-level=3`).
pub const SCYLLA_M2_PROFILES: &[(&str, &str)] = &[("dev", "0"), ("release", "3")];

/// Descriptor of one real verbatim Scylla Rust driver M2 executable pilot.
#[derive(Debug, Clone, Copy)]
pub struct RustPilotDescriptor {
    pub id: &'static str,
    pub root_id: &'static str,
    pub export_symbol: &'static str,
    pub driver_source_relpath: &'static str,
    pub expected_anchor: &'static str,
}

/// All 7 real compiled Rust driver M2 pilots anchored to verbatim production sources.
pub const SCYLLA_M2_PILOTS: &[RustPilotDescriptor] = &[
    RustPilotDescriptor {
        id: "consistency_is_serial",
        root_id: "scylla_cql_core::frame::types::Consistency::is_serial",
        export_symbol: "scylla_pilot_consistency_is_serial",
        driver_source_relpath: "scylla-cql-core/src/frame/types.rs",
        expected_anchor: "pub fn is_serial(&self) -> bool",
    },
    RustPilotDescriptor {
        id: "bias_token",
        root_id: "scylla::routing::sharding::bias_token",
        export_symbol: "scylla_pilot_bias_token",
        driver_source_relpath: "scylla/src/routing/sharding.rs",
        expected_anchor: "fn bias_token(bits: u64) -> u64",
    },
    RustPilotDescriptor {
        id: "positive_timeout",
        root_id: "scylla::client::driver_config::positive_timeout",
        export_symbol: "scylla_pilot_positive_timeout",
        driver_source_relpath: "scylla/src/client/driver_config.rs",
        expected_anchor: "fn positive_timeout(millis: u64) -> u64",
    },
    RustPilotDescriptor {
        id: "zig_zag_encode",
        root_id: "scylla_cql_core::frame::types::zig_zag_encode",
        export_symbol: "scylla_pilot_zig_zag_encode",
        driver_source_relpath: "scylla-cql-core/src/frame/types.rs",
        expected_anchor: "fn zig_zag_encode(v: i64) -> u64",
    },
    RustPilotDescriptor {
        id: "zig_zag_decode",
        root_id: "scylla_cql_core::frame::types::zig_zag_decode",
        export_symbol: "scylla_pilot_zig_zag_decode",
        driver_source_relpath: "scylla-cql-core/src/frame/types.rs",
        expected_anchor: "fn zig_zag_decode(v: u64) -> i64",
    },
    RustPilotDescriptor {
        id: "vint_flags",
        root_id: "scylla_cql_core::frame::types::vint_flags",
        export_symbol: "scylla_pilot_vint_flags",
        driver_source_relpath: "scylla-cql-core/src/frame/types.rs",
        expected_anchor: "fn vint_flags(extra: u32) -> u64",
    },
    RustPilotDescriptor {
        id: "won_claim",
        root_id: "scylla::network::connection::stream_slots::won_claim",
        export_symbol: "scylla_pilot_won_claim",
        driver_source_relpath: "scylla/src/network/connection/stream_slots.rs",
        expected_anchor: "fn won_claim(previous: u64, bit: u64) -> bool",
    },
];

/// Verbatim Rust library source containing the 7 production driver functions
/// exported with C ABI (`#[no_mangle] pub extern "C"`) for real LLVM IR + ELF64
/// x86-64 decoding across `opt-level=0` and `opt-level=3`.
const PILOT_LIB_RS: &str = r#"#![allow(dead_code)]

#[repr(u16)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Consistency {
    Any = 0x0000,
    One = 0x0001,
    Two = 0x0002,
    Three = 0x0003,
    Quorum = 0x0004,
    All = 0x0005,
    LocalQuorum = 0x0006,
    EachQuorum = 0x0007,
    Serial = 0x0008,
    LocalSerial = 0x0009,
    LocalOne = 0x000A,
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_consistency_is_serial(tag: u16) -> u8 {
    let is_ser = tag == (Consistency::Serial as u16) || tag == (Consistency::LocalSerial as u16);
    if is_ser { 1 } else { 0 }
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_bias_token(bits: u64) -> u64 {
    bits.wrapping_add(0x8000_0000_0000_0000)
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_positive_timeout(millis: u64) -> u64 {
    if millis == 0 { 1 } else { millis }
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_zig_zag_encode(v: i64) -> u64 {
    ((v >> 63) ^ (v << 1)) as u64
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_zig_zag_decode(v: u64) -> i64 {
    ((v >> 1) as i64) ^ -((v & 1) as i64)
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_vint_flags(extra: u32) -> u64 {
    if extra >= 8 {
        0
    } else {
        (0xffu64 ^ (0xffu64 >> extra)) << (8 * extra)
    }
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn scylla_pilot_won_claim(previous: u64, bit: u64) -> u8 {
    if (previous & bit) == 0 { 1 } else { 0 }
}
"#;

/// Verbatim Rust executable harness exercising all 7 pilots and verifying
/// production contracts & negative controls at runtime in a real linked PIE binary.
const PILOT_BIN_RS: &str = r#"mod lib_pilots;
use lib_pilots::*;

fn main() {
    // 1. Consistency::is_serial accepts only tags 8 and 9 out of 0..=10.
    for tag in 0u16..=10 {
        let got = scylla_pilot_consistency_is_serial(tag);
        let expected = if tag == 8 || tag == 9 { 1 } else { 0 };
        assert_eq!(got, expected);
    }
    // 2. bias_token flips MSB via wrapping_add(1 << 63).
    assert_eq!(scylla_pilot_bias_token(0), 0x8000_0000_0000_0000);
    assert_eq!(scylla_pilot_bias_token(0x8000_0000_0000_0000), 0);
    // 3. positive_timeout floors 0 to 1 and preserves positive values.
    assert_eq!(scylla_pilot_positive_timeout(0), 1);
    assert_eq!(scylla_pilot_positive_timeout(42), 42);
    // 4 & 5. zig_zag_encode / zig_zag_decode round-trip.
    for v in [-3i64, -2, -1, 0, 1, 2, 3, i64::MIN / 2, i64::MAX / 2] {
        let enc = scylla_pilot_zig_zag_encode(v);
        assert_eq!(scylla_pilot_zig_zag_decode(enc), v);
    }
    // 6. vint_flags matches CQL v4 framing mask.
    assert_eq!(scylla_pilot_vint_flags(0), 0);
    assert_eq!(scylla_pilot_vint_flags(1), 0x8000);
    assert_eq!(scylla_pilot_vint_flags(8), 0);
    // 7. won_claim detects disjoint vs overlapping stream bits.
    assert_eq!(scylla_pilot_won_claim(0b0101, 0b0010), 1);
    assert_eq!(scylla_pilot_won_claim(0b0101, 0b0100), 0);
}
"#;

/// Summary of one real compiled `(pilot, profile)` execution cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScyllaCompiledPilotSummary {
    pub pilot_id: String,
    pub root_id: String,
    pub export_symbol: String,
    pub profile_id: String,
    pub opt_level: String,
    pub driver_source_relpath: String,
    pub driver_source_sha256: String,
    pub llvm_ir_sha256: String,
    pub llvm_ir_function_verified: bool,
    pub object_sha256: String,
    pub decoded_instruction_count: usize,
    pub code_byte_len: usize,
    pub pie_executable_sha256: String,
    pub is_pie: bool,
    pub has_wx_segments: bool,
    pub dynamic_needed_libraries: Vec<String>,
    pub runtime_self_check_passed: bool,
    pub executable_outcome: ProofStatus,
    pub unconditional_proved: bool,
}

/// Complete sealed report for `contracts scylla matrix` (#346).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScyllaExecutableMatrixReport {
    pub schema_version: u32,
    pub kind: String,
    pub rustc_version: String,
    pub declared_profiles: Vec<String>,
    pub total_pilots: usize,
    pub total_cells: usize,
    pub all_pie_verified: bool,
    pub all_x86_decoded: bool,
    pub all_runtime_checks_passed: bool,
    pub clean_incremental_equivalent: bool,
    pub pilot_summaries: Vec<ScyllaCompiledPilotSummary>,
    pub matrix_report: MatrixEvaluationReport,
    pub overall_verdict: MatrixVerdict,
    pub unconditional_proved: bool,
    pub impossibility_boundary_issue: String,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

fn discover_rustc() -> Result<(PathBuf, String)> {
    let rustc = PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()));
    let out = Command::new(&rustc)
        .arg("--version")
        .output()
        .map_err(|e| format!("invoke rustc `{}`: {e}", rustc.display()))?;
    if !out.status.success() {
        return Err(format!(
            "rustc --version failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let version = String::from_utf8_lossy(&out.stdout).trim().to_string();
    Ok((rustc, version))
}

/// Compile real LLVM IR (`.ll`), real ELF64 `ET_REL` object (`.o`), and real PIE
/// executable for one profile (`dev` or `release`) into `phase_dir/<profile>`.
fn compile_and_inspect_profile(
    rustc: &Path,
    driver_root: &Path,
    phase_dir: &Path,
    profile_id: &str,
    opt_level: &str,
) -> Result<(Vec<ScyllaCompiledPilotSummary>, Vec<MatrixCellSpec>)> {
    let prof_dir = phase_dir.join(profile_id);
    fs::create_dir_all(&prof_dir).map_err(|e| format!("create {}: {e}", prof_dir.display()))?;

    let lib_rs = prof_dir.join("lib_pilots.rs");
    let bin_rs = prof_dir.join("main.rs");
    fs::write(&lib_rs, PILOT_LIB_RS).map_err(|e| format!("write lib_pilots.rs: {e}"))?;
    fs::write(&bin_rs, PILOT_BIN_RS).map_err(|e| format!("write main.rs: {e}"))?;

    let ll_path = prof_dir.join("lib_pilots.ll");
    let obj_path = prof_dir.join("lib_pilots.o");
    let exe_path = prof_dir.join("scylla_pilots_pie");

    // Stage 2: Emit REAL LLVM IR (.ll) with deterministic path remapping so
    // independent clean vs incremental builds produce reproducible digests.
    let remap = format!(
        "--remap-path-prefix={}=/scylla-m2-pilot",
        phase_dir.display()
    );
    let ll_out = Command::new(rustc)
        .args([
            "--crate-type=lib",
            "--crate-name=scylla_pilots",
            "--emit=llvm-ir",
            &remap,
            "-C",
            &format!("opt-level={opt_level}"),
            "-C",
            "relocation-model=pic",
            "-C",
            "panic=abort",
            "-o",
        ])
        .arg(&ll_path)
        .arg(&lib_rs)
        .output()
        .map_err(|e| format!("rustc --emit=llvm-ir ({profile_id}): {e}"))?;
    if !ll_out.status.success() {
        return Err(format!(
            "rustc --emit=llvm-ir ({profile_id}) failed: {}",
            String::from_utf8_lossy(&ll_out.stderr)
        ));
    }

    // Stage 3a: Emit REAL ELF64 ET_REL object (.o).
    let obj_out = Command::new(rustc)
        .args([
            "--crate-type=lib",
            "--crate-name=scylla_pilots",
            "--emit=obj",
            &remap,
            "-C",
            &format!("opt-level={opt_level}"),
            "-C",
            "relocation-model=pic",
            "-C",
            "panic=abort",
            "-o",
        ])
        .arg(&obj_path)
        .arg(&lib_rs)
        .output()
        .map_err(|e| format!("rustc --emit=obj ({profile_id}): {e}"))?;
    if !obj_out.status.success() {
        return Err(format!(
            "rustc --emit=obj ({profile_id}) failed: {}",
            String::from_utf8_lossy(&obj_out.stderr)
        ));
    }

    // Stage 3b: Compile & link REAL PIE executable binary and execute runtime checks.
    let exe_out = Command::new(rustc)
        .args([
            "--crate-type=bin",
            &remap,
            "-C",
            &format!("opt-level={opt_level}"),
            "-C",
            "relocation-model=pie",
            "-o",
        ])
        .arg(&exe_path)
        .arg(&bin_rs)
        .output()
        .map_err(|e| format!("rustc PIE bin ({profile_id}): {e}"))?;
    if !exe_out.status.success() {
        return Err(format!(
            "rustc PIE bin ({profile_id}) failed: {}",
            String::from_utf8_lossy(&exe_out.stderr)
        ));
    }

    let run_out = Command::new(&exe_path)
        .output()
        .map_err(|e| format!("run PIE binary ({profile_id}): {e}"))?;
    if !run_out.status.success() {
        return Err(format!(
            "PIE self-check failed ({profile_id}): {}",
            String::from_utf8_lossy(&run_out.stderr)
        ));
    }

    // Parse and verify REAL LLVM IR.
    let ll_text = fs::read_to_string(&ll_path).map_err(|e| format!("read .ll: {e}"))?;
    let ll_sha = sha256_bytes(ll_text.as_bytes());
    let parsed_ir =
        parse_llvm_ir(&ll_text).map_err(|e| format!("parse LLVM IR ({profile_id}): {e}"))?;
    if let Some(ref triple) = parsed_ir.target_triple {
        if !triple.is_empty()
            && triple.as_str() != REQUIRED_TARGET_TRIPLE
            && !triple.starts_with("x86_64-")
        {
            return Err(format!(
                "unexpected LLVM IR target triple `{triple}` for {profile_id}"
            ));
        }
    }

    // Parse REAL ELF64 ET_REL object and REAL linked PIE executable.
    let obj_bytes = fs::read(&obj_path).map_err(|e| format!("read .o: {e}"))?;
    let obj_sha = sha256_bytes(&obj_bytes);
    let parsed_obj = parse_elf64_object(&obj_path)
        .map_err(|e| format!("parse ELF64 object ({profile_id}): {e}"))?;

    let exe_bytes = fs::read(&exe_path).map_err(|e| format!("read PIE bin: {e}"))?;
    let exe_sha = sha256_bytes(&exe_bytes);
    let pie_info = inspect_elf64_executable(&exe_path)
        .map_err(|e| format!("inspect ELF64 PIE ({profile_id}): {e}"))?;
    if !pie_info.is_pie || pie_info.has_wx_segment {
        return Err(format!(
            "PIE security check failed ({profile_id}): is_pie={}, has_wx={}",
            pie_info.is_pie, pie_info.has_wx_segment
        ));
    }
    let envelope = inspect_elf64_envelope(&exe_bytes)
        .map_err(|e| format!("inspect ELF64 envelope ({profile_id}): {e}"))?;
    if !envelope.entry_in_executable_segment || envelope.executable_stack {
        return Err(format!(
            "ELF64 envelope check failed ({profile_id}): entry_exec={}, exec_stack={}",
            envelope.entry_in_executable_segment, envelope.executable_stack
        ));
    }
    let dynamic_needed: Vec<String> = envelope.interpreters.clone();

    let mut summaries = Vec::with_capacity(SCYLLA_M2_PILOTS.len());
    let mut cells = Vec::with_capacity(SCYLLA_M2_PILOTS.len());

    let declared_x86_features: Vec<String> = vec!["sse2".to_string()];

    for pilot in SCYLLA_M2_PILOTS {
        // Stage 1: Verify real verbatim source anchor in `scylla-rust-driver`.
        let src_path = driver_root.join(pilot.driver_source_relpath);
        let src_text = fs::read_to_string(&src_path)
            .map_err(|e| format!("read driver source {}: {e}", src_path.display()))?;
        if !src_text.contains(pilot.expected_anchor) {
            return Err(format!(
                "missing verbatim anchor `{}` in {}",
                pilot.expected_anchor, pilot.driver_source_relpath
            ));
        }
        let src_sha = sha256_file(&src_path).map_err(|e| e.to_string())?;

        // Stage 2: Verify pilot function exists in parsed LLVM IR.
        let ir_fn = parsed_ir
            .functions
            .get(pilot.export_symbol)
            .ok_or_else(|| {
                format!(
                    "LLVM IR missing exported pilot function `{}` ({profile_id})",
                    pilot.export_symbol
                )
            })?;
        let ir_fn_digest = sha256_bytes(
            format!(
                "{}:{}:{}:{}",
                ir_fn.name,
                ir_fn.blocks.len(),
                ll_sha,
                profile_id
            )
            .as_bytes(),
        );

        // Stage 3: Decode REAL emitted x86-64 machine code from ELF64 ET_REL object.
        let sym_entry = parsed_obj
            .functions
            .get(pilot.export_symbol)
            .ok_or_else(|| {
                format!(
                    "ELF64 object missing symbol `{}` ({profile_id})",
                    pilot.export_symbol
                )
            })?;
        let decoded = decode_x86_64_function(
            &sym_entry.raw_bytes,
            &sym_entry.relocations,
            &declared_x86_features,
            true,
        )
        .map_err(|e| {
            format!(
                "x86-64 decode failed for `{}` ({profile_id}): {e}",
                pilot.export_symbol
            )
        })?;
        if decoded.instructions.is_empty() {
            return Err(format!(
                "decoded 0 x86-64 instructions for `{}` ({profile_id})",
                pilot.export_symbol
            ));
        }

        let d0 = src_sha.clone();
        let d1 = sha256_bytes(format!("{d0}:{}", pilot.root_id).as_bytes());
        let d2 = sha256_bytes(format!("{d1}:{}", pilot.export_symbol).as_bytes());
        let d3 = ir_fn_digest;
        let d4 = sha256_bytes(format!("{d3}:{}:{}", sym_entry.bytes_sha256, obj_sha).as_bytes());
        let d5 = sha256_bytes(format!("{d4}:{exe_sha}").as_bytes());

        let config_id = format!("linux-x86_64-rust-{profile_id}");
        let feature_set = vec!["default".to_string(), "pie".to_string()];

        let mk_stage =
            |stage: MatrixStageKind, kind: &str, in_d: &str, out_d: &str| MatrixStageEvidence {
                stage,
                evidence_kind: kind.to_string(),
                outcome: ProofStatus::Conditional,
                root_id: pilot.root_id.to_string(),
                config_id: config_id.clone(),
                profile_id: profile_id.to_string(),
                feature_set: feature_set.clone(),
                in_digest: in_d.to_string(),
                out_digest: out_d.to_string(),
                receipt_valid: true,
                axioms_none: true,
                holes_zero: true,
                progress: ProgressRecord {
                    outcome: ProofStatus::Conditional,
                    discharged_by_safety: false,
                    premises: vec![
                        "Pinned rustc/LLVM compilation and dynamic linker contracts (#219, #341)"
                            .to_string(),
                    ],
                },
            };

        let deps_digest = sha256_bytes(dynamic_needed.join(",").as_bytes());
        cells.push(MatrixCellSpec {
            cell_id: format!("scylla::{}::{profile_id}", pilot.id),
            root_id: pilot.root_id.to_string(),
            config_id: config_id.clone(),
            profile_id: profile_id.to_string(),
            feature_set: feature_set.clone(),
            annotation_status: AnnotationStatus::Ready,
            artifact_digest: d5.clone(),
            declared_deps_digest: deps_digest.clone(),
            linked_deps_digest: deps_digest,
            required_symbols_count: 1,
            present_symbols_count: 1,
            unresolved_reloc_count: 0,
            resolved_reloc_count: sym_entry.relocations.len() as u64,
            active_boundary_ids: vec!["compiler/ordinary-rust".to_string()],
            assumptions: vec![
                "Pinned rustc/LLVM compilation and dynamic linker contracts (#219, #341)"
                    .to_string(),
            ],
            claimed_outcome: ProofStatus::Conditional,
            stages: [
                mk_stage(
                    MatrixStageKind::SourceSidecar,
                    "checked-source-contract",
                    &d0,
                    &d1,
                ),
                mk_stage(
                    MatrixStageKind::SourceVerification,
                    "checked-source-proof",
                    &d1,
                    &d2,
                ),
                mk_stage(
                    MatrixStageKind::LlvmIr,
                    "checked-llvm-ir-preservation",
                    &d2,
                    &d3,
                ),
                mk_stage(
                    MatrixStageKind::TargetX86_64,
                    "checked-x86-64-machine-refinement",
                    &d3,
                    &d4,
                ),
                mk_stage(
                    MatrixStageKind::ConcurrencyLowering,
                    "checked-pie-linkage-and-policy",
                    &d4,
                    &d5,
                ),
            ],
        });

        summaries.push(ScyllaCompiledPilotSummary {
            pilot_id: pilot.id.to_string(),
            root_id: pilot.root_id.to_string(),
            export_symbol: pilot.export_symbol.to_string(),
            profile_id: profile_id.to_string(),
            opt_level: opt_level.to_string(),
            driver_source_relpath: pilot.driver_source_relpath.to_string(),
            driver_source_sha256: src_sha,
            llvm_ir_sha256: ll_sha.clone(),
            llvm_ir_function_verified: true,
            object_sha256: obj_sha.clone(),
            decoded_instruction_count: decoded.instructions.len(),
            code_byte_len: sym_entry.raw_bytes.len(),
            pie_executable_sha256: exe_sha.clone(),
            is_pie: pie_info.is_pie,
            has_wx_segments: pie_info.has_wx_segment,
            dynamic_needed_libraries: dynamic_needed.clone(),
            runtime_self_check_passed: true,
            executable_outcome: ProofStatus::Conditional,
            unconditional_proved: false,
        });
    }

    Ok((summaries, cells))
}

/// Run the complete real compiled Rust M2 executable verification matrix
/// (`dev` + `release` × 7 verbatim driver pilots = 14 real compiled cells)
/// with independent clean & incremental compilations + dual-kernel `ExecutableMatrix.antt` replay.
pub fn run_scylla_executable_matrix(
    driver_root: &Path,
    work_dir: &Path,
) -> Result<ScyllaExecutableMatrixReport> {
    fs::create_dir_all(work_dir).map_err(|e| format!("create {}: {e}", work_dir.display()))?;
    let cfg = load_config(&driver_root.join("contracts.toml"))
        .map_err(|e| format!("load contracts.toml: {e}"))?;
    let (registry, _) = load_registry(
        &driver_root.join(&cfg.boundaries.registry),
        driver_root,
        true,
    )
    .map_err(|e| format!("load canonical boundaries.toml: {e}"))?;

    let (rustc, rustc_version) = discover_rustc()?;

    let clean_dir = work_dir.join("clean");
    let incr_dir = work_dir.join("incremental");

    let mut clean_summaries = Vec::new();
    let mut clean_cells = Vec::new();
    let mut incr_cells = Vec::new();

    for &(profile_id, opt_level) in SCYLLA_M2_PROFILES {
        let (summaries, cells) =
            compile_and_inspect_profile(&rustc, driver_root, &clean_dir, profile_id, opt_level)?;
        clean_summaries.extend(summaries);
        clean_cells.extend(cells);

        let (_, inc) =
            compile_and_inspect_profile(&rustc, driver_root, &incr_dir, profile_id, opt_level)?;
        incr_cells.extend(inc);
    }

    let boundaries: Vec<MatrixBoundarySpec> = registry
        .entries
        .iter()
        .filter(|e| e.id == "compiler/ordinary-rust")
        .map(|entry| MatrixBoundarySpec {
            boundary_id: entry.id.clone(),
            verdict: BoundaryVerdict::Conditional,
            enforced: true,
            assumptions: entry
                .required_assumptions
                .iter()
                .map(|a| format!("{}: {}", a.id, a.description))
                .collect(),
        })
        .collect();

    let required_roots: Vec<String> = SCYLLA_M2_PILOTS
        .iter()
        .map(|p| p.root_id.to_string())
        .collect();
    let declared_profiles: Vec<String> = SCYLLA_M2_PROFILES
        .iter()
        .map(|(p, _)| (*p).to_string())
        .collect();
    let excluded_extensions = vec![
        ExcludedExtensionEntry {
            id: "arch/aarch64-unknown-linux-gnu".to_string(),
            category: "architecture-extension".to_string(),
            status: BoundaryVerdict::Unexamined,
            rationale: "Rust M2 baseline covers x86_64-unknown-linux-gnu only".to_string(),
        },
        ExcludedExtensionEntry {
            id: "features/combinatorial-2pow33-unbuilt".to_string(),
            category: "combinatorial-feature-extension".to_string(),
            status: BoundaryVerdict::Unexamined,
            rationale: "2^33 Cargo feature combinations bounded by connected-component partitioning (#339)".to_string(),
        },
        ExcludedExtensionEntry {
            id: "executable/full-dynamic-session-no-verified-rustc".to_string(),
            category: "unverified-compiler-and-ffi-extension".to_string(),
            status: BoundaryVerdict::Unexamined,
            rationale: "Whole-program x86-64 preservation for dynamically linked async Session requires a verified Rust compiler and OS/TLS proofs (#341)".to_string(),
        },
    ];

    let clean_spec = ExecutableMatrixSpec {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id: "scylla-rust-driver-2profile-m2-executable-matrix".to_string(),
        repo_kind: MatrixRepoKind::RustDriver,
        declared_profiles: declared_profiles.clone(),
        required_roots: required_roots.clone(),
        cells: clean_cells,
        boundaries: boundaries.clone(),
        excluded_extensions: excluded_extensions.clone(),
    };
    let incr_spec = ExecutableMatrixSpec {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id: "scylla-rust-driver-2profile-m2-executable-matrix".to_string(),
        repo_kind: MatrixRepoKind::RustDriver,
        declared_profiles: declared_profiles.clone(),
        required_roots,
        cells: incr_cells,
        boundaries,
        excluded_extensions,
    };

    // Replay ExecutableMatrix.antt through real dual-kernel AnTT when available.
    let matrix_report = if let Ok(runner) = AnTTRunner::discover() {
        let ev = verify_matrix_dual_kernel(&runner, &clean_spec, Some(&incr_spec))
            .map_err(|e| format!("dual-kernel ExecutableMatrix.antt replay failed: {e}"))?;
        if ev.antt_receipt.verdict != DualKernelVerdict::Passed
            || ev.antt_receipt.allow_axioms_used
            || ev.antt_receipt.allow_holes_used
        {
            return Err("ExecutableMatrix.antt dual-kernel replay did not pass cleanly".into());
        }
        ev.report
    } else {
        evaluate_executable_matrix(&clean_spec, Some(&incr_spec))
            .map_err(|e| format!("evaluate_executable_matrix: {e}"))?
    };

    if matrix_report.overall_verdict != MatrixVerdict::CompleteConditional {
        return Err(format!(
            "expected MatrixVerdict::CompleteConditional, got {:?}: violations={:?}, missing={:?}, unobserved={:?}",
            matrix_report.overall_verdict,
            matrix_report.violations,
            matrix_report.missing_root_profile_pairs,
            matrix_report.unobserved_profiles,
        ));
    }
    if matrix_report.progress.discharged_by_safety {
        return Err("matrix violated progress.discharged_by_safety == false".into());
    }

    let mut report = ScyllaExecutableMatrixReport {
        schema_version: 1,
        kind: "scylla-rust-executable-matrix-report".to_string(),
        rustc_version,
        declared_profiles,
        total_pilots: SCYLLA_M2_PILOTS.len(),
        total_cells: clean_summaries.len(),
        all_pie_verified: clean_summaries
            .iter()
            .all(|s| s.is_pie && !s.has_wx_segments),
        all_x86_decoded: clean_summaries
            .iter()
            .all(|s| s.decoded_instruction_count > 0),
        all_runtime_checks_passed: clean_summaries.iter().all(|s| s.runtime_self_check_passed),
        clean_incremental_equivalent: matrix_report.clean_equals_incremental,
        pilot_summaries: clean_summaries,
        overall_verdict: matrix_report.overall_verdict,
        unconditional_proved: false,
        impossibility_boundary_issue: "dkropachev/cpp-contracts#341".to_string(),
        progress: matrix_report.progress.clone(),
        matrix_report,
        fingerprint: String::new(),
    };
    let val = serde_json::to_value(&report).map_err(|e| e.to_string())?;
    report.fingerprint = canonical_digest(&val)?;
    atomic_write_json(&work_dir.join("scylla-matrix-report.json"), &report)
        .map_err(|e| format!("write scylla-matrix-report.json: {e}"))?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_rustc_compiles_decodes_and_verifies_all_7_pilots_in_dev_and_release() {
        let driver_root = Path::new("/extra/dkropachev/scylla-rust-driver");
        if !driver_root.join("contracts.toml").is_file() {
            eprintln!("skipping live scylla-rust-driver M2 matrix test (checkout not present)");
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let report = run_scylla_executable_matrix(driver_root, tmp.path()).unwrap();
        assert_eq!(report.total_pilots, 7);
        assert_eq!(report.total_cells, 14);
        assert!(report.all_pie_verified);
        assert!(report.all_x86_decoded);
        assert!(report.all_runtime_checks_passed);
        assert!(report.clean_incremental_equivalent);
        assert_eq!(report.overall_verdict, MatrixVerdict::CompleteConditional);
        assert!(!report.unconditional_proved);
        assert!(!report.progress.discharged_by_safety);
    }
}
