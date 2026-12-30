//! Run the six-profile Seastar pilot matrix. The compiled artifacts and
//! checked policy obligations do not discharge semantic preservation.

use contracts_antt::AnTTRunner;
use contracts_boundaries::load_registry;
use contracts_exec::pilot::PilotEvidenceReceipt;
use contracts_exec::matrix::{
    evaluate_executable_matrix, ExcludedExtensionEntry, ExecutableMatrixSpec, MatrixBoundarySpec,
    MatrixCellSpec, MatrixRepoKind, MatrixStageEvidence, MatrixStageKind, MatrixVerdict,
    MatrixEvaluationReport, MATRIX_SCHEMA_VERSION,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, load_config, reject_symlink_ancestors, sha256_bytes,
    strict_contained_path, AnnotationStatus, BoundaryVerdict, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::coverage::SEASTAR_DECLARED_PROFILES;
use crate::error::SeastarError;
use crate::pilot::{
    build_seastar_pilot_config, run_seastar_pilot, verify_seastar_pilot_receipt, SeastarPilotKind,
};

/// Summary record for one `(pilot, profile)` cell executed in the 6-profile Seastar M2 matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeastarMatrixPilotSummary {
    pub pilot: SeastarPilotKind,
    pub profile_id: String,
    pub root_id: String,
    pub executable_outcome: ProofStatus,
    pub unconditional_proved: bool,
    pub is_pie: bool,
    pub decoded_function_count: usize,
    pub receipt_sha256: String,
    pub ten_axis_reverify_valid: bool,
    pub dual_kernel_passed: bool,
    /// Only the two reviewed u64 functions, with their own assumptions and kernel receipt.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub align_return_bits: Option<serde_json::Value>,
    /// Only the observed flag, count and admission transition.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gate_observation: Option<serde_json::Value>,
}

/// Complete sealed result of running Seastar's 6-profile 5-stage M2 executable coverage matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeastarExecutableMatrixResult {
    pub schema_version: u32,
    pub kind: String,
    pub overall_verdict: MatrixVerdict,
    pub unconditional_proved: bool,
    pub declared_profiles: Vec<String>,
    pub pilot_runs: Vec<SeastarMatrixPilotSummary>,
    pub bitfield_getter_checks: BTreeMap<String, serde_json::Value>,
    pub frame_header_method_checks: BTreeMap<String, serde_json::Value>,
    pub bitops_and_byteorder_checks: BTreeMap<String, serde_json::Value>,
    pub replayed_receipts: Vec<String>,
    pub matrix_report: MatrixEvaluationReport,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

const FRAME_HEADER_GETTERS: &[contracts_exec::bitfield::GetterSpec<'static>] = &[
    contracts_exec::bitfield::GetterSpec { symbol: "read_fin", method: "get_fin", field: "fin" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_rsv1", method: "get_rsv1", field: "rsv1" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_rsv2", method: "get_rsv2", field: "rsv2" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_rsv3", method: "get_rsv3", field: "rsv3" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_opcode", method: "get_opcode", field: "opcode" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_masked", method: "get_masked", field: "masked" },
    contracts_exec::bitfield::GetterSpec { symbol: "read_length", method: "get_length", field: "length" },
];

fn check_bitfield_getters(
    seastar_root: &Path,
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, SeastarError> {
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let header_path = strict_contained_path(seastar_root, "include/seastar/websocket/parser.hh")?;
    let header_sha = contracts_schema::sha256_file(&header_path)?;
    let mut out = BTreeMap::new();
    for &profile in SEASTAR_DECLARED_PROFILES {
        let flags = crate::gate::flags(profile)?;
        let sub = work_dir.join(format!("bitfield-getters-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| SeastarError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        let batch = contracts_exec::bitfield::compile_batch(
            &sub,
            &compiler,
            &flags,
            &seastar_root.join("include"),
            "seastar/websocket/parser.hh",
            "seastar::experimental::websocket::frame_header",
            FRAME_HEADER_GETTERS,
        )?;
        if contracts_schema::sha256_file(&header_path)? != header_sha {
            return Err(SeastarError::Matrix(
                "websocket parser header changed during bitfield getter check".into(),
            ));
        }
        out.insert(
            profile.to_string(),
            serde_json::json!({
                "profile": profile,
                "status": "conditional",
                "executable_outcome": "unproved",
                "whole_project_complete": false,
                "header_sha256": header_sha,
                "batch": batch,
            }),
        );
    }
    Ok(out)
}

fn check_frame_header_methods(
    seastar_root: &Path,
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, SeastarError> {
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let header_path = strict_contained_path(seastar_root, "include/seastar/websocket/parser.hh")?;
    let header_sha = contracts_schema::sha256_file(&header_path)?;
    let mut out = BTreeMap::new();
    for &profile in SEASTAR_DECLARED_PROFILES {
        let flags = crate::gate::flags(profile)?;
        let sub = work_dir.join(format!("frame-header-methods-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| SeastarError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        use contracts_exec::bitfield::{compile_record_methods, Decision, LengthPolicy, RecordMethods};
        let spec = RecordMethods {
            header: "seastar/websocket/parser.hh",
            record: "seastar::experimental::websocket::frame_header",
            predicate: "is_opcode_known",
            decision: Decision {
                field: "opcode",
                width: 4,
                accepted: &[0, 1, 2, 8, 9, 10],
            },
            length_method: "get_rest_of_header_length",
            flag: "masked",
            tag: "length",
            length: LengthPolicy {
                flag_cost: 4,
                additions: [(126, 2), (127, 8)],
            },
        };
        let batch = compile_record_methods(
            &sub,
            &compiler,
            &flags,
            &seastar_root.join("include"),
            &spec,
        )?;
        if contracts_schema::sha256_file(&header_path)? != header_sha {
            return Err(SeastarError::Matrix(
                "websocket parser header changed during frame_header method check".into(),
            ));
        }
        out.insert(
            profile.to_string(),
            serde_json::json!({
                "profile": profile,
                "status": "conditional",
                "executable_outcome": "unproved",
                "whole_project_complete": false,
                "header_sha256": header_sha,
                "batch": batch,
            }),
        );
    }
    Ok(out)
}

const BITOPS_BYTEORDER_SYMBOLS: &[&str] = &[
    "seastar_clz_u32",
    "seastar_clz_u64",
    "seastar_ctz_u32",
    "seastar_ctz_u64",
    "seastar_log2ceil_u64",
    "seastar_log2floor_u64",
    "seastar_ntohq",
    "seastar_htonq",
    "seastar_net_ntoh_u16",
    "seastar_net_ntoh_u32",
    "seastar_net_hton_u64",
];

const BITOPS_BYTEORDER_HARNESS: &str = r#"#include <cstdint>
#include <seastar/core/bitops.hh>
#include <seastar/net/byteorder.hh>

extern "C" {
__attribute__((noinline)) unsigned seastar_clz_u32(unsigned x) {
    return seastar::count_leading_zeros(x);
}
__attribute__((noinline)) unsigned seastar_clz_u64(unsigned long long x) {
    return seastar::count_leading_zeros(x);
}
__attribute__((noinline)) unsigned seastar_ctz_u32(unsigned x) {
    return seastar::count_trailing_zeros(x);
}
__attribute__((noinline)) unsigned seastar_ctz_u64(unsigned long long x) {
    return seastar::count_trailing_zeros(x);
}
__attribute__((noinline)) unsigned seastar_log2ceil_u64(uint64_t x) {
    return seastar::log2ceil(x);
}
__attribute__((noinline)) unsigned seastar_log2floor_u64(uint64_t x) {
    return seastar::log2floor(x);
}
__attribute__((noinline)) uint64_t seastar_ntohq(uint64_t x) {
    return seastar::ntohq(x);
}
__attribute__((noinline)) uint64_t seastar_htonq(uint64_t x) {
    return seastar::htonq(x);
}
__attribute__((noinline)) uint16_t seastar_net_ntoh_u16(uint16_t x) {
    return seastar::net::ntoh(x);
}
__attribute__((noinline)) uint32_t seastar_net_ntoh_u32(uint32_t x) {
    return seastar::net::ntoh(x);
}
__attribute__((noinline)) uint64_t seastar_net_hton_u64(uint64_t x) {
    return seastar::net::hton(x);
}
}

int main() {
    volatile uint64_t acc = seastar_clz_u32(1u) + seastar_clz_u64(1ull)
        + seastar_ctz_u32(1u) + seastar_ctz_u64(1ull)
        + seastar_log2ceil_u64(16ull) + seastar_log2floor_u64(16ull)
        + seastar_ntohq(1ull) + seastar_htonq(1ull)
        + seastar_net_ntoh_u16(1u) + seastar_net_ntoh_u32(1u)
        + seastar_net_hton_u64(1ull);
    return acc == 0 ? 1 : 0;
}
"#;

/// Compile and inspect Seastar's `<seastar/core/bitops.hh>` and
/// `<seastar/net/byteorder.hh>` across all 6 declared profiles, checking both
/// the ELF64 relocatable object symbols and the linked PIE ELF64 envelope via
/// the shared `contracts_exec::rust_m2::linkage::inspect_elf64_envelope`.
fn check_bitops_and_byteorder(
    seastar_root: &Path,
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, SeastarError> {
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let bitops_path = strict_contained_path(seastar_root, "include/seastar/core/bitops.hh")?;
    let byteorder_path = strict_contained_path(seastar_root, "include/seastar/net/byteorder.hh")?;
    let bitops_sha = contracts_schema::sha256_file(&bitops_path)?;
    let byteorder_sha = contracts_schema::sha256_file(&byteorder_path)?;
    let mut out = BTreeMap::new();

    for &profile in SEASTAR_DECLARED_PROFILES {
        let flags = crate::gate::flags(profile)?;
        let sub = work_dir.join(format!("bitops-byteorder-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| SeastarError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        fs::create_dir_all(&sub).map_err(|source| SeastarError::Io {
            path: sub.clone(),
            source,
        })?;
        let src_path = sub.join("bitops_byteorder.cc");
        let obj_path = sub.join("bitops_byteorder.o");
        let exe_path = sub.join("bitops_byteorder");
        fs::write(&src_path, BITOPS_BYTEORDER_HARNESS).map_err(|source| SeastarError::Io {
            path: src_path.clone(),
            source,
        })?;

        // 1. Compile relocatable ELF64 object (.o) with exact profile flags + -fPIE.
        let compile_out = contracts_exec::llvm_ir::compiler_command(&compiler)
            .args(&flags)
            .arg("-fPIE")
            .arg("-I")
            .arg(seastar_root.join("include"))
            .arg("-c")
            .arg(&src_path)
            .arg("-o")
            .arg(&obj_path)
            .output()
            .map_err(|e| SeastarError::Matrix(format!("failed to invoke clang++ for bitops/byteorder in {profile}: {e}")))?;
        if !compile_out.status.success() {
            return Err(SeastarError::Matrix(format!(
                "bitops/byteorder compilation failed in {profile}: {}",
                String::from_utf8_lossy(&compile_out.stderr)
            )));
        }

        // 2. Link PIE executable and inspect via shared ELF64 linkage envelope verifier.
        let link_out = contracts_exec::llvm_ir::compiler_command(&compiler)
            .args(&flags)
            .arg("-pie")
            .arg(&obj_path)
            .arg("-o")
            .arg(&exe_path)
            .output()
            .map_err(|e| SeastarError::Matrix(format!("failed to link bitops/byteorder PIE in {profile}: {e}")))?;
        if !link_out.status.success() {
            return Err(SeastarError::Matrix(format!(
                "bitops/byteorder PIE link failed in {profile}: {}",
                String::from_utf8_lossy(&link_out.stderr)
            )));
        }

        let obj_bytes = contracts_schema::read_regular_bytes(&obj_path)?;
        let elf_obj = contracts_exec::target_x86_64::parse_elf64_object_bytes(
            &obj_bytes,
            &obj_path.display().to_string(),
        )?;
        let mut symbols = BTreeMap::new();
        for &sym in BITOPS_BYTEORDER_SYMBOLS {
            let func = elf_obj.functions.get(sym).ok_or_else(|| {
                SeastarError::Matrix(format!(
                    "missing expected symbol `{sym}` in compiled bitops/byteorder ELF64 object for {profile}"
                ))
            })?;
            if func.raw_bytes.is_empty() {
                return Err(SeastarError::Matrix(format!(
                    "empty machine code for `{sym}` in {profile}"
                )));
            }
            symbols.insert(
                sym.to_string(),
                serde_json::json!({
                    "byte_len": func.size,
                    "code_sha256": func.bytes_sha256,
                }),
            );
        }

        let exe_bytes = contracts_schema::read_regular_bytes(&exe_path)?;
        let envelope = contracts_exec::rust_m2::linkage::inspect_elf64_envelope(&exe_bytes)?;
        if !envelope.entry_in_executable_segment
            || !envelope.has_gnu_stack
            || envelope.executable_stack
            || !envelope.has_eh_frame
        {
            return Err(SeastarError::Matrix(format!(
                "bitops/byteorder PIE envelope check failed in {profile}: entry_exec={}, gnu_stack={}, exec_stack={}, eh_frame={}",
                envelope.entry_in_executable_segment,
                envelope.has_gnu_stack,
                envelope.executable_stack,
                envelope.has_eh_frame
            )));
        }

        if contracts_schema::sha256_file(&bitops_path)? != bitops_sha
            || contracts_schema::sha256_file(&byteorder_path)? != byteorder_sha
        {
            return Err(SeastarError::Matrix(
                "bitops.hh or byteorder.hh changed during M2 check".into(),
            ));
        }

        out.insert(
            profile.to_string(),
            serde_json::json!({
                "profile": profile,
                "status": "conditional",
                "executable_outcome": "unproved",
                "whole_project_complete": false,
                "bitops_header_sha256": bitops_sha,
                "byteorder_header_sha256": byteorder_sha,
                "object_sha256": sha256_bytes(&obj_bytes),
                "symbol_count": symbols.len(),
                "symbols": symbols,
                "linked_envelope": envelope,
            }),
        );
    }
    Ok(out)
}

fn pilot_root_id(kind: SeastarPilotKind) -> &'static str {
    match kind {
        SeastarPilotKind::Align => "seastar::align_up",
        SeastarPilotKind::Gate => "seastar::gate::try_enter",
    }
}

fn build_cell_from_pilot_result(
    kind: SeastarPilotKind,
    r: &PilotEvidenceReceipt,
    reverify_valid: bool,
) -> Result<MatrixCellSpec, SeastarError> {
    let root_id = pilot_root_id(kind).to_string();
    let config_id = format!("linux-x86_64-{}", r.profile_id);
    let mut feature_set = match kind {
        SeastarPilotKind::Align => vec!["no-exceptions".to_string()],
        SeastarPilotKind::Gate => vec![
            "exceptions".to_string(),
            "scheduling-groups-16".to_string(),
        ],
    };

    if r.stage3_x86_64.executable_inspection.as_ref().is_some_and(|e| e.is_pie) {
        feature_set.push("pie".to_string());
    }

    let antt = &r.stage4_concurrency.antt_receipt;
    let axioms_none = !antt.allow_axioms_used;
    let holes_zero = !antt.allow_holes_used;
    let stage_ok = reverify_valid
        && antt.dual_kernel.terminal_passed
        && antt.dual_kernel.saw_kernel_new
        && antt.dual_kernel.saw_kernel_proved
        && axioms_none
        && holes_zero;

    // Continuous 5-stage cryptographic handoff chain bound directly to real pilot artifacts:
    //   d0 = sha256(header_sha256 || sidecar_sha256)
    //   d1 = stage1_source.stage_out_digest
    //   d2 = sha256(d1 || antt_receipt_sha256)
    //   d3 = stage2_llvm_ir.stage_out_digest
    //   d4 = stage3_x86_64.stage_out_digest
    //   d5 = stage4_concurrency.stage_out_digest == cell.artifact_digest
    let d0 = sha256_bytes(
        format!(
            "{}:{}",
            r.stage1_source.header_sha256, r.stage1_source.sidecar_sha256
        )
        .as_bytes(),
    );
    let d1 = r.stage1_source.stage_out_digest.clone();
    let antt_sha = canonical_json_sha256(antt)?;
    let d2 = sha256_bytes(format!("{d1}:{antt_sha}").as_bytes());
    let d3 = r.stage2_llvm_ir.stage_out_digest.clone();
    let d4 = r.stage3_x86_64.stage_out_digest.clone();
    let d5 = r.stage4_concurrency.stage_out_digest.clone();

    let deps_digest = canonical_json_sha256(&(
        &r.receipt_sha256,
        &r.stage2_llvm_ir.dep_file_sha256s,
        &r.stage1_source.extra_source_sha256s,
        &r.stage4_concurrency.runtime_boundary_hooks,
    ))?;

    let mk_stage = |stage: MatrixStageKind, ev_kind: &str, in_d: &str, out_d: &str| {
        MatrixStageEvidence {
            stage,
            evidence_kind: ev_kind.to_string(),
            outcome: if stage_ok {
                r.executable_outcome
            } else {
                ProofStatus::Violated
            },
            root_id: root_id.clone(),
            config_id: config_id.clone(),
            profile_id: r.profile_id.clone(),
            feature_set: feature_set.clone(),
            in_digest: in_d.to_string(),
            out_digest: out_d.to_string(),
            receipt_valid: reverify_valid,
            axioms_none,
            holes_zero,
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: r.progress.premises.clone(),
            },
        }
    };

    let decoded_count = r.stage3_x86_64.decoded_functions.len() as u64;
    let active_boundary_ids = r.stage4_concurrency.runtime_boundary_hooks.clone();
    let assumptions = vec![
        "Ordinary Clang translation, linkage and runtime behavior remain unproved".to_string(),
    ];

    Ok(MatrixCellSpec {
        cell_id: format!("seastar::{}::{}", kind.as_str(), r.profile_id),
        root_id: root_id.clone(),
        config_id: config_id.clone(),
        profile_id: r.profile_id.clone(),
        feature_set: feature_set.clone(),
        annotation_status: AnnotationStatus::Ready,
        artifact_digest: d5.clone(),
        declared_deps_digest: deps_digest.clone(),
        linked_deps_digest: deps_digest,
        required_symbols_count: decoded_count,
        present_symbols_count: decoded_count,
        unresolved_reloc_count: 0,
        resolved_reloc_count: 0,
        active_boundary_ids,
        assumptions,
        claimed_outcome: r.executable_outcome,
        stages: [
            mk_stage(
                MatrixStageKind::SourceSidecar,
                "checked-source-sidecar",
                &d0,
                &d1,
            ),
            mk_stage(
                MatrixStageKind::SourceVerification,
                "missing-source-verification",
                &d1,
                &d2,
            ),
            mk_stage(
                MatrixStageKind::LlvmIr,
                "llvm-ir-extraction",
                &d2,
                &d3,
            ),
            mk_stage(
                MatrixStageKind::TargetX86_64,
                "x86-64-decoding",
                &d3,
                &d4,
            ),
            mk_stage(
                MatrixStageKind::ConcurrencyLowering,
                "halo-and-progress-policy",
                &d4,
                &d5,
            ),
        ],
    })
}

/// Run and reverify all pilot artifacts. Only complete preservation
/// evidence would justify a positive matrix theorem.
pub fn run_seastar_executable_matrix(
    seastar_root: &Path,
    work_dir: &Path,
    runner: &AnTTRunner,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<SeastarExecutableMatrixResult, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;
    reject_symlink_ancestors(work_dir, None)?;
    fs::create_dir_all(work_dir).map_err(|source| SeastarError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;

    let mut pilot_summaries = Vec::new();
    let mut cells = Vec::new();
    let mut referenced_boundaries: BTreeSet<String> = BTreeSet::new();

    for kind in SeastarPilotKind::ALL {
        for &prof in SEASTAR_DECLARED_PROFILES {
            let run = run_seastar_pilot(
                seastar_root,
                kind,
                prof,
                work_dir,
                runner,
                clang_bin.clone(),
                extra_include_dirs.clone(),
                link_pie_executable,
            )?;
            let reverify = verify_seastar_pilot_receipt(
                &run.receipt,
                seastar_root,
                &run.workspace_dir,
                &run.pilot_config,
            );
            if !reverify.valid {
                return Err(SeastarError::Matrix(format!(
                    "10-axis receipt re-verification failed for `{}/{prof}`: {:?}",
                    kind.as_str(),
                    reverify.diagnostics
                )));
            }
            let align_return_bits = match kind {
                SeastarPilotKind::Align => Some(crate::align::verify_replayed_run(&run, runner)?),
                SeastarPilotKind::Gate => None,
            };
            for bid in &run.receipt.stage4_concurrency.runtime_boundary_hooks {
                referenced_boundaries.insert(bid.clone());
            }
            let is_pie = run
                .receipt
                .stage3_x86_64
                .executable_inspection
                .as_ref()
                .is_some_and(|e| e.is_pie);
            pilot_summaries.push(SeastarMatrixPilotSummary {
                pilot: kind,
                align_return_bits,
                gate_observation: match kind {
                    SeastarPilotKind::Gate => Some(crate::gate::observer::verify(seastar_root, &run)?),
                    SeastarPilotKind::Align => None,
                },
                profile_id: prof.to_string(),
                root_id: pilot_root_id(kind).to_string(),
                executable_outcome: run.receipt.executable_outcome,
                unconditional_proved: run.receipt.unconditional_proved,
                is_pie,
                decoded_function_count: run.receipt.stage3_x86_64.decoded_functions.len(),
                receipt_sha256: run.receipt.receipt_sha256.clone(),
                ten_axis_reverify_valid: reverify.valid,
                dual_kernel_passed: run.receipt.stage4_concurrency.antt_receipt.dual_kernel.terminal_passed,
            });
            cells.push(build_cell_from_pilot_result(kind, &run.receipt, reverify.valid)?);
        }
    }

    let spec = matrix_spec(seastar_root, cells, referenced_boundaries)?;
    // A second pass reads the persisted receipts in reverse order, rebuilds
    // the live profile configuration and rechecks all ten axes. No cells
    // from the clean spec are available to the replay evaluator.
    let mut replayed_receipts = Vec::new();
    let mut incremental_cells = Vec::new();
    let mut referenced = BTreeSet::new();
    for summary in pilot_summaries.iter().rev() {
        let config = build_seastar_pilot_config(
            seastar_root,
            summary.pilot,
            &summary.profile_id,
            work_dir,
            clang_bin.clone(),
            extra_include_dirs.clone(),
            link_pie_executable,
        )?;
        let workspace = work_dir.join(format!(
            "pilot-workspace-{}-{}", config.pilot_name, config.profile_id
        ));
        let receipt = PilotEvidenceReceipt::replay(&config, &summary.receipt_sha256, |r| {
            verify_seastar_pilot_receipt(r, seastar_root, &workspace, &config)
        })?;
        referenced.extend(receipt.stage4_concurrency.runtime_boundary_hooks.iter().cloned());
        incremental_cells.push(build_cell_from_pilot_result(summary.pilot, &receipt, true)?);
        replayed_receipts.push(receipt.receipt_sha256);
    }
    let incremental = matrix_spec(seastar_root, incremental_cells, referenced)?;
    let matrix_report = evaluate_executable_matrix(&spec, Some(&incremental))?;
    if !matrix_report.clean_equals_incremental {
        return Err(SeastarError::Matrix("pilot replay diverged from clean matrix".into()));
    }
    if matches!(matrix_report.overall_verdict, MatrixVerdict::CompleteConditional | MatrixVerdict::CompleteProved) {
        return Err(SeastarError::Matrix("pilot evidence cannot prove executable preservation".into()));
    }
    if matrix_report.progress.discharged_by_safety {
        return Err(SeastarError::Matrix(
            "Seastar M2 matrix violated progress.discharged_by_safety == false".to_string(),
        ));
    }

    let bitfield_getter_checks =
        check_bitfield_getters(seastar_root, work_dir, clang_bin.as_deref())?;
    let frame_header_method_checks =
        check_frame_header_methods(seastar_root, work_dir, clang_bin.as_deref())?;
    let bitops_and_byteorder_checks =
        check_bitops_and_byteorder(seastar_root, work_dir, clang_bin.as_deref())?;

    let mut result = SeastarExecutableMatrixResult {
        schema_version: 6,
        kind: "seastar-executable-matrix-report".to_string(),
        overall_verdict: matrix_report.overall_verdict,
        unconditional_proved: false,
        declared_profiles: SEASTAR_DECLARED_PROFILES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        pilot_runs: pilot_summaries,
        bitfield_getter_checks,
        frame_header_method_checks,
        bitops_and_byteorder_checks,
        replayed_receipts,
        progress: matrix_report.progress.clone(),
        matrix_report,
        fingerprint: String::new(),
    };
    result.fingerprint = canonical_json_sha256(&result)?;

    atomic_write_json(
        &work_dir.join("seastar-executable-matrix-report.json"),
        &result,
    )?;
    Ok(result)
}


fn matrix_spec(
    seastar_root: &Path,
    cells: Vec<MatrixCellSpec>,
    referenced_boundaries: BTreeSet<String>,
) -> Result<ExecutableMatrixSpec, SeastarError> {
    let cfg = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    let boundary_path = strict_contained_path(seastar_root, &cfg.boundaries.registry)?;
    let (registry, _) = load_registry(&boundary_path, seastar_root, true)?;

    let mut boundaries = Vec::new();
    for entry in &registry.entries {
        if referenced_boundaries.contains(&entry.id) {
            let assumptions: Vec<String> = entry
                .required_assumptions
                .iter()
                .map(|a| format!("{}: {}", a.id, a.description))
                .collect();
            boundaries.push(MatrixBoundarySpec {
                boundary_id: entry.id.clone(),
                verdict: BoundaryVerdict::Conditional,
                enforced: true,
                assumptions: if assumptions.is_empty() {
                    vec![entry.strongest_achievable_guarantee.clone()]
                } else {
                    assumptions
                },
            });
        }
    }

    Ok(ExecutableMatrixSpec {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id: "seastar-6profile-m2-executable-matrix".to_string(),
        repo_kind: MatrixRepoKind::Seastar,
        scope: contracts_exec::matrix::MatrixScope::Preservation,
        declared_profiles: SEASTAR_DECLARED_PROFILES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        required_roots: vec![
            pilot_root_id(SeastarPilotKind::Align).to_string(),
            pilot_root_id(SeastarPilotKind::Gate).to_string(),
        ],
        cells,
        boundaries,
        excluded_extensions: vec![
            ExcludedExtensionEntry {
                id: "arch/aarch64-linux-gnu".to_string(),
                category: "architecture-extension".to_string(),
                status: BoundaryVerdict::Unexamined,
                rationale: "Seastar M2 baseline covers Linux x86_64-unknown-linux-gnu only".to_string(),
            },
            ExcludedExtensionEntry {
                id: "feature/dpdk".to_string(),
                category: "unstable-feature-extension".to_string(),
                status: BoundaryVerdict::Unexamined,
                rationale: "DPDK kernel-bypass polling drivers remain explicitly unexamined (#219)".to_string(),
            },
        ],
    })
}

#[test]
fn sanitized_bitfields() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let root = PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
    let work = tempfile::tempdir().unwrap();
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(
        &contracts_exec::llvm_ir::discover_compiler("clang++").unwrap(),
    )
    .unwrap();
    for profile in ["c++23-debug", "c++26-debug"] {
        let report = contracts_exec::bitfield::compile_batch(
            &work.path().join(profile),
            &compiler,
            &crate::gate::flags(profile).unwrap(),
            &root.join("include"),
            "seastar/websocket/parser.hh",
            "seastar::experimental::websocket::frame_header",
            FRAME_HEADER_GETTERS,
        )
        .unwrap();
        assert_eq!(report["sanitizers"]["shadow_reads"], 2);
        assert_eq!(
            report["linked_image"]["locations"]
                .as_array()
                .unwrap()
                .len(),
            14
        );
        assert_eq!(report["projections"].as_array().unwrap().len(), 7);
    }
}

#[test]
fn real_frame_header_methods() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let root = PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
    let work = tempfile::tempdir().unwrap();
    let checks = check_frame_header_methods(&root, work.path(), None).unwrap();
    assert_eq!(checks.len(), 6);
    for &profile in SEASTAR_DECLARED_PROFILES {
        let entry = &checks[profile];
        assert_eq!(entry["status"], "conditional");
        assert_eq!(entry["executable_outcome"], "unproved");
        assert_eq!(entry["whole_project_complete"], false);
        assert_eq!(entry["batch"]["methods"].as_array().unwrap().len(), 2);
        let locations = entry["batch"]["linked_image"]["locations"]
            .as_array()
            .unwrap();
        if profile.ends_with("-debug") {
            assert_eq!(locations.len(), 4);
            assert_eq!(entry["batch"]["sanitizers"]["shadow_reads"], 2);
            assert_eq!(entry["batch"]["sanitizers"]["shadow_values"], 256);
        } else {
            assert_eq!(locations.len(), 2);
            assert!(entry["batch"].get("sanitizers").is_none());
        }
    }
}

#[test]
fn real_bitops_and_byteorder_m2_all_profiles() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let root = PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
    let work = tempfile::tempdir().unwrap();
    let checks = check_bitops_and_byteorder(&root, work.path(), None).unwrap();
    assert_eq!(checks.len(), 6);
    for &profile in SEASTAR_DECLARED_PROFILES {
        let entry = &checks[profile];
        assert_eq!(entry["status"], "conditional");
        assert_eq!(entry["executable_outcome"], "unproved");
        assert_eq!(entry["whole_project_complete"], false);
        assert_eq!(entry["symbol_count"], BITOPS_BYTEORDER_SYMBOLS.len());
        assert_eq!(entry["linked_envelope"]["entry_in_executable_segment"], true);
        assert_eq!(entry["linked_envelope"]["executable_stack"], false);
        assert_eq!(entry["linked_envelope"]["has_eh_frame"], true);
    }
}
