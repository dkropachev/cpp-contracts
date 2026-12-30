//! Run the multi-profile C++ executable pilot matrix declared in
//! `<repo>/contracts/cpp-project.toml`. The compiled artifacts and checked
//! policy obligations do not discharge semantic preservation.

use contracts_antt::AnTTRunner;
use contracts_boundaries::load_registry;
use contracts_exec::matrix::{
    evaluate_executable_matrix, ExcludedExtensionEntry, ExecutableMatrixSpec, MatrixBoundarySpec,
    MatrixCellSpec, MatrixEvaluationReport, MatrixRepoKind, MatrixStageEvidence, MatrixStageKind,
    MatrixVerdict, MATRIX_SCHEMA_VERSION,
};
use contracts_exec::pilot::PilotEvidenceReceipt;
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, load_config, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path, AnnotationStatus,
    BoundaryVerdict, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::CppError;
use crate::pilot::{build_cpp_pilot_config, run_cpp_pilot, verify_cpp_pilot_receipt};
use crate::project::{CppProjectConfig, PilotSpec};

/// Summary record for one `(pilot, profile)` cell executed in the C++ M2 matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CppMatrixPilotSummary {
    pub pilot: String,
    pub profile_id: String,
    pub root_id: String,
    pub executable_outcome: ProofStatus,
    pub unconditional_proved: bool,
    pub is_pie: bool,
    pub decoded_function_count: usize,
    pub receipt_sha256: String,
    pub ten_axis_reverify_valid: bool,
    pub dual_kernel_passed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub align_return_bits: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gate_observation: Option<serde_json::Value>,
}

/// Complete sealed result of running the C++ multi-profile 5-stage M2 executable matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CppExecutableMatrixResult {
    pub schema_version: u32,
    pub kind: String,
    pub overall_verdict: MatrixVerdict,
    pub unconditional_proved: bool,
    pub declared_profiles: Vec<String>,
    pub pilot_runs: Vec<CppMatrixPilotSummary>,
    pub bitfield_getter_checks: BTreeMap<String, serde_json::Value>,
    pub frame_header_method_checks: BTreeMap<String, serde_json::Value>,
    pub bitops_and_byteorder_checks: BTreeMap<String, serde_json::Value>,
    pub replayed_receipts: Vec<String>,
    pub matrix_report: MatrixEvaluationReport,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

fn check_bitfield_getters(
    repo_root: &Path,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, CppError> {
    let Some(cfg) = project.matrix.bitfield_getters.as_ref() else {
        return Ok(BTreeMap::new());
    };
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let header_path = strict_contained_path(repo_root, &cfg.header_relpath)?;
    let header_sha = sha256_file(&header_path)?;
    let getters: Vec<contracts_exec::bitfield::GetterSpec<'_>> = cfg
        .getters
        .iter()
        .map(|g| contracts_exec::bitfield::GetterSpec {
            symbol: g.symbol.as_str(),
            method: g.method.as_str(),
            field: g.field.as_str(),
        })
        .collect();

    let mut out = BTreeMap::new();
    for profile in declared_profiles {
        let flags = project.profile_flags(repo_root, profile)?;
        let sub = work_dir.join(format!("bitfield-getters-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| CppError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        let batch = contracts_exec::bitfield::compile_batch(
            &sub,
            &compiler,
            &flags,
            &repo_root.join("include"),
            &cfg.include_header,
            &cfg.record,
            &getters,
        )?;
        if sha256_file(&header_path)? != header_sha {
            return Err(CppError::Matrix(
                "bitfield getter header changed during check".into(),
            ));
        }
        out.insert(
            profile.clone(),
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
    repo_root: &Path,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, CppError> {
    let Some(cfg) = project.matrix.frame_header_methods.as_ref() else {
        return Ok(BTreeMap::new());
    };
    if cfg.additions.len() != 2 {
        return Err(CppError::Matrix(
            "frame_header_methods.additions requires exactly 2 [tag, bytes] pairs".into(),
        ));
    }
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let header_path = strict_contained_path(repo_root, &cfg.header_relpath)?;
    let header_sha = sha256_file(&header_path)?;
    let additions = [
        (cfg.additions[0][0] as u16, cfg.additions[0][1]),
        (cfg.additions[1][0] as u16, cfg.additions[1][1]),
    ];

    let mut out = BTreeMap::new();
    for profile in declared_profiles {
        let flags = project.profile_flags(repo_root, profile)?;
        let sub = work_dir.join(format!("frame-header-methods-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| CppError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        use contracts_exec::bitfield::{compile_record_methods, Decision, LengthPolicy, RecordMethods};
        let spec = RecordMethods {
            header: &cfg.include_header,
            record: &cfg.record,
            predicate: &cfg.predicate,
            decision: Decision {
                field: &cfg.decision_field,
                width: cfg.decision_width,
                accepted: &cfg.decision_accepted,
            },
            length_method: &cfg.length_method,
            flag: &cfg.flag,
            tag: &cfg.tag,
            length: LengthPolicy {
                flag_cost: cfg.flag_cost,
                additions,
            },
        };
        let batch = compile_record_methods(
            &sub,
            &compiler,
            &flags,
            &repo_root.join("include"),
            &spec,
        )?;
        if sha256_file(&header_path)? != header_sha {
            return Err(CppError::Matrix(
                "record method header changed during check".into(),
            ));
        }
        out.insert(
            profile.clone(),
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

fn check_bitops_and_byteorder(
    repo_root: &Path,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    work_dir: &Path,
    clang_bin: Option<&Path>,
) -> Result<BTreeMap<String, serde_json::Value>, CppError> {
    let Some(cfg) = project.matrix.bitops_byteorder.as_ref() else {
        return Ok(BTreeMap::new());
    };
    let compiler_path = match clang_bin {
        Some(p) => p.to_path_buf(),
        None => contracts_exec::llvm_ir::discover_compiler("clang++")?,
    };
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(&compiler_path)?;
    let harness_path = strict_contained_path(repo_root, &cfg.harness)?;
    let harness_source = read_regular_to_string(&harness_path)?;
    let mut header_shas = BTreeMap::new();
    for rel in &cfg.headers {
        let p = strict_contained_path(repo_root, rel)?;
        header_shas.insert(rel.clone(), (p.clone(), sha256_file(&p)?));
    }
    let mut out = BTreeMap::new();

    for profile in declared_profiles {
        let flags = project.profile_flags(repo_root, profile)?;
        let sub = work_dir.join(format!("bitops-byteorder-{profile}"));
        if sub.exists() {
            fs::remove_dir_all(&sub).map_err(|source| CppError::Io {
                path: sub.clone(),
                source,
            })?;
        }
        fs::create_dir_all(&sub).map_err(|source| CppError::Io {
            path: sub.clone(),
            source,
        })?;
        let src_path = sub.join("bitops_byteorder.cc");
        let obj_path = sub.join("bitops_byteorder.o");
        let exe_path = sub.join("bitops_byteorder");
        fs::write(&src_path, &harness_source).map_err(|source| CppError::Io {
            path: src_path.clone(),
            source,
        })?;

        let compile_out = contracts_exec::llvm_ir::compiler_command(&compiler)
            .args(&flags)
            .arg("-fPIE")
            .arg("-I")
            .arg(repo_root.join("include"))
            .arg("-c")
            .arg(&src_path)
            .arg("-o")
            .arg(&obj_path)
            .output()
            .map_err(|e| {
                CppError::Matrix(format!(
                    "failed to invoke clang++ for bitops/byteorder in {profile}: {e}"
                ))
            })?;
        if !compile_out.status.success() {
            return Err(CppError::Matrix(format!(
                "bitops/byteorder compilation failed in {profile}: {}",
                String::from_utf8_lossy(&compile_out.stderr)
            )));
        }

        let link_out = contracts_exec::llvm_ir::compiler_command(&compiler)
            .args(&flags)
            .arg("-pie")
            .arg(&obj_path)
            .arg("-o")
            .arg(&exe_path)
            .output()
            .map_err(|e| {
                CppError::Matrix(format!(
                    "failed to link bitops/byteorder PIE in {profile}: {e}"
                ))
            })?;
        if !link_out.status.success() {
            return Err(CppError::Matrix(format!(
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
        for sym in &cfg.symbols {
            let func = elf_obj.functions.get(sym).ok_or_else(|| {
                CppError::Matrix(format!(
                    "missing expected symbol `{sym}` in compiled bitops/byteorder ELF64 object for {profile}"
                ))
            })?;
            if func.raw_bytes.is_empty() {
                return Err(CppError::Matrix(format!(
                    "empty machine code for `{sym}` in {profile}"
                )));
            }
            symbols.insert(
                sym.clone(),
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
            return Err(CppError::Matrix(format!(
                "bitops/byteorder PIE envelope check failed in {profile}: entry_exec={}, gnu_stack={}, exec_stack={}, eh_frame={}",
                envelope.entry_in_executable_segment,
                envelope.has_gnu_stack,
                envelope.executable_stack,
                envelope.has_eh_frame
            )));
        }

        let mut header_digests = BTreeMap::new();
        for (rel, (path, sha)) in &header_shas {
            if sha256_file(path)? != *sha {
                return Err(CppError::Matrix(format!(
                    "{rel} changed during M2 check"
                )));
            }
            header_digests.insert(rel.clone(), sha.clone());
        }

        out.insert(
            profile.clone(),
            serde_json::json!({
                "profile": profile,
                "status": "conditional",
                "executable_outcome": "unproved",
                "whole_project_complete": false,
                "header_sha256s": header_digests,
                "object_sha256": sha256_bytes(&obj_bytes),
                "symbol_count": symbols.len(),
                "symbols": symbols,
                "linked_envelope": envelope,
            }),
        );
    }
    Ok(out)
}

fn build_cell_from_pilot_result(
    project_name: &str,
    spec: &PilotSpec,
    r: &PilotEvidenceReceipt,
    reverify_valid: bool,
) -> Result<MatrixCellSpec, CppError> {
    let root_id = spec.root_id.clone();
    let config_id = format!("linux-x86_64-{}", r.profile_id);
    let mut feature_set = spec.feature_set.clone();

    if r.stage3_x86_64
        .executable_inspection
        .as_ref()
        .is_some_and(|e| e.is_pie)
    {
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
        cell_id: format!("{project_name}::{}::{}", spec.name, r.profile_id),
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
            mk_stage(MatrixStageKind::LlvmIr, "llvm-ir-extraction", &d2, &d3),
            mk_stage(MatrixStageKind::TargetX86_64, "x86-64-decoding", &d3, &d4),
            mk_stage(
                MatrixStageKind::ConcurrencyLowering,
                "halo-and-progress-policy",
                &d4,
                &d5,
            ),
        ],
    })
}

/// Run and reverify all pilot artifacts configured in `<repo>/contracts/cpp-project.toml`.
/// Only complete preservation evidence would justify a positive matrix theorem.
pub fn run_cpp_executable_matrix(
    repo_root: &Path,
    work_dir: &Path,
    runner: &AnTTRunner,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<CppExecutableMatrixResult, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    reject_symlink_ancestors(work_dir, None)?;
    fs::create_dir_all(work_dir).map_err(|source| CppError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;

    let cfg = load_config(&strict_contained_path(repo_root, "contracts.toml")?)?;
    let project = CppProjectConfig::load(repo_root)?;
    let declared_profiles = project.declared_profiles(&cfg);

    let mut pilot_summaries = Vec::new();
    let mut cells = Vec::new();
    let mut referenced_boundaries: BTreeSet<String> = BTreeSet::new();

    for spec in &project.pilots {
        for prof in &declared_profiles {
            let run = run_cpp_pilot(
                repo_root,
                &spec.name,
                prof,
                work_dir,
                runner,
                clang_bin.clone(),
                extra_include_dirs.clone(),
                link_pie_executable,
            )?;
            let reverify = verify_cpp_pilot_receipt(
                &run.receipt,
                repo_root,
                &run.workspace_dir,
                &run.pilot_config,
            );
            if !reverify.valid {
                return Err(CppError::Matrix(format!(
                    "10-axis receipt re-verification failed for `{}/{prof}`: {:?}",
                    spec.name, reverify.diagnostics
                )));
            }
            let align_return_bits = if project
                .matrix
                .align_values
                .as_ref()
                .is_some_and(|a| a.pilot == spec.name)
            {
                Some(crate::align::verify_replayed_run(
                    repo_root, &project, &run, runner,
                )?)
            } else {
                None
            };
            let gate_observation = if project
                .matrix
                .gate_observer
                .as_ref()
                .is_some_and(|g| g.pilot == spec.name)
            {
                Some(crate::gate::observer::verify(repo_root, &project, &run)?)
            } else {
                None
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
            pilot_summaries.push(CppMatrixPilotSummary {
                pilot: spec.name.clone(),
                align_return_bits,
                gate_observation,
                profile_id: prof.clone(),
                root_id: spec.root_id.clone(),
                executable_outcome: run.receipt.executable_outcome,
                unconditional_proved: run.receipt.unconditional_proved,
                is_pie,
                decoded_function_count: run.receipt.stage3_x86_64.decoded_functions.len(),
                receipt_sha256: run.receipt.receipt_sha256.clone(),
                ten_axis_reverify_valid: reverify.valid,
                dual_kernel_passed: run
                    .receipt
                    .stage4_concurrency
                    .antt_receipt
                    .dual_kernel
                    .terminal_passed,
            });
            cells.push(build_cell_from_pilot_result(
                &cfg.project.name,
                spec,
                &run.receipt,
                reverify.valid,
            )?);
        }
    }

    let spec = matrix_spec(
        repo_root,
        &cfg,
        &project,
        &declared_profiles,
        cells,
        referenced_boundaries,
    )?;

    let mut replayed_receipts = Vec::new();
    let mut incremental_cells = Vec::new();
    let mut referenced = BTreeSet::new();
    for summary in pilot_summaries.iter().rev() {
        let pilot_spec = project.pilot_spec(&summary.pilot)?;
        let config = build_cpp_pilot_config(
            repo_root,
            &summary.pilot,
            &summary.profile_id,
            work_dir,
            clang_bin.clone(),
            extra_include_dirs.clone(),
            link_pie_executable,
        )?;
        let workspace = work_dir.join(format!(
            "pilot-workspace-{}-{}",
            config.pilot_name, config.profile_id
        ));
        let receipt = PilotEvidenceReceipt::replay(&config, &summary.receipt_sha256, |r| {
            verify_cpp_pilot_receipt(r, repo_root, &workspace, &config)
        })?;
        referenced.extend(
            receipt
                .stage4_concurrency
                .runtime_boundary_hooks
                .iter()
                .cloned(),
        );
        incremental_cells.push(build_cell_from_pilot_result(
            &cfg.project.name,
            pilot_spec,
            &receipt,
            true,
        )?);
        replayed_receipts.push(receipt.receipt_sha256);
    }
    let incremental = matrix_spec(
        repo_root,
        &cfg,
        &project,
        &declared_profiles,
        incremental_cells,
        referenced,
    )?;
    let matrix_report = evaluate_executable_matrix(&spec, Some(&incremental))?;
    if !matrix_report.clean_equals_incremental {
        return Err(CppError::Matrix(
            "pilot replay diverged from clean matrix".into(),
        ));
    }
    if matches!(
        matrix_report.overall_verdict,
        MatrixVerdict::CompleteConditional | MatrixVerdict::CompleteProved
    ) {
        return Err(CppError::Matrix(
            "pilot evidence cannot prove executable preservation".into(),
        ));
    }
    if matrix_report.progress.discharged_by_safety {
        return Err(CppError::Matrix(
            "C++ M2 matrix violated progress.discharged_by_safety == false".to_string(),
        ));
    }

    let bitfield_getter_checks = check_bitfield_getters(
        repo_root,
        &project,
        &declared_profiles,
        work_dir,
        clang_bin.as_deref(),
    )?;
    let frame_header_method_checks = check_frame_header_methods(
        repo_root,
        &project,
        &declared_profiles,
        work_dir,
        clang_bin.as_deref(),
    )?;
    let bitops_and_byteorder_checks = check_bitops_and_byteorder(
        repo_root,
        &project,
        &declared_profiles,
        work_dir,
        clang_bin.as_deref(),
    )?;

    let mut result = CppExecutableMatrixResult {
        schema_version: 6,
        kind: "cpp-executable-matrix-report".to_string(),
        overall_verdict: matrix_report.overall_verdict,
        unconditional_proved: false,
        declared_profiles,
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

    atomic_write_json(&work_dir.join("cpp-executable-matrix-report.json"), &result)?;
    Ok(result)
}

fn matrix_spec(
    repo_root: &Path,
    cfg: &contracts_schema::ContractsConfig,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    cells: Vec<MatrixCellSpec>,
    referenced_boundaries: BTreeSet<String>,
) -> Result<ExecutableMatrixSpec, CppError> {
    let boundary_path = strict_contained_path(repo_root, &cfg.boundaries.registry)?;
    let (registry, _) = load_registry(&boundary_path, repo_root, true)?;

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

    let matrix_id = project
        .matrix
        .matrix_id
        .clone()
        .unwrap_or_else(|| format!("{}-m2-executable-matrix", cfg.project.name));
    let required_roots = project.pilots.iter().map(|p| p.root_id.clone()).collect();
    let excluded_extensions = project
        .matrix
        .excluded_extensions
        .iter()
        .map(|e| ExcludedExtensionEntry {
            id: e.id.clone(),
            category: e.category.clone(),
            status: BoundaryVerdict::Unexamined,
            rationale: e.rationale.clone(),
        })
        .collect();

    Ok(ExecutableMatrixSpec {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id,
        repo_kind: MatrixRepoKind::Cpp,
        scope: contracts_exec::matrix::MatrixScope::Preservation,
        declared_profiles: declared_profiles.to_vec(),
        required_roots,
        cells,
        boundaries,
        excluded_extensions,
    })
}

#[test]
fn sanitized_bitfields() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
        return;
    };
    let root = PathBuf::from(root_os);
    let project = CppProjectConfig::load(&root).unwrap();
    let bg = project.matrix.bitfield_getters.as_ref().unwrap();
    let work = tempfile::tempdir().unwrap();
    let compiler = contracts_exec::llvm_ir::probe_compiler_identity(
        &contracts_exec::llvm_ir::discover_compiler("clang++").unwrap(),
    )
    .unwrap();
    let getters: Vec<contracts_exec::bitfield::GetterSpec<'_>> = bg
        .getters
        .iter()
        .map(|g| contracts_exec::bitfield::GetterSpec {
            symbol: g.symbol.as_str(),
            method: g.method.as_str(),
            field: g.field.as_str(),
        })
        .collect();
    for profile in ["c++23-debug", "c++26-debug"] {
        let report = contracts_exec::bitfield::compile_batch(
            &work.path().join(profile),
            &compiler,
            &project.profile_flags(&root, profile).unwrap(),
            &root.join("include"),
            &bg.include_header,
            &bg.record,
            &getters,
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
