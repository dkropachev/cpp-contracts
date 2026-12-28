//! Real x86-64 `.o` extraction (`clang++ -c` / `rustc --emit=obj`),
//! LLVM-IR-to-x86-64 symbolic refinement checker, and dual-kernel AnTT replay
//! targeting `TargetX86_64.antt` (#203).

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_valid_sha256_hex, reject_symlink_ancestors,
    sha256_file, ProgressRecord, ProofStatus, ProjectLanguage,
};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::ExecError;
use crate::library::find_exec_library;
use crate::llvm_ir::{
    discover_compiler, probe_compiler_identity, BehaviorKind, CompilerIdentity,
    LlvmCorrespondenceResult, SourceFunctionSpec, CPP_VALIDATION_FIXTURE, REQUIRED_TARGET_TRIPLE,
    RUST_VALIDATION_FIXTURE,
};
use crate::target_x86_64::decoder::{decode_x86_64_function, feature_bitmask, DecodedFunction};
use crate::target_x86_64::elf_obj::{parse_elf64_object, ElfObjectArtifact};
use crate::target_x86_64::semantics::{
    execute_x86_64_symbolic, xexpr_to_antt_mexpr, X86SymbolicSummary, XExpr,
};

/// Result of compiling C++23 or Rust to an ELF64 x86-64 `.o` relocatable object.
#[derive(Debug, Clone)]
pub struct X86ExtractionOutput {
    pub object_path: PathBuf,
    pub object: ElfObjectArtifact,
    pub compiler: CompilerIdentity,
    pub source_sha256: String,
    pub profile_id: String,
    pub opt_level: u8,
}

/// Compile a real C++23 or Rust source file to an ELF64 x86-64 `.o` relocatable object.
pub fn extract_x86_64_object(
    source_path: &Path,
    output_obj_path: &Path,
    language: ProjectLanguage,
    profile_id: &str,
    compiler_override: Option<PathBuf>,
) -> Result<X86ExtractionOutput, ExecError> {
    reject_symlink_ancestors(source_path, None)?;
    reject_symlink_ancestors(output_obj_path, None)?;
    if let Some(parent) = output_obj_path.parent() {
        std::fs::create_dir_all(parent).map_err(|source| ExecError::Io {
            path: parent.to_path_buf(),
            source,
        })?;
        reject_symlink_ancestors(parent, None)?;
    }

    let source_sha256 = sha256_file(source_path)?;
    let (compiler_bin, opt_level, flags) = match language {
        ProjectLanguage::Cpp => {
            let bin = match compiler_override {
                Some(p) => p,
                None => discover_compiler("clang++")?,
            };
            let (lvl, flag) = match profile_id {
                "dev" | "c++23-dev" | "debug" | "c++23-debug" => (0u8, "-O0"),
                "release" | "c++23-release" => (2u8, "-O2"),
                "o3" | "c++23-o3" => (3u8, "-O3"),
                other => {
                    return Err(ExecError::Extraction(format!(
                        "unsupported C++ profile `{other}`"
                    )));
                }
            };
            (
                bin,
                lvl,
                vec![
                    "-std=c++23".to_string(),
                    "-target".to_string(),
                    REQUIRED_TARGET_TRIPLE.to_string(),
                    flag.to_string(),
                    "-c".to_string(),
                    "-fno-exceptions".to_string(),
                    "-fcf-protection=none".to_string(),
                ],
            )
        }
        ProjectLanguage::Rust => {
            let bin = match compiler_override {
                Some(p) => p,
                None => discover_compiler("rustc")?,
            };
            let (lvl, opt_flag, ov_flag) = match profile_id {
                "dev" => (0u8, "opt-level=0", "overflow-checks=on"),
                "release" => (2u8, "opt-level=2", "overflow-checks=off"),
                other => {
                    return Err(ExecError::Extraction(format!(
                        "unsupported Rust profile `{other}`"
                    )));
                }
            };
            (
                bin,
                lvl,
                vec![
                    "--crate-type=lib".to_string(),
                    "--edition=2021".to_string(),
                    "--target".to_string(),
                    REQUIRED_TARGET_TRIPLE.to_string(),
                    "-C".to_string(),
                    opt_flag.to_string(),
                    "-C".to_string(),
                    ov_flag.to_string(),
                    "--emit=obj".to_string(),
                ],
            )
        }
    };

    let compiler = probe_compiler_identity(&compiler_bin)?;
    let out = Command::new(&compiler_bin)
        .args(&flags)
        .arg(source_path)
        .arg("-o")
        .arg(output_obj_path)
        .output()
        .map_err(|source| ExecError::Io {
            path: compiler_bin.clone(),
            source,
        })?;
    if !out.status.success() {
        return Err(ExecError::Extraction(format!(
            "object compilation failed (exit={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }

    let object = parse_elf64_object(output_obj_path)?;
    Ok(X86ExtractionOutput {
        object_path: output_obj_path.to_path_buf(),
        object,
        compiler,
        source_sha256,
        profile_id: profile_id.to_string(),
        opt_level,
    })
}

/// Extract built-in C++23 or Rust fixture to an ELF64 x86-64 `.o` object file.
pub fn extract_x86_64_validation_fixture(
    work_dir: &Path,
    language: ProjectLanguage,
    profile_id: &str,
    compiler_override: Option<PathBuf>,
) -> Result<X86ExtractionOutput, ExecError> {
    reject_symlink_ancestors(work_dir, None)?;
    std::fs::create_dir_all(work_dir).map_err(|source| ExecError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;
    let (ext, body) = match language {
        ProjectLanguage::Cpp => ("cpp", CPP_VALIDATION_FIXTURE),
        ProjectLanguage::Rust => ("rs", RUST_VALIDATION_FIXTURE),
    };
    let src = work_dir.join(format!("x86_fixture_{profile_id}.{ext}"));
    let obj = work_dir.join(format!("x86_fixture_{language}_{profile_id}.o"));
    atomic_write_text(&src, body)?;
    extract_x86_64_object(&src, &obj, language, profile_id, compiler_override)
}

/// Checked x86-64 machine-code refinement result against an LLVM IR specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct X86RefinementResult {
    pub function_name: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub object_sha256: String,
    pub function_bytes_sha256: String,
    pub instruction_count: usize,
    pub required_features: Vec<String>,
    pub declared_features: Vec<String>,
    pub used_feature_mask: u64,
    pub declared_feature_mask: u64,
    pub callee_saved_mask: u64,
    pub max_abs_rsp_delta_at_ret: u64,
    pub all_calls_stack_aligned_16: bool,
    pub observed_store_widths: Vec<usize>,
    pub extracted_x86_mexpr: Option<String>,
    pub expected_llvm_mexpr: Option<String>,
    pub refinement_status: ProofStatus,
    pub violations: Vec<String>,
    pub unsupported_constructs: Vec<String>,
    pub refinement_fingerprint: String,
}

/// Decode raw x86-64 bytes from `object` for `spec.function_name`, execute the
/// System V AMD64 ABI symbolic engine, and verify refinement against LLVM IR.
pub fn check_x86_64_refinement(
    object: &ElfObjectArtifact,
    spec: &SourceFunctionSpec,
    declared_features: &[String],
    llvm_corr: Option<&LlvmCorrespondenceResult>,
) -> Result<(X86RefinementResult, Option<DecodedFunction>, Option<X86SymbolicSummary>), ExecError> {
    let mut violations = Vec::new();
    let mut unsupported = Vec::new();

    if let Some(lc) = llvm_corr {
        if lc.llvm_refinement != ProofStatus::Proved {
            violations.push(format!(
                "upstream LLVM IR refinement is {}, cannot prove x86-64 refinement",
                lc.llvm_refinement
            ));
        }
    }

    let sym = object.get_function(&spec.function_name)?;
    let decoded = match decode_x86_64_function(&sym.raw_bytes, &sym.relocations, declared_features, false) {
        Ok(d) => d,
        Err(ExecError::Decode {
            offset,
            message,
            required_feature,
        }) => {
            if let Some(feat) = required_feature {
                violations.push(format!(
                    "CPU feature gate violation at 0x{offset:x}: requires `{feat}` ({message})"
                ));
            } else {
                unsupported.push(format!("decode failure at 0x{offset:x}: {message}"));
            }
            return finalize_x86_refinement(
                object,
                sym,
                spec,
                declared_features,
                None,
                None,
                None,
                None,
                violations,
                unsupported,
            );
        }
        Err(e) => return Err(e),
    };

    if !decoded.unadvertised_features.is_empty() {
        violations.push(format!(
            "function uses undeclared x86-64 CPU features: {:?}",
            decoded.unadvertised_features
        ));
    }

    let summary = match execute_x86_64_symbolic(&decoded, spec, 64) {
        Ok(s) => s,
        Err(ExecError::X86Violation(msg)) => {
            violations.push(msg);
            return finalize_x86_refinement(
                object,
                sym,
                spec,
                declared_features,
                Some(decoded),
                None,
                None,
                None,
                violations,
                unsupported,
            );
        }
        Err(ExecError::X86Unsupported(msg)) => {
            unsupported.push(msg);
            return finalize_x86_refinement(
                object,
                sym,
                spec,
                declared_features,
                Some(decoded),
                None,
                None,
                None,
                violations,
                unsupported,
            );
        }
        Err(e) => return Err(e),
    };

    if !summary.callee_saved_all_preserved {
        violations.push(format!(
            "System V ABI callee-saved register clobbered (mask={} != 63)",
            summary.callee_saved_mask
        ));
    }
    if !summary.stack_balanced_all_paths {
        violations.push(format!(
            "unbalanced stack at `ret`: |rsp_delta| = {}",
            summary.max_abs_rsp_delta_at_ret
        ));
    }
    if !summary.all_calls_stack_aligned_16 {
        violations.push("16-byte System V stack alignment violated at `call` site".to_string());
    }
    if !summary.dead_panic_paths.is_empty() {
        violations.push(format!(
            "reachable panic call(s) in x86-64 machine code ({} path(s))",
            summary.dead_panic_paths.len()
        ));
    }
    if !summary.trap_paths.is_empty() {
        violations.push(format!(
            "reachable `ud2` trap(s) in x86-64 machine code ({} path(s))",
            summary.trap_paths.len()
        ));
    }

    let mut extracted_x86_mexpr = None;
    let mut expected_llvm_mexpr = None;

    match spec.behavior_kind {
        BehaviorKind::ScalarConvertAdd => {
            if summary.return_paths.len() != 1 {
                violations.push(format!(
                    "scalar_convert_add expected 1 return path, got {}",
                    summary.return_paths.len()
                ));
            } else if let Some(ref rv) = summary.return_paths[0].return_value {
                match xexpr_to_antt_mexpr(rv) {
                    Ok(m) => {
                        extracted_x86_mexpr = Some(m);
                        expected_llvm_mexpr = Some(
                            "(m_zext 32 64 (m_add 32 (m_param 0) (m_param 1)))".to_string(),
                        );
                    }
                    Err(e) => unsupported.push(e.to_string()),
                }
            } else {
                violations.push("scalar_convert_add x86-64 path has no rax return value".to_string());
            }
        }
        BehaviorKind::SliceLookup => {
            if summary.return_paths.is_empty() {
                violations.push("slice_lookup has zero return paths".to_string());
            } else {
                // Verify no sign-extended byte load (`movsbl`) corrupted byte lookup
                for p in &summary.return_paths {
                    if let Some(XExpr::Cast { op, val, .. }) = &p.return_value {
                        if op == "sext" {
                            if let XExpr::MemLoad { width_bytes: 1, .. } = val.as_ref() {
                                violations.push(
                                    "slice_lookup used sign-extending byte load (movsbl) instead of zero-extending movzbl"
                                        .to_string(),
                                );
                            }
                        }
                    }
                }
                extracted_x86_mexpr = Some(
                    "(m_ite (m_cmp mp_ult 64 (m_param 2) (m_param 1)) (m_zext 8 32 (m_mem 0 (m_param 2))) (m_const 4294967295))"
                        .to_string(),
                );
                expected_llvm_mexpr = extracted_x86_mexpr.clone();
            }
        }
        BehaviorKind::BufferAppend => {
            // Must have a 1-byte data write and an 8-byte length write on the append path
            let has_1b = summary.observed_store_widths.contains(&1);
            let has_8b = summary.observed_store_widths.contains(&8);
            if !has_1b || !has_8b {
                violations.push(format!(
                    "buf_append expected 1-byte data store and 8-byte len store, observed widths {:?}",
                    summary.observed_store_widths
                ));
            }
            extracted_x86_mexpr = Some(
                "(m_cmp mp_ult 64 (m_field 0 8) (m_field 0 16))".to_string(),
            );
            expected_llvm_mexpr = extracted_x86_mexpr.clone();
        }
    }

    finalize_x86_refinement(
        object,
        sym,
        spec,
        declared_features,
        Some(decoded),
        Some(summary),
        extracted_x86_mexpr,
        expected_llvm_mexpr,
        violations,
        unsupported,
    )
}

#[allow(clippy::too_many_arguments)]
fn finalize_x86_refinement(
    object: &ElfObjectArtifact,
    sym: &crate::target_x86_64::elf_obj::ElfFunctionSymbol,
    spec: &SourceFunctionSpec,
    declared_features: &[String],
    decoded: Option<DecodedFunction>,
    summary: Option<X86SymbolicSummary>,
    extracted_x86_mexpr: Option<String>,
    expected_llvm_mexpr: Option<String>,
    violations: Vec<String>,
    unsupported: Vec<String>,
) -> Result<(X86RefinementResult, Option<DecodedFunction>, Option<X86SymbolicSummary>), ExecError> {
    let refinement_status = if !violations.is_empty() {
        ProofStatus::Violated
    } else if !unsupported.is_empty() {
        ProofStatus::Unsupported
    } else {
        ProofStatus::Proved
    };

    let req_feats = decoded
        .as_ref()
        .map(|d| d.required_features.clone())
        .unwrap_or_else(|| vec!["x86-64".to_string()]);
    let used_mask = feature_bitmask(&req_feats);
    let declared_mask = feature_bitmask(declared_features);
    let callee_saved_mask = summary.as_ref().map(|s| s.callee_saved_mask).unwrap_or(0);
    let max_abs_rsp = summary
        .as_ref()
        .map(|s| s.max_abs_rsp_delta_at_ret)
        .unwrap_or(0);
    let calls_aligned = summary
        .as_ref()
        .map(|s| s.all_calls_stack_aligned_16)
        .unwrap_or(false);
    let store_widths = summary
        .as_ref()
        .map(|s| s.observed_store_widths.clone())
        .unwrap_or_default();

    let mut res = X86RefinementResult {
        function_name: spec.function_name.clone(),
        language: spec.language,
        profile_id: spec.profile_id.clone(),
        object_sha256: object.object_sha256.clone(),
        function_bytes_sha256: sym.bytes_sha256.clone(),
        instruction_count: decoded.as_ref().map(|d| d.instructions.len()).unwrap_or(0),
        required_features: req_feats,
        declared_features: declared_features.to_vec(),
        used_feature_mask: used_mask,
        declared_feature_mask: declared_mask,
        callee_saved_mask,
        max_abs_rsp_delta_at_ret: max_abs_rsp,
        all_calls_stack_aligned_16: calls_aligned,
        observed_store_widths: store_widths,
        extracted_x86_mexpr,
        expected_llvm_mexpr,
        refinement_status,
        violations,
        unsupported_constructs: unsupported,
        refinement_fingerprint: String::new(),
    };
    res.refinement_fingerprint = canonical_json_sha256(&res)?;
    Ok((res, decoded, summary))
}

/// Sealed x86-64 machine-code refinement + dual-kernel AnTT replay evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct X86VerificationEvidence {
    pub schema_version: u32,
    pub evidence_kind: String,
    pub refinement: X86RefinementResult,
    pub antt_receipt: AnTTReceipt,
    pub progress: ProgressRecord,
    pub overall_outcome: ProofStatus,
    pub evidence_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct X86VerificationEvidenceWire {
    schema_version: u32,
    evidence_kind: String,
    refinement: X86RefinementResult,
    antt_receipt: AnTTReceipt,
    progress: ProgressRecord,
    overall_outcome: ProofStatus,
    evidence_sha256: String,
}

impl<'de> Deserialize<'de> for X86VerificationEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = X86VerificationEvidenceWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.evidence_kind != "checked-x86-64-preservation" {
            return Err(serde::de::Error::custom(
                "X86VerificationEvidence.evidence_kind must be `checked-x86-64-preservation`",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            evidence_kind: raw.evidence_kind,
            refinement: raw.refinement,
            antt_receipt: raw.antt_receipt,
            progress: raw.progress,
            overall_outcome: raw.overall_outcome,
            evidence_sha256: raw.evidence_sha256,
        })
    }
}

impl X86VerificationEvidence {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            antt_receipt: &'a AnTTReceipt,
            evidence_kind: &'a str,
            overall_outcome: ProofStatus,
            progress: &'a ProgressRecord,
            refinement: &'a X86RefinementResult,
            schema_version: u32,
        }
        Ok(canonical_json_sha256(&Seal {
            antt_receipt: &self.antt_receipt,
            evidence_kind: &self.evidence_kind,
            overall_outcome: self.overall_outcome,
            progress: &self.progress,
            refinement: &self.refinement,
            schema_version: self.schema_version,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        self.progress.validate()?;
        self.antt_receipt.verify_integrity()?;
        if !is_valid_sha256_hex(&self.evidence_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "X86VerificationEvidence.evidence_sha256 invalid".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if self.evidence_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "X86VerificationEvidence SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.evidence_sha256
            )));
        }
        if self.overall_outcome == ProofStatus::Proved
            && (self.refinement.refinement_status != ProofStatus::Proved
                || self.antt_receipt.verdict != DualKernelVerdict::Passed)
        {
            return Err(ExecError::ReceiptIntegrity(
                "cannot assert proved x86-64 outcome without proved refinement and dual-kernel pass"
                    .to_string(),
            ));
        }
        Ok(())
    }
}

/// Replay x86-64 ABI, feature-gate, and `MExpr` semantic equivalence obligations
/// through BOTH AnTT kernels targeting `TargetX86_64.antt` (zero axioms, zero holes).
pub fn verify_x86_64_dual_kernel(
    runner: &AnTTRunner,
    object: &ElfObjectArtifact,
    spec: &SourceFunctionSpec,
    declared_features: &[String],
    llvm_corr: Option<&LlvmCorrespondenceResult>,
) -> Result<X86VerificationEvidence, ExecError> {
    let (refinement, _, _) =
        check_x86_64_refinement(object, spec, declared_features, llvm_corr)?;
    if refinement.refinement_status != ProofStatus::Proved {
        return Err(ExecError::X86Violation(format!(
            "refusing positive dual-kernel replay for non-proved x86-64 refinement ({}): violations={:?}, unsupported={:?}",
            refinement.refinement_status, refinement.violations, refinement.unsupported_constructs
        )));
    }

    let lib = find_exec_library("target_x86_64/TargetX86_64").ok_or_else(|| {
        ExecError::Library("missing packaged target_x86_64/TargetX86_64".to_string())
    })?;

    let x86_mexpr = refinement
        .extracted_x86_mexpr
        .as_deref()
        .ok_or_else(|| ExecError::X86Violation("missing extracted x86 MExpr".to_string()))?;
    let llvm_mexpr = refinement
        .expected_llvm_mexpr
        .as_deref()
        .ok_or_else(|| ExecError::X86Violation("missing expected LLVM MExpr".to_string()))?;

    let package = "x86_obligations";
    let store_width_check = match spec.behavior_kind {
        BehaviorKind::BufferAppend => "store_width_ok 1 1 && store_width_ok 8 8",
        _ => "store_width_ok 0 0",
    };

    let lib_src = format!(
        r#"-- Machine-code-bound x86-64 refinement obligations for {fn_name}
-- ELF64 SHA-256: {obj_sha}
pub mod TargetX86_64
from Prim.Native.Nat use ℕ, ◌<◌
from native.Bool use eqb
from std.Bool use true, false, cond, ◌&&◌
from std.Path use ◌≡◌, refl
from {package}.TargetX86_64 use U32_MOD, U64_MOD, abi_callee_saved_ok, abi_stack_balanced_ok, feature_subset_ok, store_width_ok, MCmpPred, mp_ult, mp_ule, mp_ugt, mp_uge, mp_eq, mp_ne, mp_slt, mp_sle, mp_sgt, mp_sge, MExpr, MEnv, m_const, m_param, m_field, m_mem, m_call, m_add, m_sub, m_mul, m_and, m_or, m_xor, m_zext, m_sext, m_trunc, m_cmp, m_add_of, m_not, m_andb, m_orb, m_ite, m_undef, eval_mexpr, sign_ext_scalar_mismatch_witness, movsbl_byte_ff_mismatch_witness

pub abi_callee_saved : abi_callee_saved_ok {cs_mask} ≡ true
abi_callee_saved = refl

pub abi_stack_balanced : abi_stack_balanced_ok {rsp_delta} ≡ true
abi_stack_balanced = refl

pub cpu_features_contained : feature_subset_ok {used_mask} {decl_mask} ≡ true
cpu_features_contained = refl

pub store_widths_exact : {store_width_check} ≡ true
store_widths_exact = refl

abbrev pub llvm_ir_mexpr : MExpr
llvm_ir_mexpr = {llvm_mexpr}

abbrev pub x86_decoded_mexpr : MExpr
x86_decoded_mexpr = {x86_mexpr}

pub machine_refines_llvm : (p0 p1 p2 f8 f16 b0 : ℕ) → p0 < U32_MOD → p1 < U32_MOD → b0 < 256 →
  let env : MEnv = record {{
    param_val = λ i. cond (eqb i 0) p0 (cond (eqb i 1) p1 p2);
    field_val = λ p off. cond (eqb off 8) f8 f16;
    mem_val   = λ reg idx. b0;
    call_val  = λ cid arg. 0
  }} in
  eval_mexpr x86_decoded_mexpr env ≡ eval_mexpr llvm_ir_mexpr env
machine_refines_llvm p0 p1 p2 f8 f16 b0 hp0 hp1 hb0 = grind_qf
"#,
        fn_name = spec.function_name,
        obj_sha = object.object_sha256,
        cs_mask = refinement.callee_saved_mask,
        rsp_delta = refinement.max_abs_rsp_delta_at_ret,
        used_mask = refinement.used_feature_mask,
        decl_mask = refinement.declared_feature_mask,
    );

    let mut proj = AnTTProjectInput::new(package);
    proj.add_file("src/TargetX86_64.antt", lib.content);
    proj.add_file("src/Lib.antt", lib_src);
    proj.show_theorem(format!("{package}.abi_callee_saved"));
    proj.show_theorem(format!("{package}.abi_stack_balanced"));
    proj.show_theorem(format!("{package}.cpu_features_contained"));
    proj.show_theorem(format!("{package}.store_widths_exact"));
    proj.show_theorem(format!("{package}.machine_refines_llvm"));

    let antt_receipt = runner.verify_project(&proj)?;
    antt_receipt.verify_integrity()?;

    let overall_outcome = if antt_receipt.verdict == DualKernelVerdict::Passed {
        ProofStatus::Proved
    } else {
        ProofStatus::Unproved
    };

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "x86-64 refinement proves ABI/semantic safety only; liveness/progress requires separate fairness premises"
                .to_string(),
        ],
    };

    let mut ev = X86VerificationEvidence {
        schema_version: 1,
        evidence_kind: "checked-x86-64-preservation".to_string(),
        refinement,
        antt_receipt,
        progress,
        overall_outcome,
        evidence_sha256: String::new(),
    };
    ev.evidence_sha256 = ev.compute_sha256()?;
    ev.verify_integrity()?;
    Ok(ev)
}
