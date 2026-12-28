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

use crate::error::ExecError;
use crate::library::find_exec_library;
use crate::llvm_ir::{
    compiler_command, discover_compiler, probe_compiler_identity, BehaviorKind, CompilerIdentity,
    LlvmCorrespondenceResult, SourceFunctionSpec, CPP_VALIDATION_FIXTURE, REQUIRED_TARGET_TRIPLE,
    RUST_VALIDATION_FIXTURE,
};
use crate::target_x86_64::decoder::{decode_x86_64_function, feature_bitmask, DecodedFunction};
use crate::target_x86_64::elf_obj::{parse_elf64_object, ElfObjectArtifact};
use crate::target_x86_64::semantics::{
    execute_x86_64_symbolic, trunc_x, xcond_to_antt_mexpr, xexpr_to_antt_mexpr, X86Path,
    X86SymbolicSummary, XCond, XExpr, XStoreEffect,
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
    let out = compiler_command(&compiler)
        .args(&flags)
        .arg(source_path)
        .arg("-o")
        .arg(output_obj_path)
        .output()
        .map_err(|source| ExecError::Io {
            path: PathBuf::from(&compiler.binary_path),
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
    pub observed_data_store_width: Option<usize>,
    pub observed_len_store_width: Option<usize>,
    pub extracted_x86_mexpr: Option<String>,
    pub expected_llvm_mexpr: Option<String>,
    pub refinement_status: ProofStatus,
    pub violations: Vec<String>,
    pub unsupported_constructs: Vec<String>,
    pub refinement_fingerprint: String,
}

impl X86RefinementResult {
    pub fn compute_fingerprint(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            all_calls_stack_aligned_16: bool,
            callee_saved_mask: u64,
            declared_feature_mask: u64,
            declared_features: &'a [String],
            expected_llvm_mexpr: &'a Option<String>,
            extracted_x86_mexpr: &'a Option<String>,
            function_bytes_sha256: &'a str,
            function_name: &'a str,
            instruction_count: usize,
            language: ProjectLanguage,
            max_abs_rsp_delta_at_ret: u64,
            object_sha256: &'a str,
            observed_data_store_width: Option<usize>,
            observed_len_store_width: Option<usize>,
            observed_store_widths: &'a [usize],
            profile_id: &'a str,
            refinement_status: ProofStatus,
            required_features: &'a [String],
            unsupported_constructs: &'a [String],
            used_feature_mask: u64,
            violations: &'a [String],
        }
        Ok(canonical_json_sha256(&Seal {
            all_calls_stack_aligned_16: self.all_calls_stack_aligned_16,
            callee_saved_mask: self.callee_saved_mask,
            declared_feature_mask: self.declared_feature_mask,
            declared_features: &self.declared_features,
            expected_llvm_mexpr: &self.expected_llvm_mexpr,
            extracted_x86_mexpr: &self.extracted_x86_mexpr,
            function_bytes_sha256: &self.function_bytes_sha256,
            function_name: &self.function_name,
            instruction_count: self.instruction_count,
            language: self.language,
            max_abs_rsp_delta_at_ret: self.max_abs_rsp_delta_at_ret,
            object_sha256: &self.object_sha256,
            observed_data_store_width: self.observed_data_store_width,
            observed_len_store_width: self.observed_len_store_width,
            observed_store_widths: &self.observed_store_widths,
            profile_id: &self.profile_id,
            refinement_status: self.refinement_status,
            required_features: &self.required_features,
            unsupported_constructs: &self.unsupported_constructs,
            used_feature_mask: self.used_feature_mask,
            violations: &self.violations,
        })?)
    }
}

fn expr_contains_undef(e: &XExpr) -> bool {
    match e {
        XExpr::UndefReg(_) => true,
        XExpr::BinOp { lhs, rhs, .. } => expr_contains_undef(lhs) || expr_contains_undef(rhs),
        XExpr::Cast { val, .. } => expr_contains_undef(val),
        XExpr::PartialMerge { upper, low, .. } => {
            expr_contains_undef(upper) || expr_contains_undef(low)
        }
        XExpr::MemLoad { offset, .. } | XExpr::Ptr { offset, .. } => expr_contains_undef(offset),
        XExpr::Cond(c) => expr_contains_undef(&c.lhs) || expr_contains_undef(&c.rhs),
        XExpr::Select {
            cond, tval, fval, ..
        } => {
            expr_contains_undef(&cond.lhs)
                || expr_contains_undef(&cond.rhs)
                || expr_contains_undef(tval)
                || expr_contains_undef(fval)
        }
        _ => false,
    }
}

fn expr_contains_sext(e: &XExpr) -> bool {
    match e {
        XExpr::Cast { op, val, .. } => op == "sext" || expr_contains_sext(val),
        XExpr::MemLoad { signed, offset, .. } => *signed || expr_contains_sext(offset),
        XExpr::BinOp { lhs, rhs, .. } => expr_contains_sext(lhs) || expr_contains_sext(rhs),
        XExpr::PartialMerge { upper, low, .. } => {
            expr_contains_sext(upper) || expr_contains_sext(low)
        }
        XExpr::Select {
            cond, tval, fval, ..
        } => {
            expr_contains_sext(&cond.lhs)
                || expr_contains_sext(&cond.rhs)
                || expr_contains_sext(tval)
                || expr_contains_sext(fval)
        }
        _ => false,
    }
}

fn expr_contains_sext_byte_load(e: &XExpr) -> bool {
    match e {
        XExpr::MemLoad {
            width_bytes: 1,
            signed: true,
            ..
        } => true,
        XExpr::Cast {
            op,
            src_bits: 8,
            val,
            ..
        } if op == "sext" => {
            expr_contains_mem_load(val) || expr_contains_sext_byte_load(val)
        }
        XExpr::Cast { val, .. } => expr_contains_sext_byte_load(val),
        XExpr::BinOp { lhs, rhs, .. } => {
            expr_contains_sext_byte_load(lhs) || expr_contains_sext_byte_load(rhs)
        }
        XExpr::PartialMerge { upper, low, .. } => {
            expr_contains_sext_byte_load(upper) || expr_contains_sext_byte_load(low)
        }
        XExpr::Select { tval, fval, .. } => {
            expr_contains_sext_byte_load(tval) || expr_contains_sext_byte_load(fval)
        }
        _ => false,
    }
}

fn expr_contains_mem_load(e: &XExpr) -> bool {
    match e {
        XExpr::MemLoad { .. } => true,
        XExpr::Cast { val, .. } => expr_contains_mem_load(val),
        XExpr::BinOp { lhs, rhs, .. } => {
            expr_contains_mem_load(lhs) || expr_contains_mem_load(rhs)
        }
        XExpr::PartialMerge { upper, low, .. } => {
            expr_contains_mem_load(upper) || expr_contains_mem_load(low)
        }
        XExpr::Select { tval, fval, .. } => {
            expr_contains_mem_load(tval) || expr_contains_mem_load(fval)
        }
        _ => false,
    }
}

fn expr_references_param(e: &XExpr, target_idx: usize) -> bool {
    match e {
        XExpr::Param { index, .. } => *index == target_idx,
        XExpr::BinOp { lhs, rhs, .. } => {
            expr_references_param(lhs, target_idx) || expr_references_param(rhs, target_idx)
        }
        XExpr::Cast { val, .. } => expr_references_param(val, target_idx),
        XExpr::PartialMerge { upper, low, .. } => {
            expr_references_param(upper, target_idx) || expr_references_param(low, target_idx)
        }
        XExpr::MemLoad { offset, .. } | XExpr::Ptr { offset, .. } => {
            expr_references_param(offset, target_idx)
        }
        XExpr::Cond(c) => {
            expr_references_param(&c.lhs, target_idx) || expr_references_param(&c.rhs, target_idx)
        }
        XExpr::Select {
            cond, tval, fval, ..
        } => {
            expr_references_param(&cond.lhs, target_idx)
                || expr_references_param(&cond.rhs, target_idx)
                || expr_references_param(tval, target_idx)
                || expr_references_param(fval, target_idx)
        }
        _ => false,
    }
}

fn strip_cast_unwrap(e: &XExpr) -> &XExpr {
    match e {
        XExpr::Cast { op, val, .. } if op == "zext" || op == "trunc" => strip_cast_unwrap(val),
        XExpr::PartialMerge { low, .. } => strip_cast_unwrap(low),
        other => other,
    }
}

fn is_param_n(e: &XExpr, idx: usize) -> bool {
    matches!(strip_cast_unwrap(e), XExpr::Param { index, .. } if *index == idx)
}

fn is_field_p0(e: &XExpr, off: usize) -> bool {
    matches!(
        strip_cast_unwrap(e),
        XExpr::FieldLoad { region, offset, .. } if region == "param:0" && *offset == off
    )
}

fn is_slice_idx_lt_len(c: &XCond) -> bool {
    (c.pred == "ult" && is_param_n(&c.lhs, 2) && is_param_n(&c.rhs, 1))
        || (c.pred == "ugt" && is_param_n(&c.lhs, 1) && is_param_n(&c.rhs, 2))
}

fn is_slice_idx_ge_len(c: &XCond) -> bool {
    (c.pred == "uge" && is_param_n(&c.lhs, 2) && is_param_n(&c.rhs, 1))
        || (c.pred == "ule" && is_param_n(&c.lhs, 1) && is_param_n(&c.rhs, 2))
}

fn is_buf_len_lt_cap(c: &XCond) -> bool {
    (c.pred == "ult" && is_field_p0(&c.lhs, 8) && is_field_p0(&c.rhs, 16))
        || (c.pred == "ugt" && is_field_p0(&c.lhs, 16) && is_field_p0(&c.rhs, 8))
}

fn is_buf_len_ge_cap(c: &XCond) -> bool {
    (c.pred == "uge" && is_field_p0(&c.lhs, 8) && is_field_p0(&c.rhs, 16))
        || (c.pred == "ule" && is_field_p0(&c.lhs, 16) && is_field_p0(&c.rhs, 8))
}

fn is_len_plus_one(e: &XExpr) -> bool {
    let XExpr::BinOp { op, lhs, rhs, .. } = strip_cast_unwrap(e) else {
        return false;
    };
    if op != "add" {
        return false;
    }
    (is_field_p0(lhs, 8) && matches!(rhs.as_ref(), XExpr::Const { value: 1, .. }))
        || (is_field_p0(rhs, 8) && matches!(lhs.as_ref(), XExpr::Const { value: 1, .. }))
}

fn is_valid_slice_byte_load_expr(e: &XExpr) -> bool {
    match e {
        XExpr::Cast {
            op,
            src_bits: 8,
            val,
            ..
        } if op == "zext" => matches!(
            val.as_ref(),
            XExpr::MemLoad {
                region,
                offset,
                width_bytes: 1,
                signed: false,
            } if region == "param:0" && is_param_n(offset, 2)
        ),
        XExpr::Cast {
            op,
            src_bits: 32,
            dst_bits: 64,
            val,
        } if op == "zext" => is_valid_slice_byte_load_expr(val),
        XExpr::MemLoad {
            region,
            offset,
            width_bytes: 1,
            signed: false,
        } => region == "param:0" && is_param_n(offset, 2),
        _ => false,
    }
}

fn combine_path_conds_mexpr(conds: &[XCond]) -> Result<String, ExecError> {
    if conds.is_empty() {
        return Ok("(m_const 1)".to_string());
    }
    let mut acc = xcond_to_antt_mexpr(&conds[0])?;
    for c in &conds[1..] {
        let next = xcond_to_antt_mexpr(c)?;
        acc = format!("(m_andb {acc} {next})");
    }
    Ok(acc)
}

fn build_paths_mexpr(paths: &[X86Path], norm_bits: u8) -> Result<String, ExecError> {
    if paths.is_empty() {
        return Err(ExecError::X86Violation(
            "cannot build MExpr from zero return paths".to_string(),
        ));
    }
    if paths.len() == 1 && paths[0].conditions.is_empty() {
        let rv = paths[0].return_value.as_ref().ok_or_else(|| {
            ExecError::X86Violation("return path missing rax return value".to_string())
        })?;
        let norm = if norm_bits < 64 {
            trunc_x(rv.clone(), norm_bits)
        } else {
            rv.clone()
        };
        return xexpr_to_antt_mexpr(&norm);
    }
    let mut acc = "(m_undef 99)".to_string();
    for p in paths.iter().rev() {
        let cond = combine_path_conds_mexpr(&p.conditions)?;
        let rv = p.return_value.as_ref().ok_or_else(|| {
            ExecError::X86Violation("return path missing rax return value".to_string())
        })?;
        let norm = if norm_bits < 64 {
            trunc_x(rv.clone(), norm_bits)
        } else {
            rv.clone()
        };
        let val = xexpr_to_antt_mexpr(&norm)?;
        acc = format!("(m_ite {cond} {val} {acc})");
    }
    Ok(acc)
}

fn classify_buf_append_store(s: &XStoreEffect) -> (&'static str, bool) {
    if s.region == "field_ptr:param:0@0" {
        let ok = s.width_bytes == 1
            && is_field_p0(&s.offset, 8)
            && is_param_n(&s.value, 1);
        ("data", ok)
    } else if s.region == "param:0" {
        let ok = s.width_bytes == 8
            && matches!(s.offset, XExpr::Const { value: 8, .. })
            && is_len_plus_one(&s.value);
        ("len", ok)
    } else {
        ("other", false)
    }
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
    if !summary.observed_calls.is_empty() {
        let syms: Vec<&str> = summary
            .observed_calls
            .iter()
            .map(|c| c.symbol.as_str())
            .collect();
        violations.push(format!(
            "unexpected external call(s) on returning x86-64 path(s): {syms:?}"
        ));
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
    let expected_llvm_mexpr: Option<String>;
    let mut observed_data_store_width = None;
    let mut observed_len_store_width = None;

    match spec.behavior_kind {
        BehaviorKind::ScalarConvertAdd => {
            expected_llvm_mexpr =
                Some("(m_zext 32 64 (m_add 32 (m_param 0) (m_param 1)))".to_string());
            if !summary.observed_store_widths.is_empty() {
                violations.push(format!(
                    "scalar_convert_add must be pure with zero memory stores, observed {:?}",
                    summary.observed_store_widths
                ));
            }
            if summary.return_paths.len() != 1 {
                violations.push(format!(
                    "scalar_convert_add expected 1 return path, got {}",
                    summary.return_paths.len()
                ));
            } else if let Some(ref rv) = summary.return_paths[0].return_value {
                if expr_contains_undef(rv) {
                    violations.push(
                        "scalar_convert_add return value depends on uninitialized register (e.g. bare `ret`)"
                            .to_string(),
                    );
                } else {
                    if expr_contains_sext(rv) {
                        violations.push(
                            "scalar_convert_add must zero-extend u32 sum to u64, not sign-extend"
                                .to_string(),
                        );
                    }
                    if !expr_references_param(rv, 0) || !expr_references_param(rv, 1) {
                        violations.push(format!(
                            "scalar_convert_add return value does not depend on both parameters (param:0 and param:1): {rv:?}"
                        ));
                    }
                    match xexpr_to_antt_mexpr(rv) {
                        Ok(m) => {
                            extracted_x86_mexpr = Some(m);
                        }
                        Err(e) => unsupported.push(e.to_string()),
                    }
                }
            } else {
                violations.push("scalar_convert_add x86-64 path has no rax return value".to_string());
            }
        }
        BehaviorKind::SliceLookup => {
            expected_llvm_mexpr = Some(
                "(m_ite (m_cmp mp_ult 64 (m_param 2) (m_param 1)) (m_zext 8 32 (m_mem 0 (m_param 2))) (m_const 4294967295))"
                    .to_string(),
            );
            if !summary.observed_store_widths.is_empty() {
                violations.push(format!(
                    "slice_lookup must not write memory, observed store widths {:?}",
                    summary.observed_store_widths
                ));
            }
            if summary.return_paths.is_empty() {
                violations.push("slice_lookup has zero return paths".to_string());
            } else {
                let mut saw_inbounds = false;
                let mut saw_oob = false;
                let mut any_undef = false;
                for p in &summary.return_paths {
                    let Some(rv) = &p.return_value else {
                        violations.push("slice_lookup path missing rax return value".to_string());
                        any_undef = true;
                        continue;
                    };
                    let rv32 = trunc_x(rv.clone(), 32);
                    if expr_contains_undef(&rv32) {
                        violations.push(
                            "slice_lookup return value depends on uninitialized register (e.g. bare `ret`)"
                                .to_string(),
                        );
                        any_undef = true;
                        continue;
                    }
                    if expr_contains_sext_byte_load(&rv32) {
                        violations.push(
                            "slice_lookup used sign-extending byte load (movsbl) instead of zero-extending movzbl"
                                .to_string(),
                        );
                    }
                    if let XExpr::Select {
                        cond, tval, fval, ..
                    } = &rv32
                    {
                        if is_slice_idx_lt_len(cond) {
                            if is_valid_slice_byte_load_expr(tval) {
                                saw_inbounds = true;
                            } else {
                                violations.push(format!(
                                    "slice_lookup select true branch is not zero-extended byte load param:0[idx]: {tval:?}"
                                ));
                            }
                            if matches!(fval.as_ref(), XExpr::Const { value: 4294967295, .. }) {
                                saw_oob = true;
                            } else {
                                violations.push(format!(
                                    "slice_lookup select false branch must return -1 (4294967295), got {fval:?}"
                                ));
                            }
                        } else if is_slice_idx_ge_len(cond) {
                            if matches!(tval.as_ref(), XExpr::Const { value: 4294967295, .. }) {
                                saw_oob = true;
                            } else {
                                violations.push(format!(
                                    "slice_lookup select OOB branch must return -1 (4294967295), got {tval:?}"
                                ));
                            }
                            if is_valid_slice_byte_load_expr(fval) {
                                saw_inbounds = true;
                            } else {
                                violations.push(format!(
                                    "slice_lookup select in-bounds branch is not zero-extended byte load param:0[idx]: {fval:?}"
                                ));
                            }
                        } else {
                            violations.push(format!(
                                "slice_lookup select uses unrecognized bounds guard: {cond:?}"
                            ));
                        }
                    } else {
                        let has_lt = p.conditions.iter().any(is_slice_idx_lt_len);
                        let has_ge = p.conditions.iter().any(is_slice_idx_ge_len);
                        if has_lt {
                            saw_inbounds = true;
                            if !is_valid_slice_byte_load_expr(&rv32) {
                                violations.push(format!(
                                    "slice_lookup in-bounds path must return zext(u8 param:0[idx]), got {rv32:?}"
                                ));
                            }
                        } else if has_ge {
                            saw_oob = true;
                            if !matches!(rv32, XExpr::Const { value: 4294967295, .. }) {
                                violations.push(format!(
                                    "slice_lookup OOB path must return -1 (4294967295), got {rv32:?}"
                                ));
                            }
                        } else {
                            violations.push(format!(
                                "slice_lookup path lacks idx < len / idx >= len bounds guard: conds={:?}, rv={rv32:?}",
                                p.conditions
                            ));
                        }
                    }
                }
                if !saw_inbounds || !saw_oob {
                    violations.push(format!(
                        "slice_lookup missing required path coverage (in_bounds={saw_inbounds}, oob={saw_oob})"
                    ));
                }
                if !any_undef {
                    match build_paths_mexpr(&summary.return_paths, 32) {
                        Ok(m) => extracted_x86_mexpr = Some(m),
                        Err(e) => unsupported.push(e.to_string()),
                    }
                }
            }
        }
        BehaviorKind::BufferAppend => {
            expected_llvm_mexpr =
                Some("(m_cmp mp_ult 64 (m_field 0 8) (m_field 0 16))".to_string());
            if summary.return_paths.is_empty() {
                violations.push("buf_append has zero return paths".to_string());
            } else {
                let mut saw_append = false;
                let mut saw_full = false;
                let mut any_undef = false;
                for p in &summary.return_paths {
                    let Some(rv) = &p.return_value else {
                        violations.push("buf_append path missing rax/al return value".to_string());
                        any_undef = true;
                        continue;
                    };
                    let rv8 = trunc_x(rv.clone(), 8);
                    if expr_contains_undef(&rv8) {
                        violations.push(
                            "buf_append return value depends on uninitialized register (e.g. bare `ret`)"
                                .to_string(),
                        );
                        any_undef = true;
                        continue;
                    }
                    let has_lt = p.conditions.iter().any(is_buf_len_lt_cap);
                    let has_ge = p.conditions.iter().any(is_buf_len_ge_cap);
                    if has_lt {
                        saw_append = true;
                        let ret_is_true = matches!(rv8, XExpr::Const { value: 1, .. })
                            || matches!(&rv8, XExpr::Cond(c) if is_buf_len_lt_cap(c));
                        if !ret_is_true {
                            violations.push(format!(
                                "buf_append append path must return true (1), got {rv8:?}"
                            ));
                        }
                        if p.stores.len() != 2 {
                            violations.push(format!(
                                "buf_append append path must perform exact 2 stores (1B data + 8B len), got {}",
                                p.stores.len()
                            ));
                        }
                        let mut valid_data_stores = 0usize;
                        let mut valid_len_stores = 0usize;
                        for s in &p.stores {
                            let (kind, ok) = classify_buf_append_store(s);
                            match kind {
                                "data" => {
                                    observed_data_store_width = Some(s.width_bytes);
                                    if ok {
                                        valid_data_stores += 1;
                                    } else {
                                        violations.push(format!(
                                            "buf_append data store invalid: region={}, offset={:?}, width={}, value={:?}",
                                            s.region, s.offset, s.width_bytes, s.value
                                        ));
                                    }
                                }
                                "len" => {
                                    observed_len_store_width = Some(s.width_bytes);
                                    if ok {
                                        valid_len_stores += 1;
                                    } else {
                                        violations.push(format!(
                                            "buf_append len store invalid: region={}, offset={:?}, width={}, value={:?}",
                                            s.region, s.offset, s.width_bytes, s.value
                                        ));
                                    }
                                }
                                _ => {
                                    violations.push(format!(
                                        "buf_append unexpected store to region `{}` at {:?} (width={})",
                                        s.region, s.offset, s.width_bytes
                                    ));
                                }
                            }
                        }
                        if valid_data_stores != 1 || valid_len_stores != 1 {
                            violations.push(format!(
                                "buf_append append path requires exact 1 valid 1B data store and 1 valid 8B len+1 store (got data={valid_data_stores}, len={valid_len_stores})"
                            ));
                        }
                    } else if has_ge {
                        saw_full = true;
                        let ret_is_false = matches!(rv8, XExpr::Const { value: 0, .. })
                            || matches!(&rv8, XExpr::Cond(c) if is_buf_len_lt_cap(c));
                        if !ret_is_false {
                            violations.push(format!(
                                "buf_append full path must return false (0), got {rv8:?}"
                            ));
                        }
                        if !p.stores.is_empty() {
                            violations.push(format!(
                                "buf_append full path must perform zero stores, observed {}",
                                p.stores.len()
                            ));
                        }
                    } else {
                        violations.push(format!(
                            "buf_append path lacks len < cap / len >= cap guard: conds={:?}, stores={}",
                            p.conditions,
                            p.stores.len()
                        ));
                    }
                }
                if !saw_append || !saw_full {
                    violations.push(format!(
                        "buf_append missing required path coverage (append={saw_append}, full={saw_full})"
                    ));
                }
                if !any_undef {
                    match build_paths_mexpr(&summary.return_paths, 8) {
                        Ok(m) => extracted_x86_mexpr = Some(m),
                        Err(e) => unsupported.push(e.to_string()),
                    }
                }
            }
        }
    }

    finalize_x86_refinement(
        object,
        sym,
        spec,
        declared_features,
        Some(decoded),
        Some(summary),
        observed_data_store_width,
        observed_len_store_width,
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
    observed_data_store_width: Option<usize>,
    observed_len_store_width: Option<usize>,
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
        observed_data_store_width,
        observed_len_store_width,
        extracted_x86_mexpr,
        expected_llvm_mexpr,
        refinement_status,
        violations,
        unsupported_constructs: unsupported,
        refinement_fingerprint: String::new(),
    };
    res.refinement_fingerprint = res.compute_fingerprint()?;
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
        if self.schema_version != 1 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "X86VerificationEvidence.schema_version must be 1, got {}",
                self.schema_version
            )));
        }
        if self.evidence_kind != "checked-x86-64-preservation" {
            return Err(ExecError::ReceiptIntegrity(format!(
                "X86VerificationEvidence.evidence_kind mismatch: `{}`",
                self.evidence_kind
            )));
        }
        if !is_valid_sha256_hex(&self.evidence_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "X86VerificationEvidence.evidence_sha256 invalid".to_string(),
            ));
        }
        let expected_ref_fp = self.refinement.compute_fingerprint()?;
        if self.refinement.refinement_fingerprint != expected_ref_fp {
            return Err(ExecError::ReceiptIntegrity(format!(
                "X86VerificationEvidence.refinement.refinement_fingerprint mismatch: expected `{expected_ref_fp}`, got `{}`",
                self.refinement.refinement_fingerprint
            )));
        }
        let expected = self.compute_sha256()?;
        if self.evidence_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "X86VerificationEvidence SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.evidence_sha256
            )));
        }
        if self.overall_outcome == ProofStatus::Proved {
            if self.refinement.refinement_status != ProofStatus::Proved
                || self.antt_receipt.verdict != DualKernelVerdict::Passed
            {
                return Err(ExecError::ReceiptIntegrity(
                    "cannot assert proved x86-64 outcome without proved refinement and dual-kernel pass"
                        .to_string(),
                ));
            }
            for req in [
                "x86_obligations.abi_callee_saved",
                "x86_obligations.abi_stack_balanced",
                "x86_obligations.cpu_features_contained",
                "x86_obligations.store_widths_exact",
                "x86_obligations.machine_refines_llvm",
            ] {
                if !self
                    .antt_receipt
                    .dual_kernel
                    .shown_theorems
                    .iter()
                    .any(|t| t == req)
                {
                    return Err(ExecError::ReceiptIntegrity(format!(
                        "X86VerificationEvidence missing required shown theorem `{req}`"
                    )));
                }
            }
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
        BehaviorKind::BufferAppend => {
            let data_w = refinement.observed_data_store_width.unwrap_or(0);
            let len_w = refinement.observed_len_store_width.unwrap_or(0);
            format!("store_width_ok {data_w} 1 && store_width_ok {len_w} 8")
        }
        _ => {
            let max_w = refinement
                .observed_store_widths
                .iter()
                .copied()
                .max()
                .unwrap_or(0);
            format!("store_width_ok {max_w} 0")
        }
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
