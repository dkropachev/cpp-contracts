//! Rust M2 x86-64 object & inline machine-code refinement, Rattle checksum
//! encoding, and codegen scalar-CPU/stack certificate validation.
//!
//! Re-architects `cpp_contracts/rust_frontend/{machine,machine_inline}.py`,
//! `cpp_contracts/executable/encoding.py`, and
//! `cpp_contracts/executable/codegen/{certificate,bridge}.py` on top of
//! `crate::target_x86_64` and `crate::library`.

use contracts_schema::{
    atomic_write_json, atomic_write_text, canonical_json_sha256, is_valid_sha256_hex,
    read_regular_bytes, reject_symlink_ancestors, sha256_bytes, sha256_file, ProgressRecord,
    ProofStatus, ProjectLanguage,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::ExecError;
use crate::library::find_exec_library;
use crate::llvm_ir::{
    BehaviorKind, SourceFunctionSpec, SourceParamSpec, StructFieldSpec, StructLayoutSpec,
};
use crate::rust_m2::llvm::{
    rust_scalar_bits, PreservationExpr, PreservationProgram, RustMemoryKind, SLOT_BYTE,
    SLOT_CAPACITY, SLOT_CELL, SLOT_FIRST_ARG, SLOT_INDEX,
};
use crate::target_x86_64::decoder::{DecodedInstruction, Operand, REGS_64};
use crate::target_x86_64::elf_obj::ELF_MAGIC;
use crate::target_x86_64::{
    decode_x86_64_function, execute_x86_64_symbolic, ElfFunctionSymbol, ElfRelocation, XCond,
    XExpr, X86SymbolicSummary,
};

/// Schema version for `RustMachineRefinementReceipt`.
pub const RUST_MACHINE_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Receipt kind for `RustMachineRefinementReceipt`.
pub const RUST_MACHINE_RECEIPT_KIND: &str = "rust-m2-machine-refinement-receipt";

/// Mandatory certificate root theorems (`codegen/certificate.py::CERTIFICATE_ROOTS`).
pub const CERTIFICATE_ROOTS: [&str; 2] = [
    "artifact_gate.checked_compiles",
    "artifact_gate.checked_built",
];

/// Baseline Linux x86-64 features admitted for Rust M2 object verification.
pub const RUST_BASELINE_X86_FEATURES: [&str; 2] = ["cmov", "x86-64"];

const FORBIDDEN_CODEGEN_VERDICT_FLAGS: &[&str] = &[
    "--fallback",
    "--unproved",
    "--unproved-module",
    "--axiom",
    "--baseline",
    "--sliced",
    "--trial",
    "--only",
    "--image",
    "--mir",
    "--opt-level",
    "--passes",
    "--pass",
    "-mllvm",
];

/// Rattle 64-bit little-endian file checksum (`cpp_contracts/executable/encoding.py::checksum`).
///
/// Matches `rattle/compiler/encoding/src/checksum.rt`, including the final
/// zero-padded 32-byte block (a full 32 zero bytes when `payload.len() % 32 == 0`).
pub fn rattle_checksum(payload: &[u8]) -> [u8; 8] {
    const MULTIPLIER: u64 = 0x8F3A_D52C_69E4_1B7D;
    const WORD_MULT: u64 = 0xD6B1_4C93_7E25_A8F7;

    #[inline]
    fn mix(state: u64, word: u64) -> u64 {
        let bits = state ^ word.wrapping_mul(WORD_MULT);
        bits.rotate_left(29).wrapping_mul(MULTIPLIER)
    }

    let pad_len = 32 - (payload.len() % 32);
    let mut padded = Vec::with_capacity(payload.len() + pad_len);
    padded.extend_from_slice(payload);
    padded.resize(payload.len() + pad_len, 0u8);

    let mut lanes = [MULTIPLIER; 4];
    for chunk in padded.as_chunks::<32>().0 {
        for (i, lane) in lanes.iter_mut().enumerate() {
            let word = u64::from_le_bytes(chunk[i * 8..(i + 1) * 8].try_into().expect("8 bytes"));
            *lane = mix(*lane, word);
        }
    }
    let mut result = payload.len() as u64;
    for lane in lanes {
        result = mix(result, lane);
    }
    result.to_le_bytes()
}

/// Verify that a byte slice's trailing 8-byte Rattle checksum matches its payload.
pub fn verify_rattle_checksum(data: &[u8]) -> Result<&[u8], ExecError> {
    if data.len() < 8 {
        return Err(ExecError::Certificate(
            "payload too short for 8-byte Rattle checksum".to_string(),
        ));
    }
    let (body, tail) = data.split_at(data.len() - 8);
    let expected = rattle_checksum(body);
    if tail != expected {
        return Err(ExecError::Certificate(format!(
            "Rattle checksum mismatch: expected {}, got {}",
            hex::encode(expected),
            hex::encode(tail)
        )));
    }
    Ok(body)
}

/// Input describing a Rust standalone x86-64 object function to refine (`machine.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustMachineObjectInput {
    pub claim_name: String,
    pub unit: String,
    pub cpu: String,
    pub features: Vec<String>,
    pub object_size: usize,
    pub object_sha256: String,
    pub function: ElfFunctionSymbol,
    pub text_bytes: Vec<u8>,
    pub signature_types: Vec<String>,
    pub memory: RustMemoryKind,
    #[serde(default)]
    pub has_writes: bool,
    #[serde(default)]
    pub has_requires: bool,
}

/// ABI summary recorded for a verified standalone Rust x86-64 function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustMachineAbiSummary {
    pub arguments: Vec<String>,
    pub result_bits: u8,
    pub required_features: Vec<String>,
    pub calls: Vec<String>,
    pub max_instructions: usize,
    pub return_paths: usize,
    pub dead_panic_paths: usize,
    pub unresolved_symbols: Vec<String>,
}

/// Standalone Rust machine-code refinement report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustMachineFunctionReport {
    pub claim_name: String,
    pub unit: String,
    pub symbol: String,
    pub object_sha256: String,
    pub abi: RustMachineAbiSummary,
    pub program: PreservationProgram,
    pub program_sha256: String,
}

/// Byte span `[start, end)` within an enclosing function's machine code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ByteSpan {
    pub start: usize,
    pub end: usize,
}

/// Explicit register/stack/byte-range map for an inline x86-64 interval (`machine_inline.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustInlineMachineSite {
    pub enclosing_symbol: String,
    pub input_ssa: String,
    pub unit: String,
    /// Input bit limit (`64` for single-register `u64`, `127` for 128-bit `low`+`high` pair).
    pub input_limit_bits: u8,
    pub low_reg: String,
    #[serde(default)]
    pub high_reg: Option<String>,
    pub out_reg: String,
    pub clobbers: Vec<String>,
    #[serde(default)]
    pub private_spills: Vec<i32>,
    #[serde(default)]
    pub frame_stores: BTreeMap<i32, u64>,
    #[serde(default)]
    pub constants: Vec<ByteSpan>,
    #[serde(default)]
    pub copy: Option<ByteSpan>,
    pub ranges: Vec<ByteSpan>,
}

/// Checked inline x86-64 machine-code interval report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustInlineMachineRegionReport {
    pub enclosing_symbol: String,
    pub unit: String,
    pub input_ssa: String,
    pub instruction_count: usize,
    pub features: Vec<String>,
    pub program: PreservationProgram,
    pub program_sha256: String,
}

/// Pinned Rattle codegen optimization presets (`codegen/bridge.py`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CodegenPreset {
    Dev,
    O3,
}

/// Validated canonical optimization policy extracted from a verdict command.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodegenOptimizationPolicy {
    pub preset: CodegenPreset,
    pub whole_program: bool,
    pub fallback: bool,
    pub passes: String,
    pub flags: Vec<String>,
    pub arguments_fingerprint: String,
    pub target_architecture: String,
}

/// Prepared literal-artifact compilation certificate plan (`codegen/certificate.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompilationCertificatePlan {
    pub kind: String,
    pub outcome: ProofStatus,
    pub directory: String,
    pub gate_dir: String,
    pub mir_file: String,
    pub mir_sha256: String,
    pub mir_bytes: usize,
    pub elf_file: String,
    pub elf_sha256: String,
    pub elf_bytes: usize,
    pub model_mounts: BTreeMap<String, String>,
    pub generated_file_sha256s: BTreeMap<String, String>,
    pub packaged_codegen_antt_sha256s: BTreeMap<String, String>,
    pub certificate_roots: Vec<String>,
    pub pending: Vec<String>,
}

/// Sealed Rust M2 machine-code refinement receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RustMachineRefinementReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub profile_id: String,
    pub machine_stage: String,
    pub outcome: ProofStatus,
    pub executable_outcome: ProofStatus,
    pub progress: ProgressRecord,
    pub standalone_functions: BTreeMap<String, RustMachineFunctionReport>,
    pub inline_regions: Vec<RustInlineMachineRegionReport>,
    pub packaged_codegen_antt_sha256s: BTreeMap<String, String>,
    pub premises: Vec<String>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RustMachineRefinementReceiptWire {
    schema_version: u32,
    kind: String,
    profile_id: String,
    machine_stage: String,
    outcome: ProofStatus,
    executable_outcome: ProofStatus,
    progress: ProgressRecord,
    standalone_functions: BTreeMap<String, RustMachineFunctionReport>,
    inline_regions: Vec<RustInlineMachineRegionReport>,
    packaged_codegen_antt_sha256s: BTreeMap<String, String>,
    premises: Vec<String>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for RustMachineRefinementReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RustMachineRefinementReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.executable_outcome == ProofStatus::Proved {
            return Err(serde::de::Error::custom(
                "RustMachineRefinementReceipt cannot promote object-level machine refinement to executable_outcome=proved",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            profile_id: raw.profile_id,
            machine_stage: raw.machine_stage,
            outcome: raw.outcome,
            executable_outcome: raw.executable_outcome,
            progress: raw.progress,
            standalone_functions: raw.standalone_functions,
            inline_regions: raw.inline_regions,
            packaged_codegen_antt_sha256s: raw.packaged_codegen_antt_sha256s,
            premises: raw.premises,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl RustMachineRefinementReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            executable_outcome: ProofStatus,
            inline_regions: &'a [RustInlineMachineRegionReport],
            kind: &'a str,
            machine_stage: &'a str,
            outcome: ProofStatus,
            packaged_codegen_antt_sha256s: &'a BTreeMap<String, String>,
            premises: &'a [String],
            profile_id: &'a str,
            progress: &'a ProgressRecord,
            schema_version: u32,
            standalone_functions: &'a BTreeMap<String, RustMachineFunctionReport>,
        }
        Ok(canonical_json_sha256(&Seal {
            executable_outcome: self.executable_outcome,
            inline_regions: &self.inline_regions,
            kind: &self.kind,
            machine_stage: &self.machine_stage,
            outcome: self.outcome,
            packaged_codegen_antt_sha256s: &self.packaged_codegen_antt_sha256s,
            premises: &self.premises,
            profile_id: &self.profile_id,
            progress: &self.progress,
            schema_version: self.schema_version,
            standalone_functions: &self.standalone_functions,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != RUST_MACHINE_RECEIPT_SCHEMA_VERSION
            || self.kind != RUST_MACHINE_RECEIPT_KIND
        {
            return Err(ExecError::ReceiptIntegrity(
                "unexpected RustMachineRefinementReceipt schema_version or kind".to_string(),
            ));
        }
        self.progress.validate()?;
        if self.executable_outcome == ProofStatus::Proved {
            return Err(ExecError::ReceiptIntegrity(
                "RustMachineRefinementReceipt cannot assert executable_outcome=proved".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "invalid RustMachineRefinementReceipt SHA-256 hex".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if expected != self.receipt_sha256 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "RustMachineRefinementReceipt SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.receipt_sha256
            )));
        }
        Ok(())
    }
}

fn validate_object_envelope(input: &RustMachineObjectInput) -> Result<(), ExecError> {
    let expected_features: Vec<String> = RUST_BASELINE_X86_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut sorted_feats = input.features.clone();
    sorted_feats.sort();
    let fn_sym = &input.function;
    let actual_sha = sha256_bytes(&input.text_bytes);
    if input.cpu != "x86-64"
        || sorted_feats != expected_features
        || fn_sym.section_name != format!(".text.{}", fn_sym.name)
        || fn_sym.size != input.text_bytes.len()
        || fn_sym.bytes_sha256 != actual_sha
        || fn_sym.file_offset + input.text_bytes.len() > input.object_size
    {
        return Err(ExecError::RustM2(format!(
            "wrong machine artifact, target, or symbol metadata for `{}`",
            fn_sym.name
        )));
    }
    Ok(())
}

fn build_rust_source_spec(
    input: &RustMachineObjectInput,
    profile_id: &str,
) -> Result<(SourceFunctionSpec, u8, BTreeMap<usize, usize>), ExecError> {
    if input.signature_types.is_empty() {
        return Err(ExecError::RustM2(
            "empty signature_types in RustMachineObjectInput".to_string(),
        ));
    }
    let ret_bits = rust_scalar_bits(&input.signature_types[0])?;
    if !matches!(ret_bits, 1 | 8 | 32 | 64) {
        return Err(ExecError::RustM2(format!(
            "unsupported AMD64 return bit width {ret_bits}"
        )));
    }

    let mut params = Vec::new();
    let mut structs = Vec::new();
    let mut slots = BTreeMap::new();
    let behavior_kind;

    match input.memory {
        RustMemoryKind::Buffer => {
            behavior_kind = BehaviorKind::BufferAppend;
            params.push(SourceParamSpec {
                name: "header".to_string(),
                llvm_type: "ptr".to_string(),
                guaranteed_align: 8,
                nonnull: true,
                points_to_struct: Some("RustBuf".to_string()),
                dereferenceable_bytes: Some(24),
                is_slice_data: false,
            });
            params.push(SourceParamSpec {
                name: "byte".to_string(),
                llvm_type: "i8".to_string(),
                guaranteed_align: 1,
                nonnull: false,
                points_to_struct: None,
                dereferenceable_bytes: None,
                is_slice_data: false,
            });
            structs.push(StructLayoutSpec {
                name: "RustBuf".to_string(),
                size_bytes: 24,
                align_bytes: 8,
                fields: vec![
                    StructFieldSpec {
                        name: "ptr".to_string(),
                        offset_bytes: 0,
                        llvm_type: "ptr".to_string(),
                        role: "ptr".to_string(),
                    },
                    StructFieldSpec {
                        name: "cap".to_string(),
                        offset_bytes: 8,
                        llvm_type: "i64".to_string(),
                        role: "cap".to_string(),
                    },
                    StructFieldSpec {
                        name: "len".to_string(),
                        offset_bytes: 16,
                        llvm_type: "i64".to_string(),
                        role: "len".to_string(),
                    },
                ],
            });
            slots.insert(1, SLOT_FIRST_ARG);
        }
        RustMemoryKind::Slice => {
            behavior_kind = BehaviorKind::SliceLookup;
            params.push(SourceParamSpec {
                name: "bytes".to_string(),
                llvm_type: "ptr".to_string(),
                guaranteed_align: 1,
                nonnull: true,
                points_to_struct: None,
                dereferenceable_bytes: None,
                is_slice_data: true,
            });
            params.push(SourceParamSpec {
                name: "capacity".to_string(),
                llvm_type: "i64".to_string(),
                guaranteed_align: 8,
                nonnull: false,
                points_to_struct: None,
                dereferenceable_bytes: None,
                is_slice_data: false,
            });
            params.push(SourceParamSpec {
                name: "index".to_string(),
                llvm_type: "i64".to_string(),
                guaranteed_align: 8,
                nonnull: false,
                points_to_struct: None,
                dereferenceable_bytes: None,
                is_slice_data: false,
            });
            slots.insert(1, SLOT_CAPACITY);
            slots.insert(2, SLOT_INDEX);
        }
        RustMemoryKind::None | RustMemoryKind::MutCell => {
            behavior_kind = BehaviorKind::ScalarConvertAdd;
            for (i, ty) in input.signature_types[1..].iter().enumerate() {
                if let Some(inner) = ty.strip_prefix("&mut ") {
                    let bits = rust_scalar_bits(inner)?;
                    params.push(SourceParamSpec {
                        name: "cell".to_string(),
                        llvm_type: "ptr".to_string(),
                        guaranteed_align: (bits / 8).max(1) as usize,
                        nonnull: true,
                        points_to_struct: None,
                        dereferenceable_bytes: Some((bits / 8).max(1) as usize),
                        is_slice_data: false,
                    });
                } else {
                    let bits = rust_scalar_bits(ty)?;
                    if !matches!(bits, 8 | 32 | 64) {
                        return Err(ExecError::RustM2(format!(
                            "unsupported AMD64 argument width {bits}"
                        )));
                    }
                    params.push(SourceParamSpec {
                        name: format!("arg{i}"),
                        llvm_type: format!("i{bits}"),
                        guaranteed_align: (bits / 8) as usize,
                        nonnull: false,
                        points_to_struct: None,
                        dereferenceable_bytes: None,
                        is_slice_data: false,
                    });
                    slots.insert(i, SLOT_FIRST_ARG + i);
                }
            }
        }
    }

    let spec = SourceFunctionSpec {
        target_id: format!("rust_m2::{}", input.claim_name),
        function_name: input.function.name.clone(),
        language: ProjectLanguage::Rust,
        profile_id: profile_id.to_string(),
        opt_level: 2,
        behavior_kind,
        pointer_width_bits: 64,
        return_type: format!("i{ret_bits}"),
        parameters: params,
        structs,
        allow_nuw_add: false,
        allow_nsw_add: false,
        source_correspondence_status: ProofStatus::Conditional,
    };
    Ok((spec, ret_bits.max(8), slots))
}

fn translate_xexpr(
    x: &XExpr,
    memory: RustMemoryKind,
    has_cell: bool,
    slots: &BTreeMap<usize, usize>,
) -> Result<PreservationExpr, ExecError> {
    match x {
        XExpr::Const { value, .. } => Ok(PreservationExpr::Literal { value: *value }),
        XExpr::Param { index, .. } => {
            let slot = *slots.get(index).ok_or_else(|| {
                ExecError::RustM2(format!("unexpected AMD64 argument index {index}"))
            })?;
            Ok(PreservationExpr::Parameter { slot })
        }
        XExpr::FieldLoad {
            region,
            offset,
            width_bytes,
            signed,
        } => {
            if region != "param:0" || *signed {
                return Err(ExecError::RustM2(
                    "unexpected field base or signedness".to_string(),
                ));
            }
            if memory == RustMemoryKind::Buffer && *width_bytes == 8 && (*offset == 8 || *offset == 16)
            {
                Ok(PreservationExpr::Parameter {
                    slot: if *offset == 8 {
                        SLOT_CAPACITY
                    } else {
                        SLOT_INDEX
                    },
                })
            } else if has_cell && *width_bytes == 1 && *offset == 0 {
                Ok(PreservationExpr::Parameter { slot: 10 })
            } else {
                Err(ExecError::RustM2(format!(
                    "unexpected field offset {offset} or width {width_bytes}"
                )))
            }
        }
        XExpr::MemLoad {
            region,
            width_bytes,
            signed,
            ..
        } => {
            if memory == RustMemoryKind::Slice && region == "param:0" && *width_bytes == 1 && !*signed
            {
                Ok(PreservationExpr::Parameter { slot: SLOT_BYTE })
            } else {
                Err(ExecError::RustM2(
                    "unsupported machine memory load".to_string(),
                ))
            }
        }
        XExpr::Cast {
            op,
            src_bits,
            dst_bits,
            val,
        } => {
            let v = translate_xexpr(val, memory, has_cell, slots)?;
            match op.as_str() {
                "sext" => Ok(PreservationExpr::Extend {
                    src_bits: *src_bits,
                    dst_bits: *dst_bits,
                    value: Box::new(v),
                }),
                "zext" | "trunc" => Ok(PreservationExpr::Convert {
                    modulus_bits: (*src_bits).min(*dst_bits),
                    value: Box::new(v),
                }),
                other => Err(ExecError::RustM2(format!(
                    "unsupported machine cast `{other}`"
                ))),
            }
        }
        XExpr::PartialMerge { low, low_bits, .. } => {
            let v = translate_xexpr(low, memory, has_cell, slots)?;
            Ok(PreservationExpr::Convert {
                modulus_bits: *low_bits,
                value: Box::new(v),
            })
        }
        XExpr::BinOp { op, bits, lhs, rhs } => {
            let a = translate_xexpr(lhs, memory, has_cell, slots)?;
            let b = translate_xexpr(rhs, memory, has_cell, slots)?;
            match op.as_str() {
                "add" => Ok(PreservationExpr::Add {
                    modulus_bits: *bits,
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                }),
                "or" => Ok(PreservationExpr::UnionBits {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                }),
                "xor" => Ok(PreservationExpr::XorBits {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                }),
                "and" => Ok(PreservationExpr::Mask {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                }),
                other => Err(ExecError::RustM2(format!(
                    "unsupported machine binop `{other}`"
                ))),
            }
        }
        XExpr::Cond(c) => translate_xcond(c, memory, has_cell, slots),
        XExpr::Select {
            cond, tval, fval, ..
        } => Ok(PreservationExpr::Select {
            cond: Box::new(translate_xcond(cond, memory, has_cell, slots)?),
            tval: Box::new(translate_xexpr(tval, memory, has_cell, slots)?),
            fval: Box::new(translate_xexpr(fval, memory, has_cell, slots)?),
        }),
        other => Err(ExecError::RustM2(format!(
            "unsupported machine value or undefined register: {other:?}"
        ))),
    }
}

fn translate_xcond(
    c: &XCond,
    memory: RustMemoryKind,
    has_cell: bool,
    slots: &BTreeMap<usize, usize>,
) -> Result<PreservationExpr, ExecError> {
    let a = translate_xexpr(&c.lhs, memory, has_cell, slots)?;
    let b = translate_xexpr(&c.rhs, memory, has_cell, slots)?;
    match c.pred.as_str() {
        "eq" => Ok(PreservationExpr::Equal {
            lhs: Box::new(a),
            rhs: Box::new(b),
        }),
        "ne" => Ok(PreservationExpr::Negate {
            inner: Box::new(PreservationExpr::Equal {
                lhs: Box::new(a),
                rhs: Box::new(b),
            }),
        }),
        "ult" => Ok(PreservationExpr::Less {
            lhs: Box::new(a),
            rhs: Box::new(b),
        }),
        "ule" => Ok(PreservationExpr::LessEqual {
            lhs: Box::new(a),
            rhs: Box::new(b),
        }),
        "ugt" => Ok(PreservationExpr::Less {
            lhs: Box::new(b),
            rhs: Box::new(a),
        }),
        "uge" => Ok(PreservationExpr::LessEqual {
            lhs: Box::new(b),
            rhs: Box::new(a),
        }),
        other => Err(ExecError::RustM2(format!(
            "unsupported machine condition predicate `{other}`"
        ))),
    }
}

fn summary_to_preservation(
    summary: &X86SymbolicSummary,
    memory: RustMemoryKind,
    has_cell: bool,
    slots: &BTreeMap<usize, usize>,
) -> Result<PreservationProgram, ExecError> {
    if summary.return_paths.is_empty() {
        return Err(ExecError::RustM2(
            "x86-64 function has zero returning paths".to_string(),
        ));
    }
    let mut body = PreservationProgram::Invalid;
    for path in &summary.return_paths {
        let ret_val = path.return_value.as_ref().ok_or_else(|| {
            ExecError::RustM2("returning x86-64 path missing return value".to_string())
        })?;
        let mut pbody = PreservationProgram::MirExit {
            status: 0,
            value: translate_xexpr(ret_val, memory, has_cell, slots)?,
        };
        for st in path.stores.iter().rev() {
            let val = translate_xexpr(&st.value, memory, has_cell, slots)?;
            if memory == RustMemoryKind::Buffer
                && st.region == "field_ptr:param:0@0"
                && st.width_bytes == 1
            {
                let off = translate_xexpr(&st.offset, memory, has_cell, slots)?;
                pbody = PreservationProgram::Deposit {
                    offset: off,
                    value: val,
                    next: Box::new(pbody),
                };
            } else if st.region == "param:0"
                && ((memory == RustMemoryKind::Buffer
                    && st.width_bytes == 8
                    && matches!(st.offset, XExpr::Const { value: 16, .. }))
                    || (has_cell
                        && st.width_bytes == 1
                        && matches!(st.offset, XExpr::Const { value: 0, .. })))
            {
                pbody = PreservationProgram::Write {
                    value: val,
                    next: Box::new(pbody),
                };
            } else {
                return Err(ExecError::RustM2(format!(
                    "unexpected machine store region `{}` offset {:?} width {}",
                    st.region, st.offset, st.width_bytes
                )));
            }
        }
        if path.conditions.is_empty() {
            if summary.return_paths.len() != 1 || !summary.dead_panic_paths.is_empty() {
                return Err(ExecError::RustM2(
                    "ambiguous unconditional machine return".to_string(),
                ));
            }
            body = pbody;
        } else {
            let mut guard = translate_xcond(&path.conditions[0], memory, has_cell, slots)?;
            for c in &path.conditions[1..] {
                guard = PreservationExpr::Both {
                    lhs: Box::new(guard),
                    rhs: Box::new(translate_xcond(c, memory, has_cell, slots)?),
                };
            }
            body = PreservationProgram::Choose {
                condition: guard,
                then_branch: Box::new(pbody),
                else_branch: Box::new(body),
            };
        }
    }
    if has_cell {
        body = PreservationProgram::Assign {
            slot: 10,
            value: PreservationExpr::Parameter { slot: SLOT_CELL },
            next: Box::new(body),
        };
    }
    if memory == RustMemoryKind::Buffer {
        body = PreservationProgram::Assign {
            slot: SLOT_INDEX,
            value: PreservationExpr::Parameter { slot: SLOT_CELL },
            next: Box::new(body),
        };
    }
    Ok(body)
}

/// Refine a standalone Rust x86-64 object function (`machine.py::_whole`).
pub fn verify_rust_machine_function(
    input: &RustMachineObjectInput,
    profile_id: &str,
) -> Result<RustMachineFunctionReport, ExecError> {
    validate_object_envelope(input)?;
    let (spec, result_bits, slots) = build_rust_source_spec(input, profile_id)?;
    let decoded = decode_x86_64_function(
        &input.text_bytes,
        &input.function.relocations,
        &input.features,
        false,
    )?;
    if !decoded.unattached_relocations.is_empty() || !decoded.unadvertised_features.is_empty() {
        return Err(ExecError::RustM2(format!(
            "unaccounted relocation or unadvertised CPU feature in `{}`",
            input.function.name
        )));
    }
    for insn in &decoded.instructions {
        if let Some(ref r) = insn.relocation {
            let allowed = (insn.mnemonic == "lea"
                && r.r_type_name == "R_X86_64_PC32"
                && !r.is_undefined)
                || matches!(insn.mnemonic.as_str(), "call" | "call_ind");
            if !allowed {
                return Err(ExecError::RustM2(format!(
                    "unsupported relocation `{}` on `{}` in `{}`",
                    r.r_type_name, insn.mnemonic, input.function.name
                )));
            }
        }
    }

    let summary = execute_x86_64_symbolic(&decoded, &spec, 64)?;
    if !summary.callee_saved_all_preserved
        || !summary.stack_balanced_all_paths
        || !summary.all_calls_stack_aligned_16
    {
        return Err(ExecError::RustM2(format!(
            "ABI violation in `{}`: callee_saved={}, stack_balanced={}, calls_aligned_16={}",
            input.function.name,
            summary.callee_saved_all_preserved,
            summary.stack_balanced_all_paths,
            summary.all_calls_stack_aligned_16
        )));
    }

    let has_cell = input.has_writes && input.memory == RustMemoryKind::None;
    let program = summary_to_preservation(&summary, input.memory, has_cell, &slots)?;
    let program_sha256 = canonical_json_sha256(&program)?;
    let arg_regs: Vec<String> = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
        .iter()
        .take(spec.parameters.len())
        .map(|s| (*s).to_string())
        .collect();
    let max_insns = summary
        .return_paths
        .iter()
        .map(|p| p.insn_count)
        .max()
        .unwrap_or(0);
    let unresolved: Vec<String> = input
        .function
        .relocations
        .iter()
        .filter(|r| r.is_undefined)
        .map(|r| r.symbol_name.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    Ok(RustMachineFunctionReport {
        claim_name: input.claim_name.clone(),
        unit: input.unit.clone(),
        symbol: input.function.name.clone(),
        object_sha256: input.object_sha256.clone(),
        abi: RustMachineAbiSummary {
            arguments: arg_regs,
            result_bits,
            required_features: decoded.required_features,
            calls: summary
                .observed_calls
                .iter()
                .map(|c| c.symbol.clone())
                .collect(),
            max_instructions: max_insns,
            return_paths: summary.return_paths.len(),
            dead_panic_paths: summary.dead_panic_paths.len(),
            unresolved_symbols: unresolved,
        },
        program,
        program_sha256,
    })
}

fn check_inline_reg(name: &str) -> Result<String, ExecError> {
    if !REGS_64.contains(&name) || name == "rsp" {
        return Err(ExecError::RustM2(format!(
            "expected a 64-bit integer register other than rsp, got `{name}`"
        )));
    }
    Ok(name.to_string())
}

fn check_inline_spill_slot(op: &Operand, allowed: &BTreeSet<i32>) -> Result<i32, ExecError> {
    match op {
        Operand::Mem {
            base: Some(base),
            index: None,
            disp,
            bits: 64,
            rip_relative: false,
            ..
        } if base == "rsp" && *disp >= 0 && *disp % 8 == 0 && allowed.contains(disp) => Ok(*disp),
        _ => Err(ExecError::RustM2(
            "undeclared or misaligned inline spill slot".to_string(),
        )),
    }
}

fn decode_hoisted_constant(insns: &[DecodedInstruction]) -> Result<(String, PreservationExpr), ExecError> {
    if insns.len() != 1 {
        return Err(ExecError::RustM2(
            "expected a single hoisted immediate load".to_string(),
        ));
    }
    let insn = &insns[0];
    if !matches!(insn.mnemonic.as_str(), "mov" | "movabs") || insn.operands.len() != 2 {
        return Err(ExecError::RustM2(
            "expected mov/movabs for hoisted immediate load".to_string(),
        ));
    }
    match (&insn.operands[0], &insn.operands[1]) {
        (
            Operand::Reg {
                canonical, bits, ..
            },
            Operand::Imm { value, .. },
        ) if matches!(*bits, 32 | 64) => {
            let reg = check_inline_reg(canonical)?;
            let masked = if *bits == 64 {
                (*value as u64) as u128
            } else {
                (*value as u32) as u128
            };
            Ok((reg, PreservationExpr::Literal { value: masked }))
        }
        _ => Err(ExecError::RustM2(
            "expected register destination and immediate source for hoisted constant".to_string(),
        )),
    }
}

fn decode_hoisted_copy(
    source_reg: &str,
    insns: &[DecodedInstruction],
) -> Result<String, ExecError> {
    if insns.len() == 1 {
        let insn = &insns[0];
        if insn.mnemonic == "mov" && insn.operands.len() == 2 {
            if let (
                Operand::Reg {
                    canonical: dst,
                    bits: 64,
                    ..
                },
                Operand::Reg {
                    canonical: src,
                    bits: 64,
                    ..
                },
            ) = (&insn.operands[0], &insn.operands[1])
            {
                if src == source_reg && dst != source_reg {
                    return check_inline_reg(dst);
                }
            }
        }
    }
    Err(ExecError::RustM2(
        "invalid hoisted constant register copy".to_string(),
    ))
}

/// Verify an inline register-to-register x86-64 interval inside an enclosing object function
/// (`machine_inline.py`).
pub fn verify_rust_inline_machine_site(
    enclosing_bytes: &[u8],
    relocations: &[ElfRelocation],
    declared_features: &[String],
    site: &RustInlineMachineSite,
) -> Result<RustInlineMachineRegionReport, ExecError> {
    let mut prev_end: usize = 0;
    let mut has_prev = false;
    let mut features = BTreeSet::new();

    let mut decode_span = |span: ByteSpan| -> Result<Vec<DecodedInstruction>, ExecError> {
        if (has_prev && span.start < prev_end)
            || span.start >= span.end
            || span.end > enclosing_bytes.len()
        {
            return Err(ExecError::RustM2(format!(
                "invalid or out-of-order inline machine range [{}, {})",
                span.start, span.end
            )));
        }
        if relocations.iter().any(|r| {
            r.offset_in_function < span.end && r.offset_in_function + r.patch_width > span.start
        }) {
            return Err(ExecError::RustM2(format!(
                "relocation overlaps inline machine range [{}, {})",
                span.start, span.end
            )));
        }
        let dec = decode_x86_64_function(
            &enclosing_bytes[span.start..span.end],
            &[],
            declared_features,
            false,
        )?;
        if !dec.unadvertised_features.is_empty() {
            return Err(ExecError::RustM2(format!(
                "unsupported inline CPU features: {:?}",
                dec.unadvertised_features
            )));
        }
        for insn in &dec.instructions {
            features.insert(insn.required_feature.clone());
        }
        prev_end = span.end;
        has_prev = true;
        Ok(dec.instructions)
    };

    let mut constants = Vec::new();
    for &cspan in &site.constants {
        constants.push(decode_hoisted_constant(&decode_span(cspan)?)?);
    }
    let copy_insns = match site.copy {
        Some(cspan) => decode_span(cspan)?,
        None => Vec::new(),
    };
    let mut instructions = Vec::new();
    for &rspan in &site.ranges {
        instructions.extend(decode_span(rspan)?);
    }
    if instructions.is_empty() {
        return Err(ExecError::RustM2(
            "inline machine site decoded zero instructions".to_string(),
        ));
    }

    // Abstract execution (`machine_inline.py::_run`)
    let x = PreservationExpr::Parameter { slot: 1 };
    let low = check_inline_reg(&site.low_reg)?;
    let mut registers: BTreeMap<String, PreservationExpr> = BTreeMap::new();
    if site.input_limit_bits == 127 {
        let high_name = site.high_reg.as_deref().ok_or_else(|| {
            ExecError::RustM2("127-bit inline input requires high_reg".to_string())
        })?;
        let high = check_inline_reg(high_name)?;
        if high == low {
            return Err(ExecError::RustM2(
                "overlapping halves of an inline input".to_string(),
            ));
        }
        registers.insert(
            low,
            PreservationExpr::Convert {
                modulus_bits: 64,
                value: Box::new(x.clone()),
            },
        );
        registers.insert(
            high,
            PreservationExpr::Divide {
                lhs: Box::new(x),
                rhs: Box::new(PreservationExpr::Literal {
                    value: 1u128 << 64,
                }),
            },
        );
    } else if site.input_limit_bits == 64 && site.high_reg.is_none() {
        registers.insert(low, x);
    } else {
        return Err(ExecError::RustM2(
            "wrong inline input geometry".to_string(),
        ));
    }

    let clobber_set: BTreeSet<String> = site.clobbers.iter().cloned().collect();
    let mut written: BTreeSet<String> = BTreeSet::new();

    if !copy_insns.is_empty() && constants.is_empty() {
        return Err(ExecError::RustM2(
            "hoisted constant copy without a producer".to_string(),
        ));
    }
    if !constants.is_empty() {
        let first = &constants[0];
        if constants.iter().any(|c| c != first) {
            return Err(ExecError::RustM2(
                "inconsistent hoisted constant producers".to_string(),
            ));
        }
        let mut reg = first.0.clone();
        let val = first.1.clone();
        if !copy_insns.is_empty() {
            written.insert(reg.clone());
            reg = decode_hoisted_copy(&reg, &copy_insns)?;
        }
        written.insert(reg.clone());
        if written.iter().any(|r| registers.contains_key(r)) {
            return Err(ExecError::RustM2(
                "hoisted constant overlaps a dynamic live-in".to_string(),
            ));
        }
        if !written.is_subset(&clobber_set) {
            return Err(ExecError::RustM2(
                "undeclared hoisted constant register".to_string(),
            ));
        }
        registers.insert(reg, val);
    }

    let private: BTreeSet<i32> = site.private_spills.iter().copied().collect();
    let mut frame_stores = site.frame_stores.clone();
    if private.iter().any(|p| frame_stores.contains_key(p)) {
        return Err(ExecError::RustM2(
            "frame store overlaps private spill".to_string(),
        ));
    }
    let all_allowed_spills: BTreeSet<i32> = private
        .iter()
        .copied()
        .chain(frame_stores.keys().copied())
        .collect();
    let mut stack: BTreeMap<i32, PreservationExpr> = BTreeMap::new();
    let mut zf: Option<PreservationExpr> = None;
    let mut carry: Option<PreservationExpr> = None;

    for insn in &instructions {
        let op = insn.mnemonic.as_str();
        if insn.operands.is_empty() {
            return Err(ExecError::RustM2(format!(
                "unsupported zero-operand inline instruction `{op}`"
            )));
        }
        let dst = &insn.operands[0];
        let sources = &insn.operands[1..];
        let ok_32 = insn.op_bits == 32
            && ((op == "mov" && matches!(sources.first(), Some(Operand::Imm { .. })))
                || (op == "xor" && sources.len() == 1 && &sources[0] == dst));
        if insn.op_bits != 64 && !ok_32 {
            return Err(ExecError::RustM2(format!(
                "unexpected inline instruction width {} on `{op}`",
                insn.op_bits
            )));
        }

        let read_op = |operand: &Operand,
                       regs: &BTreeMap<String, PreservationExpr>,
                       stk: &BTreeMap<i32, PreservationExpr>|
         -> Result<PreservationExpr, ExecError> {
            match operand {
                Operand::Reg {
                    canonical,
                    bits: 64,
                    ..
                } => {
                    let r = check_inline_reg(canonical)?;
                    regs.get(&r).cloned().ok_or_else(|| {
                        ExecError::RustM2(format!("read of uninitialized inline reg `{r}`"))
                    })
                }
                Operand::Imm { value, .. } => {
                    let masked = if insn.op_bits == 64 {
                        (*value as u64) as u128
                    } else {
                        (*value as u32) as u128
                    };
                    Ok(PreservationExpr::Literal { value: masked })
                }
                Operand::Mem { .. } => {
                    let slot = check_inline_spill_slot(operand, &private)?;
                    stk.get(&slot).cloned().ok_or_else(|| {
                        ExecError::RustM2(format!("read of uninitialized inline spill [rsp+{slot}]"))
                    })
                }
                _ => Err(ExecError::RustM2(
                    "unexpected inline operand".to_string(),
                )),
            }
        };

        if matches!(dst, Operand::Mem { .. }) {
            if op != "mov" || sources.len() != 1 {
                return Err(ExecError::RustM2(format!(
                    "unsupported inline spill operation `{op}`"
                )));
            }
            let offset = check_inline_spill_slot(dst, &all_allowed_spills)?;
            let val = read_op(&sources[0], &registers, &stack)?;
            if let Some(expected_const) = frame_stores.remove(&offset) {
                if val
                    != (PreservationExpr::Literal {
                        value: expected_const as u128,
                    })
                {
                    return Err(ExecError::RustM2(format!(
                        "unexpected interleaved caller store at [rsp+{offset}]"
                    )));
                }
            } else {
                stack.insert(offset, val);
            }
            continue;
        }

        let target = match dst {
            Operand::Reg { canonical, .. } => check_inline_reg(canonical)?,
            _ => {
                return Err(ExecError::RustM2(
                    "expected inline register destination".to_string(),
                ));
            }
        };
        written.insert(target.clone());

        let new_val = match op {
            "mov" | "movabs" if sources.len() == 1 => read_op(&sources[0], &registers, &stack)?,
            "xor" if sources.len() == 1 => {
                let v = if &sources[0] == dst {
                    PreservationExpr::Literal { value: 0 }
                } else {
                    PreservationExpr::XorBits {
                        lhs: Box::new(read_op(dst, &registers, &stack)?),
                        rhs: Box::new(read_op(&sources[0], &registers, &stack)?),
                    }
                };
                zf = Some(PreservationExpr::Equal {
                    lhs: Box::new(v.clone()),
                    rhs: Box::new(PreservationExpr::Literal { value: 0 }),
                });
                carry = Some(PreservationExpr::Literal { value: 0 });
                v
            }
            "or" if sources.len() == 1 => {
                let left = read_op(dst, &registers, &stack)?;
                let right = read_op(&sources[0], &registers, &stack)?;
                zf = Some(PreservationExpr::Both {
                    lhs: Box::new(PreservationExpr::Equal {
                        lhs: Box::new(left.clone()),
                        rhs: Box::new(PreservationExpr::Literal { value: 0 }),
                    }),
                    rhs: Box::new(PreservationExpr::Equal {
                        lhs: Box::new(right.clone()),
                        rhs: Box::new(PreservationExpr::Literal { value: 0 }),
                    }),
                });
                carry = Some(PreservationExpr::Literal { value: 0 });
                match left {
                    PreservationExpr::Select {
                        cond,
                        tval,
                        fval,
                    } if *tval == PreservationExpr::Literal { value: u64::MAX as u128 }
                        && *fval == PreservationExpr::Literal { value: 0 } =>
                    {
                        PreservationExpr::Select {
                            cond,
                            tval,
                            fval: Box::new(right),
                        }
                    }
                    other => PreservationExpr::UnionBits {
                        lhs: Box::new(other),
                        rhs: Box::new(right),
                    },
                }
            }
            "cmovcc" | "cmove" | "cmovne"
                if sources.len() == 1 && matches!(insn.cond.as_deref(), Some("e" | "ne")) => {
                let z = zf.clone().ok_or_else(|| {
                    ExecError::RustM2("cmovcc without defined ZF in inline region".to_string())
                })?;
                let a = read_op(&sources[0], &registers, &stack)?;
                let b = read_op(dst, &registers, &stack)?;
                if insn.cond.as_deref() == Some("e") {
                    PreservationExpr::Select {
                        cond: Box::new(z),
                        tval: Box::new(a),
                        fval: Box::new(b),
                    }
                } else {
                    PreservationExpr::Select {
                        cond: Box::new(z),
                        tval: Box::new(b),
                        fval: Box::new(a),
                    }
                }
            }
            "neg" => {
                let old = read_op(dst, &registers, &stack)?;
                carry = Some(PreservationExpr::Less {
                    lhs: Box::new(PreservationExpr::Literal { value: 0 }),
                    rhs: Box::new(old.clone()),
                });
                zf = Some(PreservationExpr::Equal {
                    lhs: Box::new(old.clone()),
                    rhs: Box::new(PreservationExpr::Literal { value: 0 }),
                });
                PreservationExpr::Subtract {
                    modulus_bits: 64,
                    lhs: Box::new(PreservationExpr::Literal { value: 0 }),
                    rhs: Box::new(old),
                }
            }
            "sbb" if sources.len() == 1 && &sources[0] == dst => {
                let c = carry.clone().ok_or_else(|| {
                    ExecError::RustM2("sbb without defined CF in inline region".to_string())
                })?;
                zf = Some(PreservationExpr::Negate {
                    inner: Box::new(c.clone()),
                });
                PreservationExpr::Select {
                    cond: Box::new(c),
                    tval: Box::new(PreservationExpr::Literal {
                        value: u64::MAX as u128,
                    }),
                    fval: Box::new(PreservationExpr::Literal { value: 0 }),
                }
            }
            other => {
                return Err(ExecError::RustM2(format!(
                    "unsupported inline instruction or flag dependency `{other}`"
                )));
            }
        };
        registers.insert(target, new_val);
    }

    let out_reg = check_inline_reg(&site.out_reg)?;
    let used_stack: BTreeSet<i32> = stack.keys().copied().collect();
    if written != clobber_set || !written.contains(&out_reg) || used_stack != private || !frame_stores.is_empty()
    {
        return Err(ExecError::RustM2(format!(
            "incorrect inline register or stack footprint: written={written:?}, clobbers={clobber_set:?}"
        )));
    }

    let out_expr = registers
        .get(&out_reg)
        .cloned()
        .ok_or_else(|| ExecError::RustM2("missing inline output register".to_string()))?;
    let program = PreservationProgram::MirExit {
        status: 0,
        value: out_expr,
    };
    let program_sha256 = canonical_json_sha256(&program)?;
    let instruction_count =
        instructions.len() + copy_insns.len() + usize::from(!constants.is_empty());

    Ok(RustInlineMachineRegionReport {
        enclosing_symbol: site.enclosing_symbol.clone(),
        unit: site.unit.clone(),
        input_ssa: site.input_ssa.clone(),
        instruction_count,
        features: features.into_iter().collect(),
        program,
        program_sha256,
    })
}

/// Validate canonical optimization/policy flags for pinned `dev` or `o3` codegen verdicts
/// (`codegen/bridge.py::extract_optimization_flags`).
pub fn validate_codegen_optimization_flags(
    arguments: &[String],
    preset: CodegenPreset,
) -> Result<CodegenOptimizationPolicy, ExecError> {
    if arguments.len() < 4 || arguments[1] != "verdict" {
        return Err(ExecError::Certificate(
            "verdict action arguments are malformed".to_string(),
        ));
    }
    for word in arguments {
        let is_forbidden = FORBIDDEN_CODEGEN_VERDICT_FLAGS
            .iter()
            .any(|f| word == f || word.starts_with(&format!("{f}=")))
            || (word.starts_with("-O") && word != "-O3");
        if is_forbidden {
            return Err(ExecError::Certificate(format!(
                "unsupported or forbidden optimization/verdict flag `{word}`"
            )));
        }
    }
    let is_o3 = preset == CodegenPreset::O3;
    for (flag, expected) in [
        ("-O3", is_o3),
        ("--whole-program", is_o3),
        ("--no-fallback", true),
    ] {
        let count = arguments.iter().filter(|a| a.as_str() == flag).count();
        if count != usize::from(expected) {
            return Err(ExecError::Certificate(format!(
                "verdict optimization flag `{flag}` count {count} does not match preset {preset:?}"
            )));
        }
    }
    let mut policy_flags: Vec<String> = ["-O3", "--whole-program", "--no-fallback"]
        .into_iter()
        .filter(|f| arguments.iter().any(|a| a == f))
        .map(ToString::to_string)
        .collect();
    policy_flags.sort();

    let preset_str = match preset {
        CodegenPreset::Dev => "dev",
        CodegenPreset::O3 => "o3",
    };
    Ok(CodegenOptimizationPolicy {
        preset,
        whole_program: is_o3,
        fallback: false,
        passes: format!("pinned-rattle-{preset_str}-preset"),
        flags: policy_flags,
        arguments_fingerprint: canonical_json_sha256(&arguments)?,
        target_architecture: "x86_64-linux".to_string(),
    })
}

/// Reify literal bytes as a balanced AnTT `List ℕ` append tree (`codegen/certificate.py::_byte_definitions`).
pub fn render_antt_byte_definitions(name: &str, data: &[u8], chunk_size: usize) -> String {
    let chunk_size = chunk_size.max(1);
    if data.is_empty() {
        return format!("abbrev pub {name} : List ℕ\n{name} = []\n");
    }
    let mut lines = Vec::new();
    let mut nodes = Vec::new();
    for (idx, chunk) in data.chunks(chunk_size).enumerate() {
        let node = format!("{name}_part_{idx}");
        let elems: Vec<String> = chunk.iter().map(|b| b.to_string()).collect();
        lines.push(format!("abbrev {node} : List ℕ"));
        lines.push(format!("{node} = [ {} ]", elems.join(", ")));
        nodes.push(node);
    }
    let mut level = 0usize;
    while nodes.len() > 1 {
        let mut next = Vec::new();
        for (pair_idx, pair) in nodes.chunks(2).enumerate() {
            if pair.len() == 1 {
                next.push(pair[0].clone());
                continue;
            }
            let node = format!("{name}_join_{level}_{pair_idx}");
            lines.push(format!("abbrev {node} : List ℕ"));
            lines.push(format!("{node} = {} ++ {}", pair[0], pair[1]));
            next.push(node);
        }
        nodes = next;
        level += 1;
    }
    lines.push(format!("abbrev pub {name} : List ℕ"));
    lines.push(format!("{name} = {}", nodes[0]));
    lines.join("\n") + "\n"
}

/// Collect SHA-256 digests of the packaged `codegen/{Producer,ScalarCpu,Stack}.antt` libraries.
pub fn packaged_codegen_antt_digests() -> Result<BTreeMap<String, String>, ExecError> {
    let mut map = BTreeMap::new();
    for id in ["codegen/Producer", "codegen/ScalarCpu", "codegen/Stack"] {
        let lib = find_exec_library(id).ok_or_else(|| {
            ExecError::Library(format!("missing packaged `{id}.antt` library"))
        })?;
        map.insert(id.to_string(), sha256_bytes(lib.content.as_bytes()));
    }
    Ok(map)
}

/// Prepare a fresh literal-artifact compilation certificate workspace (`codegen/certificate.py`).
///
/// Validates non-empty proof expression, strict mount names (`^(?:Rattle|X86)[A-Za-z0-9_.-]*$`),
/// real ELF `\x7fELF` bytes, non-empty MIR bytes, and writes `inputs`, `candidate`, `gate`
/// projects alongside `plan.json`. Outcome is ALWAYS `ProofStatus::Unproved` until checked.
pub fn prepare_compilation_certificate(
    mir_path: &Path,
    elf_path: &Path,
    proof_expression: &str,
    model_mounts: &BTreeMap<String, PathBuf>,
    work_dir: &Path,
) -> Result<CompilationCertificatePlan, ExecError> {
    if proof_expression.trim().is_empty() {
        return Err(ExecError::Certificate(
            "a candidate proof expression is required".to_string(),
        ));
    }
    if model_mounts.is_empty() {
        return Err(ExecError::Certificate(
            "the actual typed compiler-model environment is required".to_string(),
        ));
    }
    let mount_re = Regex::new(r"^(?:Rattle|X86)[A-Za-z0-9_.-]*$").expect("valid regex");
    let mut resolved_mounts = BTreeMap::new();
    for (name, path) in model_mounts {
        if !mount_re.is_match(name) {
            return Err(ExecError::Certificate(format!(
                "invalid compiler model mount name `{name}` (cannot shadow std/native/artifact modules)"
            )));
        }
        reject_symlink_ancestors(path, None)?;
        if !path.is_dir() || !path.join("antt-project.json").is_file() {
            return Err(ExecError::Certificate(format!(
                "compiler model mount `{name}` at `{}` is not an AnTT project",
                path.display()
            )));
        }
        resolved_mounts.insert(name.clone(), path.display().to_string());
    }

    let mir_data = read_regular_bytes(mir_path)?;
    let elf_data = read_regular_bytes(elf_path)?;
    if mir_data.is_empty() || elf_data.len() < 4 || &elf_data[..4] != ELF_MAGIC {
        return Err(ExecError::Certificate(
            "nonempty MIR file and valid ELF binary (magic \\x7fELF) are required".to_string(),
        ));
    }
    let mir_sha = sha256_bytes(&mir_data);
    let elf_sha = sha256_bytes(&elf_data);

    if work_dir.exists() {
        return Err(ExecError::Certificate(format!(
            "certificate output directory `{}` must not already exist",
            work_dir.display()
        )));
    }
    fs::create_dir_all(work_dir).map_err(|source| ExecError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;

    let inputs_dir = work_dir.join("inputs");
    let candidate_dir = work_dir.join("candidate");
    let gate_dir = work_dir.join("gate");
    for d in [&inputs_dir, &candidate_dir, &gate_dir] {
        fs::create_dir_all(d.join("src")).map_err(|source| ExecError::Io {
            path: d.join("src"),
            source,
        })?;
    }

    let mut generated_file_sha256s = BTreeMap::new();

    let copy_mir = work_dir.join("input.mir");
    let copy_elf = work_dir.join("output.elf");
    fs::write(&copy_mir, &mir_data).map_err(|source| ExecError::Io {
        path: copy_mir.clone(),
        source,
    })?;
    fs::write(&copy_elf, &elf_data).map_err(|source| ExecError::Io {
        path: copy_elf.clone(),
        source,
    })?;

    let inputs_lib = format!(
        "from Prim.Native.Nat use ℕ\nfrom std.List use List, [], ◌∷◌, ◌++◌\n\n{}\n{}",
        render_antt_byte_definitions("mir_bytes", &mir_data, 256),
        render_antt_byte_definitions("elf_bytes", &elf_data, 256)
    );
    let candidate_lib = format!(
        "from Rattle.verified.specs.Compiling use Compiles\n\
         from artifact_inputs use mir_bytes, elf_bytes\n\
         from RattleSpecs.ThisTarget use ThisTarget, targeting\n\
         from RattleLanguage.Target use x86_64\n\
         instance abbrev artifact_target : ThisTarget\n\
         artifact_target = targeting x86_64\n\n\
         pub compiled : Compiles mir_bytes elf_bytes\n\
         compiled = (\n{proof_expression}\n)\n"
    );
    let gate_lib = "\
from Rattle.verified.specs.Compiling use Compiles
from Rattle.codegen.specs.Program use IsBuiltFrom, code_of
from Rattle.codegen.specs.Lemmas.Closed use correct_is_closed
from Rattle.link.specs.Loading use file_of
from Rattle.linux.specs.Lemmas.Claim use executable_meets_claim
from RattleLinux.SystemCalls use linux_calls
from std.List use map
from artifact_inputs use mir_bytes, elf_bytes
from artifact_candidate use compiled
from RattleSpecs.ThisTarget use ThisTarget, targeting
from RattleLanguage.Target use x86_64
instance abbrev artifact_target : ThisTarget
artifact_target = targeting x86_64

pub checked_compiles : Compiles mir_bytes elf_bytes
checked_compiles = compiled

pub checked_built : IsBuiltFrom checked_compiles.limits checked_compiles.config
    (map code_of checked_compiles.crates) checked_compiles.main elf_bytes
checked_built = record {
  meets = λ _ verified. executable_meets_claim verified (file_of elf_bytes) (
      checked_compiles.is_compiled (
        correct_is_closed checked_compiles.limits linux_calls
          (map code_of checked_compiles.crates) verified.typed verified.loads));
  is_compiled = checked_compiles.is_compiled;
}
";

    for (rel, content) in [
        ("inputs/src/Lib.antt", inputs_lib.as_str()),
        ("candidate/src/Lib.antt", candidate_lib.as_str()),
        ("gate/src/Lib.antt", gate_lib),
    ] {
        let dest = work_dir.join(rel);
        atomic_write_text(&dest, content)?;
        generated_file_sha256s.insert(rel.to_string(), sha256_bytes(content.as_bytes()));
    }

    let plan = CompilationCertificatePlan {
        kind: "literal-artifact-compilation-certificate".to_string(),
        outcome: ProofStatus::Unproved,
        directory: work_dir.display().to_string(),
        gate_dir: gate_dir.display().to_string(),
        mir_file: mir_path.display().to_string(),
        mir_sha256: mir_sha,
        mir_bytes: mir_data.len(),
        elf_file: elf_path.display().to_string(),
        elf_sha256: elf_sha,
        elf_bytes: elf_data.len(),
        model_mounts: resolved_mounts,
        generated_file_sha256s,
        packaged_codegen_antt_sha256s: packaged_codegen_antt_digests()?,
        certificate_roots: CERTIFICATE_ROOTS.iter().map(|s| (*s).to_string()).collect(),
        pending: vec![
            "actual backend certificate proof witness".to_string(),
            "accepted typed compiler-model provenance".to_string(),
            "decode/crate/limits/main equality to actual Program.theorem".to_string(),
            "source/MIR/process composition".to_string(),
        ],
    };
    atomic_write_json(&work_dir.join("plan.json"), &plan)?;
    Ok(plan)
}

/// Re-verify a retained `CompilationCertificatePlan` on disk fail-closed (`require_current_certificate`).
pub fn verify_compilation_certificate_state(
    plan: &CompilationCertificatePlan,
) -> Result<(), ExecError> {
    if plan.kind != "literal-artifact-compilation-certificate"
        || plan.outcome != ProofStatus::Unproved
    {
        return Err(ExecError::Certificate(
            "invalid compilation certificate kind or promoted outcome".to_string(),
        ));
    }
    let dir = Path::new(&plan.directory);
    for (rel, expected_sha) in &plan.generated_file_sha256s {
        let actual = sha256_file(&dir.join(rel))?;
        if &actual != expected_sha {
            return Err(ExecError::Certificate(format!(
                "literal artifact goal or candidate `{rel}` changed on disk"
            )));
        }
    }
    for (orig, copy_name, exp_sha, exp_len, is_elf) in [
        (&plan.mir_file, "input.mir", &plan.mir_sha256, plan.mir_bytes, false),
        (&plan.elf_file, "output.elf", &plan.elf_sha256, plan.elf_bytes, true),
    ] {
        for p in [Path::new(orig), &dir.join(copy_name)] {
            let bytes = read_regular_bytes(p)?;
            if bytes.len() != exp_len || sha256_bytes(&bytes) != *exp_sha {
                return Err(ExecError::Certificate(format!(
                    "retained certificate artifact `{}` changed on disk",
                    p.display()
                )));
            }
            if is_elf && (bytes.len() < 4 || &bytes[..4] != ELF_MAGIC) {
                return Err(ExecError::Certificate(format!(
                    "retained certificate ELF `{}` is not valid ELF",
                    p.display()
                )));
            }
        }
    }
    if plan.packaged_codegen_antt_sha256s != packaged_codegen_antt_digests()? {
        return Err(ExecError::Certificate(
            "packaged codegen ScalarCpu/Stack/Producer .antt digests drifted".to_string(),
        ));
    }
    Ok(())
}

/// Run complete Rust M2 x86-64 machine-code refinement across standalone objects and inline sites,
/// producing a sealed `RustMachineRefinementReceipt`.
pub fn check_rust_machine_refinement(
    profile_id: &str,
    standalone_inputs: &[RustMachineObjectInput],
    inline_reports: Vec<RustInlineMachineRegionReport>,
) -> Result<RustMachineRefinementReceipt, ExecError> {
    if profile_id.trim().is_empty() {
        return Err(ExecError::RustM2("profile_id must be non-empty".to_string()));
    }
    if standalone_inputs.is_empty() && inline_reports.is_empty() {
        return Err(ExecError::RustM2(
            "at least one standalone object or inline machine site is required".to_string(),
        ));
    }

    let mut standalone_functions = BTreeMap::new();
    for inp in standalone_inputs {
        let rep = verify_rust_machine_function(inp, profile_id)?;
        if standalone_functions
            .insert(inp.claim_name.clone(), rep)
            .is_some()
        {
            return Err(ExecError::RustM2(format!(
                "duplicate machine claim `{}`",
                inp.claim_name
            )));
        }
    }

    let mut premises = vec![
        "Faithful archive and ELF parsing, byte decoding and symbolic execution on baseline Linux x86-64."
            .to_string(),
        "System V integer ABI, valid return address, aligned private stack and red zone, CPU forward progress."
            .to_string(),
        "Relocations resolve to the selected definitions without interposition or instruction changes."
            .to_string(),
    ];
    if !inline_reports.is_empty() {
        premises.push(
            "Reviewed caller instruction boundaries, live registers, private slots and handoffs at inline sites. No claim for enclosing code."
                .to_string(),
        );
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "x86-64 object refinement never discharges CPU forward-progress or liveness".to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = RustMachineRefinementReceipt {
        schema_version: RUST_MACHINE_RECEIPT_SCHEMA_VERSION,
        kind: RUST_MACHINE_RECEIPT_KIND.to_string(),
        profile_id: profile_id.to_string(),
        machine_stage: "Linux x86-64 ELF64 relocatable object".to_string(),
        outcome: ProofStatus::Conditional,
        executable_outcome: ProofStatus::Unproved,
        progress,
        standalone_functions,
        inline_regions: inline_reports,
        packaged_codegen_antt_sha256s: packaged_codegen_antt_digests()?,
        premises,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}
