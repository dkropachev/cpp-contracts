//! Rust M2 LLVM IR extraction/body correspondence and inline-body verification.
//!
//! Re-architects `cpp_contracts/rust_frontend/{llvm,llvm_body,llvm_inline}.py`
//! and the LLVM stage of `verification/preservation.py` cleanly in Rust on top
//! of `crate::llvm_ir`.
//!
//! Enforces fail-closed:
//!   - Baseline Linux x86-64 triple & LLVM 22 DataLayout agreement
//!   - Fresh, regular, non-symlink partition `.ll` files with exact headers and zero `module asm`
//!   - ThinLTO / non-LTO partition attribution (`off` / `thin-local` only)
//!   - LLVM alias-scope domain owner tracking (to locate inlined bodies; never as aliasing justification)
//!   - Rejection of split functions (`symbol.<suffix>`), aliases, `undef`/`poison`/`addrspace`,
//!     cyclic CFGs, duplicate/unaccounted basic blocks, and unsupported calling conventions/attributes
//!   - Typed acyclic SSA lowering into preservation expressions for `Pure`, `MutCell`, `Slice`,
//!     and `Buffer` ABI signatures
//!   - Inline-body verification for `FallthroughShift` and `NarrowingSelect` SSA intervals
//!   - Sealed `RustLlvmPreservationReceipt` with `progress.discharged_by_safety == false`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, reject_symlink_ancestors,
    sha256_bytes, ProgressRecord, ProofStatus,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

use crate::error::ExecError;
use crate::llvm_ir::{
    compute_type_layout, parse_llvm_ir, parse_llvm_type, DataLayout, InstOperands, LlvmFunction,
    LlvmInstruction, LlvmModule, REQUIRED_TARGET_TRIPLE,
};

/// Canonical Linux x86-64 LLVM DataLayout required for Rust M2 preservation.
pub const RUST_X86_64_LINUX_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

/// Schema version for `RustLlvmPreservationReceipt`.
pub const RUST_LLVM_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Receipt kind for `RustLlvmPreservationReceipt`.
pub const RUST_LLVM_RECEIPT_KIND: &str = "rust-m2-llvm-preservation-receipt";

/// Reserved environment slots matching `rust_frontend/preservation.py`.
pub const SLOT_CELL: usize = 0;
pub const SLOT_CAPACITY: usize = 1;
pub const SLOT_INDEX: usize = 2;
pub const SLOT_BYTE: usize = 3;
pub const SLOT_FIRST_ARG: usize = 7;

const WORD_U128: u128 = 1u128 << 64;
const WIDE_HALF_U128: u128 = 1u128 << 127;

/// Allowed LTO modes for Rust M2 partition observation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RustLtoMode {
    Off,
    ThinLocal,
}

/// Memory model kind for a Rust LLVM preservation claim.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RustMemoryKind {
    None,
    MutCell,
    Slice,
    Buffer,
}

/// Expected layout geometry for a Rust buffer referent (`{ { ptr, i64 }, i64 }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustLayoutObservation {
    pub size: usize,
    pub align: usize,
    pub offsets: Vec<usize>,
}

/// Buffer referent and nested field layout observations to check against LLVM DataLayout.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustBufferGeometry {
    pub referent: RustLayoutObservation,
    pub ptr_len_field: RustLayoutObservation,
    pub cap_field: RustLayoutObservation,
}

/// Specification of a single LLVM partition file emitted by `rustc`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustLlvmPartitionFile {
    pub unit: String,
    pub path: PathBuf,
}

/// Inline call site descriptor (when a function has no standalone unit and is inlined).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustInlineSiteRef {
    pub unit: String,
    pub symbol: String,
    pub kind: RustInlineRegionKind,
    /// MIR local index of the inline output (e.g. `12` for `%_12`).
    pub output_local: usize,
    /// MIR local index of the consumer sink (`FallthroughShift`) or wide input (`NarrowingSelect`).
    pub anchor_local: usize,
    /// Optional MIR local for the narrowed select result (`NarrowingSelect`).
    #[serde(default)]
    pub narrowed_local: Option<usize>,
}

/// Supported inline-body LLVM SSA region shapes (`llvm_inline.py`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RustInlineRegionKind {
    FallthroughShift,
    NarrowingSelect,
}

/// Per-claim input for Rust LLVM observation and preservation checking.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustLlvmClaimInput {
    pub claim_name: String,
    pub symbol: String,
    pub abi: String,
    pub lto: RustLtoMode,
    /// Standalone CGU names if emitted standalone; empty if inline-only.
    #[serde(default)]
    pub units: Vec<String>,
    /// Inline owner sites if inline-only.
    #[serde(default)]
    pub inline_sites: Vec<RustInlineSiteRef>,
    /// Return type followed by parameter types in Rust scalar notation (`bool`, `u8`, `i8`,
    /// `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `usize`, `isize`, `&mut u8`, etc.).
    pub signature_types: Vec<String>,
    pub memory: RustMemoryKind,
    #[serde(default)]
    pub buffer_geometry: Option<RustBufferGeometry>,
    /// True if the function has a non-empty `requires` precondition.
    #[serde(default)]
    pub has_requires: bool,
    /// True if the function performs writes (e.g., `&mut` or buffer).
    #[serde(default)]
    pub has_writes: bool,
}

/// One observed LLVM definition (standalone or enclosing an inline owner).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservedLlvmDefinition {
    pub unit: String,
    pub symbol: String,
    pub owners: BTreeMap<String, Vec<String>>,
    pub body: String,
    pub context: String,
    pub body_sha256: String,
}

/// Inventory tuple `(unit, emitted_symbol, owner_symbol, domain_ref)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmInventoryRecord {
    pub unit: String,
    pub emitted_symbol: String,
    pub owner_symbol: String,
    pub domain: String,
}

/// Result of observing all rustc LLVM partitions for a claim set.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustLlvmPartitionObservation {
    pub claim_definitions: BTreeMap<String, Vec<ObservedLlvmDefinition>>,
    pub claim_inventories: BTreeMap<String, Vec<LlvmInventoryRecord>>,
    pub partition_sha256s: BTreeMap<String, String>,
}

mod u128_decimal {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(val: &u128, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&val.to_string())
    }

    pub fn deserialize<'de, D>(deserializer: D) -> Result<u128, D::Error>
    where
        D: Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        s.parse::<u128>().map_err(serde::de::Error::custom)
    }
}

/// Preservation expression AST produced by typed acyclic LLVM body lowering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum PreservationExpr {
    Literal {
        #[serde(with = "u128_decimal")]
        value: u128,
    },
    Parameter {
        slot: usize,
    },
    Equal {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Less {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    LessEqual {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Both {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Either {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Negate {
        inner: Box<PreservationExpr>,
    },
    Add {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Subtract {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Multiply {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Divide {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    XorBits {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Mask {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    UnionBits {
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    Convert {
        modulus_bits: u8,
        value: Box<PreservationExpr>,
    },
    Extend {
        src_bits: u8,
        dst_bits: u8,
        value: Box<PreservationExpr>,
    },
    Select {
        cond: Box<PreservationExpr>,
        tval: Box<PreservationExpr>,
        fval: Box<PreservationExpr>,
    },
    FitsAdd {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    SignedAddOk {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
    FitsMul {
        modulus_bits: u8,
        lhs: Box<PreservationExpr>,
        rhs: Box<PreservationExpr>,
    },
}

/// Preservation program AST produced by Rust LLVM/x86 lowering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PreservationProgram {
    Invalid,
    MirExit {
        status: u8,
        value: PreservationExpr,
    },
    Assign {
        slot: usize,
        value: PreservationExpr,
        next: Box<PreservationProgram>,
    },
    Write {
        value: PreservationExpr,
        next: Box<PreservationProgram>,
    },
    Fetch {
        offset: PreservationExpr,
        dest_slot: usize,
        next: Box<PreservationProgram>,
    },
    Deposit {
        offset: PreservationExpr,
        value: PreservationExpr,
        next: Box<PreservationProgram>,
    },
    Choose {
        condition: PreservationExpr,
        then_branch: Box<PreservationProgram>,
        else_branch: Box<PreservationProgram>,
    },
    Invoke {
        callee_index: usize,
        arg_slot: usize,
        arg_value: PreservationExpr,
        result_slot: usize,
        callee_program: Box<PreservationProgram>,
        next: Box<PreservationProgram>,
    },
}

impl PreservationProgram {
    pub fn guarded(condition: PreservationExpr, next: Self) -> Self {
        Self::Choose {
            condition,
            then_branch: Box::new(next),
            else_branch: Box::new(Self::Invalid),
        }
    }
}

/// Auxiliary bound proof obligation extracted for an inline region.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InlineAuxiliaryBound {
    pub inputs: Vec<String>,
    pub entry_slots: Vec<usize>,
    pub limits_bits: Vec<u8>,
    pub limit_bits: u8,
    pub program: PreservationProgram,
}

/// Concrete consumer handoff for a `NarrowingSelect` inline region.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InlineStoreHandoff {
    pub base_alloca: String,
    pub offset: u64,
    pub allocation_type: String,
    pub store_instruction: String,
    pub phi_edge: Option<String>,
}

/// Checked inline LLVM SSA region bound to its enclosing unit & symbol.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckedInlineLlvmRegion {
    pub unit: String,
    pub enclosing_symbol: String,
    pub site_index: usize,
    pub kind: RustInlineRegionKind,
    pub input_ssa: String,
    pub output_ssa: String,
    pub consumer: String,
    pub instructions: Vec<String>,
    pub entry_slots: Vec<usize>,
    pub limit_bits: u8,
    pub program: PreservationProgram,
    pub auxiliary: InlineAuxiliaryBound,
    pub handoff: Option<InlineStoreHandoff>,
}

/// Checked standalone Rust LLVM body preservation summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckedStandaloneLlvmBody {
    pub unit: String,
    pub symbol: String,
    pub entry_slots: Vec<usize>,
    pub program: PreservationProgram,
    pub program_sha256: String,
    pub basic_block_count: usize,
    pub called_leaves: Vec<String>,
}

/// Per-claim LLVM preservation verification output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustLlvmClaimReport {
    pub claim_name: String,
    pub symbol: String,
    pub memory: RustMemoryKind,
    pub layout_checks: Vec<(usize, usize)>,
    pub layout_all_matched: bool,
    pub standalone: Option<CheckedStandaloneLlvmBody>,
    pub inline_regions: Vec<CheckedInlineLlvmRegion>,
    pub inventory_count: usize,
}

/// Sealed receipt for Rust M2 LLVM IR correspondence & inline-body verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RustLlvmPreservationReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub profile_id: String,
    pub target_triple: String,
    pub target_datalayout: String,
    pub llvm_stage: String,
    pub outcome: ProofStatus,
    pub executable_outcome: ProofStatus,
    pub progress: ProgressRecord,
    pub partition_sha256s: BTreeMap<String, String>,
    pub claims: BTreeMap<String, RustLlvmClaimReport>,
    pub premises: Vec<String>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RustLlvmPreservationReceiptWire {
    schema_version: u32,
    kind: String,
    profile_id: String,
    target_triple: String,
    target_datalayout: String,
    llvm_stage: String,
    outcome: ProofStatus,
    executable_outcome: ProofStatus,
    progress: ProgressRecord,
    partition_sha256s: BTreeMap<String, String>,
    claims: BTreeMap<String, RustLlvmClaimReport>,
    premises: Vec<String>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for RustLlvmPreservationReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RustLlvmPreservationReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.executable_outcome == ProofStatus::Proved {
            return Err(serde::de::Error::custom(
                "RustLlvmPreservationReceipt cannot promote LLVM-stage evidence to executable_outcome=proved",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            profile_id: raw.profile_id,
            target_triple: raw.target_triple,
            target_datalayout: raw.target_datalayout,
            llvm_stage: raw.llvm_stage,
            outcome: raw.outcome,
            executable_outcome: raw.executable_outcome,
            progress: raw.progress,
            partition_sha256s: raw.partition_sha256s,
            claims: raw.claims,
            premises: raw.premises,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl RustLlvmPreservationReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            claims: &'a BTreeMap<String, RustLlvmClaimReport>,
            executable_outcome: ProofStatus,
            kind: &'a str,
            llvm_stage: &'a str,
            outcome: ProofStatus,
            partition_sha256s: &'a BTreeMap<String, String>,
            premises: &'a [String],
            profile_id: &'a str,
            progress: &'a ProgressRecord,
            schema_version: u32,
            target_datalayout: &'a str,
            target_triple: &'a str,
        }
        Ok(canonical_json_sha256(&Seal {
            claims: &self.claims,
            executable_outcome: self.executable_outcome,
            kind: &self.kind,
            llvm_stage: &self.llvm_stage,
            outcome: self.outcome,
            partition_sha256s: &self.partition_sha256s,
            premises: &self.premises,
            profile_id: &self.profile_id,
            progress: &self.progress,
            schema_version: self.schema_version,
            target_datalayout: &self.target_datalayout,
            target_triple: &self.target_triple,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != RUST_LLVM_RECEIPT_SCHEMA_VERSION
            || self.kind != RUST_LLVM_RECEIPT_KIND
        {
            return Err(ExecError::ReceiptIntegrity(
                "unexpected RustLlvmPreservationReceipt schema_version or kind".to_string(),
            ));
        }
        self.progress.validate()?;
        if self.executable_outcome == ProofStatus::Proved {
            return Err(ExecError::ReceiptIntegrity(
                "LLVM-stage receipt cannot assert executable_outcome=proved".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "invalid RustLlvmPreservationReceipt SHA-256 hex".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if expected != self.receipt_sha256 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "RustLlvmPreservationReceipt SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.receipt_sha256
            )));
        }
        for (name, rep) in &self.claims {
            if !rep.layout_all_matched {
                return Err(ExecError::ReceiptIntegrity(format!(
                    "claim `{name}` has unmatched LLVM layout geometry"
                )));
            }
        }
        Ok(())
    }
}

/// Map a Rust scalar type token to its bit width (on 64-bit target).
pub fn rust_scalar_bits(ty: &str) -> Result<u8, ExecError> {
    match ty {
        "bool" => Ok(1),
        "u8" | "i8" => Ok(8),
        "u16" | "i16" => Ok(16),
        "u32" | "i32" => Ok(32),
        "u64" | "i64" | "usize" | "isize" => Ok(64),
        "u128" | "i128" => Ok(128),
        other => Err(ExecError::RustM2(format!(
            "unsupported Rust scalar type `{other}`"
        ))),
    }
}

fn llvm_int_bits(ty: &str) -> Result<u8, ExecError> {
    match ty {
        "i1" => Ok(1),
        "i8" => Ok(8),
        "i16" => Ok(16),
        "i32" => Ok(32),
        "i64" => Ok(64),
        "i128" => Ok(128),
        other => Err(ExecError::RustM2(format!(
            "unsupported LLVM scalar type `{other}`"
        ))),
    }
}

/// Parse an LLVM integer/boolean constant strictly within range (rejecting poison/undef/overflow).
pub fn parse_llvm_constant(token: &str, bits: u8) -> Result<u128, ExecError> {
    if bits == 1 {
        if token == "true" {
            return Ok(1);
        }
        if token == "false" {
            return Ok(0);
        }
    }
    let val: i128 = token.parse().map_err(|_| {
        ExecError::RustM2(format!(
            "unknown, poison, or non-integer LLVM operand `{token}`"
        ))
    })?;
    if bits == 128 {
        return Ok(val as u128);
    }
    let half = 1i128 << (bits - 1);
    let modulus = 1i128 << bits;
    if val < -half || val >= modulus {
        return Err(ExecError::RustM2(format!(
            "out-of-range LLVM i{bits} operand `{token}`"
        )));
    }
    Ok(val.rem_euclid(modulus) as u128)
}

fn parse_llvm_range(
    ty: &str,
    value: PreservationExpr,
    bounds: &str,
) -> Result<PreservationExpr, ExecError> {
    let bits = llvm_int_bits(ty)?;
    let (lo_raw, hi_raw) = bounds
        .split_once(", ")
        .ok_or_else(|| ExecError::RustM2(format!("malformed LLVM range `{bounds}`")))?;
    let expected_prefix = format!("{ty} ");
    let lo_tok = lo_raw
        .strip_prefix(&expected_prefix)
        .ok_or_else(|| ExecError::RustM2(format!("unexpected range width in `{bounds}`")))?;
    let lo = parse_llvm_constant(lo_tok.trim(), bits)?;
    let hi = parse_llvm_constant(hi_raw.trim(), bits)?;
    if hi == lo {
        return Err(ExecError::RustM2("empty LLVM range".to_string()));
    }
    let ge_lo = PreservationExpr::LessEqual {
        lhs: Box::new(PreservationExpr::Literal { value: lo }),
        rhs: Box::new(value.clone()),
    };
    let lt_hi = PreservationExpr::Less {
        lhs: Box::new(value),
        rhs: Box::new(PreservationExpr::Literal { value: hi }),
    };
    if lo < hi {
        Ok(PreservationExpr::Both {
            lhs: Box::new(ge_lo),
            rhs: Box::new(lt_hi),
        })
    } else {
        Ok(PreservationExpr::Either {
            lhs: Box::new(ge_lo),
            rhs: Box::new(lt_hi),
        })
    }
}

/// Extract LLVM alias-scope inline owner domains from raw IR text (`llvm.py::_owners`).
fn extract_inline_owner_domains(
    ir: &str,
    target_names: &BTreeSet<String>,
) -> Result<BTreeMap<(String, String), Regex>, ExecError> {
    if target_names.is_empty() {
        return Ok(BTreeMap::new());
    }
    let domain_re =
        Regex::new(r#"(?m)^!(\d+) = distinct !\{!\d+, !"([^"]+)"\}$"#).expect("valid regex");
    let list_re = Regex::new(r"(?m)^!(\d+) = !\{(!\d+(?:, !\d+)*)\}$").expect("valid regex");
    let num_re = Regex::new(r"!(\d+)").expect("valid regex");

    let mut result = BTreeMap::new();
    for cap in domain_re.captures_iter(ir) {
        let dom_ref = cap[1].to_string();
        let owner_name = cap[2].to_string();
        if !target_names.contains(&owner_name) {
            continue;
        }
        let id_pat = Regex::new(&format!(
            r#"(?m)^!(\d+) = distinct !\{{\!\d+, !{}, !""#,
            regex::escape(&dom_ref)
        ))
        .map_err(|e| ExecError::RustM2(format!("invalid scope regex: {e}")))?;
        let scope_ids: BTreeSet<String> =
            id_pat.captures_iter(ir).map(|c| c[1].to_string()).collect();
        if scope_ids.is_empty() {
            return Err(ExecError::RustM2(format!(
                "missing LLVM inline scope identities for `{owner_name}` (!{dom_ref})"
            )));
        }
        let mut labels = Vec::new();
        for lcap in list_re.captures_iter(ir) {
            let key = lcap[1].to_string();
            let refs: BTreeSet<String> = num_re
                .captures_iter(&lcap[2])
                .map(|c| c[1].to_string())
                .collect();
            if refs.intersection(&scope_ids).next().is_some() {
                labels.push(key);
            }
        }
        if labels.is_empty() {
            return Err(ExecError::RustM2(format!(
                "empty LLVM inline scope domain for `{owner_name}` (!{dom_ref})"
            )));
        }
        let pat = Regex::new(&format!(
            r"!(?:alias\.scope|noalias) !(?:{})\b",
            labels.join("|")
        ))
        .map_err(|e| ExecError::RustM2(format!("invalid alias-scope pattern: {e}")))?;
        result.insert((owner_name, dom_ref), pat);
    }
    Ok(result)
}

/// Observe raw LLVM IR partitions directly from disk (`llvm.py::observe`).
///
/// Validates containment under `target_dir`, non-symlink regular files, fresh
/// `mtime_ns >= since_ns`, exact 3 module headers matching `unit`, zero
/// `module asm`, zero split/aliased symbols, and complete alias-scope domain attribution.
pub fn observe_rust_llvm_partitions(
    claims: &[RustLlvmClaimInput],
    partitions: &[RustLlvmPartitionFile],
    target_dir: &Path,
    since_ns: u128,
) -> Result<RustLlvmPartitionObservation, ExecError> {
    let selections: Vec<_> = claims
        .iter()
        .map(|c| PartitionSelection {
            claim_name: &c.claim_name,
            symbol: &c.symbol,
            abi: &c.abi,
            standalone: !c.units.is_empty(),
            inline_sites: &c.inline_sites,
        })
        .collect();
    observe_partitions(&selections, partitions, target_dir, since_ns)
}

/// File and compiler identity only. Each translator checks its own ABI and
/// memory model against the retained definition and compiler layouts.
pub struct PartitionSelection<'a> {
    pub claim_name: &'a str,
    pub symbol: &'a str,
    pub abi: &'a str,
    pub standalone: bool,
    pub inline_sites: &'a [RustInlineSiteRef],
}

pub fn observe_partitions(
    claims: &[PartitionSelection<'_>],
    partitions: &[RustLlvmPartitionFile],
    target_dir: &Path,
    since_ns: u128,
) -> Result<RustLlvmPartitionObservation, ExecError> {
    if claims.is_empty() {
        return Err(ExecError::RustM2("no LLVM roots supplied".to_string()));
    }
    if partitions.is_empty() {
        return Err(ExecError::RustM2(
            "invalid codegen partition inventory: empty".to_string(),
        ));
    }
    let mut seen_units = BTreeSet::new();
    for p in partitions {
        if !seen_units.insert(p.unit.clone()) {
            return Err(ExecError::RustM2(format!(
                "duplicate codegen partition unit `{}`",
                p.unit
            )));
        }
    }

    reject_symlink_ancestors(target_dir, None)?;
    let canon_target = fs::canonicalize(target_dir).map_err(|source| ExecError::Io {
        path: target_dir.to_path_buf(),
        source,
    })?;

    let mut symbols = BTreeSet::new();
    let mut claim_owners: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_wanted = BTreeSet::new();

    for c in claims {
        if c.abi != "Rust" {
            return Err(ExecError::RustM2(format!(
                "claim `{}` has unsupported ABI `{}` (expected `Rust`)",
                c.claim_name, c.abi
            )));
        }
        symbols.insert(c.symbol.to_owned());
        let mut owners = BTreeSet::new();
        for site in c.inline_sites {
            owners.insert(site.symbol.clone());
        }
        if owners.is_empty() {
            owners.insert(c.symbol.to_owned());
        }
        all_wanted.extend(owners.iter().cloned());
        claim_owners.insert(c.claim_name.to_owned(), owners);
    }

    let mut claim_definitions: BTreeMap<String, Vec<ObservedLlvmDefinition>> = claims
        .iter()
        .map(|c| (c.claim_name.to_owned(), Vec::new()))
        .collect();
    let mut claim_inventories: BTreeMap<String, Vec<LlvmInventoryRecord>> = claims
        .iter()
        .map(|c| (c.claim_name.to_owned(), Vec::new()))
        .collect();
    let mut partition_sha256s = BTreeMap::new();

    let header_re =
        Regex::new(r#"(?m)^(?:target (?:datalayout|triple)|source_filename) = "[^"]+"$"#)
            .expect("valid regex");
    let module_asm_re = Regex::new(r"(?m)^module asm\b").expect("valid regex");
    let define_re =
        Regex::new(r"(?ms)^define [^\n]*?@([^ (]+)\([^\n]*\{\n.*?^\}").expect("valid regex");
    let attr_re = Regex::new(r"(?m)^attributes #\d+ = .*$").expect("valid regex");
    let empty_md_re = Regex::new(r"(?m)^!\d+ = !\{\}$").expect("valid regex");

    let inline_targets: BTreeSet<String> = all_wanted.difference(&symbols).cloned().collect();
    let tracked: BTreeSet<String> = all_wanted.union(&symbols).cloned().collect();

    for part in partitions {
        let meta = fs::symlink_metadata(&part.path).map_err(|source| ExecError::Io {
            path: part.path.clone(),
            source,
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(ExecError::RustM2(format!(
                "missing or non-regular rustc LLVM output for `{}`",
                part.unit
            )));
        }
        let canon_file = fs::canonicalize(&part.path).map_err(|source| ExecError::Io {
            path: part.path.clone(),
            source,
        })?;
        if !canon_file.starts_with(&canon_target) {
            return Err(ExecError::RustM2(format!(
                "rustc LLVM output `{}` escapes target dir `{}`",
                part.path.display(),
                target_dir.display()
            )));
        }
        let mtime_ns = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        if mtime_ns < since_ns {
            return Err(ExecError::RustM2(format!(
                "stale rustc LLVM output for `{}` (mtime_ns={mtime_ns} < since_ns={since_ns})",
                part.unit
            )));
        }

        let ir = read_regular_to_string(&part.path)?;
        partition_sha256s.insert(part.unit.clone(), sha256_bytes(ir.as_bytes()));

        let headers: Vec<String> = header_re
            .find_iter(&ir)
            .map(|m| m.as_str().to_string())
            .collect();
        let expected_sf = format!(r#"source_filename = "{}""#, part.unit);
        if headers.len() != 3 || !headers.contains(&expected_sf) || module_asm_re.is_match(&ir) {
            return Err(ExecError::RustM2(format!(
                "unsupported LLVM module headers, module asm, or wrong unit `{}`",
                part.unit
            )));
        }

        let scopes = extract_inline_owner_domains(&ir, &inline_targets)?;
        let mut remaining: BTreeSet<(String, String)> = scopes.keys().cloned().collect();

        let functions: Vec<(String, String)> = define_re
            .captures_iter(&ir)
            .map(|c| (c[1].trim_matches('"').to_string(), c[0].to_string()))
            .collect();
        let raw_define_count = ir.matches("\ndefine ").count()
            + usize::from(ir.starts_with("define "));
        if functions.len() != raw_define_count {
            return Err(ExecError::RustM2(format!(
                "unsupported LLVM definition syntax in `{}` (matched {} of {})",
                part.unit,
                functions.len(),
                raw_define_count
            )));
        }

        let attributes: Vec<String> = attr_re
            .find_iter(&ir)
            .map(|m| m.as_str().to_string())
            .collect();
        let empty_mds: Vec<String> = empty_md_re
            .find_iter(&ir)
            .map(|m| m.as_str().to_string())
            .collect();
        let mut ctx_lines = headers.clone();
        ctx_lines.extend(attributes);
        ctx_lines.extend(empty_mds);
        let context = ctx_lines.join("\n");

        for (fname, body) in &functions {
            if tracked
                .iter()
                .any(|s| fname.starts_with(&format!("{s}.")))
            {
                return Err(ExecError::RustM2(format!(
                    "unsupported split LLVM function `{fname}`"
                )));
            }
            let mut belongs: BTreeMap<String, Vec<String>> = BTreeMap::new();
            belongs.insert(fname.clone(), vec!["direct".to_string()]);
            for ((owner, dom_ref), pat) in &scopes {
                if pat.is_match(body) {
                    remaining.remove(&(owner.clone(), dom_ref.clone()));
                    belongs
                        .entry(owner.clone())
                        .or_default()
                        .push(dom_ref.clone());
                }
            }

            for claim in claims {
                if fname == claim.symbol && !claim.standalone {
                    return Err(ExecError::RustM2(format!(
                        "unexpected standalone LLVM copy of inline-only symbol `{fname}`"
                    )));
                }
                let wanted_for_claim = &claim_owners[claim.claim_name];
                let mut matched_owners = BTreeMap::new();
                for (owner, doms) in &belongs {
                    if wanted_for_claim.contains(owner) {
                        matched_owners.insert(owner.clone(), doms.clone());
                    }
                }
                if matched_owners.is_empty() {
                    continue;
                }
                let inv = claim_inventories
                    .get_mut(claim.claim_name)
                    .expect("claim exists");
                for (owner, doms) in &matched_owners {
                    for dom in doms {
                        inv.push(LlvmInventoryRecord {
                            unit: part.unit.clone(),
                            emitted_symbol: fname.clone(),
                            owner_symbol: owner.clone(),
                            domain: dom.clone(),
                        });
                    }
                }
                claim_definitions
                    .get_mut(claim.claim_name)
                    .expect("claim exists")
                    .push(ObservedLlvmDefinition {
                        unit: part.unit.clone(),
                        symbol: fname.clone(),
                        owners: matched_owners,
                        body: body.clone(),
                        context: context.clone(),
                        body_sha256: sha256_bytes(body.as_bytes()),
                    });
            }
        }

        if !remaining.is_empty() {
            return Err(ExecError::RustM2(format!(
                "unresolved LLVM inline domains in `{}`: {:?}",
                part.unit, remaining
            )));
        }
        for name in &tracked {
            let alias_re = Regex::new(&format!(r"(?m)^@{}(?:\.|\s)", regex::escape(name)))
                .expect("valid regex");
            if alias_re.is_match(&ir) {
                return Err(ExecError::RustM2(format!(
                    "unsupported LLVM alias or split symbol `@{name}` in `{}`",
                    part.unit
                )));
            }
        }
    }

    Ok(RustLlvmPartitionObservation {
        claim_definitions,
        claim_inventories,
        partition_sha256s,
    })
}

/// Check pointer width/align and optional Rust buffer referent geometry against `DataLayout`.
fn check_layout_geometry(
    claim: &RustLlvmClaimInput,
    layout: &DataLayout,
) -> Result<Vec<(usize, usize)>, ExecError> {
    let mut checks = vec![
        (layout.pointer_width_bits() as usize, 64),
        (layout.pointer_align_bytes(), 8),
    ];
    if (claim.memory == RustMemoryKind::Buffer) != claim.buffer_geometry.is_some() {
        return Err(ExecError::RustM2(format!(
            "claim `{}`: missing or unexpected buffer referent geometry",
            claim.claim_name
        )));
    }
    if let Some(ref geom) = claim.buffer_geometry {
        let pairs = [
            (&geom.referent, "{ { ptr, i64 }, i64 }"),
            (&geom.ptr_len_field, "{ ptr, i64 }"),
            (&geom.cap_field, "i64"),
        ];
        for (obs, ty_str) in pairs {
            let parsed_ty = parse_llvm_type(ty_str)?;
            let data = compute_type_layout(&parsed_ty, layout, &BTreeMap::new())?;
            checks.push((obs.size, data.size_bytes));
            checks.push((obs.align, data.abi_align_bytes));
            if obs.offsets.len() != data.field_offsets.len() {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: field offset count mismatch for `{ty_str}`",
                    claim.claim_name
                )));
            }
            for (&o, &d) in obs.offsets.iter().zip(data.field_offsets.iter()) {
                checks.push((o, d));
            }
        }
    }
    for &(a, b) in &checks {
        if a != b {
            return Err(ExecError::RustM2(format!(
                "claim `{}`: LLVM layout mismatch ({a} != {b})",
                claim.claim_name
            )));
        }
    }
    Ok(checks)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SymPtr {
    allocation: String,
    offset: PtrOffset,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PtrOffset {
    Const(usize),
    Dynamic(Box<PreservationExpr>),
}

#[derive(Debug, Clone)]
enum SsaVal {
    Scalar { ty: String, expr: PreservationExpr },
    Ptr(SymPtr),
}

#[derive(Debug, Clone)]
enum BodyOp {
    Check(PreservationExpr),
    Assign {
        slot: usize,
        value: PreservationExpr,
    },
    Write(PreservationExpr),
    Fetch {
        offset: PreservationExpr,
        dest_slot: usize,
    },
    Deposit {
        offset: PreservationExpr,
        value: PreservationExpr,
    },
    Invoke {
        callee_index: usize,
        arg_slot: usize,
        arg_value: PreservationExpr,
        result_slot: usize,
        callee_program: PreservationProgram,
    },
}

/// Callback for resolving total unary `u64 -> u64` leaf calls inside standalone LLVM bodies.
pub type LeafResolver<'a> =
    &'a mut dyn FnMut(&str) -> Result<(usize, PreservationProgram), ExecError>;

/// Lower a standalone Rust post-optimization LLVM function to a `PreservationProgram`
/// (`llvm_body.py::Function`).
pub fn lower_rust_llvm_body(
    function: &LlvmFunction,
    module: &LlvmModule,
    claim: &RustLlvmClaimInput,
    checks: &mut Vec<(usize, usize)>,
    leaf_resolver: Option<LeafResolver<'_>>,
) -> Result<CheckedStandaloneLlvmBody, ExecError> {
    let layout = module
        .datalayout
        .as_ref()
        .ok_or_else(|| ExecError::RustM2("missing parsed DataLayout".to_string()))?;

    let mut blocks: BTreeMap<String, &[LlvmInstruction]> = BTreeMap::new();
    for b in &function.blocks {
        if blocks.insert(b.label.clone(), &b.instructions).is_some() {
            return Err(ExecError::RustM2(format!(
                "duplicate LLVM basic block `{}`",
                b.label
            )));
        }
    }
    if function.blocks.is_empty() {
        return Err(ExecError::RustM2("LLVM function has zero basic blocks".to_string()));
    }

    // 1. Validate ABI & build entry environment
    if claim.signature_types.is_empty() {
        return Err(ExecError::RustM2(
            "claim signature_types must contain at least the return type".to_string(),
        ));
    }
    let ret_bits = rust_scalar_bits(&claim.signature_types[0])?;
    let expected_ret_ty = format!("i{ret_bits}");

    let mut entry_slots: Vec<usize> = Vec::new();
    let mut expected_params: Vec<(String, SsaVal)> = Vec::new();
    let mut allocations: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut cell_ty: Option<String> = None;

    match claim.memory {
        RustMemoryKind::Buffer => {
            entry_slots = vec![SLOT_CAPACITY, SLOT_CELL, SLOT_BYTE, SLOT_FIRST_ARG];
            expected_params.push((
                "ptr".to_string(),
                SsaVal::Ptr(SymPtr {
                    allocation: "header".to_string(),
                    offset: PtrOffset::Const(0),
                }),
            ));
            expected_params.push((
                "i8".to_string(),
                SsaVal::Scalar {
                    ty: "i8".to_string(),
                    expr: PreservationExpr::Parameter {
                        slot: SLOT_FIRST_ARG,
                    },
                },
            ));
            allocations.insert("header".to_string(), (24, 8));
        }
        RustMemoryKind::Slice => {
            entry_slots = vec![SLOT_CAPACITY, SLOT_BYTE, SLOT_INDEX];
            expected_params.push((
                "ptr".to_string(),
                SsaVal::Ptr(SymPtr {
                    allocation: "bytes".to_string(),
                    offset: PtrOffset::Const(0),
                }),
            ));
            expected_params.push((
                "i64".to_string(),
                SsaVal::Scalar {
                    ty: "i64".to_string(),
                    expr: PreservationExpr::Parameter {
                        slot: SLOT_CAPACITY,
                    },
                },
            ));
            expected_params.push((
                "i64".to_string(),
                SsaVal::Scalar {
                    ty: "i64".to_string(),
                    expr: PreservationExpr::Parameter { slot: SLOT_INDEX },
                },
            ));
        }
        RustMemoryKind::None | RustMemoryKind::MutCell => {
            for (idx, arg_ty) in claim.signature_types[1..].iter().enumerate() {
                let slot = SLOT_FIRST_ARG + idx;
                if let Some(inner) = arg_ty.strip_prefix("&mut ") {
                    let bits = rust_scalar_bits(inner)?;
                    let llvm_ty = format!("i{bits}");
                    let parsed = parse_llvm_type(&llvm_ty)?;
                    let tl = compute_type_layout(&parsed, layout, &BTreeMap::new())?;
                    allocations.insert("cell".to_string(), (tl.size_bytes, tl.abi_align_bytes));
                    cell_ty = Some(llvm_ty);
                    entry_slots.push(SLOT_CELL);
                    expected_params.push((
                        "ptr".to_string(),
                        SsaVal::Ptr(SymPtr {
                            allocation: "cell".to_string(),
                            offset: PtrOffset::Const(0),
                        }),
                    ));
                } else {
                    let bits = rust_scalar_bits(arg_ty)?;
                    let llvm_ty = format!("i{bits}");
                    entry_slots.push(slot);
                    expected_params.push((
                        llvm_ty.clone(),
                        SsaVal::Scalar {
                            ty: llvm_ty,
                            expr: PreservationExpr::Parameter { slot },
                        },
                    ));
                }
            }
        }
    }

    if function.calling_conv != "ccc"
        || function.is_variadic
        || function.personality.is_some()
        || function.return_type.format() != expected_ret_ty
        || !function.unsupported_types.is_empty()
    {
        return Err(ExecError::RustM2(format!(
            "unsupported LLVM calling convention, signature, or linkage: {}",
            function.raw_header
        )));
    }
    if function.params.len() != expected_params.len() {
        return Err(ExecError::RustM2(format!(
            "LLVM ABI parameter count mismatch: got {}, expected {}",
            function.params.len(),
            expected_params.len()
        )));
    }

    let mut init_values: BTreeMap<String, SsaVal> = BTreeMap::new();
    let mut guards: Vec<PreservationExpr> = Vec::new();
    let mut result_ranges: Vec<String> = Vec::new();

    for ((exp_ty, val), param) in expected_params.into_iter().zip(function.params.iter()) {
        if param.ty.format() != exp_ty || init_values.contains_key(&param.name) {
            return Err(ExecError::RustM2(format!(
                "LLVM ABI argument type or identity mismatch on `{}`",
                param.name
            )));
        }
        for attr in &param.attrs {
            if attr.name == "noundef" {
                continue;
            }
            if exp_ty == "ptr" {
                let alloc_name = match &val {
                    SsaVal::Ptr(p) => p.allocation.as_str(),
                    _ => unreachable!(),
                };
                let (size, align) = allocations.get(alloc_name).copied().unwrap_or((0, 1));
                if matches!(attr.name.as_str(), "noalias" | "nofree" | "nonnull")
                    || (attr.name == "readonly" && alloc_name == "bytes")
                    || (attr.name == "captures" && attr.value.as_deref() == Some("none"))
                {
                    continue;
                }
                if attr.name == "align" {
                    let a = attr
                        .value
                        .as_deref()
                        .and_then(|v| v.parse::<usize>().ok())
                        .ok_or_else(|| ExecError::RustM2("invalid align attr".to_string()))?;
                    if a != align {
                        return Err(ExecError::RustM2(format!(
                            "LLVM param align mismatch: {a} != {align}"
                        )));
                    }
                    checks.push((a, align));
                    continue;
                }
                if attr.name == "dereferenceable" && size > 0 {
                    let d = attr
                        .value
                        .as_deref()
                        .and_then(|v| v.parse::<usize>().ok())
                        .ok_or_else(|| {
                            ExecError::RustM2("invalid dereferenceable attr".to_string())
                        })?;
                    if d != size {
                        return Err(ExecError::RustM2(format!(
                            "LLVM param dereferenceable mismatch: {d} != {size}"
                        )));
                    }
                    checks.push((d, size));
                    continue;
                }
            } else if attr.name == "range" {
                if let (Some(ref bounds), SsaVal::Scalar { expr, .. }) = (&attr.value, &val) {
                    guards.push(parse_llvm_range(&exp_ty, expr.clone(), bounds)?);
                    continue;
                }
            }
            return Err(ExecError::RustM2(format!(
                "unsupported LLVM parameter attribute `{}` ({:?})",
                attr.name, attr.value
            )));
        }
        init_values.insert(param.name.clone(), val);
    }

    for attr in &function.return_attrs {
        if attr.name == "range" {
            if let Some(ref b) = attr.value {
                result_ranges.push(b.clone());
                continue;
            }
        } else if attr.name == "noundef" || (attr.name == "zeroext" && expected_ret_ty == "i1") {
            continue;
        }
        return Err(ExecError::RustM2(format!(
            "unsupported LLVM return attribute `{}`",
            attr.name
        )));
    }
    if function.has_return_attr("zeroext") != (expected_ret_ty == "i1") {
        return Err(ExecError::RustM2("wrong LLVM bool return ABI (zeroext)".to_string()));
    }

    // Validate safe attribute groups
    let mut safe_attrs: BTreeSet<&str> = [
        "nonlazybind",
        "uwtable",
        "mustprogress",
        "nofree",
        "norecurse",
        "nosync",
        "nounwind",
        "willreturn",
        "noinline",
        "\"probe-stack\"=\"inline-asm\"",
        "\"target-cpu\"=\"x86-64\"",
    ]
    .into_iter()
    .collect();
    match claim.memory {
        RustMemoryKind::Buffer => {
            safe_attrs.insert(
                "memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none)",
            );
        }
        RustMemoryKind::Slice => {
            safe_attrs.insert("memory(argmem: read)");
        }
        RustMemoryKind::MutCell => {
            safe_attrs.insert("memory(argmem: readwrite)");
        }
        RustMemoryKind::None => {
            safe_attrs.insert("memory(none)");
        }
    }
    for group_ref in &function.attr_group_refs {
        if let Some(attrs) = module.attribute_groups.get(group_ref) {
            for a in attrs {
                if !safe_attrs.contains(a.as_str()) {
                    return Err(ExecError::RustM2(format!(
                        "unsupported LLVM function attribute `{a}` in `{group_ref}`"
                    )));
                }
            }
        }
    }

    struct Walker<'a, 'b> {
        module: &'a LlvmModule,
        layout: &'a DataLayout,
        claim: &'a RustLlvmClaimInput,
        blocks: BTreeMap<String, &'a [LlvmInstruction]>,
        allocations: BTreeMap<String, (usize, usize)>,
        cell_ty: Option<String>,
        expected_ret_ty: String,
        result_ranges: Vec<String>,
        checks: &'a mut Vec<(usize, usize)>,
        visited: BTreeSet<String>,
        called_leaves: BTreeSet<String>,
        budget: usize,
        serial: usize,
        leaf_resolver: Option<LeafResolver<'b>>,
    }

    impl<'a, 'b> Walker<'a, 'b> {
        fn walk(
            &mut self,
            label: &str,
            path: &[String],
            values: &BTreeMap<String, SsaVal>,
            stack: &BTreeMap<(String, usize), (String, usize, PreservationExpr)>,
        ) -> Result<PreservationProgram, ExecError> {
            if self.budget == 0 || path.iter().any(|p| p == label) {
                return Err(ExecError::RustM2(format!(
                    "cyclic LLVM CFG or path budget exceeded at `{label}`"
                )));
            }
            self.budget -= 1;
            self.visited.insert(label.to_string());
            let instructions = *self.blocks.get(label).ok_or_else(|| {
                ExecError::RustM2(format!("unknown LLVM basic block `{label}`"))
            })?;
            if instructions.is_empty() {
                return Err(ExecError::RustM2(format!(
                    "empty LLVM basic block `{label}`"
                )));
            }

            let mut env = values.clone();
            let mut stack = stack.clone();
            let mut ops: Vec<BodyOp> = Vec::new();
            let mut final_body: Option<PreservationProgram> = None;

            let dbg_declare_re =
                Regex::new(r"^#dbg_declare\(ptr %[^,]+, !\d+, !DIExpression\(\), !\d+\)$")
                    .expect("valid regex");
            let bad_tok_re = Regex::new(r"\b(?:undef|poison|addrspace)\b").expect("valid regex");
            let panic_re = Regex::new(
                r"^_R\w+4core9panicking(?:18panic_bounds_check|11panic_const24panic_const_add_overflow)$",
            )
            .expect("valid regex");

            for (pos, inst) in instructions.iter().enumerate() {
                let op = inst.opcode.as_str();
                if op == "unknown" && dbg_declare_re.is_match(inst.raw.trim()) {
                    continue;
                }
                let flag_set: BTreeSet<&str> = inst.flags.iter().map(|s| s.as_str()).collect();
                if bad_tok_re.is_match(&inst.raw) || flag_set.len() != inst.flags.len() {
                    return Err(ExecError::RustM2(format!(
                        "invalid LLVM operand or duplicate flag: {}",
                        inst.raw
                    )));
                }
                for (mkey, mref) in &inst.metadata {
                    if mkey == "!dbg" {
                        continue;
                    }
                    let empty_ok = self
                        .module
                        .metadata_nodes
                        .get(mref)
                        .is_some_and(|v| v == "!{}");
                    let is_ptr_load = matches!(
                        &inst.operands,
                        InstOperands::Load { ty, .. } if ty == "ptr"
                    );
                    if op != "load"
                        || !matches!(mkey.as_str(), "!nonnull" | "!noundef")
                        || !empty_ok
                        || (mkey == "!nonnull" && !is_ptr_load)
                    {
                        return Err(ExecError::RustM2(format!(
                            "unsupported LLVM metadata `{mkey}` on `{}`",
                            inst.raw
                        )));
                    }
                }
                if !flag_set.is_empty()
                    && !matches!(op, "add" | "getelementptr" | "trunc" | "call")
                {
                    return Err(ExecError::RustM2(format!(
                        "unsupported LLVM flags on `{}`",
                        inst.raw
                    )));
                }
                let is_last = pos + 1 == instructions.len();
                let is_term = matches!(op, "br" | "ret" | "unreachable");
                if is_last != is_term {
                    return Err(ExecError::RustM2(format!(
                        "malformed or unsupported LLVM terminator: {}",
                        inst.raw
                    )));
                }

                match &inst.operands {
                    InstOperands::Alloca { ty, count, align } => {
                        let valid_arr = matches!(
                            ty.as_str(),
                            "[1 x i8]" | "[2 x i8]" | "[4 x i8]" | "[8 x i8]" | "[16 x i8]"
                        );
                        let al = align.unwrap_or(0);
                        if !valid_arr || count.is_some() || !matches!(al, 1 | 2 | 4 | 8 | 16) {
                            return Err(ExecError::RustM2(format!(
                                "unsupported LLVM stack allocation: {}",
                                inst.raw
                            )));
                        }
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("alloca missing destination".to_string())
                        })?;
                        if env.contains_key(&dest) {
                            return Err(ExecError::RustM2(format!(
                                "duplicate LLVM definition `{dest}`"
                            )));
                        }
                        let parsed = parse_llvm_type(ty)?;
                        let tl = compute_type_layout(&parsed, self.layout, &BTreeMap::new())?;
                        self.allocations.insert(dest.clone(), (tl.size_bytes, al));
                        env.insert(
                            dest.clone(),
                            SsaVal::Ptr(SymPtr {
                                allocation: dest,
                                offset: PtrOffset::Const(0),
                            }),
                        );
                    }
                    InstOperands::Load {
                        ty,
                        ptr_type,
                        ptr,
                        align,
                        ordering,
                        ..
                    } => {
                        if ptr_type != "ptr" || ordering.is_some() {
                            return Err(ExecError::RustM2(format!(
                                "unsupported LLVM load: {}",
                                inst.raw
                            )));
                        }
                        let al = align.ok_or_else(|| {
                            ExecError::RustM2("LLVM load missing alignment".to_string())
                        })?;
                        let sym_ptr = Self::eval_ptr(&env, ptr)?;
                        let loaded =
                            self.access_memory(&sym_ptr, ty, al, &mut stack, &mut ops, None)?;
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("load missing destination".to_string())
                        })?;
                        self.bind_val(&mut env, &mut ops, dest, ty, loaded)?;
                    }
                    InstOperands::Store {
                        value_type,
                        value,
                        ptr_type,
                        ptr,
                        align,
                        ordering,
                        ..
                    } => {
                        if ptr_type != "ptr" || ordering.is_some() {
                            return Err(ExecError::RustM2(format!(
                                "unsupported LLVM store: {}",
                                inst.raw
                            )));
                        }
                        let al = align.ok_or_else(|| {
                            ExecError::RustM2("LLVM store missing alignment".to_string())
                        })?;
                        let sym_ptr = Self::eval_ptr(&env, ptr)?;
                        let val_expr = Self::eval_scalar(&env, value_type, value)?;
                        self.access_memory(
                            &sym_ptr,
                            value_type,
                            al,
                            &mut stack,
                            &mut ops,
                            Some(val_expr),
                        )?;
                    }
                    InstOperands::Gep {
                        base_type,
                        ptr_type,
                        ptr,
                        indices,
                    } => {
                        let valid_flags = flag_set.contains("inbounds")
                            && flag_set.iter().all(|f| matches!(*f, "inbounds" | "nuw"));
                        if base_type != "i8"
                            || ptr_type != "ptr"
                            || indices.len() != 1
                            || indices[0].ty != "i64"
                            || !valid_flags
                        {
                            return Err(ExecError::RustM2(format!(
                                "unsupported LLVM GEP: {}",
                                inst.raw
                            )));
                        }
                        let base = Self::eval_ptr(&env, ptr)?;
                        let idx_expr = Self::eval_scalar(&env, "i64", &indices[0].value)?;
                        let next_ptr = self.eval_gep(&base, idx_expr, &mut ops)?;
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("GEP missing destination".to_string())
                        })?;
                        if env.contains_key(&dest) {
                            return Err(ExecError::RustM2(format!(
                                "duplicate LLVM definition `{dest}`"
                            )));
                        }
                        env.insert(dest, SsaVal::Ptr(next_ptr));
                    }
                    InstOperands::BinOp { ty, lhs, rhs } => {
                        let left = Self::eval_scalar(&env, ty, lhs)?;
                        let right = Self::eval_scalar(&env, ty, rhs)?;
                        let bits = llvm_int_bits(ty)?;
                        let res = match op {
                            "add" => {
                                if !flag_set.iter().all(|f| matches!(*f, "nuw" | "nsw")) {
                                    return Err(ExecError::RustM2(format!(
                                        "unsupported LLVM add flag: {}",
                                        inst.raw
                                    )));
                                }
                                if flag_set.contains("nsw") {
                                    ops.push(BodyOp::Check(PreservationExpr::SignedAddOk {
                                        modulus_bits: bits,
                                        lhs: Box::new(left.clone()),
                                        rhs: Box::new(right.clone()),
                                    }));
                                }
                                if flag_set.contains("nuw") {
                                    ops.push(BodyOp::Check(PreservationExpr::FitsAdd {
                                        modulus_bits: bits,
                                        lhs: Box::new(left.clone()),
                                        rhs: Box::new(right.clone()),
                                    }));
                                }
                                PreservationExpr::Add {
                                    modulus_bits: bits,
                                    lhs: Box::new(left),
                                    rhs: Box::new(right),
                                }
                            }
                            "or" if flag_set.is_empty() => PreservationExpr::UnionBits {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            "and" if flag_set.is_empty() => PreservationExpr::Mask {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            "xor" if flag_set.is_empty() => PreservationExpr::XorBits {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            _ => {
                                return Err(ExecError::RustM2(format!(
                                    "unsupported LLVM binary opcode `{op}`: {}",
                                    inst.raw
                                )));
                            }
                        };
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("binop missing destination".to_string())
                        })?;
                        self.bind_scalar(&mut env, &mut ops, dest, ty, res)?;
                    }
                    InstOperands::ICmp {
                        predicate,
                        ty,
                        lhs,
                        rhs,
                    } => {
                        let left = Self::eval_scalar(&env, ty, lhs)?;
                        let right = Self::eval_scalar(&env, ty, rhs)?;
                        let cmp_expr = match predicate.as_str() {
                            "eq" => PreservationExpr::Equal {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            "ult" => PreservationExpr::Less {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            "ule" => PreservationExpr::LessEqual {
                                lhs: Box::new(left),
                                rhs: Box::new(right),
                            },
                            other => {
                                return Err(ExecError::RustM2(format!(
                                    "unsupported LLVM icmp predicate `{other}`"
                                )));
                            }
                        };
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("icmp missing destination".to_string())
                        })?;
                        self.bind_scalar(&mut env, &mut ops, dest, "i1", cmp_expr)?;
                    }
                    InstOperands::Cast {
                        src_type,
                        value,
                        dst_type,
                    } => {
                        let src_bits = llvm_int_bits(src_type)?;
                        let dst_bits = llvm_int_bits(dst_type)?;
                        if !flag_set.iter().all(|f| *f == "nuw")
                            || (op == "trunc") != (src_bits > dst_bits)
                            || src_bits == dst_bits
                        {
                            return Err(ExecError::RustM2(format!(
                                "invalid LLVM cast or overflow flag: {}",
                                inst.raw
                            )));
                        }
                        let x = Self::eval_scalar(&env, src_type, value)?;
                        if flag_set.contains("nuw") && dst_bits < 128 {
                            ops.push(BodyOp::Check(PreservationExpr::Less {
                                lhs: Box::new(x.clone()),
                                rhs: Box::new(PreservationExpr::Literal {
                                    value: 1u128 << dst_bits,
                                }),
                            }));
                        }
                        let res = if op == "sext" {
                            PreservationExpr::Extend {
                                src_bits,
                                dst_bits,
                                value: Box::new(x),
                            }
                        } else {
                            PreservationExpr::Convert {
                                modulus_bits: dst_bits,
                                value: Box::new(x),
                            }
                        };
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("cast missing destination".to_string())
                        })?;
                        self.bind_scalar(&mut env, &mut ops, dest, dst_type, res)?;
                    }
                    InstOperands::Phi { ty, incoming } => {
                        let prev = path.last().ok_or_else(|| {
                            ExecError::RustM2("PHI in entry block without predecessor".to_string())
                        })?;
                        let matching: Vec<&str> = incoming
                            .iter()
                            .filter(|inc| &inc.block == prev)
                            .map(|inc| inc.value.as_str())
                            .collect();
                        if matching.len() != 1 {
                            return Err(ExecError::RustM2(format!(
                                "ambiguous or missing PHI incoming edge from `{prev}`"
                            )));
                        }
                        let val = Self::eval_scalar(&env, ty, matching[0])?;
                        let dest = inst.dest.clone().ok_or_else(|| {
                            ExecError::RustM2("phi missing destination".to_string())
                        })?;
                        self.bind_scalar(&mut env, &mut ops, dest, ty, val)?;
                    }
                    InstOperands::Call {
                        ret_type,
                        callee,
                        is_indirect,
                        is_inline_asm,
                        args,
                        has_operand_bundle,
                    } => {
                        if *is_indirect || *is_inline_asm || *has_operand_bundle {
                            return Err(ExecError::RustM2(format!(
                                "unsupported indirect, inline-asm, or operand-bundle call: {}",
                                inst.raw
                            )));
                        }
                        if callee == "llvm.umax.i64"
                            && flag_set.iter().all(|f| *f == "tail")
                            && ret_type == "i64"
                            && args.len() == 2
                            && args.iter().all(|a| a.starts_with("i64 "))
                        {
                            let x = Self::eval_scalar(&env, "i64", args[0][4..].trim())?;
                            let y = Self::eval_scalar(&env, "i64", args[1][4..].trim())?;
                            let expr = PreservationExpr::Select {
                                cond: Box::new(PreservationExpr::Less {
                                    lhs: Box::new(x.clone()),
                                    rhs: Box::new(y.clone()),
                                }),
                                tval: Box::new(y),
                                fval: Box::new(x),
                            };
                            let dest = inst.dest.clone().ok_or_else(|| {
                                ExecError::RustM2("umax call missing dest".to_string())
                            })?;
                            self.bind_scalar(&mut env, &mut ops, dest, "i64", expr)?;
                        } else if panic_re.is_match(callee)
                            && pos + 2 == instructions.len()
                            && instructions[pos + 1].opcode == "unreachable"
                        {
                            // Dead panic path: trailing `unreachable` maps to `Invalid`.
                        } else if flag_set.is_empty()
                            && !callee.starts_with("llvm.")
                            && ret_type == "i64"
                            && args.len() == 1
                            && args[0].starts_with("i64 ")
                        {
                            let resolver = self.leaf_resolver.as_mut().ok_or_else(|| {
                                ExecError::RustM2(format!(
                                    "unexpected external LLVM call `{callee}` without leaf resolver"
                                ))
                            })?;
                            let (callee_index, callee_program) = resolver(callee)?;
                            let arg_val = Self::eval_scalar(&env, "i64", args[0][4..].trim())?;
                            self.serial += 1;
                            let res_slot = self.serial;
                            ops.push(BodyOp::Invoke {
                                callee_index,
                                arg_slot: SLOT_FIRST_ARG,
                                arg_value: arg_val,
                                result_slot: res_slot,
                                callee_program,
                            });
                            self.called_leaves.insert(callee.clone());
                            let dest = inst.dest.clone().ok_or_else(|| {
                                ExecError::RustM2("leaf call missing dest".to_string())
                            })?;
                            self.bind_scalar(
                                &mut env,
                                &mut ops,
                                dest,
                                "i64",
                                PreservationExpr::Parameter { slot: res_slot },
                            )?;
                        } else {
                            return Err(ExecError::RustM2(format!(
                                "unsupported LLVM intrinsic or call: {}",
                                inst.raw
                            )));
                        }
                    }
                    InstOperands::Ret { ty, value } => {
                        let rty = ty.as_deref().unwrap_or("void");
                        if rty != self.expected_ret_ty {
                            return Err(ExecError::RustM2(format!(
                                "LLVM return type mismatch: got `{rty}`, expected `{}`",
                                self.expected_ret_ty
                            )));
                        }
                        let rtok = value.as_deref().ok_or_else(|| {
                            ExecError::RustM2("missing return value".to_string())
                        })?;
                        let val = Self::eval_scalar(&env, rty, rtok)?;
                        for bounds in &self.result_ranges {
                            ops.push(BodyOp::Check(parse_llvm_range(rty, val.clone(), bounds)?));
                        }
                        final_body = Some(PreservationProgram::MirExit {
                            status: 0,
                            value: val,
                        });
                    }
                    InstOperands::Unreachable => {
                        final_body = Some(PreservationProgram::Invalid);
                    }
                    InstOperands::BrUncond { target } => {
                        let mut next_path = path.to_vec();
                        next_path.push(label.to_string());
                        final_body = Some(self.walk(target, &next_path, &env, &stack)?);
                    }
                    InstOperands::BrCond {
                        condition,
                        true_target,
                        false_target,
                    } => {
                        let cond = Self::eval_scalar(&env, "i1", condition)?;
                        let mut next_path = path.to_vec();
                        next_path.push(label.to_string());
                        let tbranch = self.walk(true_target, &next_path, &env, &stack)?;
                        let fbranch = self.walk(false_target, &next_path, &env, &stack)?;
                        final_body = Some(PreservationProgram::Choose {
                            condition: cond,
                            then_branch: Box::new(tbranch),
                            else_branch: Box::new(fbranch),
                        });
                    }
                    _ => {
                        return Err(ExecError::RustM2(format!(
                            "unsupported LLVM instruction: {}",
                            inst.raw
                        )));
                    }
                }
            }

            let mut body = final_body.ok_or_else(|| {
                ExecError::RustM2(format!("LLVM basic block `{label}` missing terminator"))
            })?;
            for item in ops.into_iter().rev() {
                body = match item {
                    BodyOp::Check(cond) => PreservationProgram::guarded(cond, body),
                    BodyOp::Assign { slot, value } => PreservationProgram::Assign {
                        slot,
                        value,
                        next: Box::new(body),
                    },
                    BodyOp::Write(value) => PreservationProgram::Write {
                        value,
                        next: Box::new(body),
                    },
                    BodyOp::Fetch { offset, dest_slot } => PreservationProgram::Fetch {
                        offset,
                        dest_slot,
                        next: Box::new(body),
                    },
                    BodyOp::Deposit { offset, value } => PreservationProgram::Deposit {
                        offset,
                        value,
                        next: Box::new(body),
                    },
                    BodyOp::Invoke {
                        callee_index,
                        arg_slot,
                        arg_value,
                        result_slot,
                        callee_program,
                    } => PreservationProgram::Invoke {
                        callee_index,
                        arg_slot,
                        arg_value,
                        result_slot,
                        callee_program: Box::new(callee_program),
                        next: Box::new(body),
                    },
                };
            }
            Ok(body)
        }

        fn eval_scalar(
            env: &BTreeMap<String, SsaVal>,
            ty: &str,
            token: &str,
        ) -> Result<PreservationExpr, ExecError> {
            if token.starts_with('%') {
                match env.get(token) {
                    Some(SsaVal::Scalar { ty: actual, expr }) if actual == ty => Ok(expr.clone()),
                    Some(_) => Err(ExecError::RustM2(format!(
                        "LLVM SSA type mismatch on `{token}` (expected `{ty}`)"
                    ))),
                    None => Err(ExecError::RustM2(format!(
                        "undefined LLVM SSA value `{token}`"
                    ))),
                }
            } else {
                let bits = llvm_int_bits(ty)?;
                Ok(PreservationExpr::Literal {
                    value: parse_llvm_constant(token, bits)?,
                })
            }
        }

        fn eval_ptr(env: &BTreeMap<String, SsaVal>, token: &str) -> Result<SymPtr, ExecError> {
            match env.get(token) {
                Some(SsaVal::Ptr(p)) => Ok(p.clone()),
                _ => Err(ExecError::RustM2(format!(
                    "expected pointer SSA value for `{token}`"
                ))),
            }
        }

        fn bind_scalar(
            &mut self,
            env: &mut BTreeMap<String, SsaVal>,
            ops: &mut Vec<BodyOp>,
            dest: String,
            ty: &str,
            value: PreservationExpr,
        ) -> Result<(), ExecError> {
            if env.contains_key(&dest) {
                return Err(ExecError::RustM2(format!(
                    "duplicate LLVM definition `{dest}`"
                )));
            }
            let _ = llvm_int_bits(ty)?;
            self.serial += 1;
            let slot = self.serial;
            ops.push(BodyOp::Assign { slot, value });
            env.insert(
                dest,
                SsaVal::Scalar {
                    ty: ty.to_string(),
                    expr: PreservationExpr::Parameter { slot },
                },
            );
            Ok(())
        }

        fn bind_val(
            &mut self,
            env: &mut BTreeMap<String, SsaVal>,
            ops: &mut Vec<BodyOp>,
            dest: String,
            ty: &str,
            val: SsaVal,
        ) -> Result<(), ExecError> {
            match val {
                SsaVal::Ptr(p) => {
                    if env.contains_key(&dest) {
                        return Err(ExecError::RustM2(format!(
                            "duplicate LLVM definition `{dest}`"
                        )));
                    }
                    env.insert(dest, SsaVal::Ptr(p));
                    Ok(())
                }
                SsaVal::Scalar { expr, .. } => self.bind_scalar(env, ops, dest, ty, expr),
            }
        }

        fn eval_gep(
            &self,
            base: &SymPtr,
            index: PreservationExpr,
            ops: &mut Vec<BodyOp>,
        ) -> Result<SymPtr, ExecError> {
            if !matches!(base.offset, PtrOffset::Const(0)) {
                return Err(ExecError::RustM2(
                    "nested LLVM pointer arithmetic".to_string(),
                ));
            }
            if base.allocation == "bytes" {
                ops.push(BodyOp::Check(PreservationExpr::Less {
                    lhs: Box::new(index.clone()),
                    rhs: Box::new(PreservationExpr::Parameter {
                        slot: SLOT_CAPACITY,
                    }),
                }));
                return Ok(SymPtr {
                    allocation: "bytes".to_string(),
                    offset: PtrOffset::Dynamic(Box::new(index)),
                });
            }
            let (size, _) = *self.allocations.get(&base.allocation).ok_or_else(|| {
                ExecError::RustM2(format!("unknown allocation `{}`", base.allocation))
            })?;
            match index {
                PreservationExpr::Literal { value } if (value as usize) < size => Ok(SymPtr {
                    allocation: base.allocation.clone(),
                    offset: PtrOffset::Const(value as usize),
                }),
                _ => Err(ExecError::RustM2(
                    "out-of-range LLVM field address".to_string(),
                )),
            }
        }

        fn access_memory(
            &mut self,
            ptr: &SymPtr,
            ty: &str,
            alignment: usize,
            stack: &mut BTreeMap<(String, usize), (String, usize, PreservationExpr)>,
            ops: &mut Vec<BodyOp>,
            store: Option<PreservationExpr>,
        ) -> Result<SsaVal, ExecError> {
            let parsed = parse_llvm_type(ty)?;
            let tl = compute_type_layout(&parsed, self.layout, &BTreeMap::new())?;
            let n = tl.size_bytes;

            if ptr.allocation == "bytes" {
                let offset_expr = match &ptr.offset {
                    PtrOffset::Dynamic(e) => (**e).clone(),
                    PtrOffset::Const(_) => {
                        return Err(ExecError::RustM2(
                            "invalid LLVM byte access at unindexed base".to_string(),
                        ));
                    }
                };
                if ty != "i8" {
                    return Err(ExecError::RustM2(
                        "invalid LLVM byte access width (must be i8)".to_string(),
                    ));
                }
                if alignment != 1 {
                    return Err(ExecError::RustM2(format!(
                        "invalid byte alignment {alignment} (expected 1)"
                    )));
                }
                self.checks.push((alignment, 1));
                if let Some(val) = store {
                    if self.claim.memory != RustMemoryKind::Buffer {
                        return Err(ExecError::RustM2(
                            "store to read-only slice".to_string(),
                        ));
                    }
                    ops.push(BodyOp::Deposit {
                        offset: offset_expr,
                        value: val,
                    });
                    return Ok(SsaVal::Scalar {
                        ty: "i8".to_string(),
                        expr: PreservationExpr::Literal { value: 0 },
                    });
                } else {
                    self.serial += 1;
                    let slot = self.serial;
                    ops.push(BodyOp::Fetch {
                        offset: offset_expr,
                        dest_slot: slot,
                    });
                    return Ok(SsaVal::Scalar {
                        ty: "i8".to_string(),
                        expr: PreservationExpr::Parameter { slot },
                    });
                }
            }

            let offset = match ptr.offset {
                PtrOffset::Const(o) => o,
                PtrOffset::Dynamic(_) => {
                    return Err(ExecError::RustM2(
                        "dynamic offset on non-bytes allocation".to_string(),
                    ));
                }
            };
            let (size, align) = *self.allocations.get(&ptr.allocation).ok_or_else(|| {
                ExecError::RustM2(format!("unknown allocation `{}`", ptr.allocation))
            })?;
            if offset + n > size || offset % tl.abi_align_bytes != 0 {
                return Err(ExecError::RustM2(
                    "LLVM field width or offset outside allocation".to_string(),
                ));
            }
            let expected_align = align.min(tl.abi_align_bytes);
            if alignment != expected_align {
                return Err(ExecError::RustM2(format!(
                    "LLVM alignment mismatch: {alignment} != {expected_align}"
                )));
            }
            self.checks.push((alignment, expected_align));

            if ptr.allocation == "cell" || ptr.allocation == "header" {
                if ptr.allocation == "header" && store.is_none() {
                    if offset == 0 && ty == "ptr" {
                        return Ok(SsaVal::Ptr(SymPtr {
                            allocation: "bytes".to_string(),
                            offset: PtrOffset::Const(0),
                        }));
                    }
                    if offset == 8 && ty == "i64" {
                        return Ok(SsaVal::Scalar {
                            ty: "i64".to_string(),
                            expr: PreservationExpr::Parameter {
                                slot: SLOT_CAPACITY,
                            },
                        });
                    }
                }
                let valid_slot = (ptr.allocation == "header" && offset == 16 && ty == "i64")
                    || (ptr.allocation == "cell"
                        && offset == 0
                        && self.cell_ty.as_deref() == Some(ty));
                if !valid_slot {
                    return Err(ExecError::RustM2(format!(
                        "invalid LLVM buffer/cell field offset {offset} or type `{ty}`"
                    )));
                }
                if let Some(val) = store {
                    ops.push(BodyOp::Write(val));
                    return Ok(SsaVal::Scalar {
                        ty: ty.to_string(),
                        expr: PreservationExpr::Literal { value: 0 },
                    });
                }
                return Ok(SsaVal::Scalar {
                    ty: ty.to_string(),
                    expr: PreservationExpr::Parameter { slot: SLOT_CELL },
                });
            }

            // Private stack slot (homogeneous non-overlapping)
            let key = (ptr.allocation.clone(), offset);
            if let Some(val) = store {
                for ((other_alloc, other_off), (other_ty, other_w, _)) in stack.iter() {
                    if other_alloc == &ptr.allocation
                        && offset < other_off + other_w
                        && *other_off < offset + n
                        && (*other_off != offset || other_ty != ty)
                    {
                        return Err(ExecError::RustM2(
                            "overlapping or type-punned LLVM stack slots".to_string(),
                        ));
                    }
                }
                stack.insert(key, (ty.to_string(), n, val));
                Ok(SsaVal::Scalar {
                    ty: ty.to_string(),
                    expr: PreservationExpr::Literal { value: 0 },
                })
            } else {
                let (actual_ty, _, val) = stack.get(&key).ok_or_else(|| {
                    ExecError::RustM2("uninitialized LLVM stack read".to_string())
                })?;
                if actual_ty != ty {
                    return Err(ExecError::RustM2(
                        "differently typed LLVM stack read".to_string(),
                    ));
                }
                Ok(SsaVal::Scalar {
                    ty: ty.to_string(),
                    expr: val.clone(),
                })
            }
        }
    }

    let mut walker = Walker {
        module,
        layout,
        claim,
        blocks,
        allocations,
        cell_ty,
        expected_ret_ty,
        result_ranges,
        checks,
        visited: BTreeSet::new(),
        called_leaves: BTreeSet::new(),
        budget: 4096,
        serial: 99,
        leaf_resolver,
    };

    let mut body = walker.walk(
        &function.blocks[0].label,
        &[],
        &init_values,
        &BTreeMap::new(),
    )?;
    if walker.visited.len() != walker.blocks.len() {
        return Err(ExecError::RustM2(
            "unaccounted LLVM basic block".to_string(),
        ));
    }
    for guard in guards {
        body = PreservationProgram::guarded(guard, body);
    }
    if claim.memory == RustMemoryKind::Buffer {
        body = PreservationProgram::Assign {
            slot: SLOT_INDEX,
            value: PreservationExpr::Parameter { slot: SLOT_CELL },
            next: Box::new(body),
        };
    }

    let program_sha256 = canonical_json_sha256(&body)?;
    Ok(CheckedStandaloneLlvmBody {
        unit: module.source_filename.clone().unwrap_or_default(),
        symbol: function.name.clone(),
        entry_slots,
        program: body,
        program_sha256,
        basic_block_count: function.blocks.len(),
        called_leaves: walker.called_leaves.into_iter().collect(),
    })
}

fn contains_ssa_token(line: &str, name: &str) -> bool {
    let bytes = line.as_bytes();
    let needle = name.as_bytes();
    if needle.is_empty() || needle.len() > bytes.len() {
        return false;
    }
    let mut start = 0usize;
    while let Some(pos) = line[start..].find(name) {
        let abs = start + pos;
        let after = abs + needle.len();
        let boundary_ok = match bytes.get(after) {
            None => true,
            Some(&b) => !(b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
        };
        if boundary_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn ssa_uses<'a>(lines: &'a [String], name: &str) -> Vec<&'a str> {
    let def_prefix = format!("{name} = ");
    lines
        .iter()
        .filter(|l| !l.starts_with(&def_prefix) && contains_ssa_token(l, name))
        .map(|s| s.as_str())
        .collect()
}

fn parse_single_instruction(line: &str) -> Result<LlvmInstruction, ExecError> {
    let wrapped = format!(
        "target datalayout = \"{RUST_X86_64_LINUX_DATALAYOUT}\"\n\
         target triple = \"{REQUIRED_TARGET_TRIPLE}\"\n\
         define void @__inline_helper() {{\nentry:\n  {line}\n  ret void\n}}\n"
    );
    let m = parse_llvm_ir(&wrapped)?;
    let f = m
        .functions
        .get("__inline_helper")
        .ok_or_else(|| ExecError::RustM2("internal inline parse error".to_string()))?;
    f.blocks
        .first()
        .and_then(|b| b.instructions.first())
        .cloned()
        .ok_or_else(|| ExecError::RustM2(format!("failed to parse inline IR line `{line}`")))
}

fn check_fallthrough_inline(
    site: &RustInlineSiteRef,
    site_index: usize,
    unit: &str,
    enclosing_symbol: &str,
    lines: &[String],
    expected_count: usize,
) -> Result<Vec<CheckedInlineLlvmRegion>, ExecError> {
    let shl_re = Regex::new(&format!(
        r"^%_{}(?:\.i\d*)? = shl i64 (%_{}(?:\.i\d*)?), %\S+$",
        site.anchor_local, site.output_local
    ))
    .expect("valid regex");
    let mut found = Vec::new();

    for (i, line) in lines.iter().enumerate() {
        if !shl_re.is_match(line) {
            continue;
        }
        if i < 4 {
            return Err(ExecError::RustM2(
                "missing preceding instructions inside inline shift region".to_string(),
            ));
        }
        let op = parse_single_instruction(&lines[i - 3])?;
        let mask = parse_single_instruction(&lines[i - 2])?;
        let cast = parse_single_instruction(&lines[i - 1])?;
        let shift = parse_single_instruction(&lines[i])?;

        for inst in [&op, &mask, &cast, &shift] {
            if inst.dest.is_none() || !inst.metadata.is_empty() {
                return Err(ExecError::RustM2(
                    "unexpected effect or metadata inside LLVM inline shift region".to_string(),
                ));
            }
        }
        let (xor_lhs, xor_rhs) = match &op.operands {
            InstOperands::BinOp { ty, lhs, rhs } if op.opcode == "xor" && ty == "i64" => {
                (lhs.clone(), rhs.clone())
            }
            _ => {
                return Err(ExecError::RustM2(format!(
                    "expected xor i64 in inline shift region, got `{}`",
                    op.raw
                )));
            }
        };
        let op_dest = op.dest.as_deref().unwrap_or("");
        if !xor_lhs.starts_with('%') || ssa_uses(lines, op_dest) != vec![lines[i].as_str()] {
            return Err(ExecError::RustM2(
                "lost scalar LLVM live-in or additional live-out in inline shift region".to_string(),
            ));
        }
        let id_pat = Regex::new(&format!(r"i64 noundef {}[,)]", regex::escape(&xor_lhs)))
            .expect("valid regex");
        let load_pat = Regex::new(&format!(
            r"^{} = load i64, ptr %\S+, align 8, !noundef !\d+$",
            regex::escape(&xor_lhs)
        ))
        .expect("valid regex");
        if !id_pat.is_match(&lines[0]) && !lines.iter().any(|l| load_pat.is_match(l)) {
            return Err(ExecError::RustM2(format!(
                "unidentified inline scalar live-in `{xor_lhs}`"
            )));
        }

        let mask_lhs = match &mask.operands {
            InstOperands::BinOp { ty, lhs, rhs }
                if mask.opcode == "and" && ty == "i8" && rhs == "63" =>
            {
                lhs.clone()
            }
            _ => {
                return Err(ExecError::RustM2(format!(
                    "expected `and i8 ..., 63` in inline shift region, got `{}`",
                    mask.raw
                )));
            }
        };
        let ev_re = Regex::new(&format!(
            r"^{} = extractvalue \{{ i16, i8 \}} %\S+, 1$",
            regex::escape(&mask_lhs)
        ))
        .expect("valid regex");
        if !ev_re.is_match(&lines[i - 4]) {
            return Err(ExecError::RustM2(
                "unsupported shift-count producer in inline shift region".to_string(),
            ));
        }
        let mask_dest = mask.dest.as_deref().unwrap_or("");
        let cast_dest = cast.dest.as_deref().unwrap_or("");
        match &cast.operands {
            InstOperands::Cast {
                src_type,
                value,
                dst_type,
            } if cast.opcode == "zext"
                && cast.flags == vec!["nneg".to_string()]
                && src_type == "i8"
                && dst_type == "i64"
                && value == mask_dest => {}
            _ => {
                return Err(ExecError::RustM2(format!(
                    "expected `zext nneg i8 to i64` in inline shift region, got `{}`",
                    cast.raw
                )));
            }
        }
        match &shift.operands {
            InstOperands::BinOp { ty, lhs, rhs }
                if shift.opcode == "shl" && ty == "i64" && lhs == op_dest && rhs == cast_dest => {}
            _ => {
                return Err(ExecError::RustM2(format!(
                    "expected `shl i64` in inline shift region, got `{}`",
                    shift.raw
                )));
            }
        }

        let rhs_const = parse_llvm_constant(&xor_rhs, 64)?;
        let low = PreservationExpr::Convert {
            modulus_bits: 6,
            value: Box::new(PreservationExpr::Parameter { slot: 1 }),
        };
        let aux_prog = PreservationProgram::guarded(
            PreservationExpr::Less {
                lhs: Box::new(low.clone()),
                rhs: Box::new(PreservationExpr::Literal { value: 128 }),
            },
            PreservationProgram::MirExit {
                status: 0,
                value: low,
            },
        );
        found.push(CheckedInlineLlvmRegion {
            unit: unit.to_string(),
            enclosing_symbol: enclosing_symbol.to_string(),
            site_index,
            kind: RustInlineRegionKind::FallthroughShift,
            input_ssa: xor_lhs,
            output_ssa: op_dest.to_string(),
            consumer: lines[i].clone(),
            instructions: lines[i - 3..i].to_vec(),
            entry_slots: vec![1],
            limit_bits: 64,
            program: PreservationProgram::MirExit {
                status: 0,
                value: PreservationExpr::XorBits {
                    lhs: Box::new(PreservationExpr::Parameter { slot: 1 }),
                    rhs: Box::new(PreservationExpr::Literal { value: rhs_const }),
                },
            },
            auxiliary: InlineAuxiliaryBound {
                inputs: vec![mask_lhs],
                entry_slots: vec![1],
                limits_bits: vec![8],
                limit_bits: 6,
                program: aux_prog,
            },
            handoff: None,
        });
    }

    if found.len() != expected_count {
        return Err(ExecError::RustM2(format!(
            "missing, duplicated, or unsupported inline shift consumer (found {}, expected {expected_count})",
            found.len()
        )));
    }
    Ok(found)
}

fn check_narrowing_handoff(
    lines: &[String],
    pos: usize,
    output: &str,
) -> Result<InlineStoreHandoff, ExecError> {
    let uses = ssa_uses(lines, output);
    if uses.is_empty() {
        return Err(ExecError::RustM2(
            "missing LLVM inline narrowing consumer".to_string(),
        ));
    }
    let mut edge: Option<String> = None;
    let mut value = output.to_string();
    if uses[0].contains(" = phi i64 ") {
        let phi = parse_single_instruction(uses[0])?;
        if let InstOperands::Phi { incoming, .. } = &phi.operands {
            let matching: Vec<&str> = incoming
                .iter()
                .filter(|inc| inc.value == output)
                .map(|inc| inc.block.as_str())
                .collect();
            if matching.len() != 1 {
                return Err(ExecError::RustM2(
                    "ambiguous LLVM field phi incoming edge".to_string(),
                ));
            }
            let prev_label = lines[..pos]
                .iter()
                .rev()
                .find(|l| {
                    let trimmed = l.trim();
                    trimmed.ends_with(':') && !trimmed.starts_with(';')
                })
                .and_then(|l| l.split(':').next())
                .ok_or_else(|| {
                    ExecError::RustM2("missing predecessor label for inline phi".to_string())
                })?;
            if prev_label != matching[0] {
                return Err(ExecError::RustM2(format!(
                    "wrong LLVM field phi predecessor: `{prev_label}` != `{}`",
                    matching[0]
                )));
            }
            edge = Some(matching[0].to_string());
            value = phi.dest.unwrap_or_default();
        }
    }
    let store_prefix = format!("store i64 {value}, ptr %");
    let stores: Vec<&str> = ssa_uses(lines, &value)
        .into_iter()
        .filter(|s| s.starts_with(&store_prefix))
        .collect();
    if stores.len() != 1 {
        return Err(ExecError::RustM2(
            "expected unique store consumer for narrowing inline result".to_string(),
        ));
    }
    let store_inst = parse_single_instruction(stores[0])?;
    let mut ptr_name = match &store_inst.operands {
        InstOperands::Store {
            ptr_type,
            ptr,
            align: Some(8),
            ..
        } if ptr_type == "ptr" => ptr.clone(),
        _ => {
            return Err(ExecError::RustM2(format!(
                "unexpected narrowing consumer store: {}",
                store_inst.raw
            )));
        }
    };

    let find_def = |name: &str| -> Result<LlvmInstruction, ExecError> {
        let pref = format!("{name} = ");
        let defs: Vec<&str> = lines
            .iter()
            .filter(|l| l.starts_with(&pref))
            .map(|s| s.as_str())
            .collect();
        if defs.len() != 1 {
            return Err(ExecError::RustM2(format!(
                "missing or duplicate definition for `{name}`"
            )));
        }
        parse_single_instruction(defs[0])
    };

    let mut addr_inst = find_def(&ptr_name)?;
    if let InstOperands::Phi { incoming, .. } = &addr_inst.operands {
        let e = edge.as_deref().ok_or_else(|| {
            ExecError::RustM2("address phi without value phi edge".to_string())
        })?;
        let m: Vec<&str> = incoming
            .iter()
            .filter(|inc| inc.block == e)
            .map(|inc| inc.value.as_str())
            .collect();
        if m.len() != 1 {
            return Err(ExecError::RustM2(
                "ambiguous address phi predecessor".to_string(),
            ));
        }
        ptr_name = m[0].to_string();
        addr_inst = find_def(&ptr_name)?;
    }

    let mut offset = 0u64;
    if let InstOperands::Gep {
        base_type,
        ptr_type,
        ptr,
        indices,
    } = &addr_inst.operands
    {
        if base_type != "i8"
            || ptr_type != "ptr"
            || indices.len() != 1
            || indices[0].ty != "i64"
            || !addr_inst.has_flag("inbounds")
            || !addr_inst.has_flag("nuw")
        {
            return Err(ExecError::RustM2(
                "unexpected LLVM field GEP in inline handoff".to_string(),
            ));
        }
        offset = parse_llvm_constant(&indices[0].value, 64)? as u64;
        ptr_name = ptr.clone();
        addr_inst = find_def(&ptr_name)?;
    }
    let alloc_ty = match &addr_inst.operands {
        InstOperands::Alloca { ty, align: Some(8), .. } => ty.clone(),
        _ => {
            return Err(ExecError::RustM2(format!(
                "expected align-8 alloca base for inline handoff, got `{}`",
                addr_inst.raw
            )));
        }
    };
    Ok(InlineStoreHandoff {
        base_alloca: ptr_name,
        offset,
        allocation_type: alloc_ty,
        store_instruction: stores[0].to_string(),
        phi_edge: edge,
    })
}

fn check_narrowing_inline(
    site: &RustInlineSiteRef,
    site_index: usize,
    unit: &str,
    enclosing_symbol: &str,
    lines: &[String],
    expected_count: usize,
) -> Result<Vec<CheckedInlineLlvmRegion>, ExecError> {
    let narrowed = site.narrowed_local.unwrap_or(site.output_local);
    let sel_re = Regex::new(&format!(
        r"^%_{narrowed}\.sroa\.0\.0(?:\.i\d*)+ = select i1 .+$"
    ))
    .expect("valid regex");
    let wide_re =
        Regex::new(&format!(r"^%_{}(?:\.i\d*)+$", site.anchor_local)).expect("valid regex");
    let mut found = Vec::new();

    for (i, line) in lines.iter().enumerate() {
        if !sel_re.is_match(line) {
            continue;
        }
        if i < 9 {
            return Err(ExecError::RustM2(
                "missing producer instructions before narrowing select".to_string(),
            ));
        }
        let mut group = Vec::with_capacity(10);
        for raw_l in &lines[i - 9..=i] {
            let inst = parse_single_instruction(raw_l)?;
            if inst.dest.is_none() || !inst.metadata.is_empty() {
                return Err(ExecError::RustM2(
                    "unexpected effect or metadata inside narrowing inline region".to_string(),
                ));
            }
            group.push(inst);
        }

        // Producer scale: zext i64->i128, mul nuw nsw 1000, udiv i32 1000000, zext nneg i32->i128, add nuw nsw
        let zext_a = match &group[0].operands {
            InstOperands::Cast {
                src_type,
                value,
                dst_type,
            } if group[0].opcode == "zext"
                && src_type == "i64"
                && dst_type == "i128"
                && value.starts_with('%') =>
            {
                value.clone()
            }
            _ => {
                return Err(ExecError::RustM2(
                    "unrecognized wide input zext in narrowing region".to_string(),
                ));
            }
        };
        let a_dest = group[0].dest.as_deref().unwrap_or("");
        match &group[1].operands {
            InstOperands::BinOp { ty, lhs, rhs }
                if group[1].opcode == "mul"
                    && ty == "i128"
                    && lhs == a_dest
                    && group[1].has_flag("nuw")
                    && group[1].has_flag("nsw")
                    && parse_llvm_constant(rhs, 128).ok() == Some(1000) => {}
            _ => {
                return Err(ExecError::RustM2(
                    "unsupported LLVM scale multiplier (expected 1000)".to_string(),
                ));
            }
        }
        let ratio_lhs = match &group[2].operands {
            InstOperands::BinOp { ty, lhs, rhs }
                if group[2].opcode == "udiv"
                    && ty == "i32"
                    && lhs.starts_with('%')
                    && parse_llvm_constant(rhs, 32).ok() == Some(1_000_000) =>
            {
                lhs.clone()
            }
            _ => {
                return Err(ExecError::RustM2(
                    "unsupported LLVM scale divisor (expected 1000000)".to_string(),
                ));
            }
        };
        let c_dest = group[2].dest.as_deref().unwrap_or("");
        match &group[3].operands {
            InstOperands::Cast {
                src_type,
                value,
                dst_type,
            } if group[3].opcode == "zext"
                && group[3].flags == vec!["nneg".to_string()]
                && src_type == "i32"
                && dst_type == "i128"
                && value == c_dest => {}
            _ => {
                return Err(ExecError::RustM2(
                    "expected `zext nneg i32 to i128` in narrowing scale".to_string(),
                ));
            }
        }
        let b_dest = group[1].dest.as_deref().unwrap_or("");
        let d_dest = group[3].dest.as_deref().unwrap_or("");
        match &group[4].operands {
            InstOperands::BinOp { ty, lhs, rhs }
                if group[4].opcode == "add"
                    && ty == "i128"
                    && lhs == b_dest
                    && rhs == d_dest
                    && group[4].has_flag("nuw")
                    && group[4].has_flag("nsw") => {}
            _ => {
                return Err(ExecError::RustM2(
                    "expected `add nuw nsw i128` in narrowing scale".to_string(),
                ));
            }
        }

        let producer_dest = group[4].dest.as_deref().unwrap_or("");
        if !wide_re.is_match(producer_dest) {
            return Err(ExecError::RustM2(format!(
                "narrowing producer `{producer_dest}` does not match wide local %_{}",
                site.anchor_local
            )));
        }

        // Guard: icmp samesign ugt i128 producer, limit
        let limit_val = match &group[5].operands {
            InstOperands::ICmp {
                predicate,
                ty,
                lhs,
                rhs,
            } if predicate == "ugt"
                && ty == "i128"
                && lhs == producer_dest
                && group[5].has_flag("samesign") =>
            {
                parse_llvm_constant(rhs, 128)?
            }
            _ => {
                return Err(ExecError::RustM2(format!(
                    "expected `icmp samesign ugt i128` in narrowing region, got `{}`",
                    group[5].raw
                )));
            }
        };

        let (trunc_inst, eq_inst) = if group[6].opcode == "trunc" {
            (&group[6], &group[7])
        } else {
            (&group[7], &group[6])
        };
        match &trunc_inst.operands {
            InstOperands::Cast {
                src_type,
                value,
                dst_type,
            } if trunc_inst.opcode == "trunc"
                && trunc_inst.has_flag("nuw")
                && src_type == "i128"
                && value == producer_dest
                && dst_type == "i64" => {}
            _ => {
                return Err(ExecError::RustM2(
                    "expected `trunc nuw i128 to i64` in narrowing region".to_string(),
                ));
            }
        }
        let eq_rhs = match &eq_inst.operands {
            InstOperands::ICmp {
                predicate,
                ty,
                lhs,
                rhs,
            } if predicate == "eq" && ty == "i128" && lhs == producer_dest => {
                parse_llvm_constant(rhs, 128)?
            }
            _ => {
                return Err(ExecError::RustM2(
                    "expected `icmp eq i128` in narrowing region".to_string(),
                ));
            }
        };

        let trunc_dest = trunc_inst.dest.as_deref().unwrap_or("");
        let eq_dest = eq_inst.dest.as_deref().unwrap_or("");
        let guard_dest = group[5].dest.as_deref().unwrap_or("");
        let choose_dest = group[8].dest.as_deref().unwrap_or("");
        let out_dest = group[9].dest.as_deref().unwrap_or("");

        let floor_true_val = match &group[8].operands {
            InstOperands::Select {
                condition,
                ty,
                true_value,
                false_value,
            } if ty == "i64" && condition == eq_dest && false_value == trunc_dest => {
                parse_llvm_constant(true_value, 64)?
            }
            _ => {
                return Err(ExecError::RustM2(
                    "expected inner `select i64` in narrowing region".to_string(),
                ));
            }
        };
        let joined_true_val = match &group[9].operands {
            InstOperands::Select {
                condition,
                ty,
                true_value,
                false_value,
            } if ty == "i64" && condition == guard_dest && false_value == choose_dest => {
                parse_llvm_constant(true_value, 64)?
            }
            _ => {
                return Err(ExecError::RustM2(
                    "expected outer `select i64` in narrowing region".to_string(),
                ));
            }
        };

        // Ensure no speculative temporary escapes
        for (tmp_dest, user_line) in [
            (trunc_dest, lines[i - 1].as_str()),
            (eq_dest, lines[i - 1].as_str()),
            (choose_dest, lines[i].as_str()),
            (guard_dest, lines[i].as_str()),
        ] {
            if ssa_uses(lines, tmp_dest) != vec![user_line] {
                return Err(ExecError::RustM2(format!(
                    "escaping speculative LLVM temporary `{tmp_dest}` in narrowing region"
                )));
            }
        }

        let handoff = check_narrowing_handoff(lines, i, out_dest)?;
        let out_uses = ssa_uses(lines, out_dest);

        // Build auxiliary scale bound program
        let product = PreservationExpr::Multiply {
            modulus_bits: 128,
            lhs: Box::new(PreservationExpr::Parameter { slot: 1 }),
            rhs: Box::new(PreservationExpr::Literal { value: 1000 }),
        };
        let quotient = PreservationExpr::Divide {
            lhs: Box::new(PreservationExpr::Parameter { slot: 2 }),
            rhs: Box::new(PreservationExpr::Literal { value: 1_000_000 }),
        };
        let total = PreservationExpr::Add {
            modulus_bits: 128,
            lhs: Box::new(product.clone()),
            rhs: Box::new(quotient.clone()),
        };
        let mut aux_prog = PreservationProgram::MirExit {
            status: 0,
            value: total,
        };
        for test in [
            PreservationExpr::FitsAdd {
                modulus_bits: 127,
                lhs: Box::new(product),
                rhs: Box::new(quotient.clone()),
            },
            PreservationExpr::Less {
                lhs: Box::new(quotient),
                rhs: Box::new(PreservationExpr::Literal { value: 1u128 << 31 }),
            },
            PreservationExpr::FitsMul {
                modulus_bits: 127,
                lhs: Box::new(PreservationExpr::Parameter { slot: 1 }),
                rhs: Box::new(PreservationExpr::Literal { value: 1000 }),
            },
        ] {
            aux_prog = PreservationProgram::guarded(test, aux_prog);
        }

        // Build narrowing select program
        let x = PreservationExpr::Parameter { slot: 1 };
        let truncated = PreservationProgram::guarded(
            PreservationExpr::Less {
                lhs: Box::new(x.clone()),
                rhs: Box::new(PreservationExpr::Literal { value: WORD_U128 }),
            },
            PreservationProgram::MirExit {
                status: 0,
                value: PreservationExpr::Convert {
                    modulus_bits: 64,
                    value: Box::new(x.clone()),
                },
            },
        );
        let inner_choose = PreservationProgram::Choose {
            condition: PreservationExpr::Equal {
                lhs: Box::new(x.clone()),
                rhs: Box::new(PreservationExpr::Literal { value: eq_rhs }),
            },
            then_branch: Box::new(PreservationProgram::MirExit {
                status: 0,
                value: PreservationExpr::Literal {
                    value: floor_true_val,
                },
            }),
            else_branch: Box::new(truncated),
        };
        let outer_choose = PreservationProgram::Choose {
            condition: PreservationExpr::Less {
                lhs: Box::new(PreservationExpr::Literal { value: limit_val }),
                rhs: Box::new(x.clone()),
            },
            then_branch: Box::new(PreservationProgram::MirExit {
                status: 0,
                value: PreservationExpr::Literal {
                    value: joined_true_val,
                },
            }),
            else_branch: Box::new(inner_choose),
        };
        let guarded_prog = PreservationProgram::guarded(
            PreservationExpr::Both {
                lhs: Box::new(PreservationExpr::Less {
                    lhs: Box::new(x),
                    rhs: Box::new(PreservationExpr::Literal {
                        value: WIDE_HALF_U128,
                    }),
                }),
                rhs: Box::new(PreservationExpr::Less {
                    lhs: Box::new(PreservationExpr::Literal { value: limit_val }),
                    rhs: Box::new(PreservationExpr::Literal {
                        value: WIDE_HALF_U128,
                    }),
                }),
            },
            outer_choose,
        );

        found.push(CheckedInlineLlvmRegion {
            unit: unit.to_string(),
            enclosing_symbol: enclosing_symbol.to_string(),
            site_index,
            kind: RustInlineRegionKind::NarrowingSelect,
            input_ssa: producer_dest.to_string(),
            output_ssa: out_dest.to_string(),
            consumer: out_uses[0].to_string(),
            instructions: lines[i - 9..=i].to_vec(),
            entry_slots: vec![1],
            limit_bits: 127,
            program: guarded_prog,
            auxiliary: InlineAuxiliaryBound {
                inputs: vec![zext_a, ratio_lhs],
                entry_slots: vec![1, 2],
                limits_bits: vec![64, 32],
                limit_bits: 127,
                program: aux_prog,
            },
            handoff: Some(handoff),
        });
    }

    if found.len() != expected_count {
        return Err(ExecError::RustM2(format!(
            "missing or duplicated LLVM narrowing site (found {}, expected {expected_count})",
            found.len()
        )));
    }
    Ok(found)
}

/// Check all inline LLVM regions for an inline-only claim (`llvm_inline.py::regions`).
pub fn check_rust_llvm_inline_regions(
    claim: &RustLlvmClaimInput,
    observed: &[ObservedLlvmDefinition],
) -> Result<Vec<CheckedInlineLlvmRegion>, ExecError> {
    if claim.signature_types.len() < 2
        || claim.signature_types[0] != "u64"
        || claim.signature_types[1] != "u64"
        || claim.memory != RustMemoryKind::None
    {
        return Err(ExecError::RustM2(format!(
            "claim `{}`: unsupported LLVM inline signature",
            claim.claim_name
        )));
    }
    let mut regions = Vec::new();
    let mut seen_outputs: BTreeSet<(String, String, String)> = BTreeSet::new();

    for (site_idx, site) in claim.inline_sites.iter().enumerate() {
        let matches: Vec<&ObservedLlvmDefinition> = observed
            .iter()
            .filter(|e| e.owners.contains_key(&site.symbol))
            .collect();
        if matches.is_empty() {
            return Err(ExecError::RustM2(format!(
                "claim `{}`: missing emitted inline owner `{}`",
                claim.claim_name, site.symbol
            )));
        }
        for emitted in matches {
            let domains = &emitted.owners[&site.symbol];
            if emitted.unit != site.unit || domains.is_empty() {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: unsupported inline partition movement (`{}` != `{}`)",
                    claim.claim_name, emitted.unit, site.unit
                )));
            }
            let lines: Vec<String> = emitted
                .body
                .lines()
                .map(|l| l.trim().to_string())
                .filter(|l| !l.is_empty() && !l.starts_with(';'))
                .collect();
            let site_regions = match site.kind {
                RustInlineRegionKind::FallthroughShift => check_fallthrough_inline(
                    site,
                    site_idx,
                    &emitted.unit,
                    &emitted.symbol,
                    &lines,
                    domains.len(),
                )?,
                RustInlineRegionKind::NarrowingSelect => check_narrowing_inline(
                    site,
                    site_idx,
                    &emitted.unit,
                    &emitted.symbol,
                    &lines,
                    domains.len(),
                )?,
            };
            for reg in site_regions {
                let key = (
                    reg.unit.clone(),
                    reg.enclosing_symbol.clone(),
                    reg.output_ssa.clone(),
                );
                if !seen_outputs.insert(key) {
                    return Err(ExecError::RustM2(format!(
                        "claim `{}`: ambiguous LLVM inline attribution",
                        claim.claim_name
                    )));
                }
                regions.push(reg);
            }
        }
    }

    if regions.is_empty() {
        return Err(ExecError::RustM2(format!(
            "claim `{}`: zero LLVM inline regions checked",
            claim.claim_name
        )));
    }
    Ok(regions)
}

/// Run complete Rust M2 LLVM IR correspondence & inline-body verification across a claim set,
/// producing a cryptographically sealed `RustLlvmPreservationReceipt`.
pub fn check_rust_llvm_preservation(
    profile_id: &str,
    claims: &[RustLlvmClaimInput],
    observation: &RustLlvmPartitionObservation,
) -> Result<RustLlvmPreservationReceipt, ExecError> {
    if profile_id.trim().is_empty() {
        return Err(ExecError::RustM2("profile_id must be non-empty".to_string()));
    }
    if claims.is_empty() {
        return Err(ExecError::RustM2("claims must be non-empty".to_string()));
    }

    type StandaloneParsedEntry<'a> = (usize, &'a RustLlvmClaimInput, LlvmModule, Vec<(usize, usize)>);
    type LoweredLeafEntry = (usize, CheckedStandaloneLlvmBody, Vec<(usize, usize)>);

    // Parse standalone modules first so leaf calls can be resolved deterministically
    let mut standalone_parsed: BTreeMap<String, StandaloneParsedEntry<'_>> = BTreeMap::new();
    let mut claim_reports: BTreeMap<String, RustLlvmClaimReport> = BTreeMap::new();
    let mut sorted_names: Vec<String> = claims.iter().map(|c| c.claim_name.clone()).collect();
    sorted_names.sort();

    for claim in claims {
        let emitted_list = observation
            .claim_definitions
            .get(&claim.claim_name)
            .filter(|v| !v.is_empty())
            .ok_or_else(|| {
                ExecError::RustM2(format!(
                    "claim `{}`: absent emitted LLVM definition",
                    claim.claim_name
                ))
            })?;
        let inv_list = observation
            .claim_inventories
            .get(&claim.claim_name)
            .cloned()
            .unwrap_or_default();

        // Check inventory completeness & deduplication
        let mut actual_inv = Vec::new();
        for e in emitted_list {
            for (owner, doms) in &e.owners {
                for dom in doms {
                    actual_inv.push(LlvmInventoryRecord {
                        unit: e.unit.clone(),
                        emitted_symbol: e.symbol.clone(),
                        owner_symbol: owner.clone(),
                        domain: dom.clone(),
                    });
                }
            }
        }
        let unique_inv: BTreeSet<_> = actual_inv.iter().cloned().collect();
        let mut sorted_actual = actual_inv.clone();
        sorted_actual.sort();
        let mut sorted_recorded = inv_list.clone();
        sorted_recorded.sort();
        if unique_inv.len() != actual_inv.len() || sorted_actual != sorted_recorded {
            return Err(ExecError::RustM2(format!(
                "claim `{}`: missing or duplicated LLVM symbol or inline domain",
                claim.claim_name
            )));
        }

        // Validate every emitted header context against x86_64-unknown-linux-gnu + DataLayout
        let mut last_layout: Option<DataLayout> = None;
        for e in emitted_list {
            let ctx_mod = parse_llvm_ir(&e.context)?;
            if ctx_mod.target_triple.as_deref() != Some(REQUIRED_TARGET_TRIPLE)
                || ctx_mod.target_datalayout.as_deref() != Some(RUST_X86_64_LINUX_DATALAYOUT)
                || ctx_mod.source_filename.as_deref() != Some(e.unit.as_str())
            {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: LLVM module triple/datalayout/unit disagrees with `{}`",
                    claim.claim_name, e.unit
                )));
            }
            last_layout = ctx_mod.datalayout;
        }
        let layout = last_layout.ok_or_else(|| {
            ExecError::RustM2("missing DataLayout after context check".to_string())
        })?;
        let checks = check_layout_geometry(claim, &layout)?;

        if !claim.units.is_empty() {
            if emitted_list.len() != 1 {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: expected exactly one standalone emitted definition, got {}",
                    claim.claim_name,
                    emitted_list.len()
                )));
            }
            let emitted = &emitted_list[0];
            if claim.units != vec![emitted.unit.clone()] || emitted.symbol != claim.symbol {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: LLVM and MIR symbol or partition mismatch",
                    claim.claim_name
                )));
            }
            let full_ir = format!("{}\n{}", emitted.context, emitted.body);
            let module = parse_llvm_ir(&full_ir)?;
            if module.functions.len() != 1 || !module.functions.contains_key(&claim.symbol) {
                return Err(ExecError::RustM2(format!(
                    "claim `{}`: wrong LLVM standalone function set",
                    claim.claim_name
                )));
            }
            let claim_idx = sorted_names
                .iter()
                .position(|n| n == &claim.claim_name)
                .expect("claim in sorted_names");
            if standalone_parsed.contains_key(&claim.symbol) {
                return Err(ExecError::RustM2(format!(
                    "duplicated standalone LLVM symbol `{}`",
                    claim.symbol
                )));
            }
            standalone_parsed.insert(claim.symbol.clone(), (claim_idx, claim, module, checks));
        } else {
            let inline_regions = check_rust_llvm_inline_regions(claim, emitted_list)?;
            claim_reports.insert(
                claim.claim_name.clone(),
                RustLlvmClaimReport {
                    claim_name: claim.claim_name.clone(),
                    symbol: claim.symbol.clone(),
                    memory: claim.memory,
                    layout_checks: checks,
                    layout_all_matched: true,
                    standalone: None,
                    inline_regions,
                    inventory_count: actual_inv.len(),
                },
            );
        }
    }

    // Lower pure leaves first, then callers that invoke leaves
    let mut lowered_leaves: BTreeMap<String, LoweredLeafEntry> = BTreeMap::new();
    let leaf_symbols: Vec<String> = standalone_parsed
        .iter()
        .filter(|(_, (_, claim, module, _))| {
            let f = &module.functions[&claim.symbol];
            !f.all_instructions().any(|i| i.opcode == "call")
        })
        .map(|(sym, _)| sym.clone())
        .collect();

    for sym in &leaf_symbols {
        let (idx, claim, module, mut checks) = standalone_parsed[sym].clone();
        let func = &module.functions[&claim.symbol];
        let body = lower_rust_llvm_body(func, &module, claim, &mut checks, None)?;
        checks.sort();
        checks.dedup();
        lowered_leaves.insert(sym.clone(), (idx, body, checks));
    }

    for (sym, (_, claim, module, base_checks)) in &standalone_parsed {
        let mut checks = base_checks.clone();
        let inv_count = observation
            .claim_inventories
            .get(&claim.claim_name)
            .map(Vec::len)
            .unwrap_or(0);
        if let Some((_, body, leaf_checks)) = lowered_leaves.get(sym) {
            claim_reports.insert(
                claim.claim_name.clone(),
                RustLlvmClaimReport {
                    claim_name: claim.claim_name.clone(),
                    symbol: sym.clone(),
                    memory: claim.memory,
                    layout_checks: leaf_checks.clone(),
                    layout_all_matched: true,
                    standalone: Some(body.clone()),
                    inline_regions: Vec::new(),
                    inventory_count: inv_count,
                },
            );
            continue;
        }
        let func = &module.functions[&claim.symbol];
        let mut resolver = |callee: &str| -> Result<(usize, PreservationProgram), ExecError> {
            let (callee_idx, callee_claim, _, _) =
                standalone_parsed.get(callee).ok_or_else(|| {
                    ExecError::RustM2(format!("unknown LLVM leaf callee `{callee}`"))
                })?;
            if callee_claim.signature_types != vec!["u64", "u64"]
                || callee_claim.memory != RustMemoryKind::None
                || callee_claim.has_writes
                || callee_claim.has_requires
            {
                return Err(ExecError::RustM2(format!(
                    "callee `{callee}` is not a selected total unary u64 -> u64 LLVM leaf"
                )));
            }
            let (_, body, _) = lowered_leaves.get(callee).ok_or_else(|| {
                ExecError::RustM2(format!(
                    "callee `{callee}` is not a call-free LLVM leaf"
                ))
            })?;
            Ok((*callee_idx, body.program.clone()))
        };
        let body = lower_rust_llvm_body(func, module, claim, &mut checks, Some(&mut resolver))?;
        checks.sort();
        checks.dedup();
        claim_reports.insert(
            claim.claim_name.clone(),
            RustLlvmClaimReport {
                claim_name: claim.claim_name.clone(),
                symbol: sym.clone(),
                memory: claim.memory,
                layout_checks: checks,
                layout_all_matched: true,
                standalone: Some(body),
                inline_regions: Vec::new(),
                inventory_count: inv_count,
            },
        );
    }

    let mut premises = vec![
        "Pinned LLVM IR serialization, well-formed SSA, textual parsing, target ABI and instruction translation."
            .to_string(),
        "Valid Rust references, initialized disjoint byte allocations, non-wrapping addresses and sufficient stack."
            .to_string(),
        "Inline scope domains and named SSA live-ins/outs identify the selected fragments. Caller context excluded."
            .to_string(),
    ];
    if claim_reports.values().any(|r| !r.inline_regions.is_empty()) {
        premises.push(
            "Each caller-supplied SSA operand at an inline interval is initialized, defined and non-poison."
                .to_string(),
        );
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "LLVM IR preservation never discharges liveness/termination progress".to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = RustLlvmPreservationReceipt {
        schema_version: RUST_LLVM_RECEIPT_SCHEMA_VERSION,
        kind: RUST_LLVM_RECEIPT_KIND.to_string(),
        profile_id: profile_id.to_string(),
        target_triple: REQUIRED_TARGET_TRIPLE.to_string(),
        target_datalayout: RUST_X86_64_LINUX_DATALAYOUT.to_string(),
        llvm_stage: "post-optimization LLVM IR".to_string(),
        outcome: ProofStatus::Conditional,
        executable_outcome: ProofStatus::Unproved,
        progress,
        partition_sha256s: observation.partition_sha256s.clone(),
        claims: claim_reports,
        premises,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}
