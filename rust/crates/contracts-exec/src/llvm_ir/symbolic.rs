//! Path-complete symbolic CFG engine, typed byte-range `SymMemSlot` memory/UB/alignment
//! checker, source-to-IR correspondence verifier, and dual-kernel AnTT replay (#201).

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, ProgressRecord, ProofStatus, ProjectLanguage,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::library::find_exec_library;
use crate::llvm_ir::datalayout::{
    alignment_divides, compute_gep_offset, compute_type_layout, parse_llvm_type, LlvmType,
};
use crate::llvm_ir::extract::{LlvmExtractionReceipt, REQUIRED_TARGET_TRIPLE};
use crate::llvm_ir::parser::{InstOperands, LlvmFunction, LlvmModule};

/// Behavior kinds supported by the checked LLVM IR correspondence engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BehaviorKind {
    ScalarConvertAdd,
    SliceLookup,
    BufferAppend,
}

/// Source-level parameter specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceParamSpec {
    pub name: String,
    pub llvm_type: String,
    pub guaranteed_align: usize,
    pub nonnull: bool,
    pub points_to_struct: Option<String>,
    pub dereferenceable_bytes: Option<usize>,
    pub is_slice_data: bool,
}

/// Source-level struct field layout specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructFieldSpec {
    pub name: String,
    pub offset_bytes: usize,
    pub llvm_type: String,
    pub role: String, // "ptr" | "len" | "cap"
}

/// Source-level struct specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructLayoutSpec {
    pub name: String,
    pub size_bytes: usize,
    pub align_bytes: usize,
    pub fields: Vec<StructFieldSpec>,
}

impl StructLayoutSpec {
    pub fn field_by_offset(&self, offset: usize) -> Option<&StructFieldSpec> {
        self.fields.iter().find(|f| f.offset_bytes == offset)
    }
}

/// Source-level function specification for LLVM IR correspondence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceFunctionSpec {
    pub target_id: String,
    pub function_name: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub opt_level: u8,
    pub behavior_kind: BehaviorKind,
    pub pointer_width_bits: u32,
    pub return_type: String,
    pub parameters: Vec<SourceParamSpec>,
    pub structs: Vec<StructLayoutSpec>,
    pub allow_nuw_add: bool,
    pub allow_nsw_add: bool,
    pub source_correspondence_status: ProofStatus,
}

impl SourceFunctionSpec {
    pub fn fingerprint(&self) -> Result<String, ExecError> {
        Ok(canonical_json_sha256(self)?)
    }

    pub fn struct_by_name(&self, name: &str) -> Option<&StructLayoutSpec> {
        self.structs.iter().find(|s| s.name == name)
    }

    /// Standard specification for `scalar_convert_add(uint32_t a, uint32_t b) -> uint64_t`.
    pub fn scalar_convert_add(
        language: ProjectLanguage,
        profile_id: &str,
        opt_level: u8,
    ) -> Self {
        Self {
            target_id: format!("exec::{language}::scalar_convert_add"),
            function_name: "scalar_convert_add".to_string(),
            language,
            profile_id: profile_id.to_string(),
            opt_level,
            behavior_kind: BehaviorKind::ScalarConvertAdd,
            pointer_width_bits: 64,
            return_type: "i64".to_string(),
            parameters: vec![
                SourceParamSpec {
                    name: "a".to_string(),
                    llvm_type: "i32".to_string(),
                    guaranteed_align: 4,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: false,
                },
                SourceParamSpec {
                    name: "b".to_string(),
                    llvm_type: "i32".to_string(),
                    guaranteed_align: 4,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: false,
                },
            ],
            structs: Vec::new(),
            allow_nuw_add: false,
            allow_nsw_add: false,
            source_correspondence_status: ProofStatus::Proved,
        }
    }

    /// Standard specification for `slice_lookup(ptr, len, idx) -> i32`.
    pub fn slice_lookup(language: ProjectLanguage, profile_id: &str, opt_level: u8) -> Self {
        Self {
            target_id: format!("exec::{language}::slice_lookup"),
            function_name: "slice_lookup".to_string(),
            language,
            profile_id: profile_id.to_string(),
            opt_level,
            behavior_kind: BehaviorKind::SliceLookup,
            pointer_width_bits: 64,
            return_type: "i32".to_string(),
            parameters: vec![
                SourceParamSpec {
                    name: "ptr".to_string(),
                    llvm_type: "ptr".to_string(),
                    guaranteed_align: 1,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: true,
                },
                SourceParamSpec {
                    name: "len".to_string(),
                    llvm_type: "i64".to_string(),
                    guaranteed_align: 8,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: false,
                },
                SourceParamSpec {
                    name: "idx".to_string(),
                    llvm_type: "i64".to_string(),
                    guaranteed_align: 8,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: false,
                },
            ],
            structs: Vec::new(),
            allow_nuw_add: false,
            allow_nsw_add: false,
            source_correspondence_status: ProofStatus::Proved,
        }
    }

    /// Standard specification for `buf_append(ByteBuf* b, uint8_t val) -> bool`.
    pub fn buf_append(language: ProjectLanguage, profile_id: &str, opt_level: u8) -> Self {
        Self {
            target_id: format!("exec::{language}::buf_append"),
            function_name: "buf_append".to_string(),
            language,
            profile_id: profile_id.to_string(),
            opt_level,
            behavior_kind: BehaviorKind::BufferAppend,
            pointer_width_bits: 64,
            return_type: "i1".to_string(),
            parameters: vec![
                SourceParamSpec {
                    name: "b".to_string(),
                    llvm_type: "ptr".to_string(),
                    guaranteed_align: 8,
                    nonnull: true,
                    points_to_struct: Some("ByteBuf".to_string()),
                    dereferenceable_bytes: Some(24),
                    is_slice_data: false,
                },
                SourceParamSpec {
                    name: "val".to_string(),
                    llvm_type: "i8".to_string(),
                    guaranteed_align: 1,
                    nonnull: false,
                    points_to_struct: None,
                    dereferenceable_bytes: None,
                    is_slice_data: false,
                },
            ],
            structs: vec![StructLayoutSpec {
                name: "ByteBuf".to_string(),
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
                        name: "len".to_string(),
                        offset_bytes: 8,
                        llvm_type: "i64".to_string(),
                        role: "len".to_string(),
                    },
                    StructFieldSpec {
                        name: "cap".to_string(),
                        offset_bytes: 16,
                        llvm_type: "i64".to_string(),
                        role: "cap".to_string(),
                    },
                ],
            }],
            allow_nuw_add: true,
            allow_nsw_add: false,
            source_correspondence_status: ProofStatus::Proved,
        }
    }
}

/// Symbolic expression AST produced by the path-complete LLVM CFG engine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymExpr {
    Const { value: u128, bits: u32 },
    Param { index: usize, name: String, bits: u32 },
    Ptr {
        region: String,
        offset: Box<SymExpr>,
        nonnull_kind: String,
    },
    FieldLoad {
        region: String,
        offset: usize,
        bits: u32,
    },
    ByteLoad {
        region: String,
        index: Box<SymExpr>,
    },
    BinOp {
        op: String,
        bits: u32,
        lhs: Box<SymExpr>,
        rhs: Box<SymExpr>,
        flags: Vec<String>,
    },
    ICmp {
        pred: String,
        bits: u32,
        lhs: Box<SymExpr>,
        rhs: Box<SymExpr>,
    },
    Cast {
        op: String,
        src_bits: u32,
        dst_bits: u32,
        val: Box<SymExpr>,
    },
    Not(Box<SymExpr>),
    Select {
        cond: Box<SymExpr>,
        tval: Box<SymExpr>,
        fval: Box<SymExpr>,
        bits: u32,
    },
    PtrToInt {
        ptr: Box<SymExpr>,
        dst_bits: u32,
    },
    PtrIsNull(Box<SymExpr>),
    Tuple(Vec<SymExpr>),
}

/// Typed byte-range memory slot tracked during symbolic execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymMemSlot {
    pub expr: SymExpr,
    pub llvm_type: String,
    pub size_bytes: usize,
    pub bits: u32,
    pub is_ptr: bool,
}

/// Symbolic write recorded along a path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymWrite {
    pub kind: String, // "field" | "byte"
    pub region: String,
    pub offset: SymExpr,
    pub bits: u32,
    pub value: SymExpr,
}

/// Symbolic side-effect or poison obligation recorded with its path conditions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymEffect {
    pub kind: String,
    pub target: String,
    pub expr: Option<SymExpr>,
    pub flags: Vec<String>,
    pub path_conds: Vec<SymExpr>,
    pub location: String,
}

/// Single explored symbolic execution path from entry to terminator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymPath {
    pub outcome: String, // "return" | "panic" | "unreachable"
    pub path_conds: Vec<SymExpr>,
    pub return_val: Option<SymExpr>,
    pub writes: Vec<SymWrite>,
    pub effects: Vec<SymEffect>,
    pub panic_callee: Option<String>,
}

fn bit_width(ty_str: &str) -> u32 {
    let s = ty_str.trim();
    if let Some(d) = s.strip_prefix('i') {
        if let Ok(b) = d.parse::<u32>() {
            return b;
        }
    }
    if s == "ptr" || s.starts_with("ptr ") {
        return 64;
    }
    0
}

fn mask_bits(bits: u32) -> u128 {
    if bits == 0 {
        0
    } else if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    }
}

fn to_signed(val: u128, bits: u32) -> i128 {
    if bits == 0 || bits >= 128 {
        return val as i128;
    }
    let u = val & mask_bits(bits);
    let sign = 1u128 << (bits - 1);
    if (u & sign) != 0 {
        (u as i128) - ((1u128 << bits) as i128)
    } else {
        u as i128
    }
}

fn sym_negate(cond: &SymExpr) -> SymExpr {
    match cond {
        SymExpr::Const { value, .. } => SymExpr::Const {
            value: if (*value & 1) != 0 { 0 } else { 1 },
            bits: 1,
        },
        SymExpr::Not(inner) => (**inner).clone(),
        SymExpr::ICmp {
            pred,
            bits,
            lhs,
            rhs,
        } => {
            let inv = match pred.as_str() {
                "eq" => "ne",
                "ne" => "eq",
                "ult" => "uge",
                "uge" => "ult",
                "ule" => "ugt",
                "ugt" => "ule",
                "slt" => "sge",
                "sge" => "slt",
                "sle" => "sgt",
                "sgt" => "sle",
                _ => return SymExpr::Not(Box::new(cond.clone())),
            };
            SymExpr::ICmp {
                pred: inv.to_string(),
                bits: *bits,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            }
        }
        other => SymExpr::Not(Box::new(other.clone())),
    }
}

fn simplify_expr(expr: SymExpr) -> SymExpr {
    match expr {
        SymExpr::BinOp {
            op,
            bits,
            lhs,
            rhs,
            flags,
        } => {
            let l = simplify_expr(*lhs);
            let r = simplify_expr(*rhs);
            if op == "and" && bits == 1 {
                if let SymExpr::Const { value, .. } = &r {
                    return if (value & 1) == 1 {
                        l
                    } else {
                        SymExpr::Const { value: 0, bits: 1 }
                    };
                }
                if let SymExpr::Const { value, .. } = &l {
                    return if (value & 1) == 1 {
                        r
                    } else {
                        SymExpr::Const { value: 0, bits: 1 }
                    };
                }
            }
            if op == "xor" && bits == 1 {
                if let SymExpr::Const { value, .. } = &r {
                    if (value & 1) == 1 {
                        return sym_negate(&l);
                    }
                }
                if let SymExpr::Const { value, .. } = &l {
                    if (value & 1) == 1 {
                        return sym_negate(&r);
                    }
                }
            }
            if let (SymExpr::Const { value: lv, .. }, SymExpr::Const { value: rv, .. }) = (&l, &r)
            {
                let m = mask_bits(bits);
                let a = lv & m;
                let b = rv & m;
                let res = match op.as_str() {
                    "add" => Some(a.wrapping_add(b) & m),
                    "sub" => Some(a.wrapping_sub(b) & m),
                    "mul" => Some(a.wrapping_mul(b) & m),
                    "and" => Some(a & b),
                    "or" => Some(a | b),
                    "xor" => Some(a ^ b),
                    _ => None,
                };
                if let Some(v) = res {
                    return SymExpr::Const { value: v, bits };
                }
            }
            SymExpr::BinOp {
                op,
                bits,
                lhs: Box::new(l),
                rhs: Box::new(r),
                flags,
            }
        }
        SymExpr::Cast {
            op,
            src_bits,
            dst_bits,
            val,
        } => {
            let v = simplify_expr(*val);
            if let SymExpr::Const { value, .. } = &v {
                let res = match op.as_str() {
                    "zext" => *value & mask_bits(src_bits),
                    "sext" => (to_signed(*value, src_bits) as u128) & mask_bits(dst_bits),
                    "trunc" => *value & mask_bits(dst_bits),
                    _ => *value,
                };
                return SymExpr::Const {
                    value: res,
                    bits: dst_bits,
                };
            }
            if op == "trunc" {
                if let SymExpr::Cast {
                    op: inner_op,
                    src_bits: inner_src,
                    val: inner_val,
                    ..
                } = &v
                {
                    if inner_op == "zext" && *inner_src == dst_bits {
                        return (**inner_val).clone();
                    }
                }
            }
            SymExpr::Cast {
                op,
                src_bits,
                dst_bits,
                val: Box::new(v),
            }
        }
        SymExpr::Select {
            cond,
            tval,
            fval,
            bits,
        } => {
            let c = simplify_expr(*cond);
            let t = simplify_expr(*tval);
            let f = simplify_expr(*fval);
            if let SymExpr::Const { value, .. } = &c {
                return if (value & 1) != 0 { t } else { f };
            }
            if t == f {
                return t;
            }
            SymExpr::Select {
                cond: Box::new(c),
                tval: Box::new(t),
                fval: Box::new(f),
                bits,
            }
        }
        other => other,
    }
}

fn is_rust_panic_symbol(name: &str) -> bool {
    name.starts_with("_RNv") && name.contains("4core9panicking")
        || name.starts_with("_ZN4core9panicking")
}

fn condition_truth_under(cond: &SymExpr, path_conds: &[SymExpr]) -> Option<bool> {
    let c = simplify_expr(cond.clone());
    if let SymExpr::Const { value, .. } = c {
        return Some((value & 1) != 0);
    }
    if path_conds.contains(&c) {
        return Some(true);
    }
    if path_conds.contains(&sym_negate(&c)) {
        return Some(false);
    }

    if let SymExpr::Not(inner) = &c {
        if matches!(**inner, SymExpr::PtrIsNull(_)) {
            return condition_truth_under(inner, path_conds).map(|v| !v);
        }
    }
    if let SymExpr::PtrIsNull(ptr) = &c {
        if let SymExpr::Ptr { nonnull_kind, .. } = ptr.as_ref() {
            if nonnull_kind == "always" {
                return Some(false);
            }
            if nonnull_kind == "guarded_slice" {
                let guard = SymExpr::ICmp {
                    pred: "ult".to_string(),
                    bits: 64,
                    lhs: Box::new(SymExpr::Param {
                        index: 2,
                        name: "idx".to_string(),
                        bits: 64,
                    }),
                    rhs: Box::new(SymExpr::Param {
                        index: 1,
                        name: "len".to_string(),
                        bits: 64,
                    }),
                };
                if path_conds.contains(&guard) {
                    return Some(false);
                }
            }
            if nonnull_kind == "guarded_buf_data" {
                let guard = SymExpr::ICmp {
                    pred: "ult".to_string(),
                    bits: 64,
                    lhs: Box::new(SymExpr::FieldLoad {
                        region: "param:0".to_string(),
                        offset: 8,
                        bits: 64,
                    }),
                    rhs: Box::new(SymExpr::FieldLoad {
                        region: "param:0".to_string(),
                        offset: 16,
                        bits: 64,
                    }),
                };
                if path_conds.contains(&guard) {
                    return Some(false);
                }
            }
        }
    }

    // Rust -O0 unsigned overflow guard for `x + 1`: `icmp ult (add x, 1), x` is false when `ult x, y` holds.
    if let SymExpr::ICmp {
        pred,
        bits,
        lhs,
        rhs,
    } = &c
    {
        if pred == "ult" {
            if let SymExpr::BinOp {
                op,
                lhs: al,
                rhs: ar,
                ..
            } = lhs.as_ref()
            {
                if op == "add" {
                    let is_x_plus_1 = (al.as_ref() == rhs.as_ref()
                        && matches!(ar.as_ref(), SymExpr::Const { value: 1, .. }))
                        || (ar.as_ref() == rhs.as_ref()
                            && matches!(al.as_ref(), SymExpr::Const { value: 1, .. }));
                    if is_x_plus_1 {
                        for pc in path_conds {
                            if let SymExpr::ICmp {
                                pred: ppred,
                                bits: pbits,
                                lhs: plhs,
                                ..
                            } = pc
                            {
                                if ppred == "ult" && *pbits == *bits && plhs.as_ref() == rhs.as_ref()
                                {
                                    return Some(false);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn check_acyclic_cfg(fn_ir: &LlvmFunction) -> Result<(), ExecError> {
    if fn_ir.blocks.is_empty() {
        return Err(ExecError::SymbolicUnsupported(
            "function has no basic blocks".to_string(),
        ));
    }
    let mut block_map = BTreeMap::new();
    for bb in &fn_ir.blocks {
        let Some(last) = bb.instructions.last() else {
            return Err(ExecError::SymbolicViolation(format!(
                "basic block `{}` is empty (no terminator)",
                bb.label
            )));
        };
        if !matches!(
            last.opcode.as_str(),
            "ret" | "br" | "switch" | "unreachable" | "invoke"
        ) {
            return Err(ExecError::SymbolicViolation(format!(
                "basic block `{}` lacks a valid terminator (ends with `{}`)",
                bb.label, last.opcode
            )));
        }
        block_map.insert(bb.label.as_str(), bb);
    }

    let mut color: BTreeMap<&str, u8> = BTreeMap::new(); // 0=white, 1=gray, 2=black
    fn dfs<'a>(
        lbl: &'a str,
        block_map: &BTreeMap<&'a str, &'a crate::llvm_ir::parser::LlvmBasicBlock>,
        color: &mut BTreeMap<&'a str, u8>,
    ) -> Result<(), ExecError> {
        let bb = block_map.get(lbl).ok_or_else(|| {
            ExecError::SymbolicUnsupported(format!("branch target block `{lbl}` not found"))
        })?;
        color.insert(lbl, 1);
        let mut succs: Vec<&str> = Vec::new();
        if let Some(term) = bb.instructions.last() {
            match &term.operands {
                InstOperands::BrUncond { target } => succs.push(target.as_str()),
                InstOperands::BrCond {
                    true_target,
                    false_target,
                    ..
                } => {
                    succs.push(true_target.as_str());
                    succs.push(false_target.as_str());
                }
                InstOperands::Switch {
                    default_target,
                    cases,
                    ..
                } => {
                    succs.push(default_target.as_str());
                    for c in cases {
                        succs.push(c.target.as_str());
                    }
                }
                InstOperands::Invoke {
                    normal_target,
                    unwind_target,
                    ..
                } => {
                    succs.push(normal_target.as_str());
                    succs.push(unwind_target.as_str());
                }
                _ => {}
            }
        }
        for nxt in succs {
            match color.get(nxt).copied().unwrap_or(0) {
                1 => {
                    return Err(ExecError::SymbolicUnsupported(format!(
                        "cyclic control flow (loop) detected at block `{nxt}`"
                    )));
                }
                0 => dfs(nxt, block_map, color)?,
                _ => {}
            }
        }
        color.insert(lbl, 2);
        Ok(())
    }

    dfs(fn_ir.blocks[0].label.as_str(), &block_map, &mut color)
}

// Accepted stack stores never overlap at different offsets. Only the
// immediate predecessor can extend into the query from the left. A
// compatible overwrite covers exactly the old slot, so the first hit
// suffices even when the query spans multiple slots.
fn first_stack_overlap<'a>(
    mem: &'a BTreeMap<(String, usize), SymMemSlot>,
    key: &(String, usize),
    size: usize,
) -> Option<(usize, &'a SymMemSlot)> {
    use std::ops::Bound::{Excluded, Included, Unbounded};

    let (region, off) = key;
    let end = off.saturating_add(size);
    if *off > 0 {
        if let Some(((reg, start), slot)) = mem.range((Unbounded, Excluded(key))).next_back() {
            if reg == region && *off < start.saturating_add(slot.size_bytes) {
                return Some((*start, slot));
            }
        }
    }
    // A zero-sized slot exactly at the query start does not overlap.
    // In that case check its successor as well.
    mem.range((Included(key), Unbounded))
        .take_while(|((reg, start), _)| reg == region && *start < end)
        .find(|((_, start), slot)| *off < start.saturating_add(slot.size_bytes))
        .map(|((_, start), slot)| (*start, slot))
}

fn extract_lifetime_ptr_arg(args: &[String]) -> Result<String, ExecError> {
    let raw = match args.len() {
        1 => args[0].trim(),
        2 => args[1].trim(),
        _ => {
            return Err(ExecError::SymbolicUnsupported(format!(
                "unsupported lifetime intrinsic argument count: {}",
                args.len()
            )));
        }
    };
    let parts: Vec<&str> = raw.split_whitespace().collect();
    if parts.len() < 2 || parts[0] != "ptr" {
        return Err(ExecError::SymbolicUnsupported(format!(
            "lifetime intrinsic requires ptr operand, got `{raw}`"
        )));
    }
    Ok(parts[parts.len() - 1].to_string())
}

/// Explore EVERY reachable symbolic path through an acyclic LLVM IR function.
pub fn explore_symbolic_cfg(
    module: &LlvmModule,
    fn_ir: &LlvmFunction,
    spec: &SourceFunctionSpec,
    max_paths: usize,
) -> Result<Vec<SymPath>, ExecError> {
    check_acyclic_cfg(fn_ir)?;
    let dl = module.datalayout.as_ref().ok_or_else(|| {
        ExecError::SymbolicUnsupported("missing DataLayout for symbolic CFG".to_string())
    })?;

    let block_map: BTreeMap<&str, &crate::llvm_ir::parser::LlvmBasicBlock> = fn_ir
        .blocks
        .iter()
        .map(|b| (b.label.as_str(), b))
        .collect();

    let mut init_env: BTreeMap<String, SymExpr> = BTreeMap::new();
    let mut struct_param_regions: BTreeSet<String> = BTreeSet::new();
    let mut struct_alloc_sizes: BTreeMap<String, usize> = BTreeMap::new();
    let mut struct_param_specs: BTreeMap<String, &StructLayoutSpec> = BTreeMap::new();

    for (idx, (lp, sp)) in fn_ir.params.iter().zip(spec.parameters.iter()).enumerate() {
        if lp.ty.is_ptr() {
            let region = format!("param:{idx}");
            if let Some(ref sname) = sp.points_to_struct {
                struct_param_regions.insert(region.clone());
                if let Some(ss) = spec.struct_by_name(sname) {
                    struct_param_specs.insert(region.clone(), ss);
                    struct_alloc_sizes.insert(
                        region.clone(),
                        sp.dereferenceable_bytes.unwrap_or(ss.size_bytes),
                    );
                }
            }
            let nn = if sp.nonnull {
                "always"
            } else if sp.is_slice_data {
                "guarded_slice"
            } else {
                "none"
            };
            init_env.insert(
                lp.name.clone(),
                SymExpr::Ptr {
                    region,
                    offset: Box::new(SymExpr::Const { value: 0, bits: 64 }),
                    nonnull_kind: nn.to_string(),
                },
            );
        } else {
            let bits = lp.ty.int_bits().unwrap_or(64);
            init_env.insert(
                lp.name.clone(),
                SymExpr::Param {
                    index: idx,
                    name: sp.name.clone(),
                    bits,
                },
            );
        }
    }

    struct Ctx<'a> {
        module: &'a LlvmModule,
        fn_ir: &'a LlvmFunction,
        dl: &'a crate::llvm_ir::datalayout::DataLayout,
        block_map: BTreeMap<&'a str, &'a crate::llvm_ir::parser::LlvmBasicBlock>,
        struct_param_regions: BTreeSet<String>,
        struct_alloc_sizes: BTreeMap<String, usize>,
        struct_param_specs: BTreeMap<String, &'a StructLayoutSpec>,
        alloca_sizes: BTreeMap<String, usize>,
        alloca_aligns: BTreeMap<String, usize>,
        paths: Vec<SymPath>,
        max_paths: usize,
    }

    fn resolve(
        tok: &str,
        ty_str: &str,
        env: &BTreeMap<String, SymExpr>,
    ) -> Result<SymExpr, ExecError> {
        let t = tok.trim();
        if let Some(v) = env.get(t) {
            return Ok(v.clone());
        }
        match t {
            "true" => return Ok(SymExpr::Const { value: 1, bits: 1 }),
            "false" => return Ok(SymExpr::Const { value: 0, bits: 1 }),
            "null" => {
                return Ok(SymExpr::Ptr {
                    region: "null".to_string(),
                    offset: Box::new(SymExpr::Const { value: 0, bits: 64 }),
                    nonnull_kind: "none".to_string(),
                });
            }
            "undef" | "poison" => {
                return Err(ExecError::SymbolicViolation(format!(
                    "encountered `{t}` operand during symbolic execution"
                )));
            }
            _ => {}
        }
        if let Ok(iv) = t.parse::<i128>() {
            let bits = bit_width(ty_str);
            let eff_bits = if bits == 0 { 64 } else { bits };
            return Ok(SymExpr::Const {
                value: (iv as u128) & mask_bits(eff_bits),
                bits: eff_bits,
            });
        }
        Err(ExecError::SymbolicUnsupported(format!(
            "unresolved symbolic operand `{tok}`"
        )))
    }

    #[allow(clippy::too_many_arguments)]
    fn step_block(
        ctx: &mut Ctx<'_>,
        bb_label: &str,
        prev_label: Option<&str>,
        mut env: BTreeMap<String, SymExpr>,
        mut stack_mem: BTreeMap<(String, usize), SymMemSlot>,
        mut field_mem: BTreeMap<(String, usize), SymMemSlot>,
        mut ended_allocas: BTreeSet<String>,
        mut writes: Vec<SymWrite>,
        mut effects: Vec<SymEffect>,
        path_conds: Vec<SymExpr>,
    ) -> Result<(), ExecError> {
        if ctx.paths.len() >= ctx.max_paths {
            return Err(ExecError::SymbolicUnsupported(format!(
                "symbolic path count exceeded limit ({})",
                ctx.max_paths
            )));
        }
        let bb = *ctx.block_map.get(bb_label).ok_or_else(|| {
            ExecError::SymbolicUnsupported(format!("missing block `{bb_label}`"))
        })?;

        // Evaluate leading PHI nodes simultaneously from incoming env
        let mut phi_updates = BTreeMap::new();
        let mut inst_start = 0usize;
        while inst_start < bb.instructions.len() && bb.instructions[inst_start].opcode == "phi" {
            let inst = &bb.instructions[inst_start];
            let prev = prev_label.ok_or_else(|| {
                ExecError::SymbolicUnsupported("phi instruction in entry block".to_string())
            })?;
            if let InstOperands::Phi { ty, incoming } = &inst.operands {
                let mut matched = false;
                for inc in incoming {
                    if inc.block == prev {
                        if let Some(ref d) = inst.dest {
                            phi_updates.insert(d.clone(), resolve(&inc.value, ty, &env)?);
                        }
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    return Err(ExecError::SymbolicUnsupported(format!(
                        "phi missing predecessor `{prev}`"
                    )));
                }
            }
            inst_start += 1;
        }
        env.extend(phi_updates);

        for inst in &bb.instructions[inst_start..] {
            let loc = format!(
                "{}:{}:{}",
                ctx.fn_ir.name,
                bb_label,
                inst.dest.as_deref().unwrap_or(&inst.opcode)
            );
            match &inst.operands {
                InstOperands::Alloca { ty, count, align } => {
                    if let Some(a) = align {
                        if *a == 0 || (*a & (*a - 1)) != 0 {
                            return Err(ExecError::SymbolicViolation(format!(
                                "invalid non-power-of-two alloca alignment {a} at {loc}"
                            )));
                        }
                    }
                    let alloc_ty = parse_llvm_type(ty)?;
                    let alloc_layout =
                        compute_type_layout(&alloc_ty, ctx.dl, &ctx.module.named_types)?;
                    let elem_count = if let Some(cs) = count {
                        let parts: Vec<&str> = cs.split_whitespace().collect();
                        if parts.len() == 2 {
                            parts[1].parse::<usize>().map_err(|_| {
                                ExecError::SymbolicUnsupported(format!(
                                    "dynamic alloca count `{cs}` unsupported at {loc}"
                                ))
                            })?
                        } else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "dynamic alloca count `{cs}` unsupported at {loc}"
                            )));
                        }
                    } else {
                        1
                    };
                    let dest = inst.dest.as_ref().ok_or_else(|| {
                        ExecError::SymbolicViolation(format!("alloca without dest at {loc}"))
                    })?;
                    let reg = format!("alloca:{dest}");
                    let eff_align = align.unwrap_or(alloc_layout.abi_align_bytes.max(1));
                    ctx.alloca_sizes
                        .insert(reg.clone(), alloc_layout.size_bytes * elem_count);
                    ctx.alloca_aligns.insert(reg.clone(), eff_align);
                    env.insert(
                        dest.clone(),
                        SymExpr::Ptr {
                            region: reg,
                            offset: Box::new(SymExpr::Const { value: 0, bits: 64 }),
                            nonnull_kind: "always".to_string(),
                        },
                    );
                }

                InstOperands::Gep {
                    base_type,
                    ptr,
                    indices,
                    ..
                } => {
                    let base = resolve(ptr, "ptr", &env)?;
                    let SymExpr::Ptr {
                        region,
                        offset: base_off,
                        nonnull_kind,
                    } = base
                    else {
                        return Err(ExecError::SymbolicViolation(format!(
                            "GEP on non-pointer at {loc}"
                        )));
                    };
                    let bty = parse_llvm_type(base_type)?;
                    let mut idx_pairs = Vec::with_capacity(indices.len());
                    for gi in indices {
                        idx_pairs.push((parse_llvm_type(&gi.ty)?, gi.value.clone()));
                    }
                    let gep_res =
                        compute_gep_offset(&bty, &idx_pairs, ctx.dl, &ctx.module.named_types)?;

                    let mut new_off = *base_off;
                    if gep_res.const_offset_bytes != 0 {
                        let delta = (gep_res.const_offset_bytes as u128) & mask_bits(64);
                        new_off = match new_off {
                            SymExpr::Const { value, .. } => SymExpr::Const {
                                value: value.wrapping_add(delta) & mask_bits(64),
                                bits: 64,
                            },
                            other => simplify_expr(SymExpr::BinOp {
                                op: "add".to_string(),
                                bits: 64,
                                lhs: Box::new(other),
                                rhs: Box::new(SymExpr::Const {
                                    value: delta,
                                    bits: 64,
                                }),
                                flags: Vec::new(),
                            }),
                        };
                    }
                    for dyn_term in &gep_res.dynamic_terms {
                        let mut idx_expr =
                            resolve(&dyn_term.operand, &format!("i{}", dyn_term.index_bits), &env)?;
                        if dyn_term.index_bits < 64 {
                            let cast_op = if inst.has_flag("nuw") { "zext" } else { "sext" };
                            idx_expr = simplify_expr(SymExpr::Cast {
                                op: cast_op.to_string(),
                                src_bits: dyn_term.index_bits,
                                dst_bits: 64,
                                val: Box::new(idx_expr),
                            });
                        }
                        let term = if dyn_term.stride_bytes == 1 {
                            idx_expr
                        } else {
                            simplify_expr(SymExpr::BinOp {
                                op: "mul".to_string(),
                                bits: 64,
                                lhs: Box::new(idx_expr),
                                rhs: Box::new(SymExpr::Const {
                                    value: dyn_term.stride_bytes as u128,
                                    bits: 64,
                                }),
                                flags: Vec::new(),
                            })
                        };
                        new_off = if matches!(new_off, SymExpr::Const { value: 0, .. }) {
                            term
                        } else {
                            simplify_expr(SymExpr::BinOp {
                                op: "add".to_string(),
                                bits: 64,
                                lhs: Box::new(new_off),
                                rhs: Box::new(term),
                                flags: Vec::new(),
                            })
                        };
                    }

                    let is_buf_ptr = !region.starts_with("alloca:")
                        && !ctx.struct_param_regions.contains(&region);
                    if is_buf_ptr
                        && (!gep_res.is_constant()
                            || gep_res.const_offset_bytes != 0
                            || inst
                                .flags
                                .iter()
                                .any(|f| matches!(f.as_str(), "inbounds" | "nuw" | "nusw")))
                    {
                        effects.push(SymEffect {
                            kind: "gep_inbounds".to_string(),
                            target: region.clone(),
                            expr: Some(new_off.clone()),
                            flags: inst.flags.clone(),
                            path_conds: path_conds.clone(),
                            location: loc.clone(),
                        });
                    }

                    let new_nn = if gep_res.is_constant() && gep_res.const_offset_bytes == 0 {
                        nonnull_kind
                    } else if ctx.struct_param_regions.contains(&region) {
                        if let SymExpr::Const { value, .. } = &new_off {
                            let sz = ctx.struct_alloc_sizes.get(&region).copied().unwrap_or(0);
                            if (*value as usize) < sz {
                                nonnull_kind
                            } else {
                                "none".to_string()
                            }
                        } else {
                            "none".to_string()
                        }
                    } else if region.starts_with("alloca:") {
                        if let SymExpr::Const { value, .. } = &new_off {
                            let sz = ctx.alloca_sizes.get(&region).copied().unwrap_or(0);
                            if (*value as usize) < sz {
                                "always".to_string()
                            } else {
                                "none".to_string()
                            }
                        } else {
                            "none".to_string()
                        }
                    } else if inst.has_flag("inbounds")
                        && (nonnull_kind == "guarded_slice" || nonnull_kind == "guarded_buf_data")
                    {
                        nonnull_kind
                    } else {
                        "none".to_string()
                    };

                    if let Some(ref d) = inst.dest {
                        env.insert(
                            d.clone(),
                            SymExpr::Ptr {
                                region,
                                offset: Box::new(new_off),
                                nonnull_kind: new_nn,
                            },
                        );
                    }
                }

                InstOperands::Store {
                    value_type,
                    value,
                    ptr,
                    align,
                    ..
                } => {
                    if inst.has_flag("volatile") || inst.has_flag("atomic") {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "volatile/atomic store outside concurrency module at {loc}"
                        )));
                    }
                    let p = resolve(ptr, "ptr", &env)?;
                    let SymExpr::Ptr {
                        region,
                        offset: ptr_off,
                        ..
                    } = p
                    else {
                        return Err(ExecError::SymbolicViolation(format!(
                            "store to non-pointer at {loc}"
                        )));
                    };
                    if region == "null" {
                        return Err(ExecError::SymbolicViolation(format!(
                            "null pointer store UB at {loc}"
                        )));
                    }
                    let val = resolve(value, value_type, &env)?;
                    let val_ty = parse_llvm_type(value_type)?;
                    let val_layout =
                        compute_type_layout(&val_ty, ctx.dl, &ctx.module.named_types)?;
                    let val_size = val_layout.size_bytes;
                    let val_bits = bit_width(value_type);
                    let val_is_ptr = val_ty.is_ptr();
                    if val_is_ptr != matches!(val, SymExpr::Ptr { .. }) {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "pointer/non-pointer type punning on store at {loc}"
                        )));
                    }

                    if region.starts_with("alloca:") {
                        if ended_allocas.contains(&region) {
                            return Err(ExecError::SymbolicViolation(format!(
                                "use-after-lifetime-end store to dead alloca `{region}` at {loc}"
                            )));
                        }
                        let SymExpr::Const { value: off_u, .. } = *ptr_off else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "dynamic offset store into local alloca at {loc}"
                            )));
                        };
                        let off = off_u as usize;
                        let alloc_sz = ctx.alloca_sizes.get(&region).copied().unwrap_or(0);
                        if off.saturating_add(val_size) > alloc_sz {
                            return Err(ExecError::SymbolicViolation(format!(
                                "out-of-bounds stack store of {val_size}B at {region}+{off} (size {alloc_sz})"
                            )));
                        }
                        if let Some(req_align) = align {
                            let alloca_align =
                                ctx.alloca_aligns.get(&region).copied().unwrap_or(1);
                            if !alignment_divides(alloca_align, *req_align)
                                || !off.is_multiple_of(*req_align)
                            {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned stack store align {req_align} at {region}+{off} (alloca align {alloca_align}) at {loc}"
                                )));
                            }
                        }
                        let val_fmt = val_ty.format();
                        let key = (region, off);
                        if let Some((e_off, e_slot)) =
                            first_stack_overlap(&stack_mem, &key, val_size)
                        {
                            if e_off != off
                                || e_slot.llvm_type != val_fmt
                                || e_slot.size_bytes != val_size
                                || e_slot.bits != val_bits
                                || e_slot.is_ptr != val_is_ptr
                            {
                                return Err(ExecError::SymbolicUnsupported(format!(
                                    "overlapping or differently-typed stack store at {}+{off}",
                                    key.0
                                )));
                            }
                        }
                        stack_mem.insert(
                            key,
                            SymMemSlot {
                                expr: val,
                                llvm_type: val_fmt,
                                size_bytes: val_size,
                                bits: val_bits,
                                is_ptr: val_is_ptr,
                            },
                        );
                    } else if ctx.struct_param_regions.contains(&region) {
                        let SymExpr::Const { value: off_u, .. } = *ptr_off else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "dynamic offset store into struct parameter at {loc}"
                            )));
                        };
                        let off = off_u as usize;
                        let alloc_sz = ctx.struct_alloc_sizes.get(&region).copied().unwrap_or(0);
                        if off.saturating_add(val_size) > alloc_sz {
                            return Err(ExecError::SymbolicViolation(format!(
                                "out-of-bounds struct store of {val_size}B at {region}+{off} (size {alloc_sz})"
                            )));
                        }
                        let val_fmt = val_ty.format();
                        if let Some(ss) = ctx.struct_param_specs.get(&region) {
                            match ss.field_by_offset(off) {
                                Some(fs) if fs.llvm_type == val_fmt => {}
                                _ => {
                                    return Err(ExecError::SymbolicViolation(format!(
                                        "struct store type `{val_fmt}` at {}+{off} mismatches declared field",
                                        ss.name
                                    )));
                                }
                            }
                        }
                        if let Some(req_align) = align {
                            let guar = ctx
                                .struct_param_specs
                                .get(&region)
                                .map(|s| s.align_bytes)
                                .unwrap_or(1);
                            if !alignment_divides(guar, *req_align) {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned struct store align {req_align} > guaranteed {guar} at {loc}"
                                )));
                            }
                        }
                        field_mem.insert(
                            (region.clone(), off),
                            SymMemSlot {
                                expr: val.clone(),
                                llvm_type: val_fmt,
                                size_bytes: val_size,
                                bits: val_bits,
                                is_ptr: val_is_ptr,
                            },
                        );
                        writes.push(SymWrite {
                            kind: "field".to_string(),
                            region,
                            offset: SymExpr::Const {
                                value: off as u128,
                                bits: 64,
                            },
                            bits: val_bits,
                            value: val,
                        });
                    } else {
                        if val_bits != 8 || val_is_ptr {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "non-byte buffer store of type `{value_type}` at {loc}"
                            )));
                        }
                        if let Some(req_align) = align {
                            if !alignment_divides(1, *req_align) {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned byte buffer store align {req_align} at {loc}"
                                )));
                            }
                        }
                        writes.push(SymWrite {
                            kind: "byte".to_string(),
                            region: region.clone(),
                            offset: (*ptr_off).clone(),
                            bits: val_bits,
                            value: val,
                        });
                        effects.push(SymEffect {
                            kind: "byte_store".to_string(),
                            target: region,
                            expr: Some((*ptr_off).clone()),
                            flags: inst.flags.clone(),
                            path_conds: path_conds.clone(),
                            location: loc,
                        });
                    }
                }

                InstOperands::Load {
                    ty, ptr, align, ..
                } => {
                    if inst.has_flag("volatile") || inst.has_flag("atomic") {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "volatile/atomic load outside concurrency module at {loc}"
                        )));
                    }
                    let p = resolve(ptr, "ptr", &env)?;
                    let SymExpr::Ptr {
                        region,
                        offset: ptr_off,
                        ..
                    } = p
                    else {
                        return Err(ExecError::SymbolicViolation(format!(
                            "load from non-pointer at {loc}"
                        )));
                    };
                    if region == "null" {
                        return Err(ExecError::SymbolicViolation(format!(
                            "null pointer load UB at {loc}"
                        )));
                    }
                    let load_ty = parse_llvm_type(ty)?;
                    let load_layout =
                        compute_type_layout(&load_ty, ctx.dl, &ctx.module.named_types)?;
                    let load_size = load_layout.size_bytes;
                    let load_bits = bit_width(ty);
                    let load_is_ptr = load_ty.is_ptr();
                    let load_fmt = load_ty.format();

                    let loaded_expr = if region.starts_with("alloca:") {
                        if ended_allocas.contains(&region) {
                            return Err(ExecError::SymbolicViolation(format!(
                                "use-after-lifetime-end load from dead alloca `{region}` at {loc}"
                            )));
                        }
                        let SymExpr::Const { value: off_u, .. } = *ptr_off else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "dynamic offset load from local alloca at {loc}"
                            )));
                        };
                        let off = off_u as usize;
                        let alloc_sz = ctx.alloca_sizes.get(&region).copied().unwrap_or(0);
                        if off.saturating_add(load_size) > alloc_sz {
                            return Err(ExecError::SymbolicViolation(format!(
                                "out-of-bounds stack load of {load_size}B at {region}+{off} (size {alloc_sz})"
                            )));
                        }
                        if let Some(req_align) = align {
                            let alloca_align =
                                ctx.alloca_aligns.get(&region).copied().unwrap_or(1);
                            if !alignment_divides(alloca_align, *req_align)
                                || !off.is_multiple_of(*req_align)
                            {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned stack load align {req_align} at {region}+{off} (alloca align {alloca_align}) at {loc}"
                                )));
                            }
                        }
                        let key = (region.clone(), off);
                        if let Some(slot) = stack_mem.get(&key) {
                            if slot.llvm_type != load_fmt
                                || slot.size_bytes != load_size
                                || slot.bits != load_bits
                                || slot.is_ptr != load_is_ptr
                            {
                                return Err(ExecError::SymbolicUnsupported(format!(
                                    "stack load type mismatch at {region}+{off}: loaded `{load_fmt}` != stored `{}`",
                                    slot.llvm_type
                                )));
                            }
                            slot.expr.clone()
                        } else if first_stack_overlap(&stack_mem, &key, load_size).is_some() {
                            return Err(ExecError::SymbolicViolation(format!(
                                "misaligned or partially initialized overlapping stack load at {region}+{off}"
                            )));
                        } else {
                            return Err(ExecError::SymbolicViolation(format!(
                                "load from uninitialized stack slot `{region}+{off}`"
                            )));
                        }
                    } else if ctx.struct_param_regions.contains(&region) {
                        let SymExpr::Const { value: off_u, .. } = *ptr_off else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "dynamic offset load from struct parameter at {loc}"
                            )));
                        };
                        let off = off_u as usize;
                        let alloc_sz = ctx.struct_alloc_sizes.get(&region).copied().unwrap_or(0);
                        if off.saturating_add(load_size) > alloc_sz {
                            return Err(ExecError::SymbolicViolation(format!(
                                "out-of-bounds struct load of {load_size}B at {region}+{off} (size {alloc_sz})"
                            )));
                        }
                        if let Some(ss) = ctx.struct_param_specs.get(&region) {
                            match ss.field_by_offset(off) {
                                Some(fs) if fs.llvm_type == load_fmt => {}
                                _ => {
                                    return Err(ExecError::SymbolicViolation(format!(
                                        "struct load type `{load_fmt}` at {}+{off} mismatches declared field",
                                        ss.name
                                    )));
                                }
                            }
                        }
                        if let Some(req_align) = align {
                            let guar = ctx
                                .struct_param_specs
                                .get(&region)
                                .map(|s| s.align_bytes)
                                .unwrap_or(1);
                            if !alignment_divides(guar, *req_align) {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned struct load align {req_align} > guaranteed {guar} at {loc}"
                                )));
                            }
                        }
                        let key = (region.clone(), off);
                        if let Some(slot) = field_mem.get(&key) {
                            slot.expr.clone()
                        } else if load_is_ptr {
                            SymExpr::Ptr {
                                region: format!("field_ptr:{region}@{off}"),
                                offset: Box::new(SymExpr::Const { value: 0, bits: 64 }),
                                nonnull_kind: "guarded_buf_data".to_string(),
                            }
                        } else {
                            SymExpr::FieldLoad {
                                region,
                                offset: off,
                                bits: load_bits,
                            }
                        }
                    } else {
                        if load_bits != 8 || load_is_ptr {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "non-byte buffer load of type `{ty}` at {loc}"
                            )));
                        }
                        if let Some(req_align) = align {
                            if !alignment_divides(1, *req_align) {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "misaligned byte buffer load align {req_align} at {loc}"
                                )));
                            }
                        }
                        effects.push(SymEffect {
                            kind: "byte_load".to_string(),
                            target: region.clone(),
                            expr: Some((*ptr_off).clone()),
                            flags: inst.flags.clone(),
                            path_conds: path_conds.clone(),
                            location: loc,
                        });
                        SymExpr::ByteLoad {
                            region,
                            index: ptr_off,
                        }
                    };
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), loaded_expr);
                    }
                }

                InstOperands::BinOp { ty, lhs, rhs } => {
                    let op = inst.opcode.as_str();
                    if matches!(op, "udiv" | "sdiv" | "urem" | "srem") {
                        // Fail closed on division/remainder (possible div-by-zero / INT_MIN / -1 UB!)
                        let r_val = resolve(rhs, ty, &env)?;
                        if matches!(r_val, SymExpr::Const { value: 0, .. }) {
                            return Err(ExecError::SymbolicViolation(format!(
                                "immediate division-by-zero UB in `{op}` at {loc}"
                            )));
                        }
                        return Err(ExecError::SymbolicViolation(format!(
                            "unguarded `{op}` division/remainder UB risk at {loc}"
                        )));
                    }
                    if matches!(op, "shl" | "lshr" | "ashr") {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "shift opcode `{op}` (overshift poison risk) unsupported at {loc}"
                        )));
                    }
                    let bits = bit_width(ty);
                    let l = resolve(lhs, ty, &env)?;
                    let r = resolve(rhs, ty, &env)?;
                    let poison_flags: Vec<String> = inst
                        .flags
                        .iter()
                        .filter(|f| matches!(f.as_str(), "nuw" | "nsw" | "exact" | "disjoint"))
                        .cloned()
                        .collect();
                    let bin_expr = simplify_expr(SymExpr::BinOp {
                        op: op.to_string(),
                        bits,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        flags: inst.flags.clone(),
                    });
                    if !poison_flags.is_empty() {
                        effects.push(SymEffect {
                            kind: "poison_arith".to_string(),
                            target: op.to_string(),
                            expr: Some(bin_expr.clone()),
                            flags: poison_flags,
                            path_conds: path_conds.clone(),
                            location: loc,
                        });
                    }
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), bin_expr);
                    }
                }

                InstOperands::ICmp {
                    predicate,
                    ty,
                    lhs,
                    rhs,
                } => {
                    if inst.has_flag("samesign") {
                        effects.push(SymEffect {
                            kind: "poison_arith".to_string(),
                            target: "icmp".to_string(),
                            expr: None,
                            flags: vec!["samesign".to_string()],
                            path_conds: path_conds.clone(),
                            location: loc.clone(),
                        });
                    }
                    let bits = bit_width(ty);
                    let l = resolve(lhs, ty, &env)?;
                    let r = resolve(rhs, ty, &env)?;
                    let ptr_bits = ctx.dl.pointer_width_bits();
                    let val = if (predicate == "eq" || predicate == "ne") && bits == ptr_bits {
                        if let (
                            SymExpr::PtrToInt { ptr, dst_bits },
                            SymExpr::Const { value: 0, .. },
                        ) = (&l, &r)
                        {
                            if *dst_bits == ptr_bits {
                                let is_null = SymExpr::PtrIsNull(ptr.clone());
                                if predicate == "eq" {
                                    is_null
                                } else {
                                    sym_negate(&is_null)
                                }
                            } else {
                                SymExpr::ICmp {
                                    pred: predicate.clone(),
                                    bits,
                                    lhs: Box::new(l),
                                    rhs: Box::new(r),
                                }
                            }
                        } else if let (
                            SymExpr::Const { value: 0, .. },
                            SymExpr::PtrToInt { ptr, dst_bits },
                        ) = (&l, &r)
                        {
                            if *dst_bits == ptr_bits {
                                let is_null = SymExpr::PtrIsNull(ptr.clone());
                                if predicate == "eq" {
                                    is_null
                                } else {
                                    sym_negate(&is_null)
                                }
                            } else {
                                SymExpr::ICmp {
                                    pred: predicate.clone(),
                                    bits,
                                    lhs: Box::new(l),
                                    rhs: Box::new(r),
                                }
                            }
                        } else {
                            SymExpr::ICmp {
                                pred: predicate.clone(),
                                bits,
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                            }
                        }
                    } else {
                        SymExpr::ICmp {
                            pred: predicate.clone(),
                            bits,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        }
                    };
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), simplify_expr(val));
                    }
                }

                InstOperands::Cast {
                    src_type,
                    value,
                    dst_type,
                } => match inst.opcode.as_str() {
                    "inttoptr" => {
                        return Err(ExecError::SymbolicViolation(format!(
                            "forbidden `inttoptr` pointer provenance fabrication at {loc}"
                        )));
                    }
                    "ptrtoint" => {
                        let ptr = resolve(value, "ptr", &env)?;
                        if !matches!(ptr, SymExpr::Ptr { .. }) {
                            return Err(ExecError::SymbolicViolation(format!(
                                "ptrtoint on non-pointer at {loc}"
                            )));
                        }
                        let dst_bits = bit_width(dst_type);
                        effects.push(SymEffect {
                            kind: "ptrtoint".to_string(),
                            target: value.clone(),
                            expr: None,
                            flags: Vec::new(),
                            path_conds: path_conds.clone(),
                            location: loc,
                        });
                        if let Some(ref d) = inst.dest {
                            env.insert(
                                d.clone(),
                                SymExpr::PtrToInt {
                                    ptr: Box::new(ptr),
                                    dst_bits,
                                },
                            );
                        }
                    }
                    "bitcast" => {
                        let sty = parse_llvm_type(src_type)?;
                        let dty = parse_llvm_type(dst_type)?;
                        let valid = matches!(
                            (&sty, &dty),
                            (LlvmType::Int(a), LlvmType::Int(b)) if a == b
                        ) || matches!(
                            (&sty, &dty),
                            (LlvmType::Ptr(a), LlvmType::Ptr(b)) if a == b
                        );
                        if !valid {
                            return Err(ExecError::SymbolicViolation(format!(
                                "invalid bitcast `{}` -> `{}` at {loc}",
                                sty.format(),
                                dty.format()
                            )));
                        }
                        let v = resolve(value, src_type, &env)?;
                        if let Some(ref d) = inst.dest {
                            env.insert(d.clone(), v);
                        }
                    }
                    "zext" | "sext" | "trunc" => {
                        let sb = bit_width(src_type);
                        let db = bit_width(dst_type);
                        let v = resolve(value, src_type, &env)?;
                        let provably_bool = matches!(
                            &v,
                            SymExpr::Const { value: 0 | 1, .. }
                                | SymExpr::ICmp { .. }
                                | SymExpr::Not(_)
                        ) || matches!(
                            &v,
                            SymExpr::Cast {
                                op,
                                src_bits: 1,
                                ..
                            } if op == "zext"
                        );
                        let poison_flags: Vec<String> = inst
                            .flags
                            .iter()
                            .filter(|f| {
                                if inst.opcode == "trunc" && db == 1 && f.as_str() == "nuw" && provably_bool {
                                    false
                                } else {
                                    matches!(f.as_str(), "nuw" | "nsw" | "nneg")
                                }
                            })
                            .cloned()
                            .collect();
                        let cast_expr = simplify_expr(SymExpr::Cast {
                            op: inst.opcode.clone(),
                            src_bits: sb,
                            dst_bits: db,
                            val: Box::new(v),
                        });
                        if !poison_flags.is_empty() {
                            effects.push(SymEffect {
                                kind: "poison_arith".to_string(),
                                target: inst.opcode.clone(),
                                expr: Some(cast_expr.clone()),
                                flags: poison_flags,
                                path_conds: path_conds.clone(),
                                location: loc,
                            });
                        }
                        if let Some(ref d) = inst.dest {
                            env.insert(d.clone(), cast_expr);
                        }
                    }
                    other => {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "unsupported cast `{other}` at {loc}"
                        )));
                    }
                },

                InstOperands::Select {
                    condition,
                    ty,
                    true_value,
                    false_value,
                } => {
                    let c = resolve(condition, "i1", &env)?;
                    let tv = resolve(true_value, ty, &env)?;
                    let fv = resolve(false_value, ty, &env)?;
                    let bits = bit_width(ty);
                    let chosen = match condition_truth_under(&c, &path_conds) {
                        Some(true) => tv,
                        Some(false) => fv,
                        None => simplify_expr(SymExpr::Select {
                            cond: Box::new(c),
                            tval: Box::new(tv),
                            fval: Box::new(fv),
                            bits,
                        }),
                    };
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), chosen);
                    }
                }

                InstOperands::ExtractValue {
                    agg_type,
                    value,
                    indices,
                } => {
                    let agg = resolve(value, agg_type, &env)?;
                    let mut cur = &agg;
                    for &idx_i in indices {
                        if let SymExpr::Tuple(elts) = cur {
                            cur = elts.get(idx_i).ok_or_else(|| {
                                ExecError::SymbolicViolation(format!(
                                    "extractvalue index {idx_i} out of bounds at {loc}"
                                ))
                            })?;
                        } else {
                            return Err(ExecError::SymbolicUnsupported(format!(
                                "extractvalue on non-tuple at {loc}"
                            )));
                        }
                    }
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), cur.clone());
                    }
                }

                InstOperands::InsertValue {
                    agg_type,
                    value,
                    elt_type,
                    elt,
                    indices,
                } => {
                    let mut elts = match resolve(value, agg_type, &env) {
                        Ok(SymExpr::Tuple(v)) => v,
                        _ => Vec::new(),
                    };
                    let ev = resolve(elt, elt_type, &env)?;
                    if indices.len() != 1 {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "nested insertvalue unsupported at {loc}"
                        )));
                    }
                    let idx_i = indices[0];
                    if elts.len() <= idx_i {
                        elts.resize(idx_i + 1, SymExpr::Const { value: 0, bits: 64 });
                    }
                    elts[idx_i] = ev;
                    if let Some(ref d) = inst.dest {
                        env.insert(d.clone(), SymExpr::Tuple(elts));
                    }
                }

                InstOperands::Call {
                    callee,
                    is_indirect,
                    is_inline_asm,
                    args,
                    has_operand_bundle,
                    ..
                } => {
                    if *is_inline_asm || *is_indirect || *has_operand_bundle {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "inline asm, indirect call, or operand bundle forbidden at {loc}"
                        )));
                    }
                    if callee.starts_with("llvm.lifetime.start.") {
                        let ptr_tok = extract_lifetime_ptr_arg(args)?;
                        if let SymExpr::Ptr { region, .. } = resolve(&ptr_tok, "ptr", &env)? {
                            ended_allocas.remove(&region);
                            // Lifetime start resets the alloca contents to uninitialized!
                            stack_mem.retain(|(r, _), _| r != &region);
                        }
                    } else if callee.starts_with("llvm.lifetime.end.") {
                        let ptr_tok = extract_lifetime_ptr_arg(args)?;
                        if let SymExpr::Ptr { region, .. } = resolve(&ptr_tok, "ptr", &env)? {
                            ended_allocas.insert(region.clone());
                            stack_mem.retain(|(r, _), _| r != &region);
                        }
                    } else if callee == "llvm.assume" {
                        // Fail closed unless the assumed predicate is provably true under path_conds!
                        if args.is_empty() {
                            return Err(ExecError::SymbolicViolation(format!(
                                "malformed llvm.assume without condition at {loc}"
                            )));
                        }
                        let parts: Vec<&str> = args[0].split_whitespace().collect();
                        if parts.len() < 2 {
                            return Err(ExecError::SymbolicViolation(format!(
                                "malformed llvm.assume operand `{}` at {loc}",
                                args[0]
                            )));
                        }
                        let cond_expr = resolve(parts[parts.len() - 1], parts[0], &env)?;
                        if condition_truth_under(&cond_expr, &path_conds) != Some(true) {
                            return Err(ExecError::SymbolicViolation(format!(
                                "unproved llvm.assume condition at {loc}: `{}`",
                                args[0]
                            )));
                        }
                    } else if callee.starts_with("llvm.dbg.")
                        || callee.starts_with("llvm.experimental.noalias.")
                    {
                        // Debug / metadata intrinsic.
                    } else if callee.starts_with("llvm.expect.") && !args.is_empty() {
                        let parts: Vec<&str> = args[0].split_whitespace().collect();
                        if parts.len() >= 2 {
                            let v = resolve(parts[1], parts[0], &env)?;
                            if let Some(ref d) = inst.dest {
                                env.insert(d.clone(), v);
                            }
                        }
                    } else if callee.starts_with("llvm.uadd.with.overflow.") && args.len() == 2 {
                        let p0: Vec<&str> = args[0].split_whitespace().collect();
                        let p1: Vec<&str> = args[1].split_whitespace().collect();
                        if p0.len() >= 2 && p1.len() >= 2 {
                            let bits = bit_width(p0[0]);
                            let a = resolve(p0[1], p0[0], &env)?;
                            let b = resolve(p1[1], p1[0], &env)?;
                            let sum = simplify_expr(SymExpr::BinOp {
                                op: "add".to_string(),
                                bits,
                                lhs: Box::new(a.clone()),
                                rhs: Box::new(b),
                                flags: Vec::new(),
                            });
                            let ov = SymExpr::ICmp {
                                pred: "ult".to_string(),
                                bits,
                                lhs: Box::new(sum.clone()),
                                rhs: Box::new(a),
                            };
                            if let Some(ref d) = inst.dest {
                                env.insert(d.clone(), SymExpr::Tuple(vec![sum, ov]));
                            }
                        }
                    } else if is_rust_panic_symbol(callee) {
                        ctx.paths.push(SymPath {
                            outcome: "panic".to_string(),
                            path_conds,
                            return_val: None,
                            writes,
                            effects,
                            panic_callee: Some(callee.clone()),
                        });
                        return Ok(());
                    } else {
                        return Err(ExecError::SymbolicUnsupported(format!(
                            "unmodeled call `@{callee}` at {loc}"
                        )));
                    }
                }

                InstOperands::BrUncond { target } => {
                    return step_block(
                        ctx,
                        target,
                        Some(bb_label),
                        env,
                        stack_mem,
                        field_mem,
                        ended_allocas,
                        writes,
                        effects,
                        path_conds,
                    );
                }

                InstOperands::BrCond {
                    condition,
                    true_target,
                    false_target,
                } => {
                    let c = resolve(condition, "i1", &env)?;
                    match condition_truth_under(&c, &path_conds) {
                        Some(true) => {
                            return step_block(
                                ctx,
                                true_target,
                                Some(bb_label),
                                env,
                                stack_mem,
                                field_mem,
                                ended_allocas,
                                writes,
                                effects,
                                path_conds,
                            );
                        }
                        Some(false) => {
                            return step_block(
                                ctx,
                                false_target,
                                Some(bb_label),
                                env,
                                stack_mem,
                                field_mem,
                                ended_allocas,
                                writes,
                                effects,
                                path_conds,
                            );
                        }
                        None => {
                            let mut t_conds = path_conds.clone();
                            t_conds.push(c.clone());
                            step_block(
                                ctx,
                                true_target,
                                Some(bb_label),
                                env.clone(),
                                stack_mem.clone(),
                                field_mem.clone(),
                                ended_allocas.clone(),
                                writes.clone(),
                                effects.clone(),
                                t_conds,
                            )?;
                            let mut f_conds = path_conds;
                            f_conds.push(sym_negate(&c));
                            return step_block(
                                ctx,
                                false_target,
                                Some(bb_label),
                                env,
                                stack_mem,
                                field_mem,
                                ended_allocas,
                                writes,
                                effects,
                                f_conds,
                            );
                        }
                    }
                }

                InstOperands::Ret { ty, value } => {
                    let rv = match (ty, value) {
                        (Some(t), Some(v)) => {
                            let expr = resolve(v, t, &env)?;
                            // Reject returning raw ptrtoint (arbitrary pointer escape)!
                            if matches!(expr, SymExpr::PtrToInt { .. }) {
                                return Err(ExecError::SymbolicViolation(format!(
                                    "ptrtoint escape via return value at {loc}"
                                )));
                            }
                            Some(expr)
                        }
                        _ => None,
                    };
                    ctx.paths.push(SymPath {
                        outcome: "return".to_string(),
                        path_conds,
                        return_val: rv,
                        writes,
                        effects,
                        panic_callee: None,
                    });
                    return Ok(());
                }

                InstOperands::Unreachable => {
                    ctx.paths.push(SymPath {
                        outcome: "unreachable".to_string(),
                        path_conds,
                        return_val: None,
                        writes,
                        effects,
                        panic_callee: None,
                    });
                    return Ok(());
                }

                _ => {
                    return Err(ExecError::SymbolicUnsupported(format!(
                        "unsupported LLVM instruction `{}` at {loc}",
                        inst.opcode
                    )));
                }
            }
        }
        Ok(())
    }

    let mut ctx = Ctx {
        module,
        fn_ir,
        dl,
        block_map,
        struct_param_regions,
        struct_alloc_sizes,
        struct_param_specs,
        alloca_sizes: BTreeMap::new(),
        alloca_aligns: BTreeMap::new(),
        paths: Vec::new(),
        max_paths,
    };

    step_block(
        &mut ctx,
        &fn_ir.blocks[0].label,
        None,
        init_env,
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeSet::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )?;

    Ok(ctx.paths)
}

/// Extracted LLVM IR semantic facts bound directly into AnTT obligation generation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedLlvmFacts {
    pub function_name: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub opt_level: u8,
    pub pointer_width_bits: u32,
    pub pointer_align_bytes: usize,
    pub observed_alignments: Vec<(String, usize, usize)>,
    pub observed_field_roles: BTreeMap<String, usize>,
    pub extracted_sexpr_antt: Option<String>,
    pub source_sexpr_antt: Option<String>,
    pub extracted_cmp_pred: Option<String>,
    pub extracted_oob_sentinel: Option<u64>,
    pub extracted_inc_op: Option<String>,
    pub extracted_has_forbidden_flag: bool,
    pub symbolic_paths_explored: usize,
    pub llvm_function_digest: String,
    pub llvm_module_raw_sha256: String,
}

/// Checked LLVM IR correspondence verdict before/after dual-kernel replay.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmCorrespondenceResult {
    pub function_name: String,
    pub target_id: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub spec_fingerprint: String,
    pub source_correspondence: ProofStatus,
    pub llvm_refinement: ProofStatus,
    pub dual_kernel_replay: ProofStatus,
    pub overall_outcome: ProofStatus,
    pub violations: Vec<String>,
    pub unsupported_constructs: Vec<String>,
    pub extracted_facts: Option<ExtractedLlvmFacts>,
    pub correspondence_fingerprint: String,
}

/// Convert a symbolic scalar expression into an AnTT `SExpr` term for `LlvmCorrespondence.antt`.
pub fn sym_expr_to_antt(expr: &SymExpr) -> Result<String, ExecError> {
    match expr {
        SymExpr::Const { value, .. } => Ok(format!("(s_const {value})")),
        SymExpr::Param { index, .. } => Ok(format!("(s_param {index})")),
        SymExpr::BinOp {
            op, bits, lhs, rhs, ..
        } => {
            let l = sym_expr_to_antt(lhs)?;
            let r = sym_expr_to_antt(rhs)?;
            match op.as_str() {
                "add" => Ok(format!("(s_add {bits} {l} {r})")),
                "sub" => Ok(format!("(s_sub {bits} {l} {r})")),
                "mul" => Ok(format!("(s_mul {bits} {l} {r})")),
                "and" => Ok(format!("(s_and {l} {r})")),
                "or" => Ok(format!("(s_or {l} {r})")),
                "xor" => Ok(format!("(s_xor {l} {r})")),
                other => Err(ExecError::SymbolicUnsupported(format!(
                    "cannot encode `{other}` to AnTT SExpr"
                ))),
            }
        }
        SymExpr::Cast {
            op, dst_bits, val, ..
        } => {
            let v = sym_expr_to_antt(val)?;
            match op.as_str() {
                "zext" => Ok(format!("(s_zext {dst_bits} {v})")),
                "trunc" => Ok(format!("(s_trunc {dst_bits} {v})")),
                other => Err(ExecError::SymbolicUnsupported(format!(
                    "cannot encode cast `{other}` to AnTT SExpr"
                ))),
            }
        }
        SymExpr::ICmp { pred, lhs, rhs, .. } => {
            let ctor = cmp_pred_to_antt(pred)?;
            let l = sym_expr_to_antt(lhs)?;
            let r = sym_expr_to_antt(rhs)?;
            Ok(format!("(s_cmp {ctor} {l} {r})"))
        }
        SymExpr::Not(inner) => Ok(format!("(s_not {})", sym_expr_to_antt(inner)?)),
        SymExpr::Select {
            cond, tval, fval, ..
        } => Ok(format!(
            "(s_select {} {} {})",
            sym_expr_to_antt(cond)?,
            sym_expr_to_antt(tval)?,
            sym_expr_to_antt(fval)?
        )),
        other => Err(ExecError::SymbolicUnsupported(format!(
            "cannot lower symbolic expression `{other:?}` into scalar AnTT SExpr"
        ))),
    }
}

pub fn cmp_pred_to_antt(pred: &str) -> Result<&'static str, ExecError> {
    match pred {
        "ult" => Ok("p_ult"),
        "ule" => Ok("p_ule"),
        "ugt" => Ok("p_ugt"),
        "uge" => Ok("p_uge"),
        "eq" => Ok("p_eq"),
        "ne" => Ok("p_ne"),
        other => Err(ExecError::SymbolicUnsupported(format!(
            "unsupported LLVM icmp predicate `{other}`"
        ))),
    }
}

/// Check correspondence between `spec` and parsed `module` (with optional extraction receipt).
pub fn check_llvm_correspondence(
    module: &LlvmModule,
    spec: &SourceFunctionSpec,
    extraction_receipt: Option<&LlvmExtractionReceipt>,
) -> Result<LlvmCorrespondenceResult, ExecError> {
    let spec_fp = spec.fingerprint()?;
    let mut violations = Vec::new();
    let mut unsupported = Vec::new();

    if let Some(rec) = extraction_receipt {
        if let Err(e) = rec.verify_integrity() {
            violations.push(format!("extraction receipt integrity failure: {e}"));
        }
        if rec.llvm_ir_sha256 != module.raw_sha256 {
            violations.push("extraction receipt llvm_ir_sha256 mismatches parsed module".to_string());
        }
        if rec.profile_id != spec.profile_id || rec.opt_level != spec.opt_level {
            violations.push(format!(
                "profile mismatch: receipt=({}/-O{}) != spec=({}/-O{})",
                rec.profile_id, rec.opt_level, spec.profile_id, spec.opt_level
            ));
        }
    }

    if module.target_triple.as_deref() != Some(REQUIRED_TARGET_TRIPLE) {
        violations.push(format!(
            "target triple {:?} != required `{REQUIRED_TARGET_TRIPLE}`",
            module.target_triple
        ));
    }
    let Some(dl) = module.datalayout.as_ref() else {
        violations.push("missing target datalayout".to_string());
        return finalize_correspondence(spec, &spec_fp, violations, unsupported, None, ProofStatus::Unproved);
    };
    if dl.pointer_width_bits() != spec.pointer_width_bits {
        violations.push(format!(
            "DataLayout pointer width {} != expected {}",
            dl.pointer_width_bits(),
            spec.pointer_width_bits
        ));
    }
    if !module.module_asm.is_empty() {
        unsupported.push("module-level inline asm is unsupported".to_string());
    }

    let Some(fn_ir) = module.functions.get(&spec.function_name) else {
        violations.push(format!(
            "target function `@{}` not found in LLVM module",
            spec.function_name
        ));
        return finalize_correspondence(spec, &spec_fp, violations, unsupported, None, ProofStatus::Unproved);
    };
    if fn_ir.is_variadic {
        unsupported.push("variadic LLVM functions are unsupported".to_string());
    }
    if !fn_ir.unsupported_types.is_empty() {
        unsupported.push(format!(
            "unsupported LLVM signature types: {:?}",
            fn_ir.unsupported_types
        ));
    }

    // Strict exact function signature validation (return type, arity, and parameter types)!
    if fn_ir.return_type.format() != spec.return_type {
        violations.push(format!(
            "function `@{}` return type `{}` != expected `{}`",
            spec.function_name,
            fn_ir.return_type.format(),
            spec.return_type
        ));
    }
    if fn_ir.params.len() != spec.parameters.len() {
        violations.push(format!(
            "function `@{}` parameter count {} != expected {}",
            spec.function_name,
            fn_ir.params.len(),
            spec.parameters.len()
        ));
    } else {
        for (lp, sp) in fn_ir.params.iter().zip(spec.parameters.iter()) {
            if lp.ty.format() != sp.llvm_type {
                violations.push(format!(
                    "parameter `{}` LLVM type `{}` != expected `{}`",
                    sp.name,
                    lp.ty.format(),
                    sp.llvm_type
                ));
            }
        }
    }

    // Check parameter alignment attributes
    let mut observed_alignments = Vec::new();
    for (lp, sp) in fn_ir.params.iter().zip(spec.parameters.iter()) {
        if let Some(req) = lp.attr_usize("align") {
            observed_alignments.push((format!("param:{}", sp.name), sp.guaranteed_align, req));
            if !alignment_divides(sp.guaranteed_align, req) {
                violations.push(format!(
                    "parameter `{}` requires align {req} > guaranteed {}",
                    sp.name, sp.guaranteed_align
                ));
            }
        }
    }

    // Run path-complete symbolic CFG engine
    let paths = match explore_symbolic_cfg(module, fn_ir, spec, 64) {
        Ok(p) => p,
        Err(ExecError::SymbolicViolation(msg)) => {
            violations.push(msg);
            return finalize_correspondence(spec, &spec_fp, violations, unsupported, None, ProofStatus::Unproved);
        }
        Err(ExecError::SymbolicUnsupported(msg)) => {
            unsupported.push(msg);
            return finalize_correspondence(spec, &spec_fp, violations, unsupported, None, ProofStatus::Unproved);
        }
        Err(e) => return Err(e),
    };

    // Reject reachable panics or unreachable traps
    for p in &paths {
        if p.outcome == "panic" {
            violations.push(format!(
                "reachable panic call `{}` under admitted preconditions",
                p.panic_callee.as_deref().unwrap_or("unknown")
            ));
        } else if p.outcome == "unreachable" {
            violations.push("reachable `unreachable` instruction".to_string());
        }
    }

    let len_field = SymExpr::FieldLoad {
        region: "param:0".to_string(),
        offset: 8,
        bits: 64,
    };
    let cap_field = SymExpr::FieldLoad {
        region: "param:0".to_string(),
        offset: 16,
        bits: 64,
    };
    let buf_guard = SymExpr::ICmp {
        pred: "ult".to_string(),
        bits: 64,
        lhs: Box::new(len_field.clone()),
        rhs: Box::new(cap_field.clone()),
    };

    // Inspect EVERY poison/overflow flag across all explored effects!
    // Reject `exact`, `disjoint`, `nneg`, `samesign` unconditionally;
    // restrict `allow_nuw_add` STRICTLY to guarded `add nuw (len, 1)` under `ult(len, cap)`.
    let mut has_forbidden_flag = false;
    for p in &paths {
        for eff in &p.effects {
            if eff.kind == "poison_arith" {
                for fl in &eff.flags {
                    match fl.as_str() {
                        "exact" | "disjoint" | "nneg" | "samesign" => {
                            has_forbidden_flag = true;
                            violations.push(format!(
                                "unjustified poison flag `{fl}` on `{}` at {}",
                                eff.target, eff.location
                            ));
                        }
                        "nsw" => {
                            if !spec.allow_nsw_add {
                                has_forbidden_flag = true;
                                violations.push(format!(
                                    "unjustified signed overflow flag `nsw` on `{}` at {}",
                                    eff.target, eff.location
                                ));
                            }
                        }
                        "nuw" => {
                            let is_justified_buf_inc = spec.allow_nuw_add
                                && spec.behavior_kind == BehaviorKind::BufferAppend
                                && eff.target == "add"
                                && eff.path_conds.contains(&buf_guard)
                                && matches!(
                                    &eff.expr,
                                    Some(SymExpr::BinOp { op, bits: 64, lhs, rhs, .. })
                                    if op == "add"
                                        && ((lhs.as_ref() == &len_field && matches!(rhs.as_ref(), SymExpr::Const { value: 1, .. }))
                                            || (rhs.as_ref() == &len_field && matches!(lhs.as_ref(), SymExpr::Const { value: 1, .. })))
                                );
                            if !is_justified_buf_inc {
                                has_forbidden_flag = true;
                                violations.push(format!(
                                    "unjustified unsigned overflow flag `nuw` on `{}` at {}",
                                    eff.target, eff.location
                                ));
                            }
                        }
                        other => {
                            has_forbidden_flag = true;
                            violations.push(format!(
                                "unmodeled poison flag `{other}` on `{}` at {}",
                                eff.target, eff.location
                            ));
                        }
                    }
                }
            }
        }
    }

    let return_paths: Vec<&SymPath> = paths.iter().filter(|p| p.outcome == "return").collect();
    let mut extracted_sexpr_antt = None;
    let mut source_sexpr_antt = None;
    let mut extracted_cmp_pred = None;
    let mut extracted_oob_sentinel = None;
    let mut extracted_inc_op = None;
    let mut observed_field_roles = BTreeMap::new();

    match spec.behavior_kind {
        BehaviorKind::ScalarConvertAdd => {
            if return_paths.len() != 1 {
                violations.push(format!(
                    "scalar_convert_add expected 1 return path, observed {}",
                    return_paths.len()
                ));
            } else if let Some(rv) = &return_paths[0].return_val {
                if !return_paths[0].writes.is_empty() {
                    violations.push("scalar_convert_add must not perform external writes".to_string());
                }
                match sym_expr_to_antt(rv) {
                    Ok(s) => {
                        extracted_sexpr_antt = Some(s);
                        source_sexpr_antt = Some(
                            "(s_zext 64 (s_add 32 (s_param 0) (s_param 1)))".to_string(),
                        );
                    }
                    Err(e) => unsupported.push(e.to_string()),
                }
            } else {
                violations.push("scalar_convert_add returned void".to_string());
            }
        }
        BehaviorKind::SliceLookup => {
            let expected_idx = SymExpr::Param {
                index: 2,
                name: "idx".to_string(),
                bits: 64,
            };
            let expected_len = SymExpr::Param {
                index: 1,
                name: "len".to_string(),
                bits: 64,
            };
            let expected_inbounds_guard = SymExpr::ICmp {
                pred: "ult".to_string(),
                bits: 64,
                lhs: Box::new(expected_idx.clone()),
                rhs: Box::new(expected_len.clone()),
            };
            let expected_oob_guard = SymExpr::ICmp {
                pred: "uge".to_string(),
                bits: 64,
                lhs: Box::new(expected_idx.clone()),
                rhs: Box::new(expected_len.clone()),
            };
            let expected_zext_load = SymExpr::Cast {
                op: "zext".to_string(),
                src_bits: 8,
                dst_bits: 32,
                val: Box::new(SymExpr::ByteLoad {
                    region: "param:0".to_string(),
                    index: Box::new(expected_idx.clone()),
                }),
            };

            let mut saw_inbounds_ok = false;
            let mut saw_oob_ok = false;

            if return_paths.len() == 1 {
                if let Some(SymExpr::Select {
                    cond, tval, fval, ..
                }) = &return_paths[0].return_val
                {
                    if cond.as_ref() == &expected_inbounds_guard
                        && tval.as_ref() == &expected_zext_load
                        && matches!(fval.as_ref(), SymExpr::Const { value, bits: 32 } if (*value & 0xFFFF_FFFF) == 0xFFFF_FFFF)
                    {
                        extracted_cmp_pred = Some("ult".to_string());
                        extracted_oob_sentinel = Some(4_294_967_295);
                        saw_inbounds_ok = true;
                        saw_oob_ok = true;
                    }
                }
            } else {
                for rp in &return_paths {
                    if !rp.writes.is_empty() {
                        violations.push("slice_lookup must not write to memory".to_string());
                    }
                    if rp.path_conds.contains(&expected_inbounds_guard) {
                        extracted_cmp_pred = Some("ult".to_string());
                        if rp.return_val.as_ref() == Some(&expected_zext_load) {
                            saw_inbounds_ok = true;
                        } else {
                            violations.push(format!(
                                "slice_lookup in-bounds path returned {:?}, expected zext i8->i32 ByteLoad(param:0[idx])",
                                rp.return_val
                            ));
                        }
                    } else if rp.path_conds.contains(&expected_oob_guard) {
                        if let Some(SymExpr::Const { value, bits: 32 }) = &rp.return_val {
                            let u32_val = (*value & 0xFFFF_FFFF) as u64;
                            extracted_oob_sentinel = Some(u32_val);
                            if u32_val == 4_294_967_295 {
                                saw_oob_ok = true;
                            } else {
                                violations.push(format!(
                                    "slice_lookup OOB path returned {u32_val}, expected 4294967295 (-1i32)"
                                ));
                            }
                        } else {
                            violations.push(format!(
                                "slice_lookup OOB path returned non-constant {:?}",
                                rp.return_val
                            ));
                        }
                        if rp.effects.iter().any(|e| e.kind == "byte_load") {
                            violations.push("slice_lookup OOB path performed unsafe byte load".to_string());
                        }
                    } else {
                        violations.push(format!(
                            "slice_lookup path has unexpected condition {:?}",
                            rp.path_conds
                        ));
                    }
                }
            }

            if !saw_inbounds_ok {
                violations.push(
                    "slice_lookup missing valid in-bounds `ult(idx, len)` -> `zext i8->i32 ByteLoad` path"
                        .to_string(),
                );
            }
            if !saw_oob_ok {
                violations.push(
                    "slice_lookup missing valid OOB `uge(idx, len)` -> `-1i32` path".to_string(),
                );
            }
        }
        BehaviorKind::BufferAppend => {
            let expected_full_guard = SymExpr::ICmp {
                pred: "uge".to_string(),
                bits: 64,
                lhs: Box::new(len_field.clone()),
                rhs: Box::new(cap_field.clone()),
            };
            let expected_val_param = SymExpr::Param {
                index: 1,
                name: "val".to_string(),
                bits: 8,
            };

            let mut saw_append_ok = false;
            let mut saw_full_ok = false;

            let is_path_bool = |rv: &Option<SymExpr>, conds: &[SymExpr], want: bool| -> bool {
                let want_u = if want { 1u128 } else { 0u128 };
                let inner = match rv {
                    Some(SymExpr::Cast { op, val, .. }) if op == "trunc" || op == "zext" => {
                        val.as_ref()
                    }
                    Some(e) => e,
                    None => return false,
                };
                match inner {
                    SymExpr::Const { value, .. } => (*value & 1) == want_u,
                    other => condition_truth_under(other, conds) == Some(want),
                }
            };

            for rp in &return_paths {
                if rp.path_conds.contains(&buf_guard) {
                    extracted_cmp_pred = Some("ult".to_string());
                    observed_field_roles.insert("len_read".to_string(), 8);
                    observed_field_roles.insert("cap_read".to_string(), 16);

                    if !is_path_bool(&rp.return_val, &rp.path_conds, true) {
                        violations.push(format!(
                            "buf_append append path returned {:?}, expected `i1 true`",
                            rp.return_val
                        ));
                    }

                    let byte_writes: Vec<&SymWrite> =
                        rp.writes.iter().filter(|w| w.kind == "byte").collect();
                    let field_writes: Vec<&SymWrite> =
                        rp.writes.iter().filter(|w| w.kind == "field").collect();

                    if byte_writes.len() != 1 {
                        violations.push(format!(
                            "buf_append append path expected exactly 1 byte write, observed {}",
                            byte_writes.len()
                        ));
                    } else {
                        let bw = byte_writes[0];
                        if bw.region == "field_ptr:param:0@0" {
                            observed_field_roles.insert("ptr_read".to_string(), 0);
                        } else {
                            violations.push(format!(
                                "buf_append byte write targeted wrong region `{}`",
                                bw.region
                            ));
                        }
                        if bw.offset != len_field {
                            violations.push(format!(
                                "buf_append byte write offset {:?} != FieldLoad(param:0@8)",
                                bw.offset
                            ));
                        }
                        if bw.value != expected_val_param {
                            violations.push(format!(
                                "buf_append byte write value {:?} != Param(1, val)",
                                bw.value
                            ));
                        }
                    }

                    if field_writes.len() != 1 {
                        violations.push(format!(
                            "buf_append append path expected exactly 1 field write, observed {}",
                            field_writes.len()
                        ));
                    } else {
                        let fw = field_writes[0];
                        if matches!(fw.offset, SymExpr::Const { value: 8, .. }) {
                            observed_field_roles.insert("len_write".to_string(), 8);
                        } else {
                            violations.push(format!(
                                "buf_append field write offset {:?} != 8",
                                fw.offset
                            ));
                        }
                        let is_exact_inc = match &fw.value {
                            SymExpr::BinOp { op, bits: 64, lhs, rhs, .. } if op == "add" => {
                                (lhs.as_ref() == &len_field
                                    && matches!(rhs.as_ref(), SymExpr::Const { value: 1, .. }))
                                    || (rhs.as_ref() == &len_field
                                        && matches!(lhs.as_ref(), SymExpr::Const { value: 1, .. }))
                            }
                            _ => false,
                        };
                        if is_exact_inc {
                            extracted_inc_op = Some("add".to_string());
                        } else {
                            violations.push(format!(
                                "buf_append length store value {:?} != exact `len + 1`",
                                fw.value
                            ));
                        }
                    }
                    saw_append_ok = true;
                } else if rp.path_conds.contains(&expected_full_guard) {
                    if !is_path_bool(&rp.return_val, &rp.path_conds, false) {
                        violations.push(format!(
                            "buf_append full path returned {:?}, expected `i1 false`",
                            rp.return_val
                        ));
                    }
                    if !rp.writes.is_empty() {
                        violations.push(format!(
                            "buf_append full path must perform ZERO writes (observed {})",
                            rp.writes.len()
                        ));
                    }
                    saw_full_ok = true;
                } else {
                    violations.push(format!(
                        "buf_append path has unexpected condition {:?}",
                        rp.path_conds
                    ));
                }
            }

            if !saw_append_ok {
                violations.push("buf_append missing valid append (`ult len, cap`) path".to_string());
            }
            if !saw_full_ok {
                violations.push("buf_append missing valid full (`uge len, cap`) path".to_string());
            }
        }
    }

    let facts = ExtractedLlvmFacts {
        function_name: spec.function_name.clone(),
        language: spec.language,
        profile_id: spec.profile_id.clone(),
        opt_level: spec.opt_level,
        pointer_width_bits: dl.pointer_width_bits(),
        pointer_align_bytes: dl.pointer_align_bytes(),
        observed_alignments,
        observed_field_roles,
        extracted_sexpr_antt,
        source_sexpr_antt,
        extracted_cmp_pred,
        extracted_oob_sentinel,
        extracted_inc_op,
        extracted_has_forbidden_flag: has_forbidden_flag,
        symbolic_paths_explored: paths.len(),
        llvm_function_digest: fn_ir.canonical_digest()?,
        llvm_module_raw_sha256: module.raw_sha256.clone(),
    };

    finalize_correspondence(
        spec,
        &spec_fp,
        violations,
        unsupported,
        Some(facts),
        ProofStatus::Unproved,
    )
}

fn finalize_correspondence(
    spec: &SourceFunctionSpec,
    spec_fp: &str,
    violations: Vec<String>,
    unsupported: Vec<String>,
    facts: Option<ExtractedLlvmFacts>,
    dual_kernel_replay: ProofStatus,
) -> Result<LlvmCorrespondenceResult, ExecError> {
    let llvm_refinement = if !violations.is_empty() {
        ProofStatus::Violated
    } else if !unsupported.is_empty() {
        ProofStatus::Unsupported
    } else {
        ProofStatus::Proved
    };

    let overall_outcome = if llvm_refinement != ProofStatus::Proved {
        llvm_refinement
    } else if dual_kernel_replay != ProofStatus::Proved {
        dual_kernel_replay
    } else if spec.source_correspondence_status == ProofStatus::Proved {
        ProofStatus::Proved
    } else {
        ProofStatus::Conditional
    };

    #[derive(Serialize)]
    struct CorrSeal<'a> {
        extracted_facts: &'a Option<ExtractedLlvmFacts>,
        function_name: &'a str,
        language: ProjectLanguage,
        llvm_refinement: ProofStatus,
        profile_id: &'a str,
        spec_fingerprint: &'a str,
        target_id: &'a str,
    }

    let correspondence_fingerprint = canonical_json_sha256(&CorrSeal {
        extracted_facts: &facts,
        function_name: &spec.function_name,
        language: spec.language,
        llvm_refinement,
        profile_id: &spec.profile_id,
        spec_fingerprint: spec_fp,
        target_id: &spec.target_id,
    })?;

    Ok(LlvmCorrespondenceResult {
        function_name: spec.function_name.clone(),
        target_id: spec.target_id.clone(),
        language: spec.language,
        profile_id: spec.profile_id.clone(),
        spec_fingerprint: spec_fp.to_string(),
        source_correspondence: spec.source_correspondence_status,
        llvm_refinement,
        dual_kernel_replay,
        overall_outcome,
        violations,
        unsupported_constructs: unsupported,
        extracted_facts: facts,
        correspondence_fingerprint,
    })
}

/// Sealed LLVM IR correspondence + dual-kernel AnTT replay evidence.
///
/// Custom `Deserialize` fails closed on `progress.discharged_by_safety == true`,
/// unknown fields, or inconsistent stage separation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LlvmVerificationEvidence {
    pub schema_version: u32,
    pub evidence_kind: String,
    pub correspondence: LlvmCorrespondenceResult,
    pub antt_receipt: AnTTReceipt,
    pub progress: ProgressRecord,
    pub evidence_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LlvmVerificationEvidenceWire {
    schema_version: u32,
    evidence_kind: String,
    correspondence: LlvmCorrespondenceResult,
    antt_receipt: AnTTReceipt,
    progress: ProgressRecord,
    evidence_sha256: String,
}

impl<'de> Deserialize<'de> for LlvmVerificationEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = LlvmVerificationEvidenceWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.evidence_kind != "checked-llvm-ir-correspondence" {
            return Err(serde::de::Error::custom(
                "LlvmVerificationEvidence.evidence_kind must be `checked-llvm-ir-correspondence`",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            evidence_kind: raw.evidence_kind,
            correspondence: raw.correspondence,
            antt_receipt: raw.antt_receipt,
            progress: raw.progress,
            evidence_sha256: raw.evidence_sha256,
        })
    }
}

impl LlvmVerificationEvidence {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            antt_receipt: &'a AnTTReceipt,
            correspondence: &'a LlvmCorrespondenceResult,
            evidence_kind: &'a str,
            progress: &'a ProgressRecord,
            schema_version: u32,
        }
        Ok(canonical_json_sha256(&Seal {
            antt_receipt: &self.antt_receipt,
            correspondence: &self.correspondence,
            evidence_kind: &self.evidence_kind,
            progress: &self.progress,
            schema_version: self.schema_version,
        })?)
    }

    /// Re-verify every fail-closed cryptographic & stage-separation invariant.
    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != 1 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "unsupported LlvmVerificationEvidence schema_version {}",
                self.schema_version
            )));
        }
        if self.evidence_kind != "checked-llvm-ir-correspondence" {
            return Err(ExecError::ReceiptIntegrity(format!(
                "invalid LlvmVerificationEvidence evidence_kind `{}`",
                self.evidence_kind
            )));
        }
        self.progress.validate()?;
        self.antt_receipt.verify_integrity()?;

        // Recompute inner correspondence_fingerprint
        #[derive(Serialize)]
        struct CorrSeal<'a> {
            extracted_facts: &'a Option<ExtractedLlvmFacts>,
            function_name: &'a str,
            language: ProjectLanguage,
            llvm_refinement: ProofStatus,
            profile_id: &'a str,
            spec_fingerprint: &'a str,
            target_id: &'a str,
        }
        let expected_corr_fp = canonical_json_sha256(&CorrSeal {
            extracted_facts: &self.correspondence.extracted_facts,
            function_name: &self.correspondence.function_name,
            language: self.correspondence.language,
            llvm_refinement: self.correspondence.llvm_refinement,
            profile_id: &self.correspondence.profile_id,
            spec_fingerprint: &self.correspondence.spec_fingerprint,
            target_id: &self.correspondence.target_id,
        })?;
        if self.correspondence.correspondence_fingerprint != expected_corr_fp {
            return Err(ExecError::ReceiptIntegrity(format!(
                "correspondence_fingerprint mismatch: expected `{expected_corr_fp}`, got `{}`",
                self.correspondence.correspondence_fingerprint
            )));
        }

        if !is_valid_sha256_hex(&self.evidence_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "evidence_sha256 is not a valid lowercase 64-hex digest".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if self.evidence_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "LlvmVerificationEvidence SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.evidence_sha256
            )));
        }
        if self.correspondence.overall_outcome == ProofStatus::Proved
            || self.correspondence.overall_outcome == ProofStatus::Conditional
        {
            if self.correspondence.llvm_refinement != ProofStatus::Proved
                || self.correspondence.dual_kernel_replay != ProofStatus::Proved
                || self.antt_receipt.verdict != DualKernelVerdict::Passed
            {
                return Err(ExecError::ReceiptIntegrity(
                    "stage separation violation: passing outcome without proved refinement and dual-kernel pass"
                        .to_string(),
                ));
            }
            for req_thm in [
                "llvm_obligations.datalayout_ptr_width_ok",
                "llvm_obligations.alignment_obligations_ok",
                "llvm_obligations.overflow_flag_sound",
                "llvm_obligations.behavior_refinement",
            ] {
                if !self
                    .antt_receipt
                    .dual_kernel
                    .shown_theorems
                    .iter()
                    .any(|t| t == req_thm)
                {
                    return Err(ExecError::ReceiptIntegrity(format!(
                        "LlvmVerificationEvidence missing required dual-kernel theorem `{req_thm}`"
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Generate IR-bound AnTT obligations referencing `LlvmCorrespondence.antt` and
/// replay them through BOTH AnTT kernels (`antt check` + `antt-core --kernel both`,
/// ZERO `--allow-axioms`, ZERO `--allow-holes`).
pub fn verify_llvm_correspondence_dual_kernel(
    runner: &AnTTRunner,
    module: &LlvmModule,
    spec: &SourceFunctionSpec,
    extraction_receipt: Option<&LlvmExtractionReceipt>,
) -> Result<LlvmVerificationEvidence, ExecError> {
    let mut corr = check_llvm_correspondence(module, spec, extraction_receipt)?;
    if corr.llvm_refinement != ProofStatus::Proved {
        return Err(ExecError::SymbolicViolation(format!(
            "refusing dual-kernel positive replay for non-proved LLVM refinement ({}): violations={:?}, unsupported={:?}",
            corr.llvm_refinement, corr.violations, corr.unsupported_constructs
        )));
    }
    let facts = corr.extracted_facts.as_ref().ok_or_else(|| {
        ExecError::SymbolicViolation("missing extracted LLVM facts for AnTT replay".to_string())
    })?;
    let lib = find_exec_library("llvm_ir/LlvmCorrespondence").ok_or_else(|| {
        ExecError::Library("missing packaged llvm_ir/LlvmCorrespondence".to_string())
    })?;

    let package = "llvm_obligations";
    let align_expr = if facts.observed_alignments.is_empty() {
        "true".to_string()
    } else {
        facts
            .observed_alignments
            .iter()
            .map(|(_, g, o)| format!("align_ok {g} {o}"))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    let forbidden_flag_bit = usize::from(facts.extracted_has_forbidden_flag);

    let mut lines = vec![
        format!("-- IR-bound LLVM correspondence obligations for {}", spec.function_name),
        format!("-- LLVM IR SHA-256: {}", facts.llvm_module_raw_sha256),
        "pub mod LlvmCorrespondence".to_string(),
        "from Prim.Native.Nat use ℕ, ◌<◌".to_string(),
        "from native.Bool use eqb".to_string(),
        "from std.Bool use true, false, cond, ◌&&◌".to_string(),
        "from std.Path use ◌≡◌, refl".to_string(),
        format!(
            "from {package}.LlvmCorrespondence use U32_MOD, U64_MOD, SENTINEL_OOB, \
            align_ok, field_offset_ok, ptr_width_ok, no_uwrap_add, inbounds_byte_ok, \
            CmpPred, p_ult, p_ule, p_ugt, p_uge, p_eq, p_ne, \
            SExpr, s_const, s_param, s_add, s_sub, s_mul, s_and, s_or, s_xor, \
            s_zext, s_trunc, s_cmp, s_not, s_select, eval_sexpr, \
            scalar_add_nuw_unsound_witness, \
            mir_slice_lookup, llvm_slice_from_ir, slice_gep_inbounds_justified, slice_lookup_empty_safe, \
            mir_buf_append, llvm_buf_from_ir, buf_append_nuw_justified, \
            buf_append_gep_inbounds_justified, buf_append_full_unchanged"
        ),
        String::new(),
        format!(
            "pub datalayout_ptr_width_ok : ptr_width_ok {} {} ≡ true",
            facts.pointer_width_bits, spec.pointer_width_bits
        ),
        "datalayout_ptr_width_ok = refl".to_string(),
        String::new(),
        format!("pub alignment_obligations_ok : {align_expr} ≡ true"),
        "alignment_obligations_ok = refl".to_string(),
        String::new(),
        format!("pub overflow_flag_sound : eqb {forbidden_flag_bit} 0 ≡ true"),
        "overflow_flag_sound = refl".to_string(),
        String::new(),
    ];

    let mut theorems = vec![
        format!("{package}.datalayout_ptr_width_ok"),
        format!("{package}.alignment_obligations_ok"),
        format!("{package}.overflow_flag_sound"),
    ];

    match spec.behavior_kind {
        BehaviorKind::ScalarConvertAdd => {
            let ext = facts.extracted_sexpr_antt.as_deref().ok_or_else(|| {
                ExecError::SymbolicViolation("missing extracted SExpr".to_string())
            })?;
            let src = facts.source_sexpr_antt.as_deref().ok_or_else(|| {
                ExecError::SymbolicViolation("missing source SExpr".to_string())
            })?;
            lines.extend([
                "abbrev pub extracted_llvm_expr : SExpr".to_string(),
                format!("extracted_llvm_expr = {ext}"),
                String::new(),
                "abbrev pub source_mir_expr : SExpr".to_string(),
                format!("source_mir_expr = {src}"),
                String::new(),
                "pub behavior_refinement : (p0 : ℕ) → (p1 : ℕ) → p0 < 4294967296 → p1 < 4294967296 → \
                 eval_sexpr extracted_llvm_expr (λ idx. cond (eqb idx 0) p0 (cond (eqb idx 1) p1 (0))) \
                 ≡ eval_sexpr source_mir_expr (λ idx. cond (eqb idx 0) p0 (cond (eqb idx 1) p1 (0)))"
                    .to_string(),
                "behavior_refinement p0 p1 h0 h1 = grind_qf".to_string(),
                String::new(),
                "pub nuw_rejection_witness : no_uwrap_add U32_MOD 4294967295 1 ≡ false".to_string(),
                "nuw_rejection_witness = scalar_add_nuw_unsound_witness".to_string(),
                String::new(),
            ]);
            theorems.push(format!("{package}.behavior_refinement"));
            theorems.push(format!("{package}.nuw_rejection_witness"));
        }
        BehaviorKind::SliceLookup => {
            let pred_ctor = cmp_pred_to_antt(
                facts.extracted_cmp_pred.as_deref().unwrap_or("invalid"),
            )?;
            let oob_val = facts.extracted_oob_sentinel.unwrap_or(0);
            lines.extend([
                format!(
                    "pub behavior_refinement : (len idx byte_val : ℕ) → \
                     llvm_slice_from_ir {pred_ctor} {oob_val} len idx byte_val ≡ mir_slice_lookup len idx byte_val"
                ),
                "behavior_refinement len idx byte_val = grind_qf".to_string(),
                String::new(),
                "pub gep_inbounds_obligation : (len idx : ℕ) → idx < len → inbounds_byte_ok idx len ≡ true"
                    .to_string(),
                "gep_inbounds_obligation = slice_gep_inbounds_justified".to_string(),
                String::new(),
                format!(
                    "pub empty_slice_obligation : (idx byte_val : ℕ) → \
                     llvm_slice_from_ir {pred_ctor} {oob_val} 0 idx byte_val ≡ SENTINEL_OOB"
                ),
                "empty_slice_obligation idx byte_val = grind_qf".to_string(),
                String::new(),
            ]);
            theorems.push(format!("{package}.behavior_refinement"));
            theorems.push(format!("{package}.gep_inbounds_obligation"));
            theorems.push(format!("{package}.empty_slice_obligation"));
        }
        BehaviorKind::BufferAppend => {
            let ptr_off = facts.observed_field_roles.get("ptr_read").copied().unwrap_or(999);
            let len_read = facts.observed_field_roles.get("len_read").copied().unwrap_or(999);
            let cap_read = facts.observed_field_roles.get("cap_read").copied().unwrap_or(999);
            let len_write = facts.observed_field_roles.get("len_write").copied().unwrap_or(999);
            let pred_ctor = cmp_pred_to_antt(
                facts.extracted_cmp_pred.as_deref().unwrap_or("invalid"),
            )?;
            let is_add = if facts.extracted_inc_op.as_deref() == Some("add") {
                "true"
            } else {
                "false"
            };
            lines.extend([
                format!(
                    "pub field_offsets_ok : field_offset_ok {ptr_off} 0 && \
                     field_offset_ok {len_read} 8 && field_offset_ok {cap_read} 16 && \
                     field_offset_ok {len_write} 8 ≡ true"
                ),
                "field_offsets_ok = refl".to_string(),
                String::new(),
                "pub nuw_precondition_discharge : (len cap : ℕ) → len < cap → cap < U64_MOD → \
                 no_uwrap_add U64_MOD len 1 ≡ true"
                    .to_string(),
                "nuw_precondition_discharge = buf_append_nuw_justified".to_string(),
                String::new(),
                format!(
                    "pub behavior_refinement : (len cap val : ℕ) → cap < U64_MOD → \
                     llvm_buf_from_ir {pred_ctor} {is_add} len cap val ≡ mir_buf_append len cap val"
                ),
                "behavior_refinement len cap val h_cap = grind_qf".to_string(),
                String::new(),
                "pub gep_inbounds_obligation : (len cap : ℕ) → len < cap → inbounds_byte_ok len cap ≡ true"
                    .to_string(),
                "gep_inbounds_obligation = buf_append_gep_inbounds_justified".to_string(),
                String::new(),
            ]);
            theorems.push(format!("{package}.field_offsets_ok"));
            theorems.push(format!("{package}.nuw_precondition_discharge"));
            theorems.push(format!("{package}.behavior_refinement"));
            theorems.push(format!("{package}.gep_inbounds_obligation"));
        }
    }

    let mut proj = AnTTProjectInput::new(package);
    proj.add_file("src/LlvmCorrespondence.antt", lib.content);
    proj.add_file("src/Lib.antt", lines.join("\n"));
    for t in &theorems {
        proj.show_theorem(t.clone());
    }

    let antt_receipt = runner.verify_project(&proj)?;
    antt_receipt.verify_integrity()?;
    corr.dual_kernel_replay = if antt_receipt.verdict == DualKernelVerdict::Passed {
        ProofStatus::Proved
    } else {
        ProofStatus::Unproved
    };
    corr.overall_outcome = if corr.dual_kernel_replay == ProofStatus::Proved {
        if corr.source_correspondence == ProofStatus::Proved {
            ProofStatus::Proved
        } else {
            ProofStatus::Conditional
        }
    } else {
        ProofStatus::Unproved
    };

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "LLVM IR correspondence proves safety/refinement only; termination/liveness progress is tracked separately"
                .to_string(),
        ],
    };

    let mut ev = LlvmVerificationEvidence {
        schema_version: 1,
        evidence_kind: "checked-llvm-ir-correspondence".to_string(),
        correspondence: corr,
        antt_receipt,
        progress,
        evidence_sha256: String::new(),
    };
    ev.evidence_sha256 = ev.compute_sha256()?;
    ev.verify_integrity()?;
    Ok(ev)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered_stack_overlap_matches_full_scan() {
        let mut slots = BTreeMap::new();
        // Adjacent slots, gaps, an empty slot before a wider one, and a
        // saturating end. Query both populated and absent regions.
        for region in ["a", "c"] {
            for (off, size_bytes) in [(0, 4), (4, 2), (8, 0), (10, 4), (usize::MAX - 2, 4)] {
                slots.insert(
                    (region.to_owned(), off),
                    SymMemSlot {
                        expr: SymExpr::Const { value: 0, bits: 32 },
                        llvm_type: "i32".into(),
                        size_bytes,
                        bits: 32,
                        is_ptr: false,
                    },
                );
            }
        }
        for region in ["a", "b", "c"] {
            for off in (0usize..=16).chain(usize::MAX - 4..=usize::MAX) {
                for size in (0..=16).chain([usize::MAX]) {
                    let key = (region.to_owned(), off);
                    let expected = slots.iter().find_map(|((reg, start), slot)| {
                        (reg == region
                            && *start < off.saturating_add(size)
                            && off < start.saturating_add(slot.size_bytes))
                        .then_some((*start, slot))
                    });
                    assert_eq!(
                        first_stack_overlap(&slots, &key, size),
                        expected,
                        "{region} offset {off}, size {size}"
                    );
                }
            }
        }
    }
}
