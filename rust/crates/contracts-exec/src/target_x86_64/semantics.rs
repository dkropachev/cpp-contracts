//! System V AMD64 ABI symbolic CFG executor over decoded raw x86-64 instructions (#203).
//!
//! Tracks all 16 GP registers (`rax..r15`) with exact 64/32/16/8-bit semantics
//! (`XPartialMerge` for 8/16-bit writes; zero-extension for 32-bit writes),
//! exact `RFLAGS` provenance (`ZF`, `CF`, `SF`, `OF`), stack spills + 128-byte
//! red zone, 16-byte stack alignment before every `call`, balanced `rsp` at `ret`,
//! callee-saved register preservation (`rbx`, `rbp`, `r12..r15`), relocation-resolved
//! calls, acyclic CFG enforcement, and panic/trap (`ud2`/`core::panicking`) detection.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::llvm_ir::SourceFunctionSpec;
use crate::target_x86_64::decoder::{DecodedFunction, DecodedInstruction, Operand, REGS_64};

pub const ABI_ARG_REGS: [&str; 6] = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
pub const ABI_CALLEE_SAVED: [&str; 6] = ["rbx", "rbp", "r12", "r13", "r14", "r15"];
pub const ABI_CALLER_SAVED: [&str; 9] = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"];

fn mask_bits(bits: u8) -> u128 {
    match bits {
        0 => 0,
        64 => u64::MAX as u128,
        b => (1u128 << b) - 1,
    }
}

fn sext_int(val: u128, src_bits: u8, dst_bits: u8) -> u128 {
    let u = val & mask_bits(src_bits);
    let sign = 1u128 << (src_bits - 1);
    let signed = if (u & sign) != 0 {
        (u as i128) - ((1u128 << src_bits) as i128)
    } else {
        u as i128
    };
    (signed as u128) & mask_bits(dst_bits)
}

fn is_rust_panic_symbol(name: &str) -> bool {
    (name.starts_with("_RNv") && name.contains("4core9panicking"))
        || name.starts_with("_ZN4core9panicking")
}

/// Symbolic x86-64 architectural expression AST (with `XPartialMerge` for 8/16-bit writes).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum XExpr {
    Const { value: u128, bits: u8 },
    Param { index: usize, name: String, bits: u8, reg: String },
    CalleeSaved(String),
    UndefReg(String),
    StackPtr { delta: i64 },
    Ptr {
        region: String,
        offset: Box<XExpr>,
        nonnull_kind: String,
    },
    GotSymbol(String),
    FieldLoad {
        region: String,
        offset: usize,
        width_bytes: usize,
        signed: bool,
    },
    MemLoad {
        region: String,
        offset: Box<XExpr>,
        width_bytes: usize,
        signed: bool,
    },
    CallResult {
        call_index: usize,
        symbol: String,
        bits: u8,
    },
    BinOp {
        op: String,
        bits: u8,
        lhs: Box<XExpr>,
        rhs: Box<XExpr>,
    },
    UnaryOp {
        op: String,
        bits: u8,
        val: Box<XExpr>,
    },
    Cast {
        op: String, // "zext" | "sext" | "trunc"
        src_bits: u8,
        dst_bits: u8,
        val: Box<XExpr>,
    },
    /// Writing `low` (`low_bits` wide: 8 or 16) into the low bits of 64-bit `upper`.
    PartialMerge {
        upper: Box<XExpr>,
        low: Box<XExpr>,
        low_bits: u8,
    },
    Cond(Box<XCond>),
    Select {
        cond: Box<XCond>,
        tval: Box<XExpr>,
        fval: Box<XExpr>,
        bits: u8,
    },
}

/// Symbolic boolean condition derived from x86-64 `RFLAGS`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct XCond {
    pub pred: String,
    pub bits: u8,
    pub lhs: XExpr,
    pub rhs: XExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum XFlags {
    Undef,
    Cmp { bits: u8, lhs: XExpr, rhs: XExpr },
    Add { bits: u8, lhs: XExpr, rhs: XExpr, result: XExpr },
    IncDec {
        bits: u8,
        old_val: XExpr,
        delta: i8, // +1 for inc, -1 for dec
        result: XExpr,
        prev_flags: Box<XFlags>,
    },
    Test { bits: u8, result: XExpr },
}

/// Recorded external memory store effect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct XStoreEffect {
    pub offset_insn: usize,
    pub region: String,
    pub offset: XExpr,
    pub value: XExpr,
    pub width_bytes: usize,
}

/// Recorded call effect with 16-byte stack alignment audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct XCallEffect {
    pub offset_insn: usize,
    pub symbol: String,
    pub reloc_type: String,
    pub rsp_delta_at_call: i64,
    pub stack_aligned_16: bool,
}

/// Single explored symbolic x86-64 execution path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86Path {
    pub conditions: Vec<XCond>,
    pub return_value: Option<XExpr>,
    pub stores: Vec<XStoreEffect>,
    pub calls: Vec<XCallEffect>,
    pub rsp_delta_at_ret: i64,
    pub callee_saved_preserved: BTreeMap<String, bool>,
    pub terminated_by: String, // "ret" | "dead-panic" | "trap"
    pub insn_count: usize,
}

/// Aggregate summary of symbolic execution across all reachable x86-64 paths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86SymbolicSummary {
    pub return_paths: Vec<X86Path>,
    pub dead_panic_paths: Vec<X86Path>,
    pub trap_paths: Vec<X86Path>,
    pub callee_saved_mask: u64,
    pub callee_saved_all_preserved: bool,
    pub stack_balanced_all_paths: bool,
    pub max_abs_rsp_delta_at_ret: u64,
    pub all_calls_stack_aligned_16: bool,
    pub observed_store_widths: Vec<usize>,
    pub observed_calls: Vec<XCallEffect>,
}

fn negate_pred(pred: &str) -> &'static str {
    match pred {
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
        "add_of" => "add_nof",
        "add_nof" => "add_of",
        "add_cf" => "add_ncf",
        "add_ncf" => "add_cf",
        "sbit" => "nsbit",
        "nsbit" => "sbit",
        _ => "ne",
    }
}

fn negate_cond(c: &XCond) -> XCond {
    XCond {
        pred: negate_pred(&c.pred).to_string(),
        bits: c.bits,
        lhs: c.lhs.clone(),
        rhs: c.rhs.clone(),
    }
}

pub fn trunc_x(val: XExpr, dst_bits: u8) -> XExpr {
    match val {
        XExpr::Const { value, .. } => XExpr::Const {
            value: value & mask_bits(dst_bits),
            bits: dst_bits,
        },
        XExpr::Param { bits, .. } if bits == dst_bits => val,
        XExpr::PartialMerge { low, low_bits, .. } if low_bits == dst_bits => *low,
        XExpr::PartialMerge { low, low_bits, .. } if low_bits > dst_bits => trunc_x(*low, dst_bits),
        XExpr::Cast {
            op,
            src_bits,
            val: inner,
            ..
        } if op == "zext" && src_bits <= dst_bits => {
            if src_bits == dst_bits {
                *inner
            } else {
                XExpr::Cast {
                    op: "zext".to_string(),
                    src_bits,
                    dst_bits,
                    val: inner,
                }
            }
        }
        XExpr::Cast {
            op,
            src_bits,
            val: inner,
            ..
        } if op == "sext" && src_bits == dst_bits => *inner,
        XExpr::BinOp { bits, .. } if bits == dst_bits => val,
        XExpr::Cond(_) if dst_bits == 8 => val,
        other => XExpr::Cast {
            op: "trunc".to_string(),
            src_bits: 64,
            dst_bits,
            val: Box::new(other),
        },
    }
}

fn zext_x(val: XExpr, src_bits: u8, dst_bits: u8) -> XExpr {
    if src_bits == dst_bits {
        return val;
    }
    if let XExpr::Const { value, .. } = val {
        return XExpr::Const {
            value: value & mask_bits(src_bits),
            bits: dst_bits,
        };
    }
    XExpr::Cast {
        op: "zext".to_string(),
        src_bits,
        dst_bits,
        val: Box::new(val),
    }
}

fn sext_x(val: XExpr, src_bits: u8, dst_bits: u8) -> XExpr {
    if src_bits == dst_bits {
        return val;
    }
    if let XExpr::Const { value, .. } = val {
        return XExpr::Const {
            value: sext_int(value, src_bits, dst_bits),
            bits: dst_bits,
        };
    }
    XExpr::Cast {
        op: "sext".to_string(),
        src_bits,
        dst_bits,
        val: Box::new(val),
    }
}

fn simplify_x(expr: XExpr) -> XExpr {
    match expr {
        XExpr::BinOp { op, bits, lhs, rhs } => {
            let l = simplify_x(*lhs);
            let r = simplify_x(*rhs);
            if op == "xor" && l == r {
                return XExpr::Const { value: 0, bits };
            }
            if op == "xor" && bits == 8 {
                // `xorb $-1, %al` (or `xor al, 0xff`) flips boolean/bit0 when applied to a Cond!
                if let (XExpr::Cond(c), XExpr::Const { value, .. }) = (&l, &r) {
                    if (*value & 0xFF) == 0xFF || (*value & 0xFF) == 1 {
                        return XExpr::Cond(Box::new(negate_cond(c)));
                    }
                }
            }
            if op == "and" {
                let all_ones = mask_bits(bits);
                if matches!(r, XExpr::Const { value, .. } if (value & all_ones) == all_ones) {
                    return l;
                }
                if matches!(l, XExpr::Const { value, .. } if (value & all_ones) == all_ones) {
                    return r;
                }
            }
            if op == "and" && bits == 8 {
                if let (XExpr::Cond(c), XExpr::Const { value: 1, .. })
                | (XExpr::Const { value: 1, .. }, XExpr::Cond(c)) = (&l, &r)
                {
                    return XExpr::Cond(c.clone());
                }
            }
            if op == "add" && bits == 64 {
                if matches!(l, XExpr::Const { value: 0, .. }) {
                    return r;
                }
                if matches!(r, XExpr::Const { value: 0, .. }) {
                    return l;
                }
                // Pointer + integer offset arithmetic (e.g., Rust -O0 `add rax, rdx` for slice indexing)
                match (&l, &r) {
                    (
                        XExpr::Ptr {
                            region,
                            offset,
                            nonnull_kind,
                        },
                        other,
                    ) if !matches!(other, XExpr::Ptr { .. } | XExpr::StackPtr { .. }) => {
                        let new_off = simplify_x(XExpr::BinOp {
                            op: "add".to_string(),
                            bits: 64,
                            lhs: offset.clone(),
                            rhs: Box::new(other.clone()),
                        });
                        return XExpr::Ptr {
                            region: region.clone(),
                            offset: Box::new(new_off),
                            nonnull_kind: nonnull_kind.clone(),
                        };
                    }
                    (
                        other,
                        XExpr::Ptr {
                            region,
                            offset,
                            nonnull_kind,
                        },
                    ) if !matches!(other, XExpr::Ptr { .. } | XExpr::StackPtr { .. }) => {
                        let new_off = simplify_x(XExpr::BinOp {
                            op: "add".to_string(),
                            bits: 64,
                            lhs: offset.clone(),
                            rhs: Box::new(other.clone()),
                        });
                        return XExpr::Ptr {
                            region: region.clone(),
                            offset: Box::new(new_off),
                            nonnull_kind: nonnull_kind.clone(),
                        };
                    }
                    _ => {}
                }
            }
            if let (XExpr::Const { value: a, .. }, XExpr::Const { value: b, .. }) = (&l, &r) {
                let m = mask_bits(bits);
                let lv = a & m;
                let rv = b & m;
                let res = match op.as_str() {
                    "add" => Some(lv.wrapping_add(rv) & m),
                    "sub" => Some(lv.wrapping_sub(rv) & m),
                    "mul" => Some(lv.wrapping_mul(rv) & m),
                    "and" => Some(lv & rv),
                    "or" => Some(lv | rv),
                    "xor" => Some(lv ^ rv),
                    _ => None,
                };
                if let Some(v) = res {
                    return XExpr::Const { value: v, bits };
                }
            }
            XExpr::BinOp {
                op,
                bits,
                lhs: Box::new(l),
                rhs: Box::new(r),
            }
        }
        other => other,
    }
}

fn eval_cond_from_flags(cc: &str, flags: &XFlags) -> Result<XCond, ExecError> {
    match flags {
        XFlags::Undef => Err(ExecError::X86Violation(format!(
            "condition `{cc}` reads undefined RFLAGS"
        ))),
        XFlags::Cmp { bits, lhs, rhs } => {
            if let (XExpr::Cond(c), XExpr::Const { value: 0, .. })
            | (XExpr::Const { value: 0, .. }, XExpr::Cond(c)) = (lhs, rhs)
            {
                if cc == "ne" {
                    return Ok((**c).clone());
                }
                if cc == "e" {
                    return Ok(negate_cond(c));
                }
            }
            if let (XExpr::Cond(c), XExpr::Const { value: 1, .. })
            | (XExpr::Const { value: 1, .. }, XExpr::Cond(c)) = (lhs, rhs)
            {
                if cc == "e" {
                    return Ok((**c).clone());
                }
                if cc == "ne" {
                    return Ok(negate_cond(c));
                }
            }
            let pred = match cc {
                "e" => "eq",
                "ne" => "ne",
                "b" => "ult",
                "ae" => "uge",
                "be" => "ule",
                "a" => "ugt",
                "l" => "slt",
                "ge" => "sge",
                "le" => "sle",
                "g" => "sgt",
                _ => {
                    return Err(ExecError::X86Unsupported(format!(
                        "unsupported cmp condition code `{cc}`"
                    )));
                }
            };
            Ok(XCond {
                pred: pred.to_string(),
                bits: *bits,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            })
        }
        XFlags::Add { bits, lhs, rhs, result } => {
            let zero = XExpr::Const {
                value: 0,
                bits: *bits,
            };
            match cc {
                "o" => Ok(XCond {
                    pred: "add_of".to_string(),
                    bits: *bits,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                }),
                "no" => Ok(XCond {
                    pred: "add_nof".to_string(),
                    bits: *bits,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                }),
                "b" => Ok(XCond {
                    pred: "add_cf".to_string(),
                    bits: *bits,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                }),
                "ae" => Ok(XCond {
                    pred: "add_ncf".to_string(),
                    bits: *bits,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                }),
                "e" => Ok(XCond {
                    pred: "eq".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "ne" => Ok(XCond {
                    pred: "ne".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "s" => Ok(XCond {
                    pred: "sbit".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "ns" => Ok(XCond {
                    pred: "nsbit".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                _ => Err(ExecError::X86Unsupported(format!(
                    "unsupported add-flags condition `{cc}`"
                ))),
            }
        }
        XFlags::IncDec {
            bits,
            old_val,
            delta,
            result,
            prev_flags,
        } => {
            let zero = XExpr::Const {
                value: 0,
                bits: *bits,
            };
            let one = XExpr::Const {
                value: 1,
                bits: *bits,
            };
            match cc {
                // `inc`/`dec` preserve CF from `prev_flags`!
                "b" | "ae" => eval_cond_from_flags(cc, prev_flags),
                "e" => Ok(XCond {
                    pred: "eq".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "ne" => Ok(XCond {
                    pred: "ne".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "s" => Ok(XCond {
                    pred: "sbit".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "ns" => Ok(XCond {
                    pred: "nsbit".to_string(),
                    bits: *bits,
                    lhs: result.clone(),
                    rhs: zero,
                }),
                "o" if *delta == 1 => Ok(XCond {
                    pred: "add_of".to_string(),
                    bits: *bits,
                    lhs: old_val.clone(),
                    rhs: one,
                }),
                "no" if *delta == 1 => Ok(XCond {
                    pred: "add_nof".to_string(),
                    bits: *bits,
                    lhs: old_val.clone(),
                    rhs: one,
                }),
                _ => Err(ExecError::X86Unsupported(format!(
                    "unsupported inc/dec condition `{cc}` (delta={delta})"
                ))),
            }
        }
        XFlags::Test { bits, result } => {
            let zero = XExpr::Const {
                value: 0,
                bits: *bits,
            };
            // Unwrap `test al, al` on a Cond directly!
            if let XExpr::Cond(c) = result {
                return match cc {
                    "ne" => Ok((**c).clone()),
                    "e" => Ok(negate_cond(c)),
                    _ => Err(ExecError::X86Unsupported(format!(
                        "unsupported test condition `{cc}` on boolean"
                    ))),
                };
            }
            let pred = match cc {
                "e" => "eq",
                "ne" => "ne",
                "s" => "sbit",
                "ns" => "nsbit",
                _ => {
                    return Err(ExecError::X86Unsupported(format!(
                        "unsupported test condition `{cc}`"
                    )));
                }
            };
            Ok(XCond {
                pred: pred.to_string(),
                bits: *bits,
                lhs: result.clone(),
                rhs: zero,
            })
        }
    }
}

fn xcond_truth_under(cond: &XCond, path_conds: &[XCond]) -> Option<bool> {
    if path_conds.contains(cond) {
        return Some(true);
    }
    if path_conds.contains(&negate_cond(cond)) {
        return Some(false);
    }
    // Check null-pointer check on non-null pointers (e.g. Rust -O0 debug check), in either operand order!
    if cond.pred == "eq" || cond.pred == "ne" {
        let maybe_ptr = match (&cond.lhs, &cond.rhs) {
            (XExpr::Ptr { nonnull_kind, .. }, XExpr::Const { value: 0, .. })
            | (XExpr::Const { value: 0, .. }, XExpr::Ptr { nonnull_kind, .. }) => {
                Some(nonnull_kind.as_str())
            }
            _ => None,
        };
        if let Some(nonnull_kind) = maybe_ptr {
            if nonnull_kind == "always" {
                return Some(cond.pred == "ne");
            }
            if (nonnull_kind == "guarded_slice" || nonnull_kind == "guarded_buf_data")
                && path_conds
                    .iter()
                    .any(|pc| pc.pred == "ult" || pc.pred == "ugt")
            {
                return Some(cond.pred == "ne");
            }
        }
    }
    // Same-region in-bounds pointer no-wraparound check (`ptr.add(idx) >= ptr`, emitted by Rust -O0 ub_checks)
    if let (
        XExpr::Ptr {
            region: r1,
            offset: o1,
            nonnull_kind: nk1,
        },
        XExpr::Ptr {
            region: r2,
            offset: o2,
            ..
        },
    ) = (&cond.lhs, &cond.rhs)
    {
        if r1 == r2
            && matches!(o2.as_ref(), XExpr::Const { value: 0, .. })
            && (nk1 == "guarded_slice" || nk1 == "guarded_buf_data")
            && path_conds.iter().any(|pc| {
                (pc.pred == "ult" && pc.lhs == **o1) || (pc.pred == "ugt" && pc.rhs == **o1)
            })
        {
            match cond.pred.as_str() {
                "ult" => return Some(false),
                "uge" => return Some(true),
                _ => {}
            }
        }
    }
    // Pointer + in-bounds offset unsigned carry check (`add ptr, idx; jb panic`)
    if let XExpr::Ptr { nonnull_kind, .. } = &cond.lhs {
        if (nonnull_kind == "guarded_slice" || nonnull_kind == "guarded_buf_data")
            && path_conds.iter().any(|pc| {
                (pc.pred == "ult" && pc.lhs == cond.rhs) || (pc.pred == "ugt" && pc.rhs == cond.rhs)
            })
        {
            if cond.pred == "add_cf" {
                return Some(false);
            }
            if cond.pred == "add_ncf" {
                return Some(true);
            }
        }
    }
    // Unsigned wraparound check `(x + 1) <u x` (emitted by Rust -O0 for `uadd.with.overflow(x, 1)`):
    // whenever `ult(x, y)` or `ugt(y, x)` holds in `path_conds`, `x < u64::MAX`, so `x + 1` cannot wrap!
    let is_plus_one_of = |sum: &XExpr, base: &XExpr| -> bool {
        matches!(
            sum,
            XExpr::BinOp { op, lhs, rhs, .. }
                if op == "add"
                    && ((lhs.as_ref() == base && matches!(rhs.as_ref(), XExpr::Const { value: 1, .. }))
                        || (rhs.as_ref() == base && matches!(lhs.as_ref(), XExpr::Const { value: 1, .. })))
        )
    };
    let bounded_below_max = |x: &XExpr| -> bool {
        path_conds
            .iter()
            .any(|pc| (pc.pred == "ult" && &pc.lhs == x) || (pc.pred == "ugt" && &pc.rhs == x))
    };
    if is_plus_one_of(&cond.lhs, &cond.rhs) && bounded_below_max(&cond.rhs) {
        match cond.pred.as_str() {
            "ult" | "ule" => return Some(false),
            "uge" | "ugt" => return Some(true),
            _ => {}
        }
    }
    if is_plus_one_of(&cond.rhs, &cond.lhs) && bounded_below_max(&cond.lhs) {
        match cond.pred.as_str() {
            "ugt" | "uge" => return Some(false),
            "ule" | "ult" => return Some(true),
            _ => {}
        }
    }
    // Unsigned add carry `add_cf(x, 1)` is false whenever `ult(x, y)` or `ugt(y, x)` holds in path_conds.
    if cond.pred == "add_cf"
        && matches!(cond.rhs, XExpr::Const { value: 1, .. })
        && path_conds
            .iter()
            .any(|pc| (pc.pred == "ult" && pc.lhs == cond.lhs) || (pc.pred == "ugt" && pc.rhs == cond.lhs))
    {
        return Some(false);
    }
    if cond.pred == "add_ncf"
        && matches!(cond.rhs, XExpr::Const { value: 1, .. })
        && path_conds
            .iter()
            .any(|pc| (pc.pred == "ult" && pc.lhs == cond.lhs) || (pc.pred == "ugt" && pc.rhs == cond.lhs))
    {
        return Some(true);
    }
    None
}

/// Convert `XExpr` to AnTT `MExpr` term syntax for `TargetX86_64.antt`.
pub fn xexpr_to_antt_mexpr(expr: &XExpr) -> Result<String, ExecError> {
    match expr {
        XExpr::Const { value, .. } => Ok(format!("(m_const {value})")),
        XExpr::Param { index, .. } => Ok(format!("(m_param {index})")),
        XExpr::FieldLoad {
            region, offset, ..
        } => {
            let pidx = region
                .strip_prefix("param:")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(0);
            Ok(format!("(m_field {pidx} {offset})"))
        }
        XExpr::MemLoad {
            offset,
            signed,
            width_bytes,
            ..
        } => {
            let idx = xexpr_to_antt_mexpr(offset)?;
            let base = format!("(m_mem 0 {idx})");
            if *signed {
                Ok(format!("(m_sext {} 32 {base})", width_bytes * 8))
            } else {
                Ok(base)
            }
        }
        XExpr::BinOp { op, bits, lhs, rhs } => {
            let l = xexpr_to_antt_mexpr(lhs)?;
            let r = xexpr_to_antt_mexpr(rhs)?;
            match op.as_str() {
                "add" => Ok(format!("(m_add {bits} {l} {r})")),
                "sub" => Ok(format!("(m_sub {bits} {l} {r})")),
                "mul" => Ok(format!("(m_mul {bits} {l} {r})")),
                "and" => Ok(format!("(m_and {l} {r})")),
                "or" => Ok(format!("(m_or {l} {r})")),
                "xor" => Ok(format!("(m_xor {l} {r})")),
                other => Err(ExecError::X86Unsupported(format!(
                    "cannot encode x86 binop `{other}` to MExpr"
                ))),
            }
        }
        XExpr::Cast {
            op,
            src_bits,
            dst_bits,
            val,
        } => {
            let v = xexpr_to_antt_mexpr(val)?;
            match op.as_str() {
                "zext" => Ok(format!("(m_zext {src_bits} {dst_bits} {v})")),
                "sext" => Ok(format!("(m_sext {src_bits} {dst_bits} {v})")),
                "trunc" => Ok(format!("(m_trunc {dst_bits} {v})")),
                other => Err(ExecError::X86Unsupported(format!(
                    "cannot encode x86 cast `{other}` to MExpr"
                ))),
            }
        }
        XExpr::PartialMerge { low, low_bits, .. } => {
            Ok(format!("(m_trunc {low_bits} {})", xexpr_to_antt_mexpr(low)?))
        }
        XExpr::Cond(c) => xcond_to_antt_mexpr(c),
        XExpr::Select {
            cond, tval, fval, ..
        } => Ok(format!(
            "(m_ite {} {} {})",
            xcond_to_antt_mexpr(cond)?,
            xexpr_to_antt_mexpr(tval)?,
            xexpr_to_antt_mexpr(fval)?
        )),
        other => Err(ExecError::X86Unsupported(format!(
            "cannot lower x86 expression `{other:?}` to MExpr"
        ))),
    }
}

pub fn xcond_to_antt_mexpr(c: &XCond) -> Result<String, ExecError> {
    let l = xexpr_to_antt_mexpr(&c.lhs)?;
    let r = xexpr_to_antt_mexpr(&c.rhs)?;
    let pred = match c.pred.as_str() {
        "ult" => "mp_ult",
        "ule" => "mp_ule",
        "ugt" => "mp_ugt",
        "uge" => "mp_uge",
        "eq" => "mp_eq",
        "ne" => "mp_ne",
        "slt" => "mp_slt",
        "sle" => "mp_sle",
        "sgt" => "mp_sgt",
        "sge" => "mp_sge",
        "add_of" => return Ok(format!("(m_add_of {} {l} {r})", c.bits)),
        "add_nof" => return Ok(format!("(m_not (m_add_of {} {l} {r}))", c.bits)),
        other => {
            return Err(ExecError::X86Unsupported(format!(
                "cannot encode x86 condition `{other}` to MCmpPred"
            )));
        }
    };
    Ok(format!("(m_cmp {pred} {} {l} {r})", c.bits))
}

#[derive(Debug, Clone)]
struct MachineState {
    regs: BTreeMap<String, XExpr>,
    flags: XFlags,
    stack: BTreeMap<i64, XExpr>,
    field_mem: BTreeMap<(String, usize), XExpr>,
    stores: Vec<XStoreEffect>,
    calls: Vec<XCallEffect>,
    path_conds: Vec<XCond>,
    visited_pcs: BTreeSet<usize>,
    insn_count: usize,
}

impl MachineState {
    fn read_reg(&self, canonical: &str, bits: u8, high_byte: bool) -> Result<XExpr, ExecError> {
        if high_byte {
            return Err(ExecError::X86Unsupported(format!(
                "high-byte register read on `{canonical}` unsupported"
            )));
        }
        let val = self
            .regs
            .get(canonical)
            .cloned()
            .unwrap_or_else(|| XExpr::UndefReg(canonical.to_string()));
        if bits == 64 {
            Ok(val)
        } else {
            Ok(trunc_x(val, bits))
        }
    }

    fn write_reg(
        &mut self,
        canonical: &str,
        bits: u8,
        high_byte: bool,
        val: XExpr,
    ) -> Result<(), ExecError> {
        if high_byte {
            return Err(ExecError::X86Unsupported(format!(
                "high-byte register write on `{canonical}` unsupported"
            )));
        }
        let new_val = match bits {
            64 => val,
            32 => zext_x(val, 32, 64), // x86-64 architectural rule: 32-bit write zero-extends to 64-bit!
            8 | 16 => {
                let prev = self
                    .regs
                    .get(canonical)
                    .cloned()
                    .unwrap_or_else(|| XExpr::UndefReg(canonical.to_string()));
                XExpr::PartialMerge {
                    upper: Box::new(prev),
                    low: Box::new(val),
                    low_bits: bits,
                }
            }
            other => {
                return Err(ExecError::X86Unsupported(format!(
                    "invalid register write width {other}"
                )));
            }
        };
        self.regs.insert(canonical.to_string(), new_val);
        Ok(())
    }

    fn rsp_delta(&self) -> Result<i64, ExecError> {
        match self.regs.get("rsp") {
            Some(XExpr::StackPtr { delta }) => Ok(*delta),
            other => Err(ExecError::X86Violation(format!(
                "non-stack pointer value in rsp: {other:?}"
            ))),
        }
    }

    fn compute_addr(&self, op: &Operand) -> Result<XExpr, ExecError> {
        let Operand::Mem {
            base,
            index,
            scale,
            disp,
            rip_relative,
            ..
        } = op
        else {
            return Err(ExecError::X86Unsupported(
                "compute_addr called on non-memory operand".to_string(),
            ));
        };
        if *rip_relative {
            return Ok(XExpr::Ptr {
                region: "rip_rel".to_string(),
                offset: Box::new(XExpr::Const {
                    value: (*disp as i64) as u128,
                    bits: 64,
                }),
                nonnull_kind: "always".to_string(),
            });
        }
        let base_val = match base.as_deref() {
            Some(r) => self.read_reg(r, 64, false)?,
            None => XExpr::Const { value: 0, bits: 64 },
        };
        // Stack pointer addressing
        if let XExpr::StackPtr { delta } = base_val {
            if index.is_some() {
                return Err(ExecError::X86Unsupported(
                    "indexed stack addressing unsupported".to_string(),
                ));
            }
            return Ok(XExpr::StackPtr {
                delta: delta + (*disp as i64),
            });
        }
        // Pointer + index*scale + disp
        if let XExpr::Ptr {
            region,
            offset,
            nonnull_kind,
        } = base_val
        {
            let mut off = *offset;
            if let Some(ref idx_r) = index {
                let mut idx_val = self.read_reg(idx_r, 64, false)?;
                if *scale > 1 {
                    idx_val = simplify_x(XExpr::BinOp {
                        op: "mul".to_string(),
                        bits: 64,
                        lhs: Box::new(idx_val),
                        rhs: Box::new(XExpr::Const {
                            value: *scale as u128,
                            bits: 64,
                        }),
                    });
                }
                off = if matches!(off, XExpr::Const { value: 0, .. }) {
                    idx_val
                } else {
                    simplify_x(XExpr::BinOp {
                        op: "add".to_string(),
                        bits: 64,
                        lhs: Box::new(off),
                        rhs: Box::new(idx_val),
                    })
                };
            }
            if *disp != 0 {
                let d = (*disp as i64) as u128 & mask_bits(64);
                off = if matches!(off, XExpr::Const { value: 0, .. }) {
                    XExpr::Const { value: d, bits: 64 }
                } else {
                    simplify_x(XExpr::BinOp {
                        op: "add".to_string(),
                        bits: 64,
                        lhs: Box::new(off),
                        rhs: Box::new(XExpr::Const { value: d, bits: 64 }),
                    })
                };
            }
            return Ok(XExpr::Ptr {
                region,
                offset: Box::new(off),
                nonnull_kind,
            });
        }
        // Integer LEA arithmetic (`lea eax, [rdi + rsi]`, `lea rax, [rcx + 1]`)
        let mut acc = base_val;
        if let Some(ref idx_r) = index {
            let mut idx_val = self.read_reg(idx_r, 64, false)?;
            if *scale > 1 {
                idx_val = simplify_x(XExpr::BinOp {
                    op: "mul".to_string(),
                    bits: 64,
                    lhs: Box::new(idx_val),
                    rhs: Box::new(XExpr::Const {
                        value: *scale as u128,
                        bits: 64,
                    }),
                });
            }
            acc = simplify_x(XExpr::BinOp {
                op: "add".to_string(),
                bits: 64,
                lhs: Box::new(acc),
                rhs: Box::new(idx_val),
            });
        }
        if *disp != 0 {
            let d = (*disp as i64) as u128 & mask_bits(64);
            acc = simplify_x(XExpr::BinOp {
                op: "add".to_string(),
                bits: 64,
                lhs: Box::new(acc),
                rhs: Box::new(XExpr::Const { value: d, bits: 64 }),
            });
        }
        Ok(acc)
    }

    fn read_operand(&self, op: &Operand, bits: u8, struct_regions: &BTreeSet<String>) -> Result<XExpr, ExecError> {
        match op {
            Operand::Reg {
                canonical,
                bits: rbits,
                high_byte,
                ..
            } => self.read_reg(canonical, *rbits, *high_byte),
            Operand::Imm { value, bits: ibits, signed } => {
                let v = if *signed {
                    (*value as u128) & mask_bits(bits.max(*ibits))
                } else {
                    (*value as u128) & mask_bits(*ibits)
                };
                Ok(XExpr::Const {
                    value: v & mask_bits(bits),
                    bits,
                })
            }
            Operand::Mem { bits: mbits, .. } => {
                let width_bytes = ((*mbits).max(bits) / 8).max(1) as usize;
                let addr = self.compute_addr(op)?;
                match addr {
                    XExpr::StackPtr { delta } => {
                        let slot = self.stack.get(&delta).cloned().ok_or_else(|| {
                            ExecError::X86Violation(format!(
                                "load from uninitialized stack slot rsp+{delta}"
                            ))
                        })?;
                        if *mbits < 64 {
                            Ok(trunc_x(slot, *mbits))
                        } else {
                            Ok(slot)
                        }
                    }
                    XExpr::Ptr { region, offset, .. } => {
                        if struct_regions.contains(&region) {
                            let XExpr::Const { value: off_u, .. } = *offset else {
                                return Err(ExecError::X86Unsupported(
                                    "dynamic offset struct load".to_string(),
                                ));
                            };
                            let off = off_u as usize;
                            if let Some(v) = self.field_mem.get(&(region.clone(), off)) {
                                return Ok(v.clone());
                            }
                            if off == 0 && width_bytes == 8 {
                                return Ok(XExpr::Ptr {
                                    region: format!("field_ptr:{region}@0"),
                                    offset: Box::new(XExpr::Const { value: 0, bits: 64 }),
                                    nonnull_kind: "guarded_buf_data".to_string(),
                                });
                            }
                            return Ok(XExpr::FieldLoad {
                                region,
                                offset: off,
                                width_bytes,
                                signed: false,
                            });
                        }
                        Ok(XExpr::MemLoad {
                            region,
                            offset,
                            width_bytes,
                            signed: false,
                        })
                    }
                    other => Err(ExecError::X86Violation(format!(
                        "memory load from non-pointer address {other:?}"
                    ))),
                }
            }
            Operand::Rel { .. } => Err(ExecError::X86Unsupported(
                "read_operand on Rel".to_string(),
            )),
        }
    }

    fn write_operand(
        &mut self,
        op: &Operand,
        bits: u8,
        val: XExpr,
        insn_offset: usize,
        struct_regions: &BTreeSet<String>,
    ) -> Result<(), ExecError> {
        match op {
            Operand::Reg {
                canonical,
                bits: rbits,
                high_byte,
                ..
            } => self.write_reg(canonical, *rbits, *high_byte, val),
            Operand::Mem { bits: mbits, .. } => {
                let width_bytes = ((*mbits).max(bits) / 8).max(1) as usize;
                let addr = self.compute_addr(op)?;
                match addr {
                    XExpr::StackPtr { delta } => {
                        let rsp = self.rsp_delta()?;
                        if delta < rsp - 128 {
                            return Err(ExecError::X86Violation(format!(
                                "stack store at rsp_0+{delta} below 128-byte System V red zone (rsp={rsp})"
                            )));
                        }
                        self.stack.insert(delta, val);
                        Ok(())
                    }
                    XExpr::Ptr { region, offset, .. } => {
                        if struct_regions.contains(&region) {
                            if let XExpr::Const { value: off_u, .. } = *offset {
                                self.field_mem
                                    .insert((region.clone(), off_u as usize), val.clone());
                            }
                        }
                        self.stores.push(XStoreEffect {
                            offset_insn: insn_offset,
                            region,
                            offset: *offset,
                            value: val,
                            width_bytes,
                        });
                        Ok(())
                    }
                    other => Err(ExecError::X86Violation(format!(
                        "memory store to non-pointer address {other:?}"
                    ))),
                }
            }
            _ => Err(ExecError::X86Unsupported(
                "write_operand on non-writable operand".to_string(),
            )),
        }
    }
}

/// Symbolically execute all reachable paths of a decoded x86-64 function under
/// System V AMD64 ABI rules.
pub fn execute_x86_64_symbolic(
    decoded: &DecodedFunction,
    spec: &SourceFunctionSpec,
    max_paths: usize,
) -> Result<X86SymbolicSummary, ExecError> {
    if decoded.instructions.is_empty() {
        return Err(ExecError::X86Unsupported(
            "decoded function has zero instructions".to_string(),
        ));
    }
    let by_off: BTreeMap<usize, &DecodedInstruction> =
        decoded.instructions.iter().map(|i| (i.offset, i)).collect();

    let mut init_regs = BTreeMap::new();
    for r in REGS_64 {
        init_regs.insert(r.to_string(), XExpr::UndefReg(r.to_string()));
    }
    for r in ABI_CALLEE_SAVED {
        init_regs.insert(r.to_string(), XExpr::CalleeSaved(r.to_string()));
    }
    init_regs.insert("rsp".to_string(), XExpr::StackPtr { delta: 0 });

    let mut struct_regions = BTreeSet::new();
    for (idx, sp) in spec.parameters.iter().enumerate() {
        if idx >= ABI_ARG_REGS.len() {
            return Err(ExecError::X86Unsupported(
                "more than 6 register ABI arguments unsupported".to_string(),
            ));
        }
        let reg = ABI_ARG_REGS[idx];
        if sp.llvm_type == "ptr" {
            let region = format!("param:{idx}");
            if sp.points_to_struct.is_some() {
                struct_regions.insert(region.clone());
            }
            let nn = if sp.nonnull {
                "always"
            } else if sp.is_slice_data {
                "guarded_slice"
            } else {
                "none"
            };
            init_regs.insert(
                reg.to_string(),
                XExpr::Ptr {
                    region,
                    offset: Box::new(XExpr::Const { value: 0, bits: 64 }),
                    nonnull_kind: nn.to_string(),
                },
            );
        } else {
            let bits = sp
                .llvm_type
                .strip_prefix('i')
                .and_then(|s| s.parse::<u8>().ok())
                .unwrap_or(64);
            init_regs.insert(
                reg.to_string(),
                XExpr::Param {
                    index: idx,
                    name: sp.name.clone(),
                    bits,
                    reg: reg.to_string(),
                },
            );
        }
    }

    let mut return_paths = Vec::new();
    let mut dead_panic_paths = Vec::new();
    let mut trap_paths = Vec::new();
    let mut worklist: Vec<(usize, MachineState)> = vec![(
        decoded.instructions[0].offset,
        MachineState {
            regs: init_regs,
            flags: XFlags::Undef,
            stack: BTreeMap::new(),
            field_mem: BTreeMap::new(),
            stores: Vec::new(),
            calls: Vec::new(),
            path_conds: Vec::new(),
            visited_pcs: BTreeSet::new(),
            insn_count: 0,
        },
    )];

    while let Some((mut pc, mut st)) = worklist.pop() {
        if return_paths.len() + dead_panic_paths.len() + trap_paths.len() >= max_paths {
            return Err(ExecError::X86Unsupported(format!(
                "x86-64 symbolic path count exceeded limit ({max_paths})"
            )));
        }
        loop {
            if !st.visited_pcs.insert(pc) {
                return Err(ExecError::X86Unsupported(format!(
                    "cyclic control flow (loop) detected at x86-64 offset 0x{pc:x}"
                )));
            }
            let insn = *by_off.get(&pc).ok_or_else(|| {
                ExecError::X86Violation(format!(
                    "execution fell off function end or jumped to invalid offset 0x{pc:x}"
                ))
            })?;
            st.insn_count += 1;
            let next_pc = insn.next_offset();

            match insn.mnemonic.as_str() {
                "nop" | "endbr64" => {
                    pc = next_pc;
                }
                "ud2" => {
                    let rsp_at_trap = st.rsp_delta().unwrap_or(0);
                    trap_paths.push(X86Path {
                        conditions: st.path_conds,
                        return_value: None,
                        stores: st.stores,
                        calls: st.calls,
                        rsp_delta_at_ret: rsp_at_trap,
                        callee_saved_preserved: BTreeMap::new(),
                        terminated_by: "trap".to_string(),
                        insn_count: st.insn_count,
                    });
                    break;
                }
                "push" => {
                    let v = st.read_operand(&insn.operands[0], 64, &struct_regions)?;
                    let new_rsp = st.rsp_delta()? - 8;
                    st.regs
                        .insert("rsp".to_string(), XExpr::StackPtr { delta: new_rsp });
                    st.stack.insert(new_rsp, v);
                    pc = next_pc;
                }
                "pop" => {
                    let rsp = st.rsp_delta()?;
                    let v = st.stack.remove(&rsp).ok_or_else(|| {
                        ExecError::X86Violation(format!(
                            "pop from uninitialized stack slot rsp+{rsp} at 0x{pc:x}"
                        ))
                    })?;
                    st.regs
                        .insert("rsp".to_string(), XExpr::StackPtr { delta: rsp + 8 });
                    st.write_operand(&insn.operands[0], 64, v, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "mov" => {
                    let src = st.read_operand(&insn.operands[1], insn.op_bits, &struct_regions)?;
                    st.write_operand(&insn.operands[0], insn.op_bits, src, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "movzx" => {
                    let src_bits = match &insn.operands[1] {
                        Operand::Reg { bits, .. } | Operand::Mem { bits, .. } => *bits,
                        _ => 8,
                    };
                    let src = st.read_operand(&insn.operands[1], src_bits, &struct_regions)?;
                    let ext = zext_x(src, src_bits, insn.op_bits);
                    st.write_operand(&insn.operands[0], insn.op_bits, ext, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "movsx" | "movsxd" => {
                    let src_bits = match &insn.operands[1] {
                        Operand::Reg { bits, .. } | Operand::Mem { bits, .. } => *bits,
                        _ => 8,
                    };
                    let mut src = st.read_operand(&insn.operands[1], src_bits, &struct_regions)?;
                    if let XExpr::MemLoad {
                        region,
                        offset,
                        width_bytes,
                        ..
                    } = src
                    {
                        src = XExpr::MemLoad {
                            region,
                            offset,
                            width_bytes,
                            signed: true,
                        };
                    }
                    let ext = sext_x(src, src_bits, insn.op_bits);
                    st.write_operand(&insn.operands[0], insn.op_bits, ext, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "lea" => {
                    let addr = st.compute_addr(&insn.operands[1])?;
                    let val = if insn.op_bits == 32 {
                        trunc_x(addr, 32)
                    } else {
                        addr
                    };
                    st.write_operand(&insn.operands[0], insn.op_bits, val, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "add" | "sub" | "and" | "or" | "xor" | "imul" => {
                    let op = if insn.mnemonic == "imul" {
                        "mul"
                    } else {
                        insn.mnemonic.as_str()
                    };
                    let l = st.read_operand(&insn.operands[0], insn.op_bits, &struct_regions)?;
                    let r = st.read_operand(&insn.operands[1], insn.op_bits, &struct_regions)?;
                    // Stack pointer adjustment (`sub rsp, N` / `add rsp, N`)
                    if let (
                        Operand::Reg { canonical, .. },
                        XExpr::StackPtr { delta },
                        XExpr::Const { value, .. },
                    ) = (&insn.operands[0], &l, &r)
                    {
                        if canonical == "rsp" && (op == "sub" || op == "add") {
                            let step = *value as i64;
                            let new_delta = if op == "sub" {
                                delta - step
                            } else {
                                delta + step
                            };
                            st.regs
                                .insert("rsp".to_string(), XExpr::StackPtr { delta: new_delta });
                            pc = next_pc;
                            continue;
                        }
                    }
                    let res = simplify_x(XExpr::BinOp {
                        op: op.to_string(),
                        bits: insn.op_bits,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                    });
                    st.flags = match op {
                        "add" => XFlags::Add {
                            bits: insn.op_bits,
                            lhs: l,
                            rhs: r,
                            result: res.clone(),
                        },
                        "sub" => XFlags::Cmp {
                            bits: insn.op_bits,
                            lhs: l,
                            rhs: r,
                        },
                        // x86-64 `imul` leaves ZF/SF/PF/AF undefined!
                        "mul" => XFlags::Undef,
                        _ => XFlags::Test {
                            bits: insn.op_bits,
                            result: res.clone(),
                        },
                    };
                    st.write_operand(&insn.operands[0], insn.op_bits, res, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "inc" | "dec" => {
                    let l = st.read_operand(&insn.operands[0], insn.op_bits, &struct_regions)?;
                    let one = XExpr::Const {
                        value: 1,
                        bits: insn.op_bits,
                    };
                    let (op, delta) = if insn.mnemonic == "inc" {
                        ("add", 1i8)
                    } else {
                        ("sub", -1i8)
                    };
                    let res = simplify_x(XExpr::BinOp {
                        op: op.to_string(),
                        bits: insn.op_bits,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(one),
                    });
                    let prev = std::mem::replace(&mut st.flags, XFlags::Undef);
                    st.flags = XFlags::IncDec {
                        bits: insn.op_bits,
                        old_val: l,
                        delta,
                        result: res.clone(),
                        prev_flags: Box::new(prev),
                    };
                    st.write_operand(&insn.operands[0], insn.op_bits, res, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "cmp" => {
                    let l = st.read_operand(&insn.operands[0], insn.op_bits, &struct_regions)?;
                    let r = st.read_operand(&insn.operands[1], insn.op_bits, &struct_regions)?;
                    st.flags = XFlags::Cmp {
                        bits: insn.op_bits,
                        lhs: l,
                        rhs: r,
                    };
                    pc = next_pc;
                }
                "test" => {
                    let l = st.read_operand(&insn.operands[0], insn.op_bits, &struct_regions)?;
                    let r = st.read_operand(&insn.operands[1], insn.op_bits, &struct_regions)?;
                    let res = if l == r {
                        l
                    } else {
                        simplify_x(XExpr::BinOp {
                            op: "and".to_string(),
                            bits: insn.op_bits,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        })
                    };
                    st.flags = XFlags::Test {
                        bits: insn.op_bits,
                        result: res,
                    };
                    pc = next_pc;
                }
                m if m.starts_with("set") => {
                    let cc = insn.cond.as_deref().unwrap_or("");
                    let cond = eval_cond_from_flags(cc, &st.flags)?;
                    st.write_operand(
                        &insn.operands[0],
                        8,
                        XExpr::Cond(Box::new(cond)),
                        pc,
                        &struct_regions,
                    )?;
                    pc = next_pc;
                }
                m if m.starts_with("cmov") => {
                    let cc = insn.cond.as_deref().unwrap_or("");
                    let cond = eval_cond_from_flags(cc, &st.flags)?;
                    let cur = st.read_operand(&insn.operands[0], insn.op_bits, &struct_regions)?;
                    let src = st.read_operand(&insn.operands[1], insn.op_bits, &struct_regions)?;
                    let val = match xcond_truth_under(&cond, &st.path_conds) {
                        Some(true) => src,
                        Some(false) => cur,
                        None => XExpr::Select {
                            cond: Box::new(cond),
                            tval: Box::new(src),
                            fval: Box::new(cur),
                            bits: insn.op_bits,
                        },
                    };
                    st.write_operand(&insn.operands[0], insn.op_bits, val, pc, &struct_regions)?;
                    pc = next_pc;
                }
                "jmp" => {
                    if let Some(ref reloc) = insn.relocation {
                        if is_rust_panic_symbol(&reloc.symbol_name) {
                            let rsp = st.rsp_delta().unwrap_or(0);
                            dead_panic_paths.push(X86Path {
                                conditions: st.path_conds,
                                return_value: None,
                                stores: st.stores,
                                calls: st.calls,
                                rsp_delta_at_ret: rsp,
                                callee_saved_preserved: BTreeMap::new(),
                                terminated_by: "dead-panic".to_string(),
                                insn_count: st.insn_count,
                            });
                            break;
                        }
                        return Err(ExecError::X86Unsupported(format!(
                            "relocated tail-call jmp to `{}` ({}) at 0x{pc:x} is unsupported",
                            reloc.symbol_name, reloc.r_type_name
                        )));
                    }
                    let Operand::Rel { target, .. } = insn.operands[0] else {
                        return Err(ExecError::X86Unsupported(format!(
                            "indirect jump forbidden at 0x{pc:x}"
                        )));
                    };
                    pc = target as usize;
                }
                m if m.starts_with('j') => {
                    let cc = insn.cond.as_deref().unwrap_or("");
                    let cond = eval_cond_from_flags(cc, &st.flags)?;
                    let Operand::Rel { target, .. } = insn.operands[0] else {
                        return Err(ExecError::X86Unsupported("non-Rel jcc".to_string()));
                    };
                    let taken_pc = target as usize;
                    match xcond_truth_under(&cond, &st.path_conds) {
                        Some(true) => {
                            pc = taken_pc;
                        }
                        Some(false) => {
                            pc = next_pc;
                        }
                        None => {
                            let mut taken_st = st.clone();
                            taken_st.path_conds.push(cond.clone());
                            worklist.push((taken_pc, taken_st));
                            st.path_conds.push(negate_cond(&cond));
                            pc = next_pc;
                        }
                    }
                }
                "call" => {
                    let reloc = insn.relocation.as_ref().ok_or_else(|| {
                        ExecError::X86Unsupported(format!(
                            "unrelocated/indirect call forbidden at 0x{pc:x}"
                        ))
                    })?;
                    let rsp = st.rsp_delta()?;
                    // Entry rsp_0 ≡ 8 (mod 16); before `call`, rsp must be 16-byte aligned: (8 + |rsp|) % 16 == 0.
                    let aligned = (8 + rsp).rem_euclid(16) == 0;
                    let eff = XCallEffect {
                        offset_insn: pc,
                        symbol: reloc.symbol_name.clone(),
                        reloc_type: reloc.r_type_name.clone(),
                        rsp_delta_at_call: rsp,
                        stack_aligned_16: aligned,
                    };
                    st.calls.push(eff);
                    if is_rust_panic_symbol(&reloc.symbol_name) {
                        dead_panic_paths.push(X86Path {
                            conditions: st.path_conds,
                            return_value: None,
                            stores: st.stores,
                            calls: st.calls,
                            rsp_delta_at_ret: rsp,
                            callee_saved_preserved: BTreeMap::new(),
                            terminated_by: "dead-panic".to_string(),
                            insn_count: st.insn_count,
                        });
                        break;
                    }
                    // Clobber caller-saved registers and red zone below rsp
                    for r in ABI_CALLER_SAVED {
                        st.regs
                            .insert(r.to_string(), XExpr::UndefReg(r.to_string()));
                    }
                    st.stack.retain(|&k, _| k >= rsp);
                    st.regs.insert(
                        "rax".to_string(),
                        XExpr::CallResult {
                            call_index: st.calls.len() - 1,
                            symbol: reloc.symbol_name.clone(),
                            bits: 64,
                        },
                    );
                    st.flags = XFlags::Undef;
                    pc = next_pc;
                }
                "ret" => {
                    let rsp_delta = st.rsp_delta()?;
                    let mut preserved = BTreeMap::new();
                    for r in ABI_CALLEE_SAVED {
                        let ok = matches!(
                            st.regs.get(r),
                            Some(XExpr::CalleeSaved(orig)) if orig == r
                        );
                        preserved.insert(r.to_string(), ok);
                    }
                    let rv = st.regs.get("rax").cloned();
                    return_paths.push(X86Path {
                        conditions: st.path_conds,
                        return_value: rv,
                        stores: st.stores,
                        calls: st.calls,
                        rsp_delta_at_ret: rsp_delta,
                        callee_saved_preserved: preserved,
                        terminated_by: "ret".to_string(),
                        insn_count: st.insn_count,
                    });
                    break;
                }
                other => {
                    return Err(ExecError::X86Unsupported(format!(
                        "unmodeled x86-64 instruction `{other}` at 0x{pc:x}"
                    )));
                }
            }
        }
    }

    let mut callee_saved_mask = 63u64;
    let mut max_abs_rsp = 0u64;
    let mut all_calls_aligned = true;
    let mut observed_store_widths = Vec::new();
    let mut observed_calls = Vec::new();

    for p in &return_paths {
        max_abs_rsp = max_abs_rsp.max(p.rsp_delta_at_ret.unsigned_abs());
        for (bit_idx, r) in ABI_CALLEE_SAVED.iter().enumerate() {
            if !p.callee_saved_preserved.get(*r).copied().unwrap_or(false) {
                callee_saved_mask &= !(1u64 << bit_idx);
            }
        }
        for s in &p.stores {
            observed_store_widths.push(s.width_bytes);
        }
        for c in &p.calls {
            if !c.stack_aligned_16 {
                all_calls_aligned = false;
            }
            observed_calls.push(c.clone());
        }
    }

    Ok(X86SymbolicSummary {
        callee_saved_all_preserved: callee_saved_mask == 63,
        stack_balanced_all_paths: max_abs_rsp == 0,
        all_calls_stack_aligned_16: all_calls_aligned,
        callee_saved_mask,
        max_abs_rsp_delta_at_ret: max_abs_rsp,
        observed_store_widths,
        observed_calls,
        return_paths,
        dead_panic_paths,
        trap_paths,
    })
}
