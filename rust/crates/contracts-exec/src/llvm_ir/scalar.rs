//! Bounded concrete evaluation of integer functions in compiler-emitted IR.
//! Only the chosen path is evaluated. Never load or run the submitted code.
use super::{
    AttrValue, InstOperands as Op, LlvmBasicBlock, LlvmFunction, LlvmInstruction, LlvmModule,
    LlvmType,
};
use crate::error::ExecError;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, ExecError>;
fn unsupported(why: impl Into<String>) -> ExecError {
    ExecError::SymbolicUnsupported(why.into())
}

fn width(ty: &str) -> Result<u32> {
    ty.strip_prefix('i')
        .and_then(|n| n.parse().ok())
        .filter(|n| (1..=64).contains(n))
        .ok_or_else(|| unsupported(format!("expected i1 through i64, got {ty}")))
}
fn mask(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
fn signed(x: u64, bits: u32) -> i128 {
    (((x << (64 - bits)) as i64) >> (64 - bits)) as i128
}

fn constant(x: &str, bits: u32) -> Result<u64> {
    match x {
        "true" if bits == 1 => Ok(1),
        "false" if bits == 1 => Ok(0),
        _ => x
            .parse::<i128>()
            .ok()
            .filter(|v| (-(1i128 << (bits - 1))..=i128::from(mask(bits))).contains(v))
            .map(|v| v as u64 & mask(bits))
            .ok_or_else(|| unsupported(format!("unsupported i{bits} operand {x}"))),
    }
}

fn check_attrs(attrs: &[AttrValue], x: u64) -> Result<()> {
    for attr in attrs {
        match attr.name.as_str() {
            "noundef" => (),
            "range" => {
                let (lo, hi) = attr
                    .value
                    .as_deref()
                    .and_then(|s| s.strip_prefix("i32 "))
                    .and_then(|s| s.split_once(','))
                    .ok_or_else(|| unsupported("invalid range"))?;
                let (lo, hi) = (constant(lo.trim(), 32)?, constant(hi.trim(), 32)?);
                if (x as u32).wrapping_sub(lo as u32) >= (hi as u32).wrapping_sub(lo as u32) {
                    return Err(unsupported("value outside declared range"));
                }
            }
            name => return Err(unsupported(format!("unsupported attribute {name}"))),
        }
    }
    Ok(())
}

fn compare(predicate: &str, x: u64, y: u64, bits: u32) -> Result<u64> {
    let (a, b) = (signed(x, bits), signed(y, bits));
    Ok(u64::from(match predicate {
        "eq" => x == y,
        "ne" => x != y,
        "ult" => x < y,
        "ule" => x <= y,
        "ugt" => x > y,
        "uge" => x >= y,
        "slt" => a < b,
        "sle" => a <= b,
        "sgt" => a > b,
        "sge" => a >= b,
        _ => return Err(unsupported(predicate)),
    }))
}

fn binary(inst: &LlvmInstruction, x: u64, y: u64, bits: u32) -> Result<u64> {
    let (a, b) = (signed(x, bits), signed(y, bits));
    let max = u128::from(mask(bits));
    let (u, v) = (u128::from(x), u128::from(y));
    let (unsigned, math) = match inst.opcode.as_str() {
        "add" => (u + v, a + b),
        "sub" => (u.wrapping_sub(v), a - b),
        "mul" => (u * v, a * b),
        "shl" if y < u64::from(bits) => (u << y, a << y),
        "and" => return Ok(x & y),
        "or" if !inst.has_flag("disjoint") || x & y == 0 => return Ok(x | y),
        "xor" => return Ok(x ^ y),
        "lshr" | "ashr" if y < u64::from(bits) && (!inst.has_flag("exact") || x >> y << y == x) => {
            return Ok(if inst.opcode == "lshr" {
                x >> y
            } else {
                (a >> y) as u64 & mask(bits)
            })
        }
        "udiv" if y != 0 && (!inst.has_flag("exact") || x.is_multiple_of(y)) => return Ok(x / y),
        "urem" if y != 0 => return Ok(x % y),
        _ => return Err(unsupported(&inst.raw)),
    };
    let result = (unsigned & max) as u64;
    if (inst.has_flag("nsw") && signed(result, bits) != math)
        || (inst.has_flag("nuw") && unsigned > max)
    {
        return Err(unsupported(format!("poison from {}", inst.raw)));
    }
    Ok(result)
}

/// Index the CFG once for a batch of inputs. The IR must be well-formed
/// compiler output. Re-entering a block would require loop/parallel phi semantics.
pub struct ScalarFunction<'a> {
    function: &'a LlvmFunction,
    blocks: BTreeMap<&'a str, &'a LlvmBasicBlock>,
}

impl<'a> ScalarFunction<'a> {
    pub fn new(module: &'a LlvmModule, name: &str, arity: usize) -> Result<Self> {
        let f = module
            .functions
            .get(name)
            .ok_or_else(|| unsupported(format!("missing definition @{name}")))?;
        if f.calling_conv != "ccc"
            || f.is_variadic
            || f.return_type != LlvmType::Int(32)
            || f.params.len() != arity
            || f.params.iter().any(|p| p.ty != LlvmType::Int(32))
            || !f.unsupported_types.is_empty()
            || f.blocks.is_empty()
            || !module.module_asm.is_empty()
            || f.linkage.as_deref().is_some_and(|l| l != "external")
        {
            return Err(unsupported(format!(
                "expected external i32 @{name} with {arity} i32 arguments"
            )));
        }
        let blocks = f
            .blocks
            .iter()
            .map(|b| (b.label.as_str(), b))
            .collect::<BTreeMap<_, _>>();
        if blocks.len() != f.blocks.len() {
            return Err(unsupported("duplicate block"));
        }
        Ok(Self {
            function: f,
            blocks,
        })
    }

    /// Charge instructions and variable-length operand lists to a shared budget.
    pub fn eval(&self, inputs: &[u32], budget: &mut usize) -> Result<u32> {
        if inputs.len() != self.function.params.len() {
            return Err(unsupported("wrong argument count"));
        }
        let mut registers = BTreeMap::new();
        for (param, &x) in self.function.params.iter().zip(inputs) {
            let x = u64::from(x);
            check_attrs(&param.attrs, x)?;
            registers.insert(param.name.as_str(), x);
        }
        let mut slots = BTreeMap::new();
        let mut visited = BTreeSet::new();
        let mut previous = None;
        let mut block = &self.function.blocks[0];
        'path: loop {
            if !visited.insert(&block.label) {
                return Err(unsupported("loop in scalar CFG"));
            }
            for inst in &block.instructions {
                let charge = match &inst.operands {
                    Op::Switch { cases, .. } => 1 + cases.len(),
                    Op::Phi { incoming, .. } => 1 + incoming.len(),
                    _ => 1,
                };
                *budget = budget
                    .checked_sub(charge)
                    .ok_or_else(|| unsupported("scalar evaluation budget exhausted"))?;
                let invalid = || unsupported(&inst.raw);
                let read = |name: &str, bits| {
                    if name.starts_with('%') {
                        registers.get(name).copied().ok_or_else(invalid)
                    } else {
                        constant(name, bits)
                    }
                };
                let dest = || inst.dest.as_deref().ok_or_else(invalid);
                let next = match &inst.operands {
                    Op::BrUncond { target } => Some(target),
                    Op::BrCond {
                        condition,
                        true_target,
                        false_target,
                    } => Some(if read(condition, 1)? != 0 {
                        true_target
                    } else {
                        false_target
                    }),
                    Op::Switch {
                        ty,
                        value,
                        default_target,
                        cases,
                    } => {
                        // Reject partial parsing of the case list.
                        if inst.raw.matches("label ").count() != cases.len() + 1 {
                            return Err(invalid());
                        }
                        let bits = width(ty)?;
                        let key = read(value, bits)?;
                        let mut target = default_target;
                        for case in cases {
                            if case.ty != *ty {
                                return Err(invalid());
                            }
                            if constant(&case.value, bits)? == key {
                                target = &case.target;
                            }
                        }
                        Some(target)
                    }
                    _ => None,
                };
                if let Some(next) = next {
                    previous = Some(block.label.as_str());
                    block = self
                        .blocks
                        .get(next.as_str())
                        .copied()
                        .ok_or_else(invalid)?;
                    continue 'path;
                }
                let x = match &inst.operands {
                    Op::Ret {
                        ty: Some(ty),
                        value: Some(v),
                    } if ty == "i32" => {
                        let x = read(v, 32)?;
                        check_attrs(&self.function.return_attrs, x)?;
                        return Ok(x as u32);
                    }
                    Op::Phi { ty, incoming } => {
                        let edge = incoming
                            .iter()
                            .find(|p| Some(p.block.as_str()) == previous)
                            .ok_or_else(invalid)?;
                        read(&edge.value, width(ty)?)?
                    }
                    Op::Select {
                        condition,
                        ty,
                        true_value,
                        false_value,
                    } => read(
                        if read(condition, 1)? != 0 {
                            true_value
                        } else {
                            false_value
                        },
                        width(ty)?,
                    )?,
                    Op::BinOp { ty, lhs, rhs } => {
                        let bits = width(ty)?;
                        binary(inst, read(lhs, bits)?, read(rhs, bits)?, bits)?
                    }
                    Op::ICmp {
                        ty,
                        predicate,
                        lhs,
                        rhs,
                    } => {
                        let bits = width(ty)?;
                        let (x, y) = (read(lhs, bits)?, read(rhs, bits)?);
                        if inst.has_flag("samesign") && signed(x ^ y, bits) < 0 {
                            return Err(invalid());
                        }
                        compare(predicate, x, y, bits)?
                    }
                    Op::Cast {
                        src_type,
                        value,
                        dst_type,
                    } => {
                        let (src, dst) = (width(src_type)?, width(dst_type)?);
                        let x = read(value, src)?;
                        match inst.opcode.as_str() {
                            "zext" if !inst.has_flag("nneg") || signed(x, src) >= 0 => x,
                            "sext" => signed(x, src) as u64 & mask(dst),
                            "trunc"
                                if (!inst.has_flag("nuw") || x <= mask(dst))
                                    && (!inst.has_flag("nsw")
                                        || signed(x, src) == signed(x, dst)) =>
                            {
                                x & mask(dst)
                            }
                            _ => return Err(invalid()),
                        }
                    }
                    // Debug builds commonly spill to scalar stack slots. Only
                    // direct, initialized, exactly typed local loads are allowed.
                    Op::Alloca {
                        ty,
                        count: None,
                        align: Some(4),
                    } if ty == "i32" || ty == "[4 x i8]" => {
                        slots.insert(dest()?, None);
                        continue;
                    }
                    Op::Store {
                        value_type,
                        value,
                        ptr,
                        align: Some(4),
                        ordering: None,
                        ..
                    } if value_type == "i32"
                        && inst.flags.is_empty()
                        && inst.metadata.is_empty() =>
                    {
                        *slots.get_mut(ptr.as_str()).ok_or_else(invalid)? = Some(read(value, 32)?);
                        continue;
                    }
                    Op::Load {
                        ty,
                        ptr,
                        align: Some(4),
                        ordering: None,
                        ..
                    } if ty == "i32" && inst.flags.is_empty() && inst.metadata.is_empty() => slots
                        .get(ptr.as_str())
                        .copied()
                        .flatten()
                        .ok_or_else(invalid)?,
                    _ => return Err(invalid()),
                };
                registers.insert(dest()?, x);
            }
            return Err(unsupported("missing terminator"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_ir::parse_llvm_ir;

    fn eval(body: &str, x: u32, budget: usize) -> Result<u32> {
        let module = parse_llvm_ir(&format!(
            "define i32 @step(i32 %x) {{

entry:
  {body}
}}"
        ))?;
        ScalarFunction::new(&module, "step", 1)?.eval(&[x], &mut { budget })
    }

    #[test]
    fn integer_width_sign_flags_and_budget() {
        let add = "%y = add i32 %x, 1\nret i32 %y";
        assert_eq!(eval(add, u32::MAX, 2).unwrap(), 0);
        assert!(eval(add, 0, 1).is_err());
        assert!(eval(&add.replace("add", "add nuw"), u32::MAX, 2).is_err());
        assert!(eval(&add.replace("add", "add nsw"), i32::MAX as u32, 2).is_err());
        let wide = "%a = sext i32 %x to i64\n%b = ashr i64 %a, 3\n%c = trunc nsw i64 %b to i32\nret i32 %c";
        assert_eq!(eval(wide, u32::MAX, 4).unwrap(), u32::MAX);
        for op in [
            "lshr exact i32 %x, 1",
            "or disjoint i32 %x, 1",
            "udiv i32 %x, 0",
            "shl i32 %x, 32",
            "add i32 %x, poison",
            "add i32 %x, undef",
        ] {
            assert!(
                eval(&format!("%y = {op}\nret i32 %y"), 1, 3).is_err(),
                "{op}"
            );
        }
    }

    #[test]
    fn unknown_effects_undefined_reads_and_cycles_are_unsupported() {
        for body in [
            "call void @unknown()\nret i32 %x",
            "store i32 %x, ptr @global, align 4\nret i32 0",
            "%p = alloca i32, align 4\n%a = load i32, ptr %p, align 4\nret i32 %a",
            "%p = alloca i32, align 4\nstore volatile i32 0, ptr %p, align 4\nret i32 1",
            "br label %forever\nforever:\nbr label %forever",
            "unreachable",
        ] {
            assert!(eval(body, 0, 100).is_err(), "{body}");
        }
        let module = parse_llvm_ir("define range(i32 -1, 2) i32 @init() {\nret i32 2\n}").unwrap();
        assert!(ScalarFunction::new(&module, "init", 0)
            .unwrap()
            .eval(&[], &mut 1)
            .is_err());
        assert!(ScalarFunction::new(&module, "init", 2).is_err());
    }
}
