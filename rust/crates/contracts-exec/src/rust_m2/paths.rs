//! Symbolically execute monomorphic word operations independently at the
//! codegen MIR and LLVM boundaries. Interactions retain both continuations.
//! The result is an open term for dual-kernel replay, never a proof by itself.
mod ir;
mod mir;
pub mod object;

use super::{ObservedLlvmDefinition, RustLayoutObservation, RUST_X86_64_LINUX_DATALAYOUT};
use crate::llvm_ir::{compute_type_layout, parse_llvm_ir, parse_llvm_type, REQUIRED_TARGET_TRIPLE};
use contracts_schema::sha256_bytes;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub const OBSERVATIONS: &str = r#"
pub data WordObservation : Type 0 where
  returnedWord : ℕ → ℕ → ℕ → WordObservation
  resumedWord terminatedWord : ℕ → ℕ → WordObservation
  pollWord : Bool → ℕ → WordObservation
  transferWord : ℕ → ℕ → WordObservation
  scanWord : ℕ → ℕ → WordObservation
  readWord : ℕ → WordObservation → WordObservation
  storedWord : ℕ → ℕ → WordObservation → WordObservation
  overflowedWord negatedMinimum : WordObservation → WordObservation
  droppedWord : ℕ → WordObservation → WordObservation → WordObservation
"#;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Interactions {
    overflow: String,
    neg_overflow: String,
    terminate: String,
    checked_add_blocks: Vec<usize>,
    checked_neg_blocks: Vec<usize>,
    owner: Option<String>,
    glue: Option<String>,
    drop: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub definition: String,
    pub symbol: String,
    pub unit: String,
    pub optimized: Value,
    pub referent: Option<RustLayoutObservation>,
    pub fields: Option<[RustLayoutObservation; 2]>,
    pub interactions: Interactions,
    pub settings: Value,
    pub emitted: ObservedLlvmDefinition,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Relation {
    pub mir: String,
    pub llvm: String,
    pub geometry: Vec<(usize, usize)>,
    pub mir_blocks: Vec<usize>,
    pub llvm_blocks: Vec<String>,
    /// Exact compiler symbols for interactions that require separate proofs.
    pub boundaries: Vec<String>,
}

type Check<T> = Result<T, String>;

fn require(test: bool, diagnostic: &str) -> Check<()> {
    test.then_some(()).ok_or_else(|| diagnostic.to_owned())
}

// Symbols in these expressions are fixed input slots, never user text.
// Bitwise operators on words commute. The operands can exchange
// places when a three-address operation becomes a two-address one.
fn bit(op: &str, a: &str, b: &str) -> String {
    let (a, b) = if a < b { (b, a) } else { (a, b) };
    format!("(bit_{op} {a} {b})")
}

// Masking at addition implements the u64 machine result at both endpoints.
fn add(a: &str, b: &str) -> String {
    format!("(bit_and ({a} + {b}) 18446744073709551615)")
}

// Interpret constant shifts over 64-bit words. Reject poison-generating
// overshifts even when an output bit could otherwise mask the bad input.
fn shift(op: &str, value: &str, amount: &str) -> Check<String> {
    let n = amount
        .parse::<u32>()
        .map_err(|_| "shift count is not constant")?;
    require(n < 64, "overshift")?;
    let scale = 1u64 << n;
    let mask = u64::MAX;
    let fill = !(mask >> n);
    let result = match op {
        "shl" => format!("(bit_and ({value} * {scale}) {mask})"),
        "lshr" => format!("({value} / {scale})"),
        "ashr" => format!(
            "(bit_or ({value} / {scale}) (cond (ltb {value} 9223372036854775808) 0 {fill}))"
        ),
        _ => return Err("unknown shift".into()),
    };
    Ok(result)
}

fn negate(a: &str) -> String {
    format!("(bit_and (18446744073709551616 - {a}) 18446744073709551615)")
}

fn branch(test: &str, yes: String, no: String) -> String {
    format!("(cond {test} {yes} {no})")
}

#[derive(Clone)]
struct Memory([String; 2]);

impl Memory {
    fn initial() -> Self {
        Self(["x".into(), "y".into()])
    }

    fn exit(&self, kind: &str) -> String {
        format!("({kind} {} {})", self.0[0], self.0[1])
    }

    fn store(&mut self, field: usize, value: String, events: &mut Vec<String>) -> Check<()> {
        let slot = self.0.get_mut(field).ok_or("store outside referent")?;
        events.push(format!("storedWord {field} {value}"));
        *slot = value;
        Ok(())
    }
}

fn wrap(events: Vec<String>, exit: String) -> Check<String> {
    let mut result = exit;
    for event in events.into_iter().rev() {
        require(event.len() + result.len() < 65536, "oversized observation")?;
        result = format!("({event} {result})");
    }
    require(result.len() < 65536, "oversized observation")?;
    Ok(result)
}

impl Input {
    pub fn relation(&self) -> Check<Relation> {
        let e = &self.emitted;
        let m = &self.optimized;
        require(
            !self.symbol.is_empty()
                && self.symbol == e.symbol
                && self.unit == e.unit
                && e.body_sha256 == sha256_bytes(e.body.as_bytes())
                && self.settings["target_layout"] == RUST_X86_64_LINUX_DATALAYOUT
                && self.settings["cpu"] == "x86-64"
                && self.settings["features"] == ""
                && self.settings["panic"] == "unwind"
                && m["unwinds"] == true
                && m["def_hash"] == self.definition
                && m["query"] == "instance_mir"
                && m["phase"] == "Runtime(Optimized)"
                && m["inlined"].as_array().is_some_and(Vec::is_empty)
                && m["closures"].as_array().is_some_and(Vec::is_empty),
            "wrong codegen settings, MIR identity or LLVM body",
        )?;
        let module =
            parse_llvm_ir(&format!("{}\n{}", e.context, e.body)).map_err(|e| e.to_string())?;
        require(
            module.target_triple.as_deref() == Some(REQUIRED_TARGET_TRIPLE)
                && module.target_datalayout.as_deref() == Some(RUST_X86_64_LINUX_DATALAYOUT)
                && module.source_filename.as_ref() == Some(&self.unit)
                && module.functions.len() == 1
                && module.module_asm.is_empty()
                && module.aliases.is_empty(),
            "wrong LLVM module or data layout",
        )?;
        let layout = module
            .datalayout
            .as_ref()
            .ok_or("missing LLVM DataLayout")?;
        let mut geometry = vec![
            (64, layout.pointer_width_bits() as usize),
            (8, layout.pointer_align_bytes()),
        ];
        let pairs = match (&self.referent, &self.fields) {
            (Some(r), Some(fields)) if r.offsets == [0, 8] => vec![
                (r, "{ i64, i64 }"),
                (&fields[0], "i64"),
                (&fields[1], "i64"),
            ],
            (None, None) => vec![],
            _ => return Err("inconsistent referent geometry".into()),
        };
        let word = compute_type_layout(
            &parse_llvm_type("i64").map_err(|e| e.to_string())?,
            layout,
            &BTreeMap::new(),
        )
        .map_err(|e| e.to_string())?;
        geometry.extend([(8, word.size_bytes), (8, word.abi_align_bytes)]);
        for (observed, ty) in pairs {
            let parsed = parse_llvm_type(ty).map_err(|e| e.to_string())?;
            let expected = compute_type_layout(&parsed, layout, &BTreeMap::new())
                .map_err(|e| e.to_string())?;
            require(
                observed.offsets.len() == expected.field_offsets.len(),
                "wrong field count",
            )?;
            geometry.push((observed.size, expected.size_bytes));
            geometry.push((observed.align, expected.abi_align_bytes));
            geometry.extend(observed.offsets.iter().copied().zip(expected.field_offsets));
        }
        require(
            geometry.iter().all(|(a, b)| a == b),
            "Rust and LLVM layouts disagree",
        )?;
        let (mir, mir_blocks) = mir::execute(self)?;
        let (llvm, llvm_blocks, boundaries) = ir::execute(self, &module)?;
        Ok(Relation {
            mir,
            llvm,
            geometry,
            mir_blocks,
            llvm_blocks,
            boundaries,
        })
    }
}
