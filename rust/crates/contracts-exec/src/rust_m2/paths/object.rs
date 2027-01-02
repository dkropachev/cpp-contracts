//! Compare the observable actions of LLVM and an entire ELF function. The
//! two interpreters agree on ABI slots, never on a supplied output value.
mod ir;
mod x86;

const EMPTY: &str = "(eqb n 0)";
const LAST: &str = "(eqb (i + 1) n)";

use super::*;
use crate::rust_m2::{RlibMember, RUST_BASELINE_X86_FEATURES};
use crate::target_x86_64::{DecodedInstruction, ElfFunctionSymbol, ElfObjectArtifact};
use contracts_schema::is_valid_sha256_hex;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Abi {
    Unary,
    Binary,
    Pair,
    Slice,
    Dispatch,
    Poll,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Origin {
    pub abi: Abi,
    pub definition: String,
    pub inlined: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Extra {
    pub origin: Origin,
    pub settings: Value,
    pub source_sha256: String,
    pub partition: String,
    pub partition_sha256: String,
    pub emitted: ObservedLlvmDefinition,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Code {
    pub member: RlibMember,
    pub function: ElfFunctionSymbol,
    pub text: Vec<u8>,
}

impl Code {
    pub fn capture(obj: &ElfObjectArtifact, member: &RlibMember, symbol: &str) -> Check<Self> {
        let f = obj
            .functions
            .get(symbol)
            .ok_or("missing function in object")?;
        let section = obj
            .sections
            .iter()
            .find(|s| s.index == f.section_index)
            .ok_or("missing text section")?;
        require(
            obj.object_sha256 == member.sha256
                && obj.file_size == member.size
                && !obj.executable_stack
                && obj.gnu_isa_needed.is_empty()
                && obj.gnu_property_features.is_empty()
                && section.sh_type == 1
                && section.sh_flags & 7 == 6
                && f.offset_in_section == 0
                && section.sh_offset == f.file_offset
                && section.sh_size == f.size
                && section.name == f.section_name,
            "unsupported object features or partial text section",
        )?;
        Ok(Self {
            member: member.clone(),
            function: f.clone(),
            text: f.raw_bytes.clone(),
        })
    }
    fn decode(&self, unit: &str, symbol: &str) -> Check<Vec<DecodedInstruction>> {
        let m = &self.member;
        let f = &self.function;
        require(
            m.name.ends_with(&format!(".{unit}.rcgu.o"))
                && m.offset.checked_add(m.size) == Some(m.end)
                && is_valid_sha256_hex(&m.sha256)
                && f.name == symbol
                && f.relocations.is_empty()
                && f.offset_in_section == 0
                && f.size == self.text.len()
                && (1..=2048).contains(&f.size)
                && f.file_offset
                    .checked_add(f.size)
                    .is_some_and(|end| end <= m.size)
                && f.bytes_sha256 == sha256_bytes(&self.text),
            "wrong unit, symbol, lookup range, relocation or text digest",
        )?;
        let features = RUST_BASELINE_X86_FEATURES
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>();
        let decoded =
            crate::target_x86_64::decode_x86_64_function(&self.text, &[], &features, false)
                .map_err(|e| e.to_string())?;
        require(
            decoded.total_bytes == self.text.len()
                && decoded.unadvertised_features.is_empty()
                && decoded.instructions.len() <= 128
                && decoded
                    .instructions
                    .iter()
                    .all(|i| !i.fs_segment && !i.lock_prefix),
            "unsupported machine feature, segment, lock or body size",
        )?;
        Ok(decoded.instructions)
    }
}

// A loop is cut at the point immediately before reading the current word.
// The checked entry either exits or supplies the initial cursor. A step
// is universal in cursor, accumulator and current word. Its recursive leaf
// must advance by exactly one under the not-at-end guard.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Actions {
    pub entry: String,
    pub step: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instruction {
    pub offset: usize,
    pub end: usize,
    pub mnemonic: String,
    pub successors: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Correspondence {
    pub abi: Abi,
    pub llvm: Actions,
    pub llvm_blocks: Vec<String>,
    pub machine: Actions,
    pub instructions: Vec<Instruction>,
    pub loop_header: Option<usize>,
    pub vtable_byte_offset: Option<usize>,
}

pub fn check(code: &Code, word: Option<&Input>, extra: Option<&Extra>) -> Check<Correspondence> {
    let (abi, emitted, llvm, llvm_blocks, slot) = match (word, extra) {
        (Some(w), None) => {
            let relation = w.relation()?;
            require(
                relation.boundaries.is_empty(),
                "exception or destructor still open",
            )?;
            let abi = if w.referent.is_some() {
                Abi::Pair
            } else if w.optimized["arguments"] == 1 {
                Abi::Unary
            } else {
                Abi::Binary
            };
            (
                abi,
                &w.emitted,
                Actions {
                    entry: relation.llvm,
                    step: None,
                },
                relation.llvm_blocks,
                None,
            )
        }
        (None, Some(e)) => {
            let (actions, blocks, slot) = ir::execute(e)?;
            (e.origin.abi, &e.emitted, actions, blocks, slot)
        }
        _ => return Err("ambiguous LLVM observation".into()),
    };
    let instructions = code.decode(&emitted.unit, &emitted.symbol)?;
    let (machine, edges, loop_header) = x86::execute(abi, &instructions)?;
    Ok(Correspondence {
        abi,
        llvm,
        llvm_blocks,
        machine,
        instructions: instructions
            .into_iter()
            .map(|i| Instruction {
                offset: i.offset,
                end: i.next_offset(),
                mnemonic: i.mnemonic,
                successors: edges[&i.offset].clone(),
            })
            .collect(),
        loop_header,
        vtable_byte_offset: slot,
    })
}

fn finish(value: &str) -> String {
    format!("(returnedWord {value} x y)")
}

// LLVM and x86 can reverse the operands of bit operations. Canonicalize
// only these commutative unsigned operations in the loop relation.
fn scan_op(op: &str, a: &str, b: &str) -> Check<String> {
    require(a.len() + b.len() < 2048, "oversized loop expression")?;
    match op {
        "xor" | "and" | "or" => Ok(bit(op, a, b)),
        "shl" | "lshr" | "ashr" => shift(op, a, b),
        _ => Err("unsupported loop operation".into()),
    }
}
