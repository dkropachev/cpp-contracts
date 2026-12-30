//! Rust M2 event object / event machine / event memory / event path lowering & verification.
//!
//! Re-architects `cpp_contracts/rust_frontend/{event_object,event_machine,event_memory,event_paths}.py`
//! and `cpp_contracts/verification/events.py` cleanly in Rust on top of `crate::target_x86_64`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::error::ExecError;
use crate::target_x86_64::decoder::{DecodedInstruction, Operand};
use crate::target_x86_64::elf_obj::{
    ElfFunctionSymbol, ElfObjectArtifact, ElfRelocation, ElfSection, SHT_RELA,
};
use crate::target_x86_64::decode_x86_64_function;

/// Schema version for `RustEventVerificationReceipt`.
pub const RUST_EVENTS_SCHEMA_VERSION: u32 = 1;

/// Receipt kind for `RustEventVerificationReceipt`.
pub const RUST_EVENTS_RECEIPT_KIND: &str = "rust-object-events";

/// All 28 canonical driver/synchronization event operations (`verification/events.py::OPERATIONS`).
pub const CANONICAL_EVENT_OPERATIONS: [&str; 28] = [
    "submit", "poll", "take", "check", "release", "restore", "destroy", "dispose", "error",
    "request", "capacity", "claim", "slot", "lock", "fence", "observe", "close", "scan",
    "extract", "clone", "replace", "unlock", "wake", "discard", "clear", "insert", "remove",
    "notify",
];

// ---------------------------------------------------------------------------
// 1. Event Object Tables: LSDA `.gcc_except_table` + `.rodata` Jump Tables (`event_object.py`)
// ---------------------------------------------------------------------------

/// One ULEB128 call-site row parsed from `.gcc_except_table.<fn>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LsdaCallSite {
    pub start: usize,
    pub end: usize,
    pub landing_pad: usize,
    pub action: usize,
}

/// Resolved branch and unwind tables for an event function (`event_object.py::tables`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EventObjectTables {
    /// Function-relative byte offsets of indirect jump table targets (`.rodata.<fn>`).
    #[serde(default)]
    pub jump_targets: Vec<usize>,
    /// Unwind call-site landing pads (`.gcc_except_table.<fn>`).
    #[serde(default)]
    pub unwind_pads: Vec<LsdaCallSite>,
}

/// Parse an LSDA `.gcc_except_table` section (`event_object.py::landing_pads`).
///
/// Enforces implicit LPStart (`\xff\xff` or `\xff\x9b`), ULEB128 call-site encoding (`0x01`),
/// non-zero lengths, monotonic non-overlapping intervals, and exact suffix bounds.
pub fn parse_lsda_landing_pads(data: &[u8]) -> Result<Vec<LsdaCallSite>, ExecError> {
    if data.len() < 3 || (data[0] != 0xff || (data[1] != 0xff && data[1] != 0x9b)) {
        return Err(ExecError::Events(
            "unsupported Rust LSDA landing pad encoding".to_string(),
        ));
    }
    let mut pos = 2usize;

    let read_uleb = |pos: &mut usize| -> Result<usize, ExecError> {
        let mut n = 0usize;
        for shift in (0..35).step_by(7) {
            let byte = *data
                .get(*pos)
                .ok_or_else(|| ExecError::Events("truncated LSDA ULEB128".to_string()))?;
            *pos += 1;
            n |= ((byte & 0x7f) as usize) << shift;
            if byte < 0x80 {
                return Ok(n);
            }
        }
        Err(ExecError::Events("oversized LSDA ULEB128 value".to_string()))
    };

    let mut limit = data.len();
    if data[1] == 0x9b {
        let tt_off = read_uleb(&mut pos)?;
        limit = pos
            .checked_add(tt_off)
            .ok_or_else(|| ExecError::Events("LSDA type table offset overflow".to_string()))?;
    }
    if data.get(pos) != Some(&0x01) {
        return Err(ExecError::Events(
            "non-ULEB128 LSDA call-site table encoding".to_string(),
        ));
    }
    pos += 1;
    let cs_len = read_uleb(&mut pos)?;
    let end = pos
        .checked_add(cs_len)
        .ok_or_else(|| ExecError::Events("LSDA call-site length overflow".to_string()))?;
    if end > limit || limit > data.len() {
        return Err(ExecError::Events("unexpected LSDA suffix bounds".to_string()));
    }

    let mut pads: Vec<LsdaCallSite> = Vec::new();
    while pos < end {
        let start = read_uleb(&mut pos)?;
        let length = read_uleb(&mut pos)?;
        let landing_pad = read_uleb(&mut pos)?;
        let action = read_uleb(&mut pos)?;
        let row_end = start
            .checked_add(length)
            .ok_or_else(|| ExecError::Events("LSDA call-site range overflow".to_string()))?;
        if length == 0 || pads.last().is_some_and(|prev| start < prev.end) {
            return Err(ExecError::Events(
                "invalid or overlapping LSDA call-site interval".to_string(),
            ));
        }
        pads.push(LsdaCallSite {
            start,
            end: row_end,
            landing_pad,
            action,
        });
    }
    if pos != end {
        return Err(ExecError::Events(
            "LSDA call-site cursor did not match exact table end".to_string(),
        ));
    }
    Ok(pads)
}

const JUMP_PREFIX: &str = ".rodata.";
const LSDA_PREFIX: &str = ".gcc_except_table.";

// A present key with no section records a duplicate. Reject it only if queried.
type SectionIndex<'a, K> = HashMap<K, Option<&'a ElfSection>>;

fn record_section<'a, K: Eq + std::hash::Hash>(
    index: &mut SectionIndex<'a, K>,
    key: K,
    section: &'a ElfSection,
) {
    index
        .entry(key)
        .and_modify(|s| *s = None)
        .or_insert(Some(section));
}

/// Borrow the event sections and bytes of a single parsed ELF object.
pub struct EventTableIndex<'a> {
    sections: &'a [ElfSection],
    bytes: &'a [u8],
    jumps: SectionIndex<'a, &'a str>,
    lsda: SectionIndex<'a, &'a str>,
    relocations: SectionIndex<'a, usize>,
}

impl<'a> EventTableIndex<'a> {
    pub fn new(obj: &'a ElfObjectArtifact, bytes: &'a [u8]) -> Self {
        let mut index = Self {
            sections: &obj.sections,
            bytes,
            jumps: HashMap::new(),
            lsda: HashMap::new(),
            relocations: HashMap::new(),
        };
        for sec in &obj.sections {
            if let Some(name) = sec.name.strip_prefix(JUMP_PREFIX) {
                record_section(&mut index.jumps, name, sec);
            } else if let Some(name) = sec.name.strip_prefix(LSDA_PREFIX) {
                record_section(&mut index.lsda, name, sec);
            }
            // Count headers, including empty RELA sections and named tables
            // with the wrong type. The parsed relocation entries lose this detail.
            if sec.sh_type == SHT_RELA {
                record_section(&mut index.relocations, sec.sh_info as usize, sec);
            }
        }
        index
    }
}

/// Extract `.rodata.<fn>` jump targets and `.gcc_except_table.<fn>` LSDA tables from an ELF64 `.o`
/// (`event_object.py::tables`).
pub fn extract_event_tables(
    index: &EventTableIndex<'_>,
    fn_sym: &ElfFunctionSymbol,
) -> Result<EventObjectTables, ExecError> {
    let mut tables = EventObjectTables::default();
    let obj_bytes = index.bytes;

    for (prefix, names) in [(JUMP_PREFIX, &index.jumps), (LSDA_PREFIX, &index.lsda)] {
        let Some(&found) = names.get(fn_sym.name.as_str()) else {
            continue;
        };
        let Some(sec) = found else {
            return Err(ExecError::Events(format!(
                "duplicate table section `{prefix}{}`",
                fn_sym.name
            )));
        };
        if sec.sh_type != 1 || sec.sh_flags != 2 {
            return Err(ExecError::Events(format!(
                "expected read-only PROGBITS section for `{}`",
                sec.name
            )));
        }
        let raw = obj_bytes
            .get(sec.sh_offset..sec.sh_offset + sec.sh_size)
            .ok_or_else(|| ExecError::Events("table section out of bounds".to_string()))?;
        let rels = index.relocations.get(&sec.index);
        if prefix == LSDA_PREFIX {
            if rels.is_some() {
                return Err(ExecError::Events(
                    "relocated LSDA `.gcc_except_table` is unsupported".to_string(),
                ));
            }
            tables.unwind_pads = parse_lsda_landing_pads(raw)?;
            continue;
        }
        let Some(&Some(rel)) = rels else {
            return Err(ExecError::Events(
                "expected unique `.rela` section for jump table".to_string(),
            ));
        };
        let sym = index
            .sections
            .get(rel.sh_link as usize)
            .ok_or_else(|| ExecError::Events("invalid jump table sh_link".to_string()))?;
        if sym.sh_type != 2
            || sym.sh_entsize != 24
            || rel.sh_entsize != 24
            || sec.sh_size % 4 != 0
            || rel.sh_size != 6 * sec.sh_size
        {
            return Err(ExecError::Events(
                "invalid jump table relocation geometry".to_string(),
            ));
        }
        let count = sec.sh_size / 4;
        for index in 0..count {
            let r_off = rel.sh_offset + 24 * index;
            let r_offset = u64::from_le_bytes(obj_bytes[r_off..r_off + 8].try_into().unwrap());
            let r_info = u64::from_le_bytes(obj_bytes[r_off + 8..r_off + 16].try_into().unwrap());
            let r_addend =
                i64::from_le_bytes(obj_bytes[r_off + 16..r_off + 24].try_into().unwrap());
            let sym_idx = (r_info >> 32) as usize;
            let r_type = (r_info & 0xffff_ffff) as u32;
            if sym_idx * 24 + 24 > sym.sh_size {
                return Err(ExecError::Events(
                    "jump table relocation symbol index out of range".to_string(),
                ));
            }
            let s_off = sym.sh_offset + sym_idx * 24;
            let st_info = obj_bytes[s_off + 4];
            let st_shndx = u16::from_le_bytes([obj_bytes[s_off + 6], obj_bytes[s_off + 7]]);
            let st_value = u64::from_le_bytes(obj_bytes[s_off + 8..s_off + 16].try_into().unwrap());
            if r_offset != (4 * index) as u64
                || r_type != 2
                || st_info != 3
                || st_shndx as usize != fn_sym.section_index
                || st_value != 0
            {
                return Err(ExecError::Events(
                    "foreign or malformed jump table entry".to_string(),
                ));
            }
            let target = r_addend - (r_offset as i64);
            if target < 0 {
                return Err(ExecError::Events(
                    "negative jump table target offset".to_string(),
                ));
            }
            tables.jump_targets.push(target as usize);
        }
    }

    Ok(tables)
}

// ---------------------------------------------------------------------------
// 2. Event Machine Decoder & Symbolic/Concrete Byte Interpreter (`event_machine.py`)
// ---------------------------------------------------------------------------

/// Event-extended decoded machine instruction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventInstruction {
    pub offset: usize,
    pub length: usize,
    pub mnemonic: String,
    pub operands: Vec<Operand>,
    pub op_bits: u8,
    pub cond: Option<String>,
    pub relocation: Option<ElfRelocation>,
}

impl EventInstruction {
    pub const fn next_offset(&self) -> usize {
        self.offset + self.length
    }
}

/// Decode an event function's machine bytes, supporting `lock cmpxchg`, `xchg`,
/// `lock orl $0, -0x40(%rsp)` barrier, `tzcnt rcx->rax`, and baseline x86-64+cmov instructions,
/// and verifying every jump-table target and LSDA landing pad lies on an instruction boundary.
pub fn decode_event_function(
    text_bytes: &[u8],
    relocations: &[ElfRelocation],
    tables: &EventObjectTables,
) -> Result<BTreeMap<usize, EventInstruction>, ExecError> {
    if text_bytes.is_empty() {
        return Err(ExecError::Events("empty event function text".to_string()));
    }
    let mut code = BTreeMap::new();
    let mut pos = 0usize;
    let declared = vec!["x86-64".to_string(), "cmov".to_string()];

    while pos < text_bytes.len() {
        let tail = &text_bytes[pos..];
        // 1. `lock orl $0, -0x40(%rsp)` -> fence barrier (`f0 83 4c 24 c0 00`)
        if tail.len() >= 6 && &tail[..6] == b"\xf0\x83\x4c\x24\xc0\x00" {
            code.insert(
                pos,
                EventInstruction {
                    offset: pos,
                    length: 6,
                    mnemonic: "barrier".to_string(),
                    operands: Vec::new(),
                    op_bits: 32,
                    cond: None,
                    relocation: None,
                },
            );
            pos += 6;
            continue;
        }
        // 2. `tzcnt %rcx, %rax` (`f3 48 0f bc c1`)
        if tail.len() >= 5 && &tail[..4] == b"\xf3\x48\x0f\xbc" {
            if tail[4] != 0xc1 {
                return Err(ExecError::Events("unexpected tzcnt operand".to_string()));
            }
            code.insert(
                pos,
                EventInstruction {
                    offset: pos,
                    length: 5,
                    mnemonic: "tzcnt".to_string(),
                    operands: Vec::new(),
                    op_bits: 64,
                    cond: None,
                    relocation: None,
                },
            );
            pos += 5;
            continue;
        }

        // Standard chunk: find next special prefix or decode via `decode_x86_64_function`
        let chunk_end = find_next_special_offset(text_bytes, pos);
        let slice = &text_bytes[pos..chunk_end];
        let mut local_relocs = Vec::new();
        for r in relocations {
            if r.offset_in_function >= pos && r.offset_in_function < chunk_end {
                let mut cloned = r.clone();
                cloned.offset_in_function -= pos;
                local_relocs.push(cloned);
            }
        }
        let dec = decode_x86_64_function(slice, &local_relocs, &declared, true)?;
        if !dec.unattached_relocations.is_empty() || !dec.unadvertised_features.is_empty() {
            return Err(ExecError::Events(format!(
                "incomplete event x86 decoding at offset {pos:#x}"
            )));
        }
        for insn in dec.instructions {
            let abs_off = pos + insn.offset;
            let mnemonic = normalize_event_mnemonic(&insn);
            let mut rel = insn.relocation;
            if let Some(ref mut r) = rel {
                r.offset_in_function += pos;
            }
            // Shift relative branch targets to absolute function offsets
            let operands = insn
                .operands
                .into_iter()
                .map(|op| match op {
                    Operand::Rel {
                        target,
                        disp,
                        bits,
                        rel_offset,
                        rel_width,
                    } => Operand::Rel {
                        target: target + pos as isize,
                        disp,
                        bits,
                        rel_offset: rel_offset + pos,
                        rel_width,
                    },
                    other => other,
                })
                .collect();
            code.insert(
                abs_off,
                EventInstruction {
                    offset: abs_off,
                    length: insn.length,
                    mnemonic,
                    operands,
                    op_bits: insn.op_bits,
                    cond: insn.cond,
                    relocation: rel,
                },
            );
        }
        pos = chunk_end;
    }

    for &target in &tables.jump_targets {
        if !code.contains_key(&target) {
            return Err(ExecError::Events(format!(
                "invalid jump table branch target {target:#x}"
            )));
        }
    }
    for pad in &tables.unwind_pads {
        if !code.contains_key(&pad.start)
            || (pad.end != text_bytes.len() && !code.contains_key(&pad.end))
            || !code.contains_key(&pad.landing_pad)
        {
            return Err(ExecError::Events(format!(
                "invalid LSDA landing pad boundary ({:#x}..{:#x} -> {:#x})",
                pad.start, pad.end, pad.landing_pad
            )));
        }
    }
    Ok(code)
}

fn find_next_special_offset(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 1;
    while i < bytes.len() {
        let tail = &bytes[i..];
        if (tail.len() >= 6 && &tail[..6] == b"\xf0\x83\x4c\x24\xc0\x00")
            || (tail.len() >= 5 && &tail[..4] == b"\xf3\x48\x0f\xbc")
        {
            return i;
        }
        i += 1;
    }
    bytes.len()
}

fn normalize_event_mnemonic(insn: &DecodedInstruction) -> String {
    if insn.lock_prefix && insn.mnemonic == "cmpxchg" {
        "cas".to_string()
    } else if insn.mnemonic == "xchg" {
        "exchange".to_string()
    } else {
        insn.mnemonic.clone()
    }
}

/// Symbolic region address for `EventMachine`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct EventAddress {
    pub region: String,
    pub offset: i64,
}

impl EventAddress {
    pub fn new(region: impl Into<String>, offset: i64) -> Self {
        Self {
            region: region.into(),
            offset,
        }
    }

    pub fn add(&self, delta: i64) -> Self {
        Self {
            region: self.region.clone(),
            offset: self.offset + delta,
        }
    }
}

/// Concrete or symbolic value tracked in `EventMachine` registers and memory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EventValue {
    Int(u64),
    Addr(EventAddress),
    Sym(String),
    BinSym {
        op: String,
        lhs: Box<EventValue>,
        rhs: Box<EventValue>,
    },
    Unknown,
}

/// Outcome returned by `EventMachine::run`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EventRunOutcome {
    Return,
    Unwind,
    Boundary,
    Custom(String),
}

/// Minimal byte-precise path machine for event synchronization routines (`event_machine.py::Machine`).
pub struct EventMachine {
    pub fn_name: String,
    pub code: BTreeMap<usize, EventInstruction>,
    pub tables: EventObjectTables,
    pub regs: BTreeMap<String, EventValue>,
    pub mem: BTreeMap<EventAddress, EventValue>,
    pub flags: BTreeMap<String, bool>,
    pub pc: usize,
    pub path: Vec<usize>,
    pub calls: Vec<(usize, String)>,
}

impl EventMachine {
    pub fn new(
        fn_name: impl Into<String>,
        code: BTreeMap<usize, EventInstruction>,
        tables: EventObjectTables,
        initial_regs: BTreeMap<String, EventValue>,
    ) -> Self {
        let mut regs = initial_regs;
        regs.insert("rsp".to_string(), EventValue::Addr(EventAddress::new("stack", 0)));
        Self {
            fn_name: fn_name.into(),
            code,
            tables,
            regs,
            mem: BTreeMap::new(),
            flags: BTreeMap::new(),
            pc: 0,
            path: Vec::new(),
            calls: Vec::new(),
        }
    }

    pub fn reg(&self, name: &str) -> EventValue {
        self.regs.get(name).cloned().unwrap_or(EventValue::Unknown)
    }

    pub fn set_reg(&mut self, name: impl Into<String>, val: EventValue) {
        self.regs.insert(name.into(), val);
    }

    pub fn write_mem(&mut self, addr: EventAddress, val: EventValue) {
        self.mem.insert(addr, val);
    }

    pub fn read_mem(&self, addr: &EventAddress) -> EventValue {
        self.mem.get(addr).cloned().unwrap_or(EventValue::Unknown)
    }

    fn eval_addr(&self, op: &Operand) -> Result<EventAddress, ExecError> {
        match op {
            Operand::Mem {
                base,
                index,
                scale,
                disp,
                rip_relative,
                ..
            } => {
                if *rip_relative {
                    return Err(ExecError::Events(
                        "RIP-relative memory address without relocation symbol".to_string(),
                    ));
                }
                let base_reg = base.as_deref().ok_or_else(|| {
                    ExecError::Events("absolute memory address unsupported".to_string())
                })?;
                let base_val = match self.reg(base_reg) {
                    EventValue::Addr(a) => a,
                    other => {
                        return Err(ExecError::Events(format!(
                            "unknown base register `{base_reg}` = {other:?}"
                        )));
                    }
                };
                let idx_delta = if let Some(idx_reg) = index {
                    match self.reg(idx_reg) {
                        EventValue::Int(v) => (v as i64) * (*scale as i64),
                        _ => {
                            return Err(ExecError::Events(
                                "non-constant index register in event machine".to_string(),
                            ));
                        }
                    }
                } else {
                    0
                };
                Ok(base_val.add(*disp as i64 + idx_delta))
            }
            _ => Err(ExecError::Events("expected memory operand".to_string())),
        }
    }

    fn read_operand(&self, op: &Operand) -> Result<EventValue, ExecError> {
        match op {
            Operand::Imm { value, .. } => Ok(EventValue::Int(*value as u64)),
            Operand::Reg {
                canonical,
                high_byte,
                ..
            } => {
                if *high_byte {
                    return Err(ExecError::Events("high-byte register unsupported".to_string()));
                }
                Ok(self.reg(canonical))
            }
            Operand::Mem { .. } => {
                let addr = self.eval_addr(op)?;
                Ok(self.read_mem(&addr))
            }
            Operand::Rel { .. } => Err(ExecError::Events(
                "unexpected relative operand in read_operand".to_string(),
            )),
        }
    }

    fn write_operand(&mut self, op: &Operand, val: EventValue) -> Result<(), ExecError> {
        match op {
            Operand::Reg {
                canonical,
                high_byte,
                ..
            } => {
                if *high_byte {
                    return Err(ExecError::Events("high-byte register unsupported".to_string()));
                }
                self.set_reg(canonical.clone(), val);
                Ok(())
            }
            Operand::Mem { .. } => {
                let addr = self.eval_addr(op)?;
                self.write_mem(addr, val);
                Ok(())
            }
            _ => Err(ExecError::Events("invalid write destination".to_string())),
        }
    }

    /// Execute a finite acyclic path until `until` offset, `ret`, or `_Unwind_Resume`.
    pub fn run<FCall, FAtom>(
        &mut self,
        start: usize,
        until: Option<usize>,
        mut on_call: FCall,
        mut on_atomic: FAtom,
    ) -> Result<EventRunOutcome, ExecError>
    where
        FCall: FnMut(&mut Self, &str) -> Result<Option<String>, ExecError>,
        FAtom: FnMut(&mut Self, &EventInstruction) -> Result<(), ExecError>,
    {
        self.pc = start;
        let mut seen = BTreeSet::new();
        while Some(self.pc) != until {
            if !seen.insert(self.pc) {
                return Err(ExecError::Events(format!(
                    "unjustified internal cycle at {:#x}",
                    self.pc
                )));
            }
            self.path.push(self.pc);
            let insn = self.code.get(&self.pc).cloned().ok_or_else(|| {
                ExecError::Events(format!("PC {:#x} not on instruction boundary", self.pc))
            })?;
            self.pc = insn.next_offset();

            match insn.mnemonic.as_str() {
                "ret" => {
                    if self.reg("rsp") != EventValue::Addr(EventAddress::new("stack", 0)) {
                        return Err(ExecError::Events("unbalanced stack at ret".to_string()));
                    }
                    return Ok(EventRunOutcome::Return);
                }
                m if m == "jmp" || (m.starts_with('j') && insn.cond.is_some()) => {
                    if insn.relocation.is_some() {
                        return Err(ExecError::Events("unexpected tail call".to_string()));
                    }
                    let taken = if m == "jmp" {
                        true
                    } else {
                        let cond = insn.cond.as_deref().unwrap_or("");
                        *self.flags.get(cond).ok_or_else(|| {
                            ExecError::Events(format!("unknown flag `{cond}` for jcc"))
                        })?
                    };
                    if taken {
                        if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                            self.pc = *target as usize;
                        }
                    }
                }
                "push" => {
                    let v = self.read_operand(&insn.operands[0])?;
                    if let EventValue::Addr(sp) = self.reg("rsp") {
                        let new_sp = sp.add(-8);
                        self.write_mem(new_sp.clone(), v);
                        self.set_reg("rsp", EventValue::Addr(new_sp));
                    }
                }
                "pop" => {
                    if let EventValue::Addr(sp) = self.reg("rsp") {
                        let v = self.read_mem(&sp);
                        self.write_operand(&insn.operands[0], v)?;
                        self.set_reg("rsp", EventValue::Addr(sp.add(8)));
                    }
                }
                "mov" | "movzx" | "movsx" => {
                    let v = self.read_operand(&insn.operands[1])?;
                    self.write_operand(&insn.operands[0], v)?;
                }
                "lea" => {
                    let addr = self.eval_addr(&insn.operands[1])?;
                    self.write_operand(&insn.operands[0], EventValue::Addr(addr))?;
                }
                "tzcnt" => match self.reg("rcx") {
                    EventValue::Int(v) if v != 0 => {
                        self.set_reg("rax", EventValue::Int(v.trailing_zeros() as u64));
                        self.flags.clear();
                    }
                    _ => {
                        return Err(ExecError::Events(
                            "undefined zero or symbolic tzcnt input".to_string(),
                        ));
                    }
                },
                "cmp" => {
                    let a = self.read_operand(&insn.operands[0])?;
                    let b = self.read_operand(&insn.operands[1])?;
                    self.flags.clear();
                    match (a, b) {
                        (EventValue::Addr(_), EventValue::Int(0)) => {
                            self.flags.insert("e".to_string(), false);
                            self.flags.insert("ne".to_string(), true);
                        }
                        (EventValue::Int(x), EventValue::Int(y)) => {
                            self.flags.insert("e".to_string(), x == y);
                            self.flags.insert("ne".to_string(), x != y);
                            self.flags.insert("ae".to_string(), x >= y);
                            self.flags.insert("ge".to_string(), (x as i64) >= (y as i64));
                        }
                        (x, y) => {
                            return Err(ExecError::Events(format!(
                                "unknown comparison in event machine: {x:?}, {y:?}"
                            )));
                        }
                    }
                }
                "add" | "sub" | "xor" | "and" | "or" | "test" => {
                    let a = &insn.operands[0];
                    let b = &insn.operands[1];
                    self.flags.clear();
                    let res = if insn.mnemonic == "xor" && a == b {
                        EventValue::Int(0)
                    } else {
                        let lv = self.read_operand(a)?;
                        let rv = self.read_operand(b)?;
                        match (insn.mnemonic.as_str(), lv, rv) {
                            ("add", EventValue::Addr(addr), EventValue::Int(n)) => {
                                EventValue::Addr(addr.add(n as i64))
                            }
                            ("sub", EventValue::Addr(addr), EventValue::Int(n)) => {
                                EventValue::Addr(addr.add(-(n as i64)))
                            }
                            ("add", EventValue::Int(x), EventValue::Int(y)) => {
                                EventValue::Int(x.wrapping_add(y))
                            }
                            ("sub", EventValue::Int(x), EventValue::Int(y)) => {
                                EventValue::Int(x.wrapping_sub(y))
                            }
                            ("xor", EventValue::Int(x), EventValue::Int(y)) => {
                                EventValue::Int(x ^ y)
                            }
                            ("and" | "test", EventValue::Int(x), EventValue::Int(y)) => {
                                EventValue::Int(x & y)
                            }
                            ("or", EventValue::Int(x), EventValue::Int(y)) => {
                                EventValue::Int(x | y)
                            }
                            (op @ ("or" | "and"), lv, rv) if insn.op_bits == 64 => {
                                EventValue::BinSym {
                                    op: op.to_string(),
                                    lhs: Box::new(lv),
                                    rhs: Box::new(rv),
                                }
                            }
                            (op, lv, rv) => {
                                return Err(ExecError::Events(format!(
                                    "unknown arithmetic input to `{op}`: {lv:?}, {rv:?}"
                                )));
                            }
                        }
                    };
                    if let EventValue::Int(v) = res {
                        self.flags.insert("e".to_string(), v == 0);
                        self.flags.insert("ne".to_string(), v != 0);
                    }
                    if insn.mnemonic != "test" {
                        self.write_operand(a, res)?;
                    }
                }
                "cas" | "exchange" | "barrier" => {
                    on_atomic(self, &insn)?;
                }
                "call" | "call_ind" => {
                    let sp_ok = matches!(
                        self.reg("rsp"),
                        EventValue::Addr(ref a) if a.region == "stack" && (a.offset - 8).rem_euclid(16) == 0
                    );
                    if !sp_ok {
                        return Err(ExecError::Events(
                            "misaligned stack at event machine call".to_string(),
                        ));
                    }
                    let callee = if let Some(ref rel) = insn.relocation {
                        if !rel.symbol_name.is_empty() {
                            rel.symbol_name.clone()
                        } else {
                            rel.symbol_section
                                .as_deref()
                                .unwrap_or("")
                                .trim_start_matches(".text.")
                                .to_string()
                        }
                    } else {
                        return Err(ExecError::Events(
                            "unresolved call in event machine".to_string(),
                        ));
                    };
                    self.calls.push((insn.offset, callee.clone()));
                    // Clobber red zone below current rsp
                    if let EventValue::Addr(sp) = self.reg("rsp") {
                        self.mem
                            .retain(|k, _| !(k.region == "stack" && k.offset < sp.offset));
                    }
                    if callee == "_Unwind_Resume" {
                        if self.reg("rdi") != EventValue::Addr(EventAddress::new("exception", 0)) {
                            return Err(ExecError::Events("changed unwind token".to_string()));
                        }
                        return Ok(EventRunOutcome::Unwind);
                    }
                    if let Some(res) = on_call(self, &callee)? {
                        if res == "panic" {
                            let call_site_ip = insn.next_offset() - 1;
                            let pads: Vec<usize> = self
                                .tables
                                .unwind_pads
                                .iter()
                                .filter(|p| {
                                    p.start <= call_site_ip && call_site_ip < p.end && p.action == 0
                                })
                                .map(|p| p.landing_pad)
                                .collect();
                            if pads.len() != 1 || pads[0] == 0 {
                                return Err(ExecError::Events(
                                    "missing action-zero cleanup landing pad on panic".to_string(),
                                ));
                            }
                            let pad_pc = pads[0];
                            self.set_reg("rax", EventValue::Addr(EventAddress::new("exception", 0)));
                            self.set_reg("rdx", EventValue::Int(0));
                            self.pc = pad_pc;
                        } else {
                            return Ok(EventRunOutcome::Custom(res));
                        }
                    }
                }
                other => {
                    return Err(ExecError::Events(format!(
                        "unsupported instruction `{other}` on event path at {:#x}",
                        insn.offset
                    )));
                }
            }
        }
        Ok(EventRunOutcome::Boundary)
    }
}

// ---------------------------------------------------------------------------
// 3. Synchronization Verifiers & Coroutine Frame Mapping (`event_memory.py`, `event_paths.py`)
// ---------------------------------------------------------------------------

/// Verified locked CAS RMW retry-loop summary (`event_memory.py::rmw`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RmwVerification {
    pub operation: String, // "or" | "and"
    pub ordering: u8,
    pub header_offset: usize,
    pub cas_offset: usize,
    pub retry_offset: usize,
}

/// Verify a locked `barrier` fence function emits a single hardware barrier at the selected ordering.
pub fn verify_fence_barrier(
    code: BTreeMap<usize, EventInstruction>,
    tables: EventObjectTables,
    order: u64,
) -> Result<usize, ExecError> {
    let mut init = BTreeMap::new();
    init.insert("rdi".to_string(), EventValue::Int(order));
    let mut machine = EventMachine::new("fence", code, tables, init);
    let mut barrier_sites = Vec::new();
    let outcome = machine.run(
        0,
        None,
        |_, callee| Err(ExecError::Events(format!("unexpected call `{callee}` in fence"))),
        |_, insn| {
            if insn.mnemonic != "barrier" {
                return Err(ExecError::Events(format!(
                    "unexpected atomic `{}` in fence",
                    insn.mnemonic
                )));
            }
            barrier_sites.push(insn.offset);
            Ok(())
        },
    )?;
    if outcome != EventRunOutcome::Return || barrier_sites.len() != 1 {
        return Err(ExecError::Events(
            "fence function must execute exactly one hardware barrier and return".to_string(),
        ));
    }
    Ok(barrier_sites[0])
}

/// Coroutine frame layout mapping specification (`event_paths.py::frame_mapping`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineFrameSpec {
    pub def_hash: String,
    pub poll_instance: String,
    pub cancel_instance: String,
    pub tag_offset: usize,
    pub tag_bytes: usize,
    pub frame_size: usize,
    /// Per-await-variant: `(pinned_field_offset, drop_flag_offsets_and_expected_bools)`.
    pub variants: BTreeMap<usize, CoroutineVariantLayout>,
}

/// Single suspended variant's pinned field and saved drop flags.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineVariantLayout {
    pub pinned_offset: usize,
    pub pinned_owned: bool,
    pub pinned_needs_drop: bool,
    pub saved_flags: Vec<(usize, bool)>,
}

/// Validate direct-tag coroutine frame layout and cancellation shim correspondence (`event_paths.py::frame_mapping`).
pub fn verify_coroutine_frame_mapping(spec: &CoroutineFrameSpec) -> Result<(), ExecError> {
    if spec.tag_bytes != 1 || spec.tag_offset >= spec.frame_size {
        return Err(ExecError::Events(
            "missing direct-tag (1-byte) coroutine layout".to_string(),
        ));
    }
    let fn_base = spec
        .poll_instance
        .strip_suffix("::{closure#0}")
        .ok_or_else(|| {
            ExecError::Events(format!(
                "poll instance `{}` must end with `::{{closure#0}}`",
                spec.poll_instance
            ))
        })?;
    let expected_cancel = format!(
        "std::ptr::drop_glue::<{{async fn body of {fn_base}()}}> - shim(Some({{async fn body of {fn_base}()}}))"
    );
    if spec.cancel_instance != expected_cancel {
        return Err(ExecError::Events(format!(
            "wrong cancellation shim `{}` (expected `{expected_cancel}`)",
            spec.cancel_instance
        )));
    }
    if spec.variants.is_empty() {
        return Err(ExecError::Events(
            "missing reachable coroutine cancellation variants".to_string(),
        ));
    }
    for (&variant_id, v) in &spec.variants {
        if variant_id == 0 {
            return Err(ExecError::Events(
                "variant 0 is unstarted and cannot be a suspended cancellation state".to_string(),
            ));
        }
        if !v.pinned_owned || !v.pinned_needs_drop {
            return Err(ExecError::Events(format!(
                "variant {variant_id} pinned field must be owned and need drop"
            )));
        }
        let mut used_offsets = BTreeSet::new();
        used_offsets.insert(spec.tag_offset);
        if v.pinned_offset >= spec.frame_size || !used_offsets.insert(v.pinned_offset) {
            return Err(ExecError::Events(format!(
                "variant {variant_id} invalid or overlapping pinned offset"
            )));
        }
        for &(flag_off, _) in &v.saved_flags {
            if flag_off >= spec.frame_size || !used_offsets.insert(flag_off) {
                return Err(ExecError::Events(format!(
                    "variant {variant_id} invalid or overlapping drop-flag offset {flag_off}"
                )));
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 4. Event Trace & Wake-Transfer Handoff Verification (`verification/events.py`)
// ---------------------------------------------------------------------------

/// Lock ordering observation for coherence/visibility checking (`events.py`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LockOrderKind {
    Skipped,
    RegisterFirst,
    ScanFirst,
}

/// Memory coherence observation row (`events.py::facts["orders"]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryOrderObservation {
    pub first_fence_is_left: bool,
    pub left_observes_closed: bool,
    pub right_observes_lock: bool,
    pub first_lock: LockOrderKind,
}

/// Single driver transition edge for wake-transfer handoff lowering (`events.py::lower_handoff`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DriverTransitionEdge {
    pub edge_id: String,
    pub owner: String,
    pub operation: String,
    pub from_state: String,
    pub to_state: String,
    pub event_label: Option<String>,
}

/// Concrete event trace recorded for a driver step.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EventTraceRecord {
    pub events: Vec<String>,
    #[serde(default)]
    pub tag: Option<u8>,
}

/// Full input for Rust M2 event trace & wake-transfer verification (`verification/events.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustEventVerificationSpec {
    pub claim_op: String,        // "or"
    pub clear_op: String,        // "and"
    pub sc_install: bool,
    pub sc_shutdown: bool,
    pub orders: Vec<MemoryOrderObservation>,
    pub frame: CoroutineFrameSpec,
    /// Map of driver operation name -> required marker event + concrete traces.
    pub operation_traces: BTreeMap<String, (String, Vec<EventTraceRecord>)>,
    pub transitions: Vec<DriverTransitionEdge>,
    pub state_abstraction: BTreeMap<String, String>,
    pub premises: Vec<String>,
}

/// Lowered transition graph with finite internal machine prefixes split out (`events.py::lower_handoff`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoweredHandoffGraph {
    pub states: Vec<String>,
    pub transitions: Vec<DriverTransitionEdge>,
    pub state_abstraction: BTreeMap<String, String>,
    pub machine_cases_sha256: String,
}

/// Sealed receipt for Rust M2 event object/machine/memory/path verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RustEventVerificationReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub status: ProofStatus,
    pub progress: ProgressRecord,
    pub orders_checked: usize,
    pub lowered_driver_edges: usize,
    pub machine_cases_sha256: String,
    pub premises: Vec<String>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RustEventVerificationReceiptWire {
    schema_version: u32,
    kind: String,
    status: ProofStatus,
    progress: ProgressRecord,
    orders_checked: usize,
    lowered_driver_edges: usize,
    machine_cases_sha256: String,
    premises: Vec<String>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for RustEventVerificationReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RustEventVerificationReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.status == ProofStatus::Proved {
            return Err(serde::de::Error::custom(
                "RustEventVerificationReceipt cannot assert unconditional status=proved (must be conditional at most)",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            status: raw.status,
            progress: raw.progress,
            orders_checked: raw.orders_checked,
            lowered_driver_edges: raw.lowered_driver_edges,
            machine_cases_sha256: raw.machine_cases_sha256,
            premises: raw.premises,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl RustEventVerificationReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            kind: &'a str,
            lowered_driver_edges: usize,
            machine_cases_sha256: &'a str,
            orders_checked: usize,
            premises: &'a [String],
            progress: &'a ProgressRecord,
            schema_version: u32,
            status: ProofStatus,
        }
        Ok(canonical_json_sha256(&Seal {
            kind: &self.kind,
            lowered_driver_edges: self.lowered_driver_edges,
            machine_cases_sha256: &self.machine_cases_sha256,
            orders_checked: self.orders_checked,
            premises: &self.premises,
            progress: &self.progress,
            schema_version: self.schema_version,
            status: self.status,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != RUST_EVENTS_SCHEMA_VERSION
            || self.kind != RUST_EVENTS_RECEIPT_KIND
        {
            return Err(ExecError::ReceiptIntegrity(
                "unexpected RustEventVerificationReceipt schema_version or kind".to_string(),
            ));
        }
        self.progress.validate()?;
        if self.status == ProofStatus::Proved {
            return Err(ExecError::ReceiptIntegrity(
                "RustEventVerificationReceipt cannot assert unconditional proved".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256)
            || self.compute_sha256()? != self.receipt_sha256
        {
            return Err(ExecError::ReceiptIntegrity(
                "RustEventVerificationReceipt SHA-256 mismatch".to_string(),
            ));
        }
        Ok(())
    }
}

/// Validate a sequence of event operation tokens against `CANONICAL_EVENT_OPERATIONS`.
pub fn validate_event_path(events: &[String]) -> Result<(), ExecError> {
    for ev in events {
        if !CANONICAL_EVENT_OPERATIONS.contains(&ev.as_str()) {
            return Err(ExecError::Events(format!(
                "unknown event operation `{ev}`"
            )));
        }
    }
    Ok(())
}

/// Check memory visibility/coherence law (`events.py::certificate` / `Memory.antt`).
///
/// With SC fences on both `install` and `shutdown`, it is impossible for `install`
/// not to observe `closed` while `shutdown` skips the lock (`!left_observes_closed && first_lock == Skipped`).
pub fn check_memory_coherence_order(
    sc_install: bool,
    sc_shutdown: bool,
    order: &MemoryOrderObservation,
) -> Result<(), ExecError> {
    let lock_taken = order.first_lock != LockOrderKind::Skipped;
    if order.right_observes_lock != lock_taken {
        return Err(ExecError::Events(
            "incorrect lock observation vs LockOrderKind".to_string(),
        ));
    }
    if sc_install && sc_shutdown && !order.left_observes_closed && !lock_taken {
        return Err(ExecError::Events(
            "coherence violation: SC install & shutdown fences forbid both sides missing observation".to_string(),
        ));
    }
    if !order.left_observes_closed && order.first_lock == LockOrderKind::Skipped {
        return Err(ExecError::Events(
            "lost wake handoff: neither closed observed nor lock acquired".to_string(),
        ));
    }
    Ok(())
}

/// Split one finite internal machine prefix off every `owner == "driver"` edge (`events.py::lower_handoff`).
pub fn lower_driver_handoff(
    transitions: &[DriverTransitionEdge],
    state_abstraction: &BTreeMap<String, String>,
    operation_traces: &BTreeMap<String, (String, Vec<EventTraceRecord>)>,
) -> Result<LoweredHandoffGraph, ExecError> {
    let mut states: BTreeSet<String> = state_abstraction.keys().cloned().collect();
    let mut abstraction = state_abstraction.clone();
    let mut lowered_edges = Vec::new();
    let mut selected_cases: BTreeMap<String, (String, String, Vec<EventTraceRecord>)> =
        BTreeMap::new();

    for edge in transitions {
        if edge.owner != "driver" {
            lowered_edges.push(edge.clone());
            continue;
        }
        let (marker, cases) = operation_traces.get(&edge.operation).ok_or_else(|| {
            ExecError::Events(format!(
                "missing concrete machine traces for driver operation `{}`",
                edge.operation
            ))
        })?;
        if cases.is_empty() {
            return Err(ExecError::Events(format!(
                "empty concrete machine traces for driver operation `{}`",
                edge.operation
            )));
        }
        for row in cases {
            validate_event_path(&row.events)?;
            let count = row.events.iter().filter(|e| e.as_str() == marker).count();
            if count != 1 {
                return Err(ExecError::Events(format!(
                    "machine path does not implement `{}` (marker `{marker}` appeared {count} times)",
                    edge.operation
                )));
            }
        }
        let abs_src = abstraction.get(&edge.from_state).cloned().ok_or_else(|| {
            ExecError::Events(format!(
                "missing state abstraction for `{}`",
                edge.from_state
            ))
        })?;
        let mid = format!("internal.{}", edge.edge_id);
        states.insert(mid.clone());
        abstraction.insert(mid.clone(), abs_src);
        lowered_edges.push(DriverTransitionEdge {
            edge_id: mid.clone(),
            owner: edge.owner.clone(),
            operation: edge.operation.clone(),
            from_state: edge.from_state.clone(),
            to_state: mid.clone(),
            event_label: None,
        });
        let mut public_step = edge.clone();
        public_step.from_state = mid;
        lowered_edges.push(public_step);
        selected_cases.insert(
            edge.edge_id.clone(),
            (edge.operation.clone(), marker.clone(), cases.clone()),
        );
    }

    let machine_cases_sha256 = canonical_json_sha256(&selected_cases)?;
    Ok(LoweredHandoffGraph {
        states: states.into_iter().collect(),
        transitions: lowered_edges,
        state_abstraction: abstraction,
        machine_cases_sha256,
    })
}

/// Run complete Rust M2 event verification (claim/clear RMW projections, memory coherence orders,
/// coroutine frame mapping, and driver wake-transfer handoff lowering), producing a sealed
/// `RustEventVerificationReceipt`.
pub fn verify_rust_event_traces(
    spec: &RustEventVerificationSpec,
) -> Result<RustEventVerificationReceipt, ExecError> {
    if spec.claim_op != "or" || spec.clear_op != "and" {
        return Err(ExecError::Events(format!(
            "invalid RMW bitmap operations: claim=`{}` (expected `or`), clear=`{}` (expected `and`)",
            spec.claim_op, spec.clear_op
        )));
    }
    if spec.orders.is_empty() {
        return Err(ExecError::Events(
            "at least one memory order observation is required".to_string(),
        ));
    }
    for order in &spec.orders {
        check_memory_coherence_order(spec.sc_install, spec.sc_shutdown, order)?;
    }
    verify_coroutine_frame_mapping(&spec.frame)?;
    let lowered = lower_driver_handoff(
        &spec.transitions,
        &spec.state_abstraction,
        &spec.operation_traces,
    )?;
    let driver_edge_count = spec
        .transitions
        .iter()
        .filter(|e| e.owner == "driver")
        .count();

    let progress = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: vec![
            "Wake-transfer progress depends on explicit justice/fairness assumptions, never safety alone"
                .to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = RustEventVerificationReceipt {
        schema_version: RUST_EVENTS_SCHEMA_VERSION,
        kind: RUST_EVENTS_RECEIPT_KIND.to_string(),
        status: ProofStatus::Conditional,
        progress,
        orders_checked: spec.orders.len(),
        lowered_driver_edges: driver_edge_count,
        machine_cases_sha256: lowered.machine_cases_sha256,
        premises: spec.premises.clone(),
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}
