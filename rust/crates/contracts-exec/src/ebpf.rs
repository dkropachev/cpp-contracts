//! Fail-closed C/eBPF ELF64 (`EM_BPF = 247`) verifier and SHA-256-sealed
//! `EbpfVerificationWitness` generator (`#600`).
//!
//! Parses Clang-compiled eBPF ELF64 relocatable objects (`clang -target bpf -O2 -c`)
//! directly from raw bytes (no external tools), decodes standard 64-bit eBPF
//! instructions (`ALU64`/`ALU32`, `LD_IMM64`, `LDX`/`ST`/`STX`, `JMP`/`JMP32`,
//! `CALL`, `EXIT`), and verifies fail-closed:
//!   1. Bounded packet/context/stack pointer access (no unguarded out-of-bounds
//!      packet load past a verified `data_end` check, no stack overrun past 512B),
//!   2. Bounded forward control-flow / loop termination (no unbounded backward
//!      jump cycles; bounded loops must exhibit strictly progressing bounded
//!      counters and terminate within finite iterations),
//!   3. Approved BPF helper call allowlist (deny-by-default; rejects undeclared
//!      or untrusted BPF helper IDs and unresolved external call relocations),
//!   4. Safe program termination (`EXIT` reachable on all paths, zero
//!      uninitialized `R0` return, no fall-through past end of bytecode).
//!
//! Emits a SHA-256-sealed `EbpfVerificationWitness` cryptographically bound to
//! both the `.o` file SHA-256 and the target BPF bytecode section SHA-256.

use contracts_boundaries::PolicyViolation;
use contracts_schema::{canonical_json_sha256, read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

use crate::error::ExecError;
use crate::target_x86_64::elf_obj::{
    ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, ET_REL, EV_CURRENT, SHF_EXECINSTR, SHT_PROGBITS, SHT_REL,
    SHT_RELA, SHT_SYMTAB,
};

/// ELF64 `e_machine` value for Linux eBPF (`EM_BPF`).
pub const EM_BPF: u16 = 247;

/// Supported `EbpfVerificationWitness` schema version.
pub const EBPF_VERIFICATION_WITNESS_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for an eBPF verification witness.
pub const EBPF_VERIFICATION_WITNESS_KIND: &str = "ebpf-verification-witness";

/// Maximum BPF stack frame size in bytes (Linux eBPF ABI).
pub const BPF_MAX_STACK_BYTES: i64 = 512;

/// Maximum safe context struct load offset (covers `xdp_md`, `__sk_buff`, `pt_regs`).
const BPF_MAX_CTX_BYTES: i64 = 256;

/// Default finite loop bound for bounded-loop termination checks.
pub const DEFAULT_MAX_LOOP_ITERATIONS: usize = 64;

/// Default global abstract-state exploration cap (fails closed if exceeded).
pub const DEFAULT_MAX_EXPLORED_STATES: usize = 8192;

// eBPF instruction classes (low 3 bits of opcode).
const BPF_LD: u8 = 0x00;
const BPF_LDX: u8 = 0x01;
const BPF_ST: u8 = 0x02;
const BPF_STX: u8 = 0x03;
const BPF_ALU: u8 = 0x04;
const BPF_JMP: u8 = 0x05;
const BPF_JMP32: u8 = 0x06;
const BPF_ALU64: u8 = 0x07;

// Size modifiers (bits 3..4).
const BPF_W: u8 = 0x00;
const BPF_H: u8 = 0x08;
const BPF_B: u8 = 0x10;
const BPF_DW: u8 = 0x18;

// Mode modifiers (bits 5..7).
const BPF_IMM: u8 = 0x00;
const BPF_MEM: u8 = 0x60;
const BPF_MEMSX: u8 = 0x80;
const BPF_ATOMIC: u8 = 0xc0;

// Source modifier (bit 3).
const BPF_K: u8 = 0x00;
const BPF_X: u8 = 0x08;

// ALU opcodes (bits 4..7).
const BPF_ADD: u8 = 0x00;
const BPF_SUB: u8 = 0x10;
const BPF_MUL: u8 = 0x20;
const BPF_DIV: u8 = 0x30;
const BPF_OR: u8 = 0x40;
const BPF_AND: u8 = 0x50;
const BPF_LSH: u8 = 0x60;
const BPF_RSH: u8 = 0x70;
const BPF_NEG: u8 = 0x80;
const BPF_MOD: u8 = 0x90;
const BPF_XOR: u8 = 0xa0;
const BPF_MOV: u8 = 0xb0;
const BPF_ARSH: u8 = 0xc0;
const BPF_END: u8 = 0xd0;

// JMP opcodes (bits 4..7).
const BPF_JA: u8 = 0x00;
const BPF_JEQ: u8 = 0x10;
const BPF_JGT: u8 = 0x20;
const BPF_JGE: u8 = 0x30;
const BPF_JSET: u8 = 0x40;
const BPF_JNE: u8 = 0x50;
const BPF_JSGT: u8 = 0x60;
const BPF_JSGE: u8 = 0x70;
const BPF_CALL: u8 = 0x80;
const BPF_EXIT: u8 = 0x90;
const BPF_JLT: u8 = 0xa0;
const BPF_JLE: u8 = 0xb0;
const BPF_JSLT: u8 = 0xc0;
const BPF_JSLE: u8 = 0xd0;

/// Verification policy options for `verify_ebpf_elf_object` / `verify_ebpf_elf_bytes`.
#[derive(Debug, Clone)]
pub struct EbpfVerifyOptions {
    /// Optional explicit ELF section name to verify (e.g., `"xdp"`, `"tc"`, `".text"`).
    pub program_section: Option<String>,
    /// Explicitly approved BPF helper numeric IDs (deny-by-default when empty).
    pub allowed_helpers: BTreeSet<i32>,
    /// Maximum iterations allowed per back-edge before failing closed.
    pub max_loop_iterations: usize,
    /// Maximum total abstract states explored before failing closed.
    pub max_explored_states: usize,
}

impl Default for EbpfVerifyOptions {
    fn default() -> Self {
        Self {
            program_section: None,
            allowed_helpers: BTreeSet::new(),
            max_loop_iterations: DEFAULT_MAX_LOOP_ITERATIONS,
            max_explored_states: DEFAULT_MAX_EXPLORED_STATES,
        }
    }
}

/// SHA-256-sealed verification witness emitted for an eBPF ELF64 object (`#600`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EbpfVerificationWitness {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub object_path: String,
    pub object_sha256: String,
    pub program_section: String,
    pub program_symbols: Vec<String>,
    pub bytecode_size: usize,
    pub instruction_count: usize,
    pub bytecode_sha256: String,
    pub allowed_helpers: Vec<i32>,
    pub invoked_helpers: Vec<i32>,
    pub packet_access_count: usize,
    pub max_verified_packet_offset: i64,
    pub stack_access_count: usize,
    pub bounded_loop_count: usize,
    pub exit_instruction_count: usize,
    pub explored_states: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub violations: Vec<PolicyViolation>,
    pub witness_fingerprint: String,
}

#[derive(Serialize)]
struct EbpfWitnessFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    passed: bool,
    object_path: &'a str,
    object_sha256: &'a str,
    program_section: &'a str,
    program_symbols: &'a [String],
    bytecode_size: usize,
    instruction_count: usize,
    bytecode_sha256: &'a str,
    allowed_helpers: &'a [i32],
    invoked_helpers: &'a [i32],
    packet_access_count: usize,
    max_verified_packet_offset: i64,
    stack_access_count: usize,
    bounded_loop_count: usize,
    exit_instruction_count: usize,
    explored_states: usize,
    violations: &'a [PolicyViolation],
}

fn compute_witness_fingerprint(w: &EbpfVerificationWitness) -> Result<String, ExecError> {
    let payload = EbpfWitnessFingerprintPayload {
        schema_version: w.schema_version,
        kind: &w.kind,
        passed: w.passed,
        object_path: &w.object_path,
        object_sha256: &w.object_sha256,
        program_section: &w.program_section,
        program_symbols: &w.program_symbols,
        bytecode_size: w.bytecode_size,
        instruction_count: w.instruction_count,
        bytecode_sha256: &w.bytecode_sha256,
        allowed_helpers: &w.allowed_helpers,
        invoked_helpers: &w.invoked_helpers,
        packet_access_count: w.packet_access_count,
        max_verified_packet_offset: w.max_verified_packet_offset,
        stack_access_count: w.stack_access_count,
        bounded_loop_count: w.bounded_loop_count,
        exit_instruction_count: w.exit_instruction_count,
        explored_states: w.explored_states,
        violations: &w.violations,
    };
    Ok(canonical_json_sha256(&payload)?)
}

/// Verify the SHA-256 fingerprint intactness of an `EbpfVerificationWitness`.
pub fn verify_ebpf_witness_fingerprint(witness: &EbpfVerificationWitness) -> bool {
    compute_witness_fingerprint(witness)
        .map(|fp| fp == witness.witness_fingerprint)
        .unwrap_or(false)
}

fn rd_u16(data: &[u8], off: usize) -> Result<u16, ExecError> {
    let s = data
        .get(off..off + 2)
        .ok_or_else(|| ExecError::Elf(format!("truncated eBPF ELF64 u16 at {off:#x}")))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(data: &[u8], off: usize) -> Result<u32, ExecError> {
    let s = data
        .get(off..off + 4)
        .ok_or_else(|| ExecError::Elf(format!("truncated eBPF ELF64 u32 at {off:#x}")))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn rd_u64(data: &[u8], off: usize) -> Result<u64, ExecError> {
    let s = data
        .get(off..off + 8)
        .ok_or_else(|| ExecError::Elf(format!("truncated eBPF ELF64 u64 at {off:#x}")))?;
    Ok(u64::from_le_bytes(s.try_into().expect("8 bytes")))
}

fn rd_cstr(table: &[u8], pos: usize) -> Result<String, ExecError> {
    let tail = table
        .get(pos..)
        .ok_or_else(|| ExecError::Elf(format!("ELF string offset {pos} out of bounds")))?;
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| ExecError::Elf("unterminated ELF string".to_string()))?;
    std::str::from_utf8(&tail[..nul])
        .map(ToString::to_string)
        .map_err(|_| ExecError::Elf("invalid UTF-8 in ELF string table".to_string()))
}

#[derive(Clone, Copy)]
struct BpfSectionHdr {
    name_off: usize,
    sh_type: u32,
    sh_flags: u64,
    sh_offset: usize,
    sh_size: usize,
    sh_link: usize,
    sh_info: usize,
}

struct ParsedEbpfSection {
    section_name: String,
    bytecode: Vec<u8>,
    symbols: Vec<String>,
    relocation_count: usize,
}

fn extract_ebpf_program_section(
    data: &[u8],
    requested_section: Option<&str>,
) -> Result<ParsedEbpfSection, ExecError> {
    if data.len() < 64 || &data[..4] != ELF_MAGIC {
        return Err(ExecError::Elf(
            "eBPF object does not begin with valid ELF64 magic".to_string(),
        ));
    }
    if data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB || data[6] != EV_CURRENT {
        return Err(ExecError::Elf(
            "eBPF object must be little-endian ELF64 version 1".to_string(),
        ));
    }
    let elf_type = rd_u16(data, 16)?;
    let machine = rd_u16(data, 18)?;
    let ehsize = rd_u16(data, 52)?;
    if ehsize != 64 {
        return Err(ExecError::Elf("invalid ELF64 header size".to_string()));
    }
    if elf_type != ET_REL {
        return Err(ExecError::Elf(format!(
            "expected relocatable eBPF ELF64 object (ET_REL=1), got e_type={elf_type}"
        )));
    }
    if machine != EM_BPF {
        return Err(ExecError::Elf(format!(
            "expected eBPF ELF64 e_machine=EM_BPF ({EM_BPF}), got e_machine={machine}"
        )));
    }

    let shoff = rd_u64(data, 40)? as usize;
    let shsize = rd_u16(data, 58)? as usize;
    let shnum = rd_u16(data, 60)? as usize;
    let shstrndx = rd_u16(data, 62)? as usize;
    if shsize != 64 || shnum == 0 || shstrndx == 0 || shstrndx >= shnum {
        return Err(ExecError::Elf(
            "invalid or missing ELF64 section header table".to_string(),
        ));
    }
    let sh_table_end = shoff
        .checked_add(
            shsize
                .checked_mul(shnum)
                .ok_or_else(|| ExecError::Elf("ELF64 section table size overflow".into()))?,
        )
        .ok_or_else(|| ExecError::Elf("ELF64 section table offset overflow".into()))?;
    if sh_table_end > data.len() {
        return Err(ExecError::Elf(
            "ELF64 section header table extends past EOF".to_string(),
        ));
    }

    let mut hdrs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff + i * 64;
        let name_off = rd_u32(data, base)? as usize;
        let sh_type = rd_u32(data, base + 4)?;
        let sh_flags = rd_u64(data, base + 8)?;
        let sh_offset = rd_u64(data, base + 24)? as usize;
        let sh_size = rd_u64(data, base + 32)? as usize;
        let sh_link = rd_u32(data, base + 40)? as usize;
        let sh_info = rd_u32(data, base + 44)? as usize;
        if sh_type != 8 && sh_offset.checked_add(sh_size).is_none_or(|e| e > data.len()) {
            return Err(ExecError::Elf(format!(
                "ELF64 section #{i} extends past EOF"
            )));
        }
        hdrs.push(BpfSectionHdr {
            name_off,
            sh_type,
            sh_flags,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
        });
    }

    let shstr_hdr = hdrs[shstrndx];
    let shstr = &data[shstr_hdr.sh_offset..shstr_hdr.sh_offset + shstr_hdr.sh_size];
    let mut names = Vec::with_capacity(shnum);
    for h in &hdrs {
        names.push(rd_cstr(shstr, h.name_off)?);
    }

    let exec_sections: Vec<usize> = hdrs
        .iter()
        .enumerate()
        .filter(|(_, h)| {
            h.sh_type == SHT_PROGBITS && (h.sh_flags & SHF_EXECINSTR) != 0 && h.sh_size > 0
        })
        .map(|(i, _)| i)
        .collect();

    let chosen_idx = match requested_section {
        Some(wanted) => exec_sections
            .iter()
            .copied()
            .find(|&i| names[i] == wanted)
            .ok_or_else(|| {
                ExecError::Elf(format!(
                    "executable eBPF program section `{wanted}` not found in object (available: {:?})",
                    exec_sections.iter().map(|&i| names[i].as_str()).collect::<Vec<_>>()
                ))
            })?,
        None => {
            if exec_sections.is_empty() {
                return Err(ExecError::Elf(
                    "eBPF ELF64 object contains no non-empty executable program sections"
                        .to_string(),
                ));
            } else if exec_sections.len() == 1 {
                exec_sections[0]
            } else {
                let non_text: Vec<usize> = exec_sections
                    .iter()
                    .copied()
                    .filter(|&i| names[i] != ".text")
                    .collect();
                if non_text.len() == 1 {
                    non_text[0]
                } else {
                    return Err(ExecError::Elf(format!(
                        "ambiguous eBPF ELF64 object with multiple executable sections {:?}; specify --program <SECTION>",
                        exec_sections.iter().map(|&i| names[i].as_str()).collect::<Vec<_>>()
                    )));
                }
            }
        }
    };

    let chosen_hdr = hdrs[chosen_idx];
    if !chosen_hdr.sh_size.is_multiple_of(8) {
        return Err(ExecError::Elf(format!(
            "eBPF section `{}` size {} is not a multiple of 8 bytes",
            names[chosen_idx], chosen_hdr.sh_size
        )));
    }
    let bytecode = data[chosen_hdr.sh_offset..chosen_hdr.sh_offset + chosen_hdr.sh_size].to_vec();

    // Count relocations targeting this program section.
    let mut relocation_count = 0usize;
    for h in &hdrs {
        if (h.sh_type == SHT_REL || h.sh_type == SHT_RELA) && h.sh_info == chosen_idx {
            let entsize = if h.sh_type == SHT_REL { 16 } else { 24 };
            if !h.sh_size.is_multiple_of(entsize) {
                return Err(ExecError::Elf(
                    "malformed eBPF relocation section size".to_string(),
                ));
            }
            relocation_count += h.sh_size / entsize;
        }
    }

    // Collect defined symbols inside the chosen program section.
    let mut symbols = BTreeSet::new();
    for h in &hdrs {
        if h.sh_type == SHT_SYMTAB && h.sh_size.is_multiple_of(24) {
            if let Some(str_hdr) = hdrs.get(h.sh_link) {
                let strtab = &data[str_hdr.sh_offset..str_hdr.sh_offset + str_hdr.sh_size];
                for off in (h.sh_offset..h.sh_offset + h.sh_size).step_by(24) {
                    let st_name = rd_u32(data, off)? as usize;
                    let st_shndx = rd_u16(data, off + 6)? as usize;
                    if st_shndx == chosen_idx {
                        let name = rd_cstr(strtab, st_name)?;
                        if !name.is_empty() {
                            symbols.insert(name);
                        }
                    }
                }
            }
        }
    }

    Ok(ParsedEbpfSection {
        section_name: names[chosen_idx].clone(),
        bytecode,
        symbols: symbols.into_iter().collect(),
        relocation_count,
    })
}

/// Decoded 64-bit eBPF instruction (1 or 2 eight-byte slots).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedEbpfInsn {
    pub pc: usize,
    pub opcode: u8,
    pub dst: u8,
    pub src: u8,
    pub off: i16,
    pub imm: i32,
    /// Full 64-bit immediate for `LD_IMM64` (`opcode == 0x18`), else `imm as i64`.
    pub imm64: i64,
    /// Number of 8-byte slots consumed (`1`, or `2` for `LD_IMM64`).
    pub slots: usize,
}

fn mem_access_size(opcode: u8) -> Option<i64> {
    match opcode & 0x18 {
        BPF_B => Some(1),
        BPF_H => Some(2),
        BPF_W => Some(4),
        BPF_DW => Some(8),
        _ => None,
    }
}

fn decode_ebpf_program(
    bytecode: &[u8],
) -> Result<(Vec<Option<DecodedEbpfInsn>>, usize), Vec<PolicyViolation>> {
    if bytecode.is_empty() || !bytecode.len().is_multiple_of(8) {
        return Err(vec![PolicyViolation::new(
            "invalid_bytecode_length",
            format!(
                "eBPF bytecode length {} must be a positive multiple of 8",
                bytecode.len()
            ),
        )]);
    }

    let slot_count = bytecode.len() / 8;
    let mut insns: Vec<Option<DecodedEbpfInsn>> = vec![None; slot_count];
    let mut violations = Vec::new();
    let mut insn_count = 0usize;
    let mut pc = 0usize;

    while pc < slot_count {
        let base = pc * 8;
        let opcode = bytecode[base];
        let regs = bytecode[base + 1];
        let dst = regs & 0x0f;
        let src = (regs >> 4) & 0x0f;
        let off = i16::from_le_bytes([bytecode[base + 2], bytecode[base + 3]]);
        let imm = i32::from_le_bytes([
            bytecode[base + 4],
            bytecode[base + 5],
            bytecode[base + 6],
            bytecode[base + 7],
        ]);

        if dst > 10 || src > 10 {
            violations.push(PolicyViolation::new(
                "invalid_register",
                format!("eBPF insn pc={pc} uses out-of-range register (dst=r{dst}, src=r{src})"),
            ));
            pc += 1;
            continue;
        }

        let class = opcode & 0x07;
        let mut slots = 1usize;
        let mut imm64 = imm as i64;
        let mut writes_dst = false;

        match class {
            BPF_LD => {
                if opcode == (BPF_LD | BPF_DW | BPF_IMM) {
                    if src != 0 {
                        violations.push(PolicyViolation::new(
                            "unsupported_ld_imm64_pseudo",
                            format!(
                                "eBPF insn pc={pc}: pseudo LD_IMM64 (src={src}) requires explicit map/relocation policy"
                            ),
                        ));
                    }
                    if pc + 1 >= slot_count {
                        violations.push(PolicyViolation::new(
                            "truncated_ld_imm64",
                            format!("eBPF insn pc={pc}: LD_IMM64 truncated at end of bytecode"),
                        ));
                        break;
                    }
                    let next_base = (pc + 1) * 8;
                    let next_op = bytecode[next_base];
                    let next_regs = bytecode[next_base + 1];
                    let next_off =
                        i16::from_le_bytes([bytecode[next_base + 2], bytecode[next_base + 3]]);
                    let next_imm = u32::from_le_bytes([
                        bytecode[next_base + 4],
                        bytecode[next_base + 5],
                        bytecode[next_base + 6],
                        bytecode[next_base + 7],
                    ]);
                    if next_op != 0 || next_regs != 0 || next_off != 0 {
                        violations.push(PolicyViolation::new(
                            "malformed_ld_imm64_second_slot",
                            format!(
                                "eBPF insn pc={pc}: LD_IMM64 second slot has non-zero opcode/regs/off"
                            ),
                        ));
                    }
                    imm64 = (((next_imm as u64) << 32) | (imm as u32 as u64)) as i64;
                    slots = 2;
                    writes_dst = true;
                } else {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported BPF_LD opcode {opcode:#04x}"),
                    ));
                }
            }
            BPF_LDX => {
                let mode = opcode & 0xe0;
                let size_ok = mem_access_size(opcode).is_some();
                let valid = (mode == BPF_MEM && size_ok)
                    || (mode == BPF_MEMSX && matches!(opcode & 0x18, BPF_B | BPF_H | BPF_W));
                if !valid {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported BPF_LDX opcode {opcode:#04x}"),
                    ));
                }
                writes_dst = true;
            }
            BPF_ST => {
                let mode = opcode & 0xe0;
                if mode != BPF_MEM || mem_access_size(opcode).is_none() {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported BPF_ST opcode {opcode:#04x}"),
                    ));
                }
            }
            BPF_STX => {
                let mode = opcode & 0xe0;
                let valid = (mode == BPF_MEM && mem_access_size(opcode).is_some())
                    || (mode == BPF_ATOMIC && matches!(opcode & 0x18, BPF_W | BPF_DW));
                if !valid {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported BPF_STX opcode {opcode:#04x}"),
                    ));
                }
            }
            BPF_ALU | BPF_ALU64 => {
                let op = opcode & 0xf0;
                let valid = matches!(
                    op,
                    BPF_ADD
                        | BPF_SUB
                        | BPF_MUL
                        | BPF_DIV
                        | BPF_OR
                        | BPF_AND
                        | BPF_LSH
                        | BPF_RSH
                        | BPF_NEG
                        | BPF_MOD
                        | BPF_XOR
                        | BPF_MOV
                        | BPF_ARSH
                        | BPF_END
                );
                if !valid {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported ALU opcode {opcode:#04x}"),
                    ));
                }
                writes_dst = true;
            }
            BPF_JMP | BPF_JMP32 => {
                let op = opcode & 0xf0;
                let valid = match op {
                    BPF_JA => (opcode & 0x08) == BPF_K,
                    BPF_CALL => {
                        class == BPF_JMP && (opcode & 0x08) == BPF_K && dst == 0 && off == 0
                    }
                    BPF_EXIT => {
                        class == BPF_JMP
                            && (opcode & 0x08) == BPF_K
                            && dst == 0
                            && src == 0
                            && off == 0
                            && imm == 0
                    }
                    BPF_JEQ | BPF_JGT | BPF_JGE | BPF_JSET | BPF_JNE | BPF_JSGT | BPF_JSGE
                    | BPF_JLT | BPF_JLE | BPF_JSLT | BPF_JSLE => true,
                    _ => false,
                };
                if !valid {
                    violations.push(PolicyViolation::new(
                        "unsupported_opcode",
                        format!("eBPF insn pc={pc}: unsupported JMP opcode {opcode:#04x}"),
                    ));
                }
            }
            _ => unreachable!(),
        }

        if writes_dst && dst == 10 {
            violations.push(PolicyViolation::new(
                "readonly_frame_pointer_write",
                format!("eBPF insn pc={pc}: writing to read-only frame pointer R10 is forbidden"),
            ));
        }

        insns[pc] = Some(DecodedEbpfInsn {
            pc,
            opcode,
            dst,
            src,
            off,
            imm,
            imm64,
            slots,
        });
        insn_count += 1;
        pc += slots;
    }

    // Validate all jump targets land on valid instruction boundaries inside bytecode.
    for insn in insns.iter().flatten() {
        let class = insn.opcode & 0x07;
        if class == BPF_JMP || class == BPF_JMP32 {
            let op = insn.opcode & 0xf0;
            let target_opt: Option<isize> = match op {
                BPF_JA if class == BPF_JMP => Some(insn.pc as isize + 1 + insn.off as isize),
                BPF_JA if class == BPF_JMP32 => Some(insn.pc as isize + 1 + insn.imm as isize),
                BPF_JEQ | BPF_JGT | BPF_JGE | BPF_JSET | BPF_JNE | BPF_JSGT | BPF_JSGE
                | BPF_JLT | BPF_JLE | BPF_JSLT | BPF_JSLE => {
                    Some(insn.pc as isize + 1 + insn.off as isize)
                }
                _ => None,
            };
            if let Some(target) = target_opt {
                if target < 0
                    || (target as usize) >= slot_count
                    || insns[target as usize].is_none()
                {
                    violations.push(PolicyViolation::new(
                        "invalid_jump_target",
                        format!(
                            "eBPF insn pc={} jumps to invalid instruction slot {target} (total slots={slot_count})",
                            insn.pc
                        ),
                    ));
                }
            }
        }
    }

    if violations.is_empty() {
        Ok((insns, insn_count))
    } else {
        Err(violations)
    }
}

/// Abstract value tracked per eBPF register (R0..R10).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum RegVal {
    Uninit,
    CtxPtr { offset: i64 },
    StackPtr { offset: i64 },
    PacketPtr { min_off: i64, max_off: i64 },
    PacketEnd,
    Scalar { min: i64, max: i64 },
}

impl RegVal {
    const UNKNOWN_SCALAR: Self = Self::Scalar {
        min: i64::MIN,
        max: i64::MAX,
    };

    const fn const_scalar(v: i64) -> Self {
        Self::Scalar { min: v, max: v }
    }

    const fn as_const_scalar(self) -> Option<i64> {
        match self {
            Self::Scalar { min, max } if min == max => Some(min),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct AbsState {
    regs: [RegVal; 11],
    /// Number of bytes from `ctx->data` proven `<= ctx->data_end` on this path.
    packet_verified_len: i64,
    /// Bitset over 64-bit stack slots (512 bytes = 64 x 8-byte slots; byte-level tracked via BTreeSet).
    stack_init_bytes: BTreeSet<i16>,
}

impl AbsState {
    fn entry() -> Self {
        let mut regs = [RegVal::Uninit; 11];
        regs[1] = RegVal::CtxPtr { offset: 0 };
        regs[10] = RegVal::StackPtr { offset: 0 };
        Self {
            regs,
            packet_verified_len: 0,
            stack_init_bytes: BTreeSet::new(),
        }
    }
}

#[derive(Default)]
struct AnalysisStats {
    invoked_helpers: BTreeSet<i32>,
    packet_access_count: usize,
    max_verified_packet_offset: i64,
    stack_access_count: usize,
    bounded_loop_backedges: BTreeSet<(usize, usize)>,
    exit_pcs: BTreeSet<usize>,
    explored_states: usize,
    violations: Vec<PolicyViolation>,
}

struct Analyzer<'a> {
    insns: &'a [Option<DecodedEbpfInsn>],
    opts: &'a EbpfVerifyOptions,
    on_stack: HashSet<(usize, AbsState)>,
    verified_safe: HashSet<(usize, AbsState)>,
    backedge_history: BTreeMap<(usize, usize), Vec<AbsState>>,
    stats: AnalysisStats,
}

impl<'a> Analyzer<'a> {
    fn new(insns: &'a [Option<DecodedEbpfInsn>], opts: &'a EbpfVerifyOptions) -> Self {
        Self {
            insns,
            opts,
            on_stack: HashSet::new(),
            verified_safe: HashSet::new(),
            backedge_history: BTreeMap::new(),
            stats: AnalysisStats::default(),
        }
    }

    fn push_violation(&mut self, code: &str, msg: String) {
        if self.stats.violations.len() < 32 {
            self.stats.violations.push(PolicyViolation::new(code, msg));
        }
    }

    fn explore(&mut self, start_pc: usize, start_state: AbsState) -> bool {
        enum DfsAction {
            Enter {
                pc: usize,
                state: AbsState,
                backedge: Option<(usize, usize)>,
            },
            Exit {
                key: (usize, AbsState),
                backedge: Option<(usize, usize)>,
                vio_before: usize,
            },
        }

        let mut work_stack: Vec<DfsAction> = vec![DfsAction::Enter {
            pc: start_pc,
            state: start_state,
            backedge: None,
        }];

        while let Some(action) = work_stack.pop() {
            match action {
                DfsAction::Exit {
                    key,
                    backedge,
                    vio_before,
                } => {
                    self.on_stack.remove(&key);
                    if let Some(edge) = backedge {
                        if let Some(h) = self.backedge_history.get_mut(&edge) {
                            h.pop();
                            if h.is_empty() {
                                self.backedge_history.remove(&edge);
                            }
                        }
                    }
                    if self.stats.violations.len() == vio_before && self.backedge_history.is_empty()
                    {
                        self.verified_safe.insert(key);
                    }
                }
                DfsAction::Enter {
                    pc,
                    state,
                    backedge,
                } => {
                    if self.stats.violations.len() >= 32 {
                        continue;
                    }
                    if self.stats.explored_states >= self.opts.max_explored_states {
                        self.push_violation(
                            "state_space_limit_exceeded",
                            format!(
                                "eBPF verification exceeded maximum abstract state cap ({})",
                                self.opts.max_explored_states
                            ),
                        );
                        continue;
                    }

                    if let Some(edge) = backedge {
                        let (from_pc, next_pc) = edge;
                        let hist = self.backedge_history.entry(edge).or_default();
                        if hist.len() >= self.opts.max_loop_iterations {
                            self.push_violation(
                                "unbounded_loop_or_cycle",
                                format!(
                                    "eBPF back-edge pc={from_pc}->{next_pc} exceeded finite loop bound ({} iterations)",
                                    self.opts.max_loop_iterations
                                ),
                            );
                            continue;
                        }
                        if let Some(prev) = hist.last() {
                            if !has_monotone_counter_progress(prev, &state) {
                                self.push_violation(
                                    "unbounded_loop_or_cycle",
                                    format!(
                                        "eBPF back-edge pc={from_pc}->{next_pc} lacks a strictly progressing bounded scalar loop counter"
                                    ),
                                );
                                continue;
                            }
                        }
                    }

                    let key = (pc, state.clone());
                    if self.on_stack.contains(&key) {
                        self.push_violation(
                            "unbounded_loop_or_cycle",
                            format!(
                                "eBPF pc={pc}: unbounded cycle detected (re-entered identical abstract state)"
                            ),
                        );
                        continue;
                    }
                    if self.verified_safe.contains(&key) {
                        continue;
                    }

                    self.stats.explored_states += 1;
                    self.on_stack.insert(key.clone());
                    if let Some(edge) = backedge {
                        self.backedge_history
                            .entry(edge)
                            .or_default()
                            .push(state.clone());
                        self.stats.bounded_loop_backedges.insert(edge);
                    }

                    let vio_before = self.stats.violations.len();
                    work_stack.push(DfsAction::Exit {
                        key,
                        backedge,
                        vio_before,
                    });

                    let successors = self.step_successors(pc, state);
                    for (next_pc, next_state) in successors.into_iter().rev() {
                        if next_pc >= self.insns.len() {
                            self.push_violation(
                                "fallthrough_past_end",
                                format!(
                                    "eBPF pc={pc}: control flow falls off end of program without EXIT"
                                ),
                            );
                            continue;
                        }
                        let next_backedge = if next_pc <= pc {
                            Some((pc, next_pc))
                        } else {
                            None
                        };
                        work_stack.push(DfsAction::Enter {
                            pc: next_pc,
                            state: next_state,
                            backedge: next_backedge,
                        });
                    }
                }
            }
        }

        self.stats.violations.is_empty()
    }

    fn step_successors(&mut self, pc: usize, mut state: AbsState) -> Vec<(usize, AbsState)> {
        let Some(insn) = self.insns.get(pc).and_then(|o| *o) else {
            self.push_violation(
                "invalid_instruction_pc",
                format!("eBPF reached invalid instruction slot pc={pc}"),
            );
            return Vec::new();
        };

        let class = insn.opcode & 0x07;
        let next_pc = pc + insn.slots;

        match class {
            BPF_LD => {
                // Plain LD_IMM64 (verified during decode).
                state.regs[insn.dst as usize] = RegVal::const_scalar(insn.imm64);
                vec![(next_pc, state)]
            }

            BPF_LDX => {
                let size = mem_access_size(insn.opcode).expect("validated size");
                let base_val = state.regs[insn.src as usize];
                let loaded =
                    match self.check_memory_load(pc, base_val, insn.off as i64, size, &state) {
                        Ok(v) => v,
                        Err((code, msg)) => {
                            self.push_violation(code, msg);
                            return Vec::new();
                        }
                    };
                state.regs[insn.dst as usize] = loaded;
                vec![(next_pc, state)]
            }

            BPF_ST => {
                let size = mem_access_size(insn.opcode).expect("validated size");
                let base_val = state.regs[insn.dst as usize];
                if let Err((code, msg)) =
                    self.check_memory_store(pc, base_val, insn.off as i64, size, &mut state)
                {
                    self.push_violation(code, msg);
                    return Vec::new();
                }
                vec![(next_pc, state)]
            }

            BPF_STX => {
                if matches!(state.regs[insn.src as usize], RegVal::Uninit) {
                    self.push_violation(
                        "uninitialized_register_read",
                        format!("eBPF pc={pc}: STX reads uninitialized register r{}", insn.src),
                    );
                    return Vec::new();
                }
                let size = mem_access_size(insn.opcode).expect("validated size");
                let base_val = state.regs[insn.dst as usize];
                if let Err((code, msg)) =
                    self.check_memory_store(pc, base_val, insn.off as i64, size, &mut state)
                {
                    self.push_violation(code, msg);
                    return Vec::new();
                }
                vec![(next_pc, state)]
            }

            BPF_ALU | BPF_ALU64 => {
                let is_64 = class == BPF_ALU64;
                let op = insn.opcode & 0xf0;
                let is_reg = (insn.opcode & 0x08) == BPF_X;

                let rhs = if op == BPF_NEG || op == BPF_END {
                    RegVal::const_scalar(0)
                } else if is_reg {
                    let v = state.regs[insn.src as usize];
                    if matches!(v, RegVal::Uninit) {
                        self.push_violation(
                            "uninitialized_register_read",
                            format!(
                                "eBPF pc={pc}: ALU reads uninitialized source register r{}",
                                insn.src
                            ),
                        );
                        return Vec::new();
                    }
                    v
                } else {
                    RegVal::const_scalar(insn.imm as i64)
                };

                let lhs = if op == BPF_MOV {
                    RegVal::const_scalar(0)
                } else {
                    let v = state.regs[insn.dst as usize];
                    if matches!(v, RegVal::Uninit) {
                        self.push_violation(
                            "uninitialized_register_read",
                            format!(
                                "eBPF pc={pc}: ALU reads uninitialized destination register r{}",
                                insn.dst
                            ),
                        );
                        return Vec::new();
                    }
                    v
                };

                match eval_alu(pc, op, is_64, insn.off, lhs, rhs) {
                    Ok(res) => {
                        state.regs[insn.dst as usize] = res;
                        vec![(next_pc, state)]
                    }
                    Err((code, msg)) => {
                        self.push_violation(code, msg);
                        Vec::new()
                    }
                }
            }

            BPF_JMP | BPF_JMP32 => {
                let op = insn.opcode & 0xf0;
                match op {
                    BPF_EXIT => {
                        match state.regs[0] {
                            RegVal::Uninit => {
                                self.push_violation(
                                    "uninitialized_r0_return",
                                    format!("eBPF pc={pc}: EXIT returns uninitialized R0"),
                                );
                            }
                            RegVal::Scalar { .. } => {
                                self.stats.exit_pcs.insert(pc);
                            }
                            other => {
                                self.push_violation(
                                    "pointer_leak_in_r0_return",
                                    format!(
                                        "eBPF pc={pc}: EXIT leaks non-scalar pointer value {other:?} in R0"
                                    ),
                                );
                            }
                        }
                        Vec::new()
                    }
                    BPF_JA => {
                        let target = if class == BPF_JMP {
                            (pc as isize + 1 + insn.off as isize) as usize
                        } else {
                            (pc as isize + 1 + insn.imm as isize) as usize
                        };
                        vec![(target, state)]
                    }
                    BPF_CALL => {
                        if insn.src != 0 {
                            self.push_violation(
                                "unsupported_bpf_call",
                                format!(
                                    "eBPF pc={pc}: unsupported non-helper BPF CALL (src_reg={})",
                                    insn.src
                                ),
                            );
                            return Vec::new();
                        }
                        let helper_id = insn.imm;
                        if helper_id <= 0 || !self.opts.allowed_helpers.contains(&helper_id) {
                            self.push_violation(
                                "unapproved_bpf_helper",
                                format!(
                                    "eBPF pc={pc}: call to unapproved BPF helper ID {helper_id} (allowed: {:?})",
                                    self.opts.allowed_helpers
                                ),
                            );
                            return Vec::new();
                        }
                        self.stats.invoked_helpers.insert(helper_id);
                        // Conservative BPF calling convention: R1..R5 clobbered, R0 = unknown scalar,
                        // packet bounds invalidated if helper could reallocate packet buffers.
                        for reg in &mut state.regs[1..=5] {
                            *reg = RegVal::Uninit;
                        }
                        state.regs[0] = RegVal::UNKNOWN_SCALAR;
                        state.packet_verified_len = 0;
                        vec![(next_pc, state)]
                    }
                    _ => {
                        let is_64 = class == BPF_JMP;
                        let is_reg = (insn.opcode & 0x08) == BPF_X;
                        let lhs = state.regs[insn.dst as usize];
                        if matches!(lhs, RegVal::Uninit) {
                            self.push_violation(
                                "uninitialized_register_read",
                                format!(
                                    "eBPF pc={pc}: conditional jump reads uninitialized r{}",
                                    insn.dst
                                ),
                            );
                            return Vec::new();
                        }
                        let rhs = if is_reg {
                            let v = state.regs[insn.src as usize];
                            if matches!(v, RegVal::Uninit) {
                                self.push_violation(
                                    "uninitialized_register_read",
                                    format!(
                                        "eBPF pc={pc}: conditional jump reads uninitialized r{}",
                                        insn.src
                                    ),
                                );
                                return Vec::new();
                            }
                            v
                        } else {
                            RegVal::const_scalar(insn.imm as i64)
                        };

                        let target = (pc as isize + 1 + insn.off as isize) as usize;
                        let (taken_opt, fall_opt) = refine_branch_states(
                            &state,
                            op,
                            is_64,
                            insn.dst as usize,
                            if is_reg { Some(insn.src as usize) } else { None },
                            lhs,
                            rhs,
                        );

                        let mut out = Vec::with_capacity(2);
                        if let Some(taken_state) = taken_opt {
                            out.push((target, taken_state));
                        }
                        if let Some(fall_state) = fall_opt {
                            out.push((next_pc, fall_state));
                        }
                        out
                    }
                }
            }

            _ => unreachable!(),
        }
    }

    fn check_memory_load(
        &mut self,
        pc: usize,
        base: RegVal,
        off: i64,
        size: i64,
        state: &AbsState,
    ) -> Result<RegVal, (&'static str, String)> {
        match base {
            RegVal::CtxPtr { offset } => {
                let eff = offset.saturating_add(off);
                if eff < 0 || eff + size > BPF_MAX_CTX_BYTES {
                    return Err((
                        "ctx_access_out_of_bounds",
                        format!(
                            "eBPF pc={pc}: context load [{eff}, {}) exceeds safe context bounds [0, {BPF_MAX_CTX_BYTES})",
                            eff + size
                        ),
                    ));
                }
                // Standard Linux `struct xdp_md` (data=0, data_end=4) and
                // `struct __sk_buff` (data=76, data_end=80) packet pointer fields.
                if size == 4 && (eff == 0 || eff == 76) {
                    Ok(RegVal::PacketPtr {
                        min_off: 0,
                        max_off: 0,
                    })
                } else if size == 4 && (eff == 4 || eff == 80) {
                    Ok(RegVal::PacketEnd)
                } else {
                    Ok(RegVal::UNKNOWN_SCALAR)
                }
            }
            RegVal::PacketPtr { min_off, max_off } => {
                let lo = min_off.checked_add(off).ok_or((
                    "unguarded_packet_access",
                    format!("eBPF pc={pc}: packet pointer offset overflow"),
                ))?;
                let hi = max_off
                    .checked_add(off)
                    .and_then(|v| v.checked_add(size))
                    .ok_or((
                        "unguarded_packet_access",
                        format!("eBPF pc={pc}: packet pointer upper bound overflow"),
                    ))?;
                if lo < 0 || hi > state.packet_verified_len {
                    return Err((
                        "unguarded_packet_access",
                        format!(
                            "eBPF pc={pc}: unguarded packet load [{lo}, {hi}) exceeds verified data_end bound [0, {})",
                            state.packet_verified_len
                        ),
                    ));
                }
                self.stats.packet_access_count += 1;
                if hi > self.stats.max_verified_packet_offset {
                    self.stats.max_verified_packet_offset = hi;
                }
                Ok(RegVal::UNKNOWN_SCALAR)
            }
            RegVal::StackPtr { offset } => {
                let lo = offset.saturating_add(off);
                let hi = lo.saturating_add(size);
                if lo < -BPF_MAX_STACK_BYTES || hi > 0 {
                    return Err((
                        "stack_access_out_of_bounds",
                        format!(
                            "eBPF pc={pc}: stack load [{lo}, {hi}) outside [-{BPF_MAX_STACK_BYTES}, 0)"
                        ),
                    ));
                }
                for b in lo..hi {
                    if !state.stack_init_bytes.contains(&(b as i16)) {
                        return Err((
                            "uninitialized_stack_read",
                            format!("eBPF pc={pc}: stack load reads uninitialized byte at R10{b:+}"),
                        ));
                    }
                }
                self.stats.stack_access_count += 1;
                Ok(RegVal::UNKNOWN_SCALAR)
            }
            other => Err((
                "invalid_pointer_deref",
                format!("eBPF pc={pc}: memory load through non-pointer value {other:?}"),
            )),
        }
    }

    fn check_memory_store(
        &mut self,
        pc: usize,
        base: RegVal,
        off: i64,
        size: i64,
        state: &mut AbsState,
    ) -> Result<(), (&'static str, String)> {
        match base {
            RegVal::StackPtr { offset } => {
                let lo = offset.saturating_add(off);
                let hi = lo.saturating_add(size);
                if lo < -BPF_MAX_STACK_BYTES || hi > 0 {
                    return Err((
                        "stack_access_out_of_bounds",
                        format!(
                            "eBPF pc={pc}: stack store [{lo}, {hi}) outside [-{BPF_MAX_STACK_BYTES}, 0)"
                        ),
                    ));
                }
                for b in lo..hi {
                    state.stack_init_bytes.insert(b as i16);
                }
                self.stats.stack_access_count += 1;
                Ok(())
            }
            RegVal::PacketPtr { min_off, max_off } => {
                let lo = min_off.checked_add(off).ok_or((
                    "unguarded_packet_access",
                    format!("eBPF pc={pc}: packet store offset overflow"),
                ))?;
                let hi = max_off
                    .checked_add(off)
                    .and_then(|v| v.checked_add(size))
                    .ok_or((
                        "unguarded_packet_access",
                        format!("eBPF pc={pc}: packet store upper bound overflow"),
                    ))?;
                if lo < 0 || hi > state.packet_verified_len {
                    return Err((
                        "unguarded_packet_access",
                        format!(
                            "eBPF pc={pc}: unguarded packet store [{lo}, {hi}) exceeds verified data_end bound [0, {})",
                            state.packet_verified_len
                        ),
                    ));
                }
                self.stats.packet_access_count += 1;
                if hi > self.stats.max_verified_packet_offset {
                    self.stats.max_verified_packet_offset = hi;
                }
                Ok(())
            }
            RegVal::CtxPtr { .. } => Err((
                "ctx_write_forbidden",
                format!("eBPF pc={pc}: direct write to BPF context pointer is forbidden"),
            )),
            other => Err((
                "invalid_pointer_deref",
                format!("eBPF pc={pc}: memory store through non-pointer value {other:?}"),
            )),
        }
    }
}

fn has_monotone_counter_progress(prev: &AbsState, next: &AbsState) -> bool {
    for r in 0..10 {
        if let (Some(a), Some(b)) = (
            prev.regs[r].as_const_scalar(),
            next.regs[r].as_const_scalar(),
        ) {
            if a != b {
                return true;
            }
        }
        if let (
            RegVal::PacketPtr {
                min_off: a_min,
                max_off: a_max,
            },
            RegVal::PacketPtr {
                min_off: b_min,
                max_off: b_max,
            },
        ) = (prev.regs[r], next.regs[r])
        {
            if a_min == a_max && b_min == b_max && a_min != b_min {
                return true;
            }
        }
    }
    false
}

fn mask_for_width(v: i64, is_64: bool) -> i64 {
    if is_64 {
        v
    } else {
        (v as u32) as i64
    }
}

fn eval_alu(
    pc: usize,
    op: u8,
    is_64: bool,
    off: i16,
    lhs: RegVal,
    rhs: RegVal,
) -> Result<RegVal, (&'static str, String)> {
    if op == BPF_MOV {
        if off == 0 {
            return match rhs {
                RegVal::Scalar { min, max } if !is_64 => {
                    if min == max {
                        Ok(RegVal::const_scalar((min as u32) as i64))
                    } else {
                        Ok(RegVal::Scalar {
                            min: 0,
                            max: u32::MAX as i64,
                        })
                    }
                }
                other => Ok(other),
            };
        }
        // MOVSX (sign-extending move).
        if let Some(c) = rhs.as_const_scalar() {
            let sext = match off {
                8 => (c as i8) as i64,
                16 => (c as i16) as i64,
                32 => (c as i32) as i64,
                _ => c,
            };
            return Ok(RegVal::const_scalar(mask_for_width(sext, is_64)));
        }
        return Ok(RegVal::UNKNOWN_SCALAR);
    }

    if op == BPF_END {
        return Ok(RegVal::UNKNOWN_SCALAR);
    }

    if op == BPF_NEG {
        return match lhs.as_const_scalar() {
            Some(a) => Ok(RegVal::const_scalar(mask_for_width(
                a.wrapping_neg(),
                is_64,
            ))),
            None => Ok(RegVal::UNKNOWN_SCALAR),
        };
    }

    // Pointer arithmetic: PacketPtr +/- Scalar, StackPtr +/- Scalar, CtxPtr +/- Scalar.
    if is_64 && (op == BPF_ADD || op == BPF_SUB) {
        match (lhs, rhs) {
            (RegVal::PacketPtr { min_off, max_off }, RegVal::Scalar { min, max })
                if min != i64::MIN && max != i64::MAX =>
            {
                let (new_min, new_max) = if op == BPF_ADD {
                    (min_off.saturating_add(min), max_off.saturating_add(max))
                } else {
                    (min_off.saturating_sub(max), max_off.saturating_sub(min))
                };
                return Ok(RegVal::PacketPtr {
                    min_off: new_min,
                    max_off: new_max,
                });
            }
            (RegVal::StackPtr { offset }, RegVal::Scalar { min, max }) if min == max => {
                let next = if op == BPF_ADD {
                    offset.saturating_add(min)
                } else {
                    offset.saturating_sub(min)
                };
                return Ok(RegVal::StackPtr { offset: next });
            }
            (RegVal::CtxPtr { offset }, RegVal::Scalar { min, max }) if min == max => {
                let next = if op == BPF_ADD {
                    offset.saturating_add(min)
                } else {
                    offset.saturating_sub(min)
                };
                return Ok(RegVal::CtxPtr { offset: next });
            }
            (RegVal::PacketPtr { .. }, RegVal::PacketPtr { .. }) if op == BPF_SUB => {
                return Ok(RegVal::UNKNOWN_SCALAR);
            }
            _ => {}
        }
    }

    // Division/modulo by zero check.
    if op == BPF_DIV || op == BPF_MOD {
        match rhs {
            RegVal::Scalar { min, max } if min <= 0 && max >= 0 => {
                return Err((
                    "div_by_zero",
                    format!("eBPF pc={pc}: potential division/modulo by zero"),
                ));
            }
            RegVal::Scalar { .. } => {}
            _ => {
                return Err((
                    "div_by_non_scalar",
                    format!("eBPF pc={pc}: division/modulo by non-scalar operand"),
                ));
            }
        }
    }

    // Constant-fold exact scalars (critical for bounded loop induction variables!).
    if let (Some(a), Some(b)) = (lhs.as_const_scalar(), rhs.as_const_scalar()) {
        let a_eff = mask_for_width(a, is_64);
        let b_eff = mask_for_width(b, is_64);
        let res = match op {
            BPF_ADD => a_eff.wrapping_add(b_eff),
            BPF_SUB => a_eff.wrapping_sub(b_eff),
            BPF_MUL => a_eff.wrapping_mul(b_eff),
            BPF_DIV => {
                if b_eff == 0 {
                    return Err(("div_by_zero", format!("eBPF pc={pc}: division by zero")));
                }
                ((a_eff as u64) / (b_eff as u64)) as i64
            }
            BPF_MOD => {
                if b_eff == 0 {
                    return Err(("div_by_zero", format!("eBPF pc={pc}: modulo by zero")));
                }
                ((a_eff as u64) % (b_eff as u64)) as i64
            }
            BPF_OR => a_eff | b_eff,
            BPF_AND => a_eff & b_eff,
            BPF_XOR => a_eff ^ b_eff,
            BPF_LSH => a_eff.wrapping_shl((b_eff as u32) & if is_64 { 63 } else { 31 }),
            BPF_RSH => ((a_eff as u64)
                .wrapping_shr((b_eff as u32) & if is_64 { 63 } else { 31 }))
                as i64,
            BPF_ARSH => a_eff.wrapping_shr((b_eff as u32) & if is_64 { 63 } else { 31 }),
            _ => return Ok(RegVal::UNKNOWN_SCALAR),
        };
        return Ok(RegVal::const_scalar(mask_for_width(res, is_64)));
    }

    // Track upper bound for bitwise AND with positive constant (common in BPF header parsing).
    if op == BPF_AND {
        if let Some(mask) = rhs.as_const_scalar() {
            if mask >= 0 {
                return Ok(RegVal::Scalar { min: 0, max: mask });
            }
        }
    }

    Ok(RegVal::UNKNOWN_SCALAR)
}

fn eval_const_cond(op: u8, is_64: bool, a: i64, b: i64) -> bool {
    let (au, bu, ai, bi) = if is_64 {
        (a as u64, b as u64, a, b)
    } else {
        (
            (a as u32) as u64,
            (b as u32) as u64,
            (a as i32) as i64,
            (b as i32) as i64,
        )
    };
    match op {
        BPF_JEQ => au == bu,
        BPF_JNE => au != bu,
        BPF_JGT => au > bu,
        BPF_JGE => au >= bu,
        BPF_JLT => au < bu,
        BPF_JLE => au <= bu,
        BPF_JSGT => ai > bi,
        BPF_JSGE => ai >= bi,
        BPF_JSLT => ai < bi,
        BPF_JSLE => ai <= bi,
        BPF_JSET => (au & bu) != 0,
        _ => false,
    }
}

/// Refine abstract states for `(taken_branch, fallthrough_branch)` of a conditional jump.
///
/// Crucially:
/// - Evaluates exact constant comparisons deterministically (pruning dead branches in bounded loops),
/// - Extracts `data + N <= data_end` packet bounds proofs on BOTH `(PacketPtr op PacketEnd)` and
///   `(PacketEnd op PacketPtr)` comparison orderings!
fn refine_branch_states(
    state: &AbsState,
    op: u8,
    is_64: bool,
    dst_idx: usize,
    _src_idx: Option<usize>,
    lhs: RegVal,
    rhs: RegVal,
) -> (Option<AbsState>, Option<AbsState>) {
    // 1. Exact constant scalar comparison.
    if let (Some(a), Some(b)) = (lhs.as_const_scalar(), rhs.as_const_scalar()) {
        return if eval_const_cond(op, is_64, a, b) {
            (Some(state.clone()), None)
        } else {
            (None, Some(state.clone()))
        };
    }

    let mut taken = state.clone();
    let mut fall = state.clone();

    // 2. Packet bounds check refinement: `PacketPtr` vs `PacketEnd`.
    match (lhs, rhs) {
        (RegVal::PacketPtr { min_off, .. }, RegVal::PacketEnd) if min_off > 0 => match op {
            // `if ptr > end goto L` -> fallthrough proves `ptr <= end` -> `data_end - data >= min_off`
            // `if ptr >= end goto L` -> fallthrough proves `ptr < end` -> `data_end - data >= min_off`
            BPF_JGT | BPF_JSGT | BPF_JGE | BPF_JSGE => {
                fall.packet_verified_len = fall.packet_verified_len.max(min_off);
            }
            // `if ptr <= end goto L` / `if ptr < end goto L` -> taken proves `data_end - data >= min_off`
            BPF_JLE | BPF_JSLE | BPF_JLT | BPF_JSLT => {
                taken.packet_verified_len = taken.packet_verified_len.max(min_off);
            }
            _ => {}
        },
        (RegVal::PacketEnd, RegVal::PacketPtr { min_off, .. }) if min_off > 0 => match op {
            // `if end < ptr goto L` / `if end <= ptr goto L` -> fallthrough proves `end >= ptr`
            BPF_JLT | BPF_JSLT | BPF_JLE | BPF_JSLE => {
                fall.packet_verified_len = fall.packet_verified_len.max(min_off);
            }
            // `if end >= ptr goto L` / `if end > ptr goto L` -> taken proves `end >= ptr`
            BPF_JGE | BPF_JSGE | BPF_JGT | BPF_JSGT => {
                taken.packet_verified_len = taken.packet_verified_len.max(min_off);
            }
            _ => {}
        },
        (RegVal::Scalar { min, max }, RegVal::Scalar { min: k, max: k2 }) if k == k2 => {
            // Simple scalar range tightening against constant `k` for dst register.
            match op {
                BPF_JEQ => {
                    if k < min || k > max {
                        return (None, Some(fall));
                    }
                    taken.regs[dst_idx] = RegVal::const_scalar(k);
                }
                BPF_JNE => {
                    if k < min || k > max {
                        return (Some(taken), None);
                    }
                    fall.regs[dst_idx] = RegVal::const_scalar(k);
                }
                BPF_JGT if min >= 0 && k >= 0 => {
                    if max <= k {
                        return (None, Some(fall));
                    }
                    if min > k {
                        return (Some(taken), None);
                    }
                    taken.regs[dst_idx] = RegVal::Scalar {
                        min: k.saturating_add(1),
                        max,
                    };
                    fall.regs[dst_idx] = RegVal::Scalar { min, max: k };
                }
                BPF_JGE if min >= 0 && k >= 0 => {
                    if max < k {
                        return (None, Some(fall));
                    }
                    if min >= k {
                        return (Some(taken), None);
                    }
                    taken.regs[dst_idx] = RegVal::Scalar { min: k, max };
                    fall.regs[dst_idx] = RegVal::Scalar {
                        min,
                        max: k.saturating_sub(1),
                    };
                }
                BPF_JLT if min >= 0 && k >= 0 => {
                    if min >= k {
                        return (None, Some(fall));
                    }
                    if max < k {
                        return (Some(taken), None);
                    }
                    taken.regs[dst_idx] = RegVal::Scalar {
                        min,
                        max: k.saturating_sub(1),
                    };
                    fall.regs[dst_idx] = RegVal::Scalar { min: k, max };
                }
                BPF_JLE if min >= 0 && k >= 0 => {
                    if min > k {
                        return (None, Some(fall));
                    }
                    if max <= k {
                        return (Some(taken), None);
                    }
                    taken.regs[dst_idx] = RegVal::Scalar { min, max: k };
                    fall.regs[dst_idx] = RegVal::Scalar {
                        min: k.saturating_add(1),
                        max,
                    };
                }
                _ => {}
            }
        }
        _ => {}
    }

    (Some(taken), Some(fall))
}

/// Verify an eBPF ELF64 (`EM_BPF = 247`) object directly from raw bytes and emit
/// a SHA-256-sealed `EbpfVerificationWitness`.
///
/// Structural ELF parse errors return `Err(ExecError)`; safety/policy failures
/// return `Ok(witness)` with `witness.passed == false` and populated `violations`.
pub fn verify_ebpf_elf_bytes(
    object_path_label: &str,
    data: &[u8],
    opts: &EbpfVerifyOptions,
) -> Result<EbpfVerificationWitness, ExecError> {
    let object_sha256 = sha256_bytes(data);
    let parsed = extract_ebpf_program_section(data, opts.program_section.as_deref())?;
    let bytecode_sha256 = sha256_bytes(&parsed.bytecode);
    let bytecode_size = parsed.bytecode.len();

    let mut violations: Vec<PolicyViolation> = Vec::new();
    if parsed.relocation_count > 0 {
        violations.push(PolicyViolation::new(
            "unresolved_ebpf_relocations",
            format!(
                "eBPF section `{}` contains {} unresolved relocation(s); external map/subprogram relocations are rejected fail-closed",
                parsed.section_name, parsed.relocation_count
            ),
        ));
    }

    let (insns_opt, instruction_count) = match decode_ebpf_program(&parsed.bytecode) {
        Ok((insns, count)) => (Some(insns), count),
        Err(decode_violations) => {
            violations.extend(decode_violations);
            (None, bytecode_size / 8)
        }
    };

    let mut stats = AnalysisStats::default();
    if let Some(ref insns) = insns_opt {
        let mut analyzer = Analyzer::new(insns, opts);
        let entry_ok = analyzer.explore(0, AbsState::entry());
        stats = analyzer.stats;
        if entry_ok && stats.exit_pcs.is_empty() && stats.violations.is_empty() {
            stats.violations.push(PolicyViolation::new(
                "no_reachable_exit",
                "eBPF program has no reachable EXIT instruction".to_string(),
            ));
        }
    }
    violations.extend(stats.violations);

    let passed = violations.is_empty();
    let mut witness = EbpfVerificationWitness {
        schema_version: EBPF_VERIFICATION_WITNESS_SCHEMA_VERSION,
        kind: EBPF_VERIFICATION_WITNESS_KIND.to_string(),
        passed,
        object_path: object_path_label.to_string(),
        object_sha256,
        program_section: parsed.section_name,
        program_symbols: parsed.symbols,
        bytecode_size,
        instruction_count,
        bytecode_sha256,
        allowed_helpers: opts.allowed_helpers.iter().copied().collect(),
        invoked_helpers: stats.invoked_helpers.into_iter().collect(),
        packet_access_count: stats.packet_access_count,
        max_verified_packet_offset: stats.max_verified_packet_offset,
        stack_access_count: stats.stack_access_count,
        bounded_loop_count: stats.bounded_loop_backedges.len(),
        exit_instruction_count: stats.exit_pcs.len(),
        explored_states: stats.explored_states,
        violations,
        witness_fingerprint: String::new(),
    };
    witness.witness_fingerprint = compute_witness_fingerprint(&witness)?;
    Ok(witness)
}

/// Verify an eBPF ELF64 (`.o`) file on disk (refusing symlinks) and emit a
/// SHA-256-sealed `EbpfVerificationWitness`.
pub fn verify_ebpf_elf_object(
    object_path: &Path,
    opts: &EbpfVerifyOptions,
) -> Result<EbpfVerificationWitness, ExecError> {
    let bytes = read_regular_bytes(object_path)?;
    verify_ebpf_elf_bytes(&object_path.display().to_string(), &bytes, opts)
}

/// Re-verify a sealed `EbpfVerificationWitness` against a live `.o` object on disk.
///
/// Any 1-bit tamper in the `.o` file, target BPF bytecode section, or witness
/// JSON fails closed immediately.
pub fn verify_ebpf_witness_against_object(
    witness: &EbpfVerificationWitness,
    object_path: &Path,
) -> Result<(), ExecError> {
    if witness.schema_version != EBPF_VERIFICATION_WITNESS_SCHEMA_VERSION
        || witness.kind != EBPF_VERIFICATION_WITNESS_KIND
    {
        return Err(ExecError::Elf(
            "invalid EbpfVerificationWitness schema_version or kind".to_string(),
        ));
    }
    if !verify_ebpf_witness_fingerprint(witness) {
        return Err(ExecError::Elf(
            "EbpfVerificationWitness SHA-256 fingerprint mismatch (tampered witness)".to_string(),
        ));
    }
    if !witness.passed {
        return Err(ExecError::Elf(
            "EbpfVerificationWitness has passed=false".to_string(),
        ));
    }
    let bytes = read_regular_bytes(object_path)?;
    let actual_obj_sha = sha256_bytes(&bytes);
    if actual_obj_sha != witness.object_sha256 {
        return Err(ExecError::Elf(format!(
            "eBPF object SHA-256 mismatch on `{}`: witness pins `{}`, live object is `{actual_obj_sha}`",
            object_path.display(),
            witness.object_sha256
        )));
    }
    let parsed = extract_ebpf_program_section(&bytes, Some(&witness.program_section))?;
    let actual_bytecode_sha = sha256_bytes(&parsed.bytecode);
    if actual_bytecode_sha != witness.bytecode_sha256 {
        return Err(ExecError::Elf(format!(
            "eBPF section `{}` bytecode SHA-256 mismatch: witness pins `{}`, live section is `{actual_bytecode_sha}`",
            witness.program_section, witness.bytecode_sha256
        )));
    }
    Ok(())
}

/// Build a minimal valid ELF64 `EM_BPF` (`ET_REL`) object containing a single
/// executable BPF section from raw 8-byte eBPF instructions (useful for unit
/// tests and self-contained verification harnesses when no BPF compiler is present).
pub fn build_synthetic_ebpf_elf64(section_name: &str, bytecode: &[u8]) -> Vec<u8> {
    assert!(
        bytecode.len().is_multiple_of(8),
        "eBPF bytecode length must be a multiple of 8"
    );

    let mut shstrtab = Vec::new();
    shstrtab.push(0u8); // offset 0: ""
    let sec_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(section_name.as_bytes());
    shstrtab.push(0u8);
    let shstrtab_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab");
    shstrtab.push(0u8);

    let prog_off: usize = 64;
    let shstr_off: usize = prog_off + bytecode.len();
    let shoff_unaligned: usize = shstr_off + shstrtab.len();
    let shoff: usize = (shoff_unaligned + 7) & !7;
    let total_size = shoff + 3 * 64;

    let mut buf = vec![0u8; total_size];
    // ELF64 Header
    buf[0..4].copy_from_slice(ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = EV_CURRENT;
    buf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_BPF.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // e_version
    buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    buf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    buf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // Section data
    buf[prog_off..prog_off + bytecode.len()].copy_from_slice(bytecode);
    buf[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(&shstrtab);

    // Section header 1: BPF program section
    let s1 = shoff + 64;
    buf[s1..s1 + 4].copy_from_slice(&sec_name_off.to_le_bytes());
    buf[s1 + 4..s1 + 8].copy_from_slice(&SHT_PROGBITS.to_le_bytes());
    buf[s1 + 8..s1 + 16].copy_from_slice(&(0x2u64 | SHF_EXECINSTR).to_le_bytes()); // SHF_ALLOC | SHF_EXECINSTR
    buf[s1 + 24..s1 + 32].copy_from_slice(&(prog_off as u64).to_le_bytes());
    buf[s1 + 32..s1 + 40].copy_from_slice(&(bytecode.len() as u64).to_le_bytes());
    buf[s1 + 48..s1 + 56].copy_from_slice(&8u64.to_le_bytes());

    // Section header 2: .shstrtab
    let s2 = shoff + 128;
    buf[s2..s2 + 4].copy_from_slice(&shstrtab_name_off.to_le_bytes());
    buf[s2 + 4..s2 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
    buf[s2 + 24..s2 + 32].copy_from_slice(&(shstr_off as u64).to_le_bytes());
    buf[s2 + 32..s2 + 40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    buf[s2 + 48..s2 + 56].copy_from_slice(&1u64.to_le_bytes());

    buf
}
