//! Whole-binary ELF64 link verification (`CanLink`) and AWS AMI deployment
//! digest pinning (`#599`).
//!
//! Strictly inspects raw ELF64 bytes without shelling out to `readelf`/`ldd`/`objdump`:
//! - Validates ELF64 header (`ET_EXEC` / `ET_DYN` PIE, `EM_X86_64` / `EM_AARCH64`),
//!   `PT_LOAD` W^X hygiene, non-executable `PT_GNU_STACK`, `PT_DYNAMIC` ↔ `.dynamic`
//!   consistency, `.text`, `.symtab`/`.dynsym`, `DT_NEEDED`, and PLT/GOT relocations.
//! - Verifies exact SHA-256 digests of the linked binary and every `DT_NEEDED` `.so`
//!   (and optional `.a` archive) against `contracts/deployment-manifest.toml`.
//! - Verifies compiler provenance (`.comment`) and recorded compiler flags
//!   (`.debug_str` when compiled with `-grecord-command-line`).
//! - Links and verifies WS-2 `KernelConformanceReceipt` SHA-256 + fingerprint.
//! - Enforces `uninstantiated-template-unit == 0` across all linked targets.
//! - Emits a sealed, SHA-256-fingerprinted `BinaryDeploymentCertificate` whose
//!   `unconditional_proved` remains `false` whenever any `pinned-tcb` / `external-attested`
//!   library, dynamic loader, or kernel boundary remains (honoring WS-0).

use contracts_boundaries::attestation::{
    load_external_attestation, validate_external_attestation, ExternalProofAttestation,
};
use contracts_boundaries::deployment::{
    build_flags_digest, deployment_manifest_digest, load_deployment_manifest,
    validate_deployment_manifest_with_attestations, verify_manifest_kernel_conformance_receipt,
    CompilerPin, DeploymentManifest, DeploymentPlatform, LibraryTrustStatus,
    VerifiedKernelReceiptPin, BINARY_DEPLOYMENT_CERTIFICATE_KIND,
    BINARY_DEPLOYMENT_CERTIFICATE_SCHEMA_VERSION,
};
use contracts_boundaries::PolicyViolation;
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes, sha256_bytes,
};
use flate2::read::ZlibDecoder;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

use crate::error::ExecError;
use crate::target_x86_64::elf_obj::{
    ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PF_W, PF_X,
    PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHN_UNDEF,
    SHT_NOBITS, SHT_RELA, SHT_SYMTAB, STT_FUNC,
};

const EM_AARCH64: u16 = 183;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const SHT_DYNAMIC: u32 = 6;
const SHT_DYNSYM: u32 = 11;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_SONAME: i64 = 14;

const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STB_GNU_UNIQUE: u8 = 10;
const STT_GNU_IFUNC: u8 = 10;

const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8;

const R_AARCH64_GLOB_DAT: u32 = 1025;
const R_AARCH64_JUMP_SLOT: u32 = 1026;
const R_AARCH64_RELATIVE: u32 = 1027;

const SHF_COMPRESSED: u64 = 0x800;
const ELFCOMPRESS_ZLIB: u32 = 1;
const MAX_DECOMPRESSED_DEBUG_STR_BYTES: usize = 64 * 1024 * 1024;

fn rd_u16(data: &[u8], off: usize) -> Result<u16, ExecError> {
    let s = data
        .get(off..off + 2)
        .ok_or_else(|| ExecError::Linkage(format!("truncated ELF64 u16 at {off:#x}")))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(data: &[u8], off: usize) -> Result<u32, ExecError> {
    let s = data
        .get(off..off + 4)
        .ok_or_else(|| ExecError::Linkage(format!("truncated ELF64 u32 at {off:#x}")))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn rd_u64(data: &[u8], off: usize) -> Result<u64, ExecError> {
    let s = data
        .get(off..off + 8)
        .ok_or_else(|| ExecError::Linkage(format!("truncated ELF64 u64 at {off:#x}")))?;
    Ok(u64::from_le_bytes(s.try_into().expect("8 bytes")))
}

fn rd_i64(data: &[u8], off: usize) -> Result<i64, ExecError> {
    Ok(rd_u64(data, off)? as i64)
}

fn rd_cstr(table: &[u8], pos: usize) -> Result<String, ExecError> {
    let tail = table
        .get(pos..)
        .ok_or_else(|| ExecError::Linkage(format!("ELF string offset {pos} out of bounds")))?;
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| ExecError::Linkage("unterminated ELF string".to_string()))?;
    std::str::from_utf8(&tail[..nul])
        .map(ToString::to_string)
        .map_err(|_| ExecError::Linkage("invalid UTF-8 in ELF string table".to_string()))
}

fn expected_elf_machine(target_arch: &str) -> Result<u16, ExecError> {
    match target_arch {
        "x86_64" => Ok(EM_X86_64),
        "aarch64" => Ok(EM_AARCH64),
        other => Err(ExecError::Linkage(format!(
            "unsupported ELF target_arch `{other}`"
        ))),
    }
}

fn arch_name_for_machine(machine: u16) -> &'static str {
    match machine {
        EM_X86_64 => "x86_64",
        EM_AARCH64 => "aarch64",
        _ => "unknown",
    }
}

#[derive(Clone, Copy)]
struct SectionHdr {
    name_off: usize,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: usize,
    sh_size: usize,
    sh_link: usize,
    sh_entsize: usize,
}

fn parse_section_headers(data: &[u8]) -> Result<(Vec<SectionHdr>, BTreeMap<String, usize>), ExecError> {
    let shoff = rd_u64(data, 40)? as usize;
    let shsize = rd_u16(data, 58)? as usize;
    let shnum = rd_u16(data, 60)? as usize;
    let shstrndx = rd_u16(data, 62)? as usize;

    if shsize != 64 || shnum == 0 || shstrndx == 0 || shstrndx >= shnum {
        return Err(ExecError::Linkage(
            "invalid or missing ELF64 section header table".to_string(),
        ));
    }
    let sh_table_end = shoff
        .checked_add(
            shsize
                .checked_mul(shnum)
                .ok_or_else(|| ExecError::Linkage("ELF64 section table size overflow".into()))?,
        )
        .ok_or_else(|| ExecError::Linkage("ELF64 section table offset overflow".into()))?;
    if sh_table_end > data.len() {
        return Err(ExecError::Linkage(
            "ELF64 section header table extends past EOF".to_string(),
        ));
    }

    let mut hdrs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff + i * 64;
        let name_off = rd_u32(data, base)? as usize;
        let sh_type = rd_u32(data, base + 4)?;
        let sh_flags = rd_u64(data, base + 8)?;
        let sh_addr = rd_u64(data, base + 16)?;
        let sh_offset = rd_u64(data, base + 24)? as usize;
        let sh_size = if sh_type == SHT_NOBITS {
            0
        } else {
            rd_u64(data, base + 32)? as usize
        };
        let sh_link = rd_u32(data, base + 40)? as usize;
        let sh_entsize = rd_u64(data, base + 56)? as usize;
        if sh_offset.checked_add(sh_size).is_none_or(|e| e > data.len()) {
            return Err(ExecError::Linkage(format!(
                "ELF64 section #{i} extends past EOF"
            )));
        }
        hdrs.push(SectionHdr {
            name_off,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_entsize,
        });
    }

    let shstr_hdr = hdrs[shstrndx];
    let shstr = &data[shstr_hdr.sh_offset..shstr_hdr.sh_offset + shstr_hdr.sh_size];
    let mut by_name = BTreeMap::new();
    for (idx, h) in hdrs.iter().enumerate() {
        let name = rd_cstr(shstr, h.name_off)?;
        if !name.is_empty() && by_name.insert(name.clone(), idx).is_some() {
            return Err(ExecError::Linkage(format!(
                "ambiguous duplicate ELF64 section `{name}`"
            )));
        }
    }
    Ok((hdrs, by_name))
}

fn parse_nul_strings(bytes: &[u8]) -> Vec<String> {
    bytes
        .split(|&b| b == 0)
        .filter(|s| !s.is_empty())
        .filter_map(|s| std::str::from_utf8(s).ok())
        .map(ToString::to_string)
        .collect()
}

fn split_command_line_tokens(line: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut current = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut escape = false;

    for ch in line.chars() {
        if escape {
            current.push(ch);
            escape = false;
            continue;
        }
        match ch {
            '\\' if !in_single => escape = true,
            '\'' if !in_double => in_single = !in_single,
            '"' if !in_single => in_double = !in_double,
            c if c.is_whitespace() && !in_single && !in_double => {
                if !current.is_empty() {
                    tokens.push(std::mem::take(&mut current));
                }
            }
            c => current.push(c),
        }
    }
    if !current.is_empty() {
        tokens.push(current);
    }
    tokens
}

fn decompress_debug_section_if_needed(
    hdr: SectionHdr,
    raw: &[u8],
) -> Result<std::borrow::Cow<'_, [u8]>, ExecError> {
    if (hdr.sh_flags & SHF_COMPRESSED) == 0 {
        return Ok(std::borrow::Cow::Borrowed(raw));
    }
    if raw.len() < 24 {
        return Err(ExecError::Linkage(
            "truncated SHF_COMPRESSED ELF64 section header".to_string(),
        ));
    }
    let ch_type = rd_u32(raw, 0)?;
    let ch_size = rd_u64(raw, 8)? as usize;
    if ch_type != ELFCOMPRESS_ZLIB {
        // Unsupported compression algorithm (e.g., zstd): skip command-line extraction cleanly.
        return Ok(std::borrow::Cow::Borrowed(&[]));
    }
    if ch_size > MAX_DECOMPRESSED_DEBUG_STR_BYTES {
        return Err(ExecError::Linkage(format!(
            "compressed `.debug_str` uncompressed size {ch_size} exceeds safety cap"
        )));
    }
    let mut decoder = ZlibDecoder::new(&raw[24..]);
    let mut out = Vec::with_capacity(ch_size);
    decoder
        .by_ref()
        .take((ch_size as u64).saturating_add(1))
        .read_to_end(&mut out)
        .map_err(|e| ExecError::Linkage(format!("corrupt zlib `.debug_str`: {e}")))?;
    if out.len() != ch_size {
        return Err(ExecError::Linkage(format!(
            "decompressed `.debug_str` length mismatch: expected {ch_size}, got {}",
            out.len()
        )));
    }
    Ok(std::borrow::Cow::Owned(out))
}

fn extract_recorded_compiler_command_lines(debug_str: &[u8]) -> Vec<String> {
    parse_nul_strings(debug_str)
        .into_iter()
        .filter(|s| {
            (s.contains("clang version ") || s.starts_with("GNU C"))
                && (s.contains(" --driver-mode=") || s.contains(" -std=") || s.contains(" -O"))
        })
        .collect()
}

/// Complete raw ELF64 whole-binary inspection output (no external tools).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedElf64BinaryInspection {
    pub sha256: String,
    pub size: usize,
    pub elf_type: u16,
    pub machine: u16,
    pub is_pie: bool,
    pub entry: u64,
    pub entry_in_executable_segment: bool,
    pub has_gnu_stack: bool,
    pub has_nonexec_stack: bool,
    pub has_gnu_relro: bool,
    pub has_wx_segment: bool,
    pub interpreters: Vec<String>,
    pub dt_needed: Vec<String>,
    pub soname: Option<String>,
    pub text_addr: u64,
    pub text_size: usize,
    pub defined_text_functions: BTreeMap<String, (u64, u64)>,
    pub undefined_global_dynamic_symbols: Vec<String>,
    pub undefined_weak_dynamic_symbols: Vec<String>,
    pub undefined_global_symtab_symbols: Vec<String>,
    pub rela_dyn_count: usize,
    pub rela_plt_count: usize,
    pub rela_text_count: usize,
    pub got_relative_count: usize,
    pub plt_imports: Vec<String>,
    pub elf_comments: Vec<String>,
    pub recorded_compiler_command_lines: Vec<String>,
    pub has_dwarf_debug_info: bool,
}

/// Inspect a linked ELF64 executable (`ET_EXEC` or `ET_DYN` PIE) directly from raw bytes.
pub fn inspect_linked_elf64_binary(data: &[u8]) -> Result<LinkedElf64BinaryInspection, ExecError> {
    if data.len() < 64 || &data[..4] != ELF_MAGIC {
        return Err(ExecError::Linkage(
            "binary does not begin with valid ELF64 magic".to_string(),
        ));
    }
    if data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB || data[6] != EV_CURRENT {
        return Err(ExecError::Linkage(
            "only little-endian ELF64 version 1 binaries are supported".to_string(),
        ));
    }

    let elf_type = rd_u16(data, 16)?;
    let machine = rd_u16(data, 18)?;
    let version = rd_u32(data, 20)?;
    let entry = rd_u64(data, 24)?;
    let phoff = rd_u64(data, 32)? as usize;
    let ehsize = rd_u16(data, 52)?;
    let phsize = rd_u16(data, 54)? as usize;
    let phnum = rd_u16(data, 56)? as usize;

    if version != 1 || ehsize != 64 {
        return Err(ExecError::Linkage("invalid ELF64 header version or size".into()));
    }
    if !matches!(elf_type, ET_EXEC | ET_DYN) {
        return Err(ExecError::Linkage(format!(
            "expected linked executable (ET_EXEC=2 or ET_DYN=3), got e_type={elf_type}"
        )));
    }
    if !matches!(machine, EM_X86_64 | EM_AARCH64) {
        return Err(ExecError::Linkage(format!(
            "unsupported ELF64 e_machine={machine} (supported: EM_X86_64=62, EM_AARCH64=183)"
        )));
    }
    if phnum == 0 || phnum == 0xFFFF || phsize != 56 || phoff < 64 {
        return Err(ExecError::Linkage(
            "invalid ELF64 program header table".to_string(),
        ));
    }
    let ph_end = phoff
        .checked_add(
            phsize
                .checked_mul(phnum)
                .ok_or_else(|| ExecError::Linkage("program header size overflow".into()))?,
        )
        .ok_or_else(|| ExecError::Linkage("program header offset overflow".into()))?;
    if ph_end > data.len() {
        return Err(ExecError::Linkage(
            "ELF64 program header table exceeds file".to_string(),
        ));
    }

    let mut entry_in_executable_segment = false;
    let mut has_gnu_stack = false;
    let mut stack_exec = false;
    let mut has_gnu_relro = false;
    let mut has_wx_segment = false;
    let mut interpreters = Vec::new();
    let mut pt_needed_offsets: Vec<u64> = Vec::new();
    let mut pt_soname_offset: Option<u64> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phsize;
        let p_type = rd_u32(data, base)?;
        let p_flags = rd_u32(data, base + 4)?;
        let p_offset = rd_u64(data, base + 8)?;
        let p_vaddr = rd_u64(data, base + 16)?;
        let p_filesz = rd_u64(data, base + 32)?;
        let p_memsz = rd_u64(data, base + 40)?;
        let p_align = rd_u64(data, base + 48)?;

        let seg_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| ExecError::Linkage("ELF segment offset overflow".into()))?;
        if seg_end > data.len() {
            return Err(ExecError::Linkage(format!(
                "ELF64 program header #{idx} exceeds file"
            )));
        }
        if p_type == PT_LOAD {
            if p_filesz > p_memsz {
                return Err(ExecError::Linkage("PT_LOAD file_size > memory_size".into()));
            }
            if p_align > 1
                && (!p_align.is_power_of_two() || p_vaddr.wrapping_sub(p_offset) % p_align != 0)
            {
                return Err(ExecError::Linkage(
                    "invalid PT_LOAD alignment or offset congruence".into(),
                ));
            }
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                has_wx_segment = true;
            }
            if (p_flags & PF_X) != 0
                && entry >= p_vaddr
                && entry < p_vaddr.saturating_add(p_memsz)
            {
                entry_in_executable_segment = true;
            }
        } else if p_type == PT_GNU_STACK {
            has_gnu_stack = true;
            if (p_flags & PF_X) != 0 {
                stack_exec = true;
            }
        } else if p_type == PT_GNU_RELRO {
            has_gnu_relro = true;
        } else if p_type == PT_INTERP {
            let raw = &data[p_offset as usize..seg_end];
            if raw.is_empty() || *raw.last().unwrap() != 0 || raw[..raw.len() - 1].contains(&0) {
                return Err(ExecError::Linkage("invalid PT_INTERP string".into()));
            }
            let interp = std::str::from_utf8(&raw[..raw.len() - 1])
                .map_err(|_| ExecError::Linkage("non-UTF-8 PT_INTERP".into()))?;
            interpreters.push(interp.to_string());
        } else if p_type == PT_DYNAMIC {
            if !p_filesz.is_multiple_of(16) {
                return Err(ExecError::Linkage("invalid PT_DYNAMIC table size".into()));
            }
            let mut terminated = false;
            for at in (p_offset as usize..seg_end).step_by(16) {
                let tag = rd_i64(data, at)?;
                let val = rd_u64(data, at + 8)?;
                if tag == DT_NULL {
                    terminated = true;
                    break;
                }
                if tag == DT_NEEDED {
                    pt_needed_offsets.push(val);
                } else if tag == DT_SONAME {
                    pt_soname_offset = Some(val);
                }
            }
            if !terminated {
                return Err(ExecError::Linkage("unterminated PT_DYNAMIC table".into()));
            }
        }
    }

    let (hdrs, by_name) = parse_section_headers(data)?;

    let text_idx = *by_name
        .get(".text")
        .ok_or_else(|| ExecError::Linkage("missing `.text` section".to_string()))?;
    let text_hdr = hdrs[text_idx];
    if text_hdr.sh_size == 0 {
        return Err(ExecError::Linkage("`.text` section is empty".to_string()));
    }
    if (text_hdr.sh_flags & (SHF_ALLOC | SHF_EXECINSTR)) != (SHF_ALLOC | SHF_EXECINSTR)
        || (text_hdr.sh_flags & SHF_WRITE) != 0
    {
        return Err(ExecError::Linkage(
            "`.text` section must be SHF_ALLOC|SHF_EXECINSTR and non-writable".to_string(),
        ));
    }

    // Parse `.dynamic` + `.dynstr` and cross-check against `PT_DYNAMIC`.
    let mut dt_needed = Vec::new();
    let mut soname = None;
    if let Some(&dyn_idx) = by_name.get(".dynamic") {
        let dyn_hdr = hdrs[dyn_idx];
        if dyn_hdr.sh_type != SHT_DYNAMIC || !dyn_hdr.sh_size.is_multiple_of(16) {
            return Err(ExecError::Linkage("invalid `.dynamic` section".into()));
        }
        let dynstr_hdr = hdrs
            .get(dyn_hdr.sh_link)
            .ok_or_else(|| ExecError::Linkage("invalid `.dynamic` sh_link".into()))?;
        let dynstr = &data[dynstr_hdr.sh_offset..dynstr_hdr.sh_offset + dynstr_hdr.sh_size];

        let mut sh_needed_offsets = Vec::new();
        let mut sh_soname_offset = None;
        for at in (dyn_hdr.sh_offset..dyn_hdr.sh_offset + dyn_hdr.sh_size).step_by(16) {
            let tag = rd_i64(data, at)?;
            let val = rd_u64(data, at + 8)?;
            if tag == DT_NULL {
                break;
            }
            if tag == DT_NEEDED {
                sh_needed_offsets.push(val);
            } else if tag == DT_SONAME {
                sh_soname_offset = Some(val);
            }
        }
        if !pt_needed_offsets.is_empty() && pt_needed_offsets != sh_needed_offsets {
            return Err(ExecError::Linkage(
                "PT_DYNAMIC and `.dynamic` DT_NEEDED tables disagree".to_string(),
            ));
        }
        for off in sh_needed_offsets {
            dt_needed.push(rd_cstr(dynstr, off as usize)?);
        }
        let effective_soname = sh_soname_offset.or(pt_soname_offset);
        if let Some(off) = effective_soname {
            soname = Some(rd_cstr(dynstr, off as usize)?);
        }
    } else if !pt_needed_offsets.is_empty() {
        return Err(ExecError::Linkage(
            "binary has PT_DYNAMIC DT_NEEDED entries but lacks `.dynamic` section".to_string(),
        ));
    }

    let symtab_idx = by_name.get(".symtab").copied();
    let dynsym_idx = by_name.get(".dynsym").copied();
    if symtab_idx.is_none() && dynsym_idx.is_none() {
        return Err(ExecError::Linkage(
            "binary lacks both `.symtab` and `.dynsym` symbol tables".to_string(),
        ));
    }

    let mut defined_text_functions: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut undefined_global_symtab_symbols = BTreeSet::new();
    let mut undefined_global_dynamic_symbols = BTreeSet::new();
    let mut undefined_weak_dynamic_symbols = BTreeSet::new();

    if let Some(idx) = symtab_idx {
        let sym_hdr = hdrs[idx];
        if sym_hdr.sh_type != SHT_SYMTAB || !sym_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage("invalid `.symtab` section".into()));
        }
        let str_hdr = hdrs
            .get(sym_hdr.sh_link)
            .ok_or_else(|| ExecError::Linkage("invalid `.symtab` sh_link".into()))?;
        let strtab = &data[str_hdr.sh_offset..str_hdr.sh_offset + str_hdr.sh_size];

        for off in (sym_hdr.sh_offset..sym_hdr.sh_offset + sym_hdr.sh_size).step_by(24) {
            let n_off = rd_u32(data, off)? as usize;
            let info = data[off + 4];
            let shndx = rd_u16(data, off + 6)?;
            let value = rd_u64(data, off + 8)?;
            let size = rd_u64(data, off + 16)?;
            let name = rd_cstr(strtab, n_off)?;
            let bind = info >> 4;
            let sym_type = info & 0x0f;

            if name.is_empty() {
                continue;
            }
            if shndx == SHN_UNDEF {
                if bind == STB_GLOBAL {
                    undefined_global_symtab_symbols.insert(name);
                }
            } else if shndx as usize == text_idx && matches!(sym_type, STT_FUNC | STT_GNU_IFUNC) {
                let end = value
                    .checked_add(size)
                    .ok_or_else(|| ExecError::Linkage(format!("symbol `{name}` overflow")))?;
                let text_end = text_hdr
                    .sh_addr
                    .checked_add(text_hdr.sh_size as u64)
                    .ok_or_else(|| ExecError::Linkage("`.text` end overflow".into()))?;
                if value < text_hdr.sh_addr || end > text_end {
                    return Err(ExecError::Linkage(format!(
                        "`.text` symbol `{name}` [{value:#x}..{end:#x}] outside `.text` [{:#x}..{text_end:#x}]",
                        text_hdr.sh_addr
                    )));
                }
                defined_text_functions.entry(name).or_insert((value, size));
            }
        }
    }

    let mut dynsym_names: Vec<String> = Vec::new();
    if let Some(idx) = dynsym_idx {
        let sym_hdr = hdrs[idx];
        if sym_hdr.sh_type != SHT_DYNSYM || !sym_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage("invalid `.dynsym` section".into()));
        }
        let str_hdr = hdrs
            .get(sym_hdr.sh_link)
            .ok_or_else(|| ExecError::Linkage("invalid `.dynsym` sh_link".into()))?;
        let dynstr = &data[str_hdr.sh_offset..str_hdr.sh_offset + str_hdr.sh_size];

        for off in (sym_hdr.sh_offset..sym_hdr.sh_offset + sym_hdr.sh_size).step_by(24) {
            let n_off = rd_u32(data, off)? as usize;
            let info = data[off + 4];
            let shndx = rd_u16(data, off + 6)?;
            let value = rd_u64(data, off + 8)?;
            let size = rd_u64(data, off + 16)?;
            let name = rd_cstr(dynstr, n_off)?;
            let bind = info >> 4;
            let sym_type = info & 0x0f;

            dynsym_names.push(name.clone());
            if name.is_empty() {
                continue;
            }
            if shndx == SHN_UNDEF {
                if matches!(bind, STB_GLOBAL | STB_GNU_UNIQUE) {
                    undefined_global_dynamic_symbols.insert(name);
                } else if bind == STB_WEAK {
                    undefined_weak_dynamic_symbols.insert(name);
                }
            } else if shndx as usize == text_idx && matches!(sym_type, STT_FUNC | STT_GNU_IFUNC) {
                defined_text_functions.entry(name).or_insert((value, size));
            }
        }
    }

    // Relocations & PLT/GOT inspection.
    let mut rela_dyn_count = 0usize;
    let mut got_relative_count = 0usize;
    let mut plt_imports = BTreeSet::new();
    let (r_relative, r_jump_slot, r_glob_dat) = match machine {
        EM_X86_64 => (R_X86_64_RELATIVE, R_X86_64_JUMP_SLOT, R_X86_64_GLOB_DAT),
        EM_AARCH64 => (R_AARCH64_RELATIVE, R_AARCH64_JUMP_SLOT, R_AARCH64_GLOB_DAT),
        _ => unreachable!(),
    };

    if let Some(&idx) = by_name.get(".rela.dyn") {
        let rel_hdr = hdrs[idx];
        if rel_hdr.sh_type != SHT_RELA || !rel_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage("invalid `.rela.dyn` section".into()));
        }
        let entsize = if rel_hdr.sh_entsize == 0 {
            24
        } else {
            rel_hdr.sh_entsize
        };
        if entsize != 24 {
            return Err(ExecError::Linkage("unexpected `.rela.dyn` sh_entsize".into()));
        }
        for off in (rel_hdr.sh_offset..rel_hdr.sh_offset + rel_hdr.sh_size).step_by(24) {
            let info = rd_u64(data, off + 8)?;
            let r_type = (info & 0xffff_ffff) as u32;
            let sym_idx = (info >> 32) as usize;
            if sym_idx != 0 && sym_idx >= dynsym_names.len() {
                return Err(ExecError::Linkage(format!(
                    "`.rela.dyn` symbol index {sym_idx} out of bounds (dynsym len={})",
                    dynsym_names.len()
                )));
            }
            rela_dyn_count += 1;
            if r_type == r_relative {
                got_relative_count += 1;
            } else if r_type == r_glob_dat && sym_idx != 0 {
                let sname = &dynsym_names[sym_idx];
                if !sname.is_empty() {
                    plt_imports.insert(sname.clone());
                }
            }
        }
    }

    let mut rela_plt_count = 0usize;
    if let Some(&idx) = by_name.get(".rela.plt") {
        let rel_hdr = hdrs[idx];
        if rel_hdr.sh_type != SHT_RELA || !rel_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage("invalid `.rela.plt` section".into()));
        }
        for off in (rel_hdr.sh_offset..rel_hdr.sh_offset + rel_hdr.sh_size).step_by(24) {
            let info = rd_u64(data, off + 8)?;
            let r_type = (info & 0xffff_ffff) as u32;
            let sym_idx = (info >> 32) as usize;
            if sym_idx >= dynsym_names.len() {
                return Err(ExecError::Linkage(format!(
                    "`.rela.plt` symbol index {sym_idx} out of bounds (dynsym len={})",
                    dynsym_names.len()
                )));
            }
            rela_plt_count += 1;
            if r_type == r_jump_slot {
                let sname = &dynsym_names[sym_idx];
                if !sname.is_empty() {
                    plt_imports.insert(sname.clone());
                }
            }
        }
        if rela_plt_count > 0
            && !by_name.contains_key(".plt")
            && !by_name.contains_key(".plt.got")
            && !by_name.contains_key(".plt.sec")
            && !by_name.contains_key(".got.plt")
        {
            return Err(ExecError::Linkage(
                "`.rela.plt` is non-empty but binary lacks `.plt`/`.got.plt` sections".into(),
            ));
        }
    }

    let mut rela_text_count = 0usize;
    if let Some(&idx) = by_name.get(".rela.text") {
        let rel_hdr = hdrs[idx];
        if rel_hdr.sh_type != SHT_RELA || !rel_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage("invalid `.rela.text` section".into()));
        }
        rela_text_count = rel_hdr.sh_size / 24;
    }

    let elf_comments = by_name
        .get(".comment")
        .map(|&idx| {
            let h = hdrs[idx];
            parse_nul_strings(&data[h.sh_offset..h.sh_offset + h.sh_size])
        })
        .unwrap_or_default();

    let recorded_compiler_command_lines = if let Some(&idx) = by_name.get(".debug_str") {
        let h = hdrs[idx];
        let raw = &data[h.sh_offset..h.sh_offset + h.sh_size];
        let buf = decompress_debug_section_if_needed(h, raw)?;
        extract_recorded_compiler_command_lines(&buf)
    } else {
        Vec::new()
    };

    let has_dwarf_debug_info = by_name.contains_key(".debug_info")
        || by_name.contains_key(".debug_str")
        || by_name.contains_key(".debug_line");

    Ok(LinkedElf64BinaryInspection {
        sha256: sha256_bytes(data),
        size: data.len(),
        elf_type,
        machine,
        is_pie: elf_type == ET_DYN,
        entry,
        entry_in_executable_segment,
        has_gnu_stack,
        has_nonexec_stack: has_gnu_stack && !stack_exec,
        has_gnu_relro,
        has_wx_segment,
        interpreters,
        dt_needed,
        soname,
        text_addr: text_hdr.sh_addr,
        text_size: text_hdr.sh_size,
        defined_text_functions,
        undefined_global_dynamic_symbols: undefined_global_dynamic_symbols.into_iter().collect(),
        undefined_weak_dynamic_symbols: undefined_weak_dynamic_symbols.into_iter().collect(),
        undefined_global_symtab_symbols: undefined_global_symtab_symbols.into_iter().collect(),
        rela_dyn_count,
        rela_plt_count,
        rela_text_count,
        got_relative_count,
        plt_imports: plt_imports.into_iter().collect(),
        elf_comments,
        recorded_compiler_command_lines,
        has_dwarf_debug_info,
    })
}

/// Raw ELF64 shared library (`.so`) inspection result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedLibraryInspection {
    pub elf_sha256: String,
    pub machine: u16,
    pub soname: Option<String>,
    pub exported_dynsyms: BTreeSet<String>,
}

/// Inspect a shared library ELF64 (`ET_DYN`) from raw bytes.
pub fn inspect_shared_library_elf64(data: &[u8]) -> Result<SharedLibraryInspection, ExecError> {
    if data.len() < 64 || &data[..4] != ELF_MAGIC {
        return Err(ExecError::Linkage(
            "shared library does not begin with ELF64 magic".to_string(),
        ));
    }
    if data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB || data[6] != EV_CURRENT {
        return Err(ExecError::Linkage(
            "shared library must be little-endian ELF64 version 1".to_string(),
        ));
    }
    let elf_type = rd_u16(data, 16)?;
    let machine = rd_u16(data, 18)?;
    if elf_type != ET_DYN {
        return Err(ExecError::Linkage(format!(
            "shared library must be ET_DYN (3), got e_type={elf_type}"
        )));
    }
    if !matches!(machine, EM_X86_64 | EM_AARCH64) {
        return Err(ExecError::Linkage(format!(
            "unsupported shared library e_machine={machine}"
        )));
    }

    let (hdrs, by_name) = parse_section_headers(data)?;
    let mut soname = None;
    if let Some(&dyn_idx) = by_name.get(".dynamic") {
        let dyn_hdr = hdrs[dyn_idx];
        if dyn_hdr.sh_type == SHT_DYNAMIC && dyn_hdr.sh_size.is_multiple_of(16) {
            if let Some(dynstr_hdr) = hdrs.get(dyn_hdr.sh_link) {
                let dynstr =
                    &data[dynstr_hdr.sh_offset..dynstr_hdr.sh_offset + dynstr_hdr.sh_size];
                for at in (dyn_hdr.sh_offset..dyn_hdr.sh_offset + dyn_hdr.sh_size).step_by(16) {
                    let tag = rd_i64(data, at)?;
                    let val = rd_u64(data, at + 8)?;
                    if tag == DT_NULL {
                        break;
                    }
                    if tag == DT_SONAME {
                        soname = Some(rd_cstr(dynstr, val as usize)?);
                    }
                }
            }
        }
    }

    let mut exported_dynsyms = BTreeSet::new();
    if let Some(&dynsym_idx) = by_name.get(".dynsym") {
        let sym_hdr = hdrs[dynsym_idx];
        if sym_hdr.sh_type != SHT_DYNSYM || !sym_hdr.sh_size.is_multiple_of(24) {
            return Err(ExecError::Linkage(
                "invalid `.dynsym` in shared library".to_string(),
            ));
        }
        let str_hdr = hdrs
            .get(sym_hdr.sh_link)
            .ok_or_else(|| ExecError::Linkage("invalid `.dynsym` sh_link in `.so`".into()))?;
        let dynstr = &data[str_hdr.sh_offset..str_hdr.sh_offset + str_hdr.sh_size];
        for off in (sym_hdr.sh_offset..sym_hdr.sh_offset + sym_hdr.sh_size).step_by(24) {
            let n_off = rd_u32(data, off)? as usize;
            let info = data[off + 4];
            let shndx = rd_u16(data, off + 6)?;
            let bind = info >> 4;
            if shndx != SHN_UNDEF && matches!(bind, STB_GLOBAL | STB_WEAK | STB_GNU_UNIQUE) {
                let name = rd_cstr(dynstr, n_off)?;
                if !name.is_empty() {
                    exported_dynsyms.insert(name);
                }
            }
        }
    }

    Ok(SharedLibraryInspection {
        elf_sha256: sha256_bytes(data),
        machine,
        soname,
        exported_dynsyms,
    })
}

/// Safely read a regular file after resolving symlinks (system `.so` SONAMEs like
/// `/lib64/libstdc++.so.6 -> libstdc++.so.6.0.36` are legitimately symlinks on Linux).
/// Rejects directories, FIFOs, sockets, and device files.
fn read_followed_regular_file(path: &Path) -> Result<(PathBuf, Vec<u8>), ExecError> {
    let canonical = fs::canonicalize(path).map_err(|e| {
        ExecError::Linkage(format!(
            "cannot resolve pinned artifact `{}`: {e}",
            path.display()
        ))
    })?;
    let meta = fs::metadata(&canonical).map_err(|e| {
        ExecError::Linkage(format!(
            "cannot stat pinned artifact `{}`: {e}",
            canonical.display()
        ))
    })?;
    if !meta.is_file() {
        return Err(ExecError::Linkage(format!(
            "pinned artifact `{}` is not a regular file",
            canonical.display()
        )));
    }
    let bytes = fs::read(&canonical).map_err(|e| {
        ExecError::Linkage(format!(
            "cannot read pinned artifact `{}`: {e}",
            canonical.display()
        ))
    })?;
    Ok((canonical, bytes))
}

fn resolve_manifest_relative(manifest_dir: &Path, raw_path: &str) -> PathBuf {
    let p = Path::new(raw_path);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        manifest_dir.join(p)
    }
}

/// Single linked-target binding entry parsed from scoped/M2 evidence JSON.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedTargetBinding {
    pub target_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol_binding_kind: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_sha256: Option<String>,
}

fn extract_witness_binding(val: &Value) -> Result<LinkedTargetBinding, ExecError> {
    let witness_obj = if let Some(arr) = val.as_array() {
        arr.first().ok_or_else(|| {
            ExecError::Linkage("empty tuple in scoped evidence m2_witnesses".to_string())
        })?
    } else {
        val
    };
    let obj = witness_obj.as_object().ok_or_else(|| {
        ExecError::Linkage("m2_witnesses entry must be an object or [witness, fact] pair".into())
    })?;
    let target_id = obj
        .get("target_id")
        .and_then(Value::as_str)
        .ok_or_else(|| ExecError::Linkage("m2 witness missing `target_id`".into()))?
        .to_string();
    let profile_id = obj
        .get("profile_id")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    let symbol_binding_kind = obj
        .get("symbol_binding_kind")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    let elf_symbol_name = obj
        .get("elf_symbol_name")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    let elf_symbol_sha256 = obj
        .get("elf_symbol_sha256")
        .and_then(Value::as_str)
        .map(ToString::to_string);
    Ok(LinkedTargetBinding {
        target_id,
        profile_id,
        symbol_binding_kind,
        elf_symbol_name,
        elf_symbol_sha256,
    })
}

/// Parse either a full `contracts cpp verify` `scoped-evidence.json` snapshot
/// (`evidence.m2_witnesses`) or a standalone linked-target bindings report (`targets` / `m2_witnesses`).
pub fn parse_scoped_linked_evidence(bytes: &[u8]) -> Result<Vec<LinkedTargetBinding>, ExecError> {
    let root: Value = serde_json::from_slice(bytes)
        .map_err(|e| ExecError::Linkage(format!("invalid scoped evidence JSON: {e}")))?;
    let obj = root
        .as_object()
        .ok_or_else(|| ExecError::Linkage("scoped evidence JSON root must be an object".into()))?;

    if let Some(evidence) = obj.get("evidence").and_then(Value::as_object) {
        if let Some(arr) = evidence.get("m2_witnesses").and_then(Value::as_array) {
            return arr.iter().map(extract_witness_binding).collect();
        }
    }
    if let Some(arr) = obj.get("m2_witnesses").and_then(Value::as_array) {
        return arr.iter().map(extract_witness_binding).collect();
    }
    if let Some(arr) = obj.get("targets").and_then(Value::as_array) {
        let mut out = Vec::with_capacity(arr.len());
        for item in arr {
            let parsed: LinkedTargetBinding = serde_json::from_value(item.clone()).map_err(|e| {
                ExecError::Linkage(format!("invalid target binding in scoped evidence: {e}"))
            })?;
            out.push(parsed);
        }
        return Ok(out);
    }
    Err(ExecError::Linkage(
        "scoped evidence JSON must contain `evidence.m2_witnesses`, `m2_witnesses`, or `targets`"
            .to_string(),
    ))
}

/// Options for `verify_linked_binary_deployment`.
#[derive(Debug, Clone)]
pub struct BinaryDeploymentVerifyOptions {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub scoped_evidence_path: Option<PathBuf>,
    pub kernel_receipt_path: Option<PathBuf>,
}

/// Audited ELF64 summary embedded in `BinaryDeploymentCertificate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditedBinarySummary {
    pub path: String,
    pub sha256: String,
    pub size: usize,
    pub elf_type: u16,
    pub is_pie: bool,
    pub machine: u16,
    pub arch: String,
    pub entry_in_executable_segment: bool,
    pub has_nonexec_stack: bool,
    pub has_gnu_relro: bool,
    pub has_wx_segment: bool,
    pub interpreters: Vec<String>,
    pub dt_needed: Vec<String>,
    pub defined_text_function_count: usize,
    pub rela_dyn_count: usize,
    pub rela_plt_count: usize,
    pub rela_text_count: usize,
    pub got_relative_count: usize,
    pub plt_import_count: usize,
    pub undefined_global_dynamic_symbol_count: usize,
    pub elf_comments: Vec<String>,
    pub recorded_build_flags_verified: bool,
    pub has_dwarf_debug_info: bool,
}

/// Audited shared library entry embedded in `BinaryDeploymentCertificate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditedDynamicLibrary {
    pub soname: String,
    pub path: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolved_path: Option<String>,
    pub declared_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actual_sha256: Option<String>,
    pub sha256_matched: bool,
    pub dt_needed_matched: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_soname: Option<String>,
    pub trust_status: LibraryTrustStatus,
    pub exported_symbol_count: usize,
}

/// Audited static archive entry embedded in `BinaryDeploymentCertificate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditedStaticArchive {
    pub name: String,
    pub path: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolved_path: Option<String>,
    pub declared_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actual_sha256: Option<String>,
    pub sha256_matched: bool,
    pub trust_status: LibraryTrustStatus,
}

/// Sealed, SHA-256-fingerprinted whole-binary deployment verification certificate (`#599`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BinaryDeploymentCertificate {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub unconditional_proved: bool,
    pub progress_discharged_by_safety: bool,
    pub manifest_sha256: String,
    pub target_arch: String,
    pub compiler: CompilerPin,
    pub build_profile: String,
    pub build_flags: Vec<String>,
    pub build_flags_sha256: String,
    pub platform: DeploymentPlatform,
    pub binary: AuditedBinarySummary,
    pub can_link_passed: bool,
    pub linked_libraries: Vec<AuditedDynamicLibrary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub static_archives: Vec<AuditedStaticArchive>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_conformance: Option<VerifiedKernelReceiptPin>,
    pub scoped_evidence_checked: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scoped_evidence_sha256: Option<String>,
    pub linked_target_count: usize,
    pub direct_elf_symbol_count: usize,
    pub inlined_dwarf_subprogram_count: usize,
    pub uninstantiated_template_unit_count: usize,
    pub eliminated_unexamined_boundaries: Vec<String>,
    pub remaining_tcb_boundaries: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub violations: Vec<PolicyViolation>,
    pub certificate_fingerprint: String,
}

#[derive(Serialize)]
struct CertificateFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    passed: bool,
    unconditional_proved: bool,
    progress_discharged_by_safety: bool,
    manifest_sha256: &'a str,
    target_arch: &'a str,
    compiler: &'a CompilerPin,
    build_profile: &'a str,
    build_flags: &'a [String],
    build_flags_sha256: &'a str,
    platform: &'a DeploymentPlatform,
    binary: &'a AuditedBinarySummary,
    can_link_passed: bool,
    linked_libraries: &'a [AuditedDynamicLibrary],
    static_archives: &'a [AuditedStaticArchive],
    kernel_conformance: Option<&'a VerifiedKernelReceiptPin>,
    scoped_evidence_checked: bool,
    scoped_evidence_sha256: Option<&'a str>,
    linked_target_count: usize,
    direct_elf_symbol_count: usize,
    inlined_dwarf_subprogram_count: usize,
    uninstantiated_template_unit_count: usize,
    eliminated_unexamined_boundaries: &'a [String],
    remaining_tcb_boundaries: &'a [String],
    violations: &'a [PolicyViolation],
}

fn compute_certificate_fingerprint(cert: &BinaryDeploymentCertificate) -> Result<String, ExecError> {
    let payload = CertificateFingerprintPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        passed: cert.passed,
        unconditional_proved: cert.unconditional_proved,
        progress_discharged_by_safety: cert.progress_discharged_by_safety,
        manifest_sha256: &cert.manifest_sha256,
        target_arch: &cert.target_arch,
        compiler: &cert.compiler,
        build_profile: &cert.build_profile,
        build_flags: &cert.build_flags,
        build_flags_sha256: &cert.build_flags_sha256,
        platform: &cert.platform,
        binary: &cert.binary,
        can_link_passed: cert.can_link_passed,
        linked_libraries: &cert.linked_libraries,
        static_archives: &cert.static_archives,
        kernel_conformance: cert.kernel_conformance.as_ref(),
        scoped_evidence_checked: cert.scoped_evidence_checked,
        scoped_evidence_sha256: cert.scoped_evidence_sha256.as_deref(),
        linked_target_count: cert.linked_target_count,
        direct_elf_symbol_count: cert.direct_elf_symbol_count,
        inlined_dwarf_subprogram_count: cert.inlined_dwarf_subprogram_count,
        uninstantiated_template_unit_count: cert.uninstantiated_template_unit_count,
        eliminated_unexamined_boundaries: &cert.eliminated_unexamined_boundaries,
        remaining_tcb_boundaries: &cert.remaining_tcb_boundaries,
        violations: &cert.violations,
    };
    Ok(canonical_json_sha256(&payload)?)
}

/// Verify a sealed `BinaryDeploymentCertificate`'s SHA-256 fingerprint intactness.
pub fn verify_binary_deployment_certificate_fingerprint(cert: &BinaryDeploymentCertificate) -> bool {
    compute_certificate_fingerprint(cert)
        .map(|fp| fp == cert.certificate_fingerprint)
        .unwrap_or(false)
}

/// Re-verify a sealed `BinaryDeploymentCertificate` against a `DeploymentManifest` fail-closed.
///
/// Invalidates on any fingerprint tamper, modified compiler flag, changed AMI/kernel/library pin,
/// failed status, or non-zero `uninstantiated_template_unit_count`.
pub fn verify_binary_deployment_certificate(
    cert: &BinaryDeploymentCertificate,
    manifest: &DeploymentManifest,
) -> Result<(), ExecError> {
    if cert.schema_version != BINARY_DEPLOYMENT_CERTIFICATE_SCHEMA_VERSION
        || cert.kind != BINARY_DEPLOYMENT_CERTIFICATE_KIND
    {
        return Err(ExecError::Linkage(
            "invalid BinaryDeploymentCertificate schema_version or kind".to_string(),
        ));
    }
    if !verify_binary_deployment_certificate_fingerprint(cert) {
        return Err(ExecError::Linkage(
            "BinaryDeploymentCertificate SHA-256 fingerprint mismatch (tampered certificate)"
                .to_string(),
        ));
    }
    let expected_manifest_sha = deployment_manifest_digest(manifest)
        .map_err(|e| ExecError::Linkage(e.to_string()))?;
    if cert.manifest_sha256 != expected_manifest_sha {
        return Err(ExecError::Linkage(format!(
            "deployment manifest digest mismatch: certificate pins `{}`, manifest is `{expected_manifest_sha}`",
            cert.manifest_sha256
        )));
    }
    let expected_flags_sha = build_flags_digest(&manifest.build_flags)
        .map_err(|e| ExecError::Linkage(e.to_string()))?;
    if cert.build_flags_sha256 != expected_flags_sha || cert.build_flags != manifest.build_flags {
        return Err(ExecError::Linkage(
            "compiler build_flags drift invalidates BinaryDeploymentCertificate".to_string(),
        ));
    }
    if !cert.passed || !cert.can_link_passed || cert.uninstantiated_template_unit_count != 0 {
        return Err(ExecError::Linkage(format!(
            "certificate is not passing (passed={}, can_link={}, uninstantiated_template_unit={})",
            cert.passed, cert.can_link_passed, cert.uninstantiated_template_unit_count
        )));
    }
    Ok(())
}

fn compiler_comment_matches(comment: &str, compiler: &CompilerPin) -> bool {
    if !comment.contains(&compiler.version) {
        return false;
    }
    let lower_name = compiler.name.to_ascii_lowercase();
    let lower_comment = comment.to_ascii_lowercase();
    if lower_name.contains("clang") {
        lower_comment.contains("clang")
    } else if lower_name.contains("g++") || lower_name.contains("gcc") {
        lower_comment.contains("gcc")
    } else {
        true
    }
}

/// Audit a real linked ELF64 executable against a `DeploymentManifest`, optional
/// scoped/M2 evidence JSON, and optional WS-2 `KernelConformanceReceipt` JSON.
///
/// Returns a sealed `BinaryDeploymentCertificate`. Policy/integrity failures set
/// `cert.passed = false` and populate `cert.violations` fail-closed. Structural I/O
/// or malformed manifest/ELF errors return `Err(ExecError)`.
pub fn verify_linked_binary_deployment(
    opts: &BinaryDeploymentVerifyOptions,
) -> Result<BinaryDeploymentCertificate, ExecError> {
    let (manifest, manifest_summary) = load_deployment_manifest(&opts.manifest_path)
        .map_err(|e| ExecError::Linkage(e.to_string()))?;
    let manifest_dir = opts
        .manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."));

    let bin_bytes = read_regular_bytes(&opts.binary_path)?;
    let elf = inspect_linked_elf64_binary(&bin_bytes)?;

    let mut violations: Vec<PolicyViolation> = Vec::new();
    let expected_machine = expected_elf_machine(&manifest.target_arch)?;

    // 0. Resolve any external formal proof attestations declared in the manifest and
    // verify every `trust_status = "external-attested"` dependency against them fail-closed.
    let mut loaded_attestations: Vec<ExternalProofAttestation> = Vec::new();
    for att_ref in &manifest.external_attestation_files {
        let att_path = resolve_manifest_relative(manifest_dir, att_ref);
        match load_external_attestation(&att_path) {
            Ok((att, _)) => loaded_attestations.push(att),
            Err(err) => {
                if err.violations().is_empty() {
                    violations.push(PolicyViolation::new(
                        "external_attestation_load_error",
                        format!(
                            "failed to load external attestation `{}`: {err}",
                            att_path.display()
                        ),
                    ));
                } else {
                    violations.extend(err.violations().iter().cloned());
                }
            }
        }
    }
    for att in &manifest.external_attestations {
        if let Err(err) = validate_external_attestation(att) {
            violations.extend(err.violations().iter().cloned());
        }
    }
    if !loaded_attestations.is_empty() || !manifest.external_attestation_files.is_empty() {
        if let Err(err) =
            validate_deployment_manifest_with_attestations(&manifest, &loaded_attestations)
        {
            if err.violations().is_empty() {
                violations.push(PolicyViolation::new(
                    "external_attestation_validation_error",
                    err.to_string(),
                ));
            } else {
                violations.extend(err.violations().iter().cloned());
            }
        }
    }

    // 1. ELF64 machine, entry, and memory-protection hygiene.
    if elf.machine != expected_machine {
        violations.push(PolicyViolation::new(
            "elf_arch_mismatch",
            format!(
                "linked binary architecture `{}` (e_machine={}) does not match manifest target_arch `{}`",
                arch_name_for_machine(elf.machine),
                elf.machine,
                manifest.target_arch
            ),
        ));
    }
    if !elf.entry_in_executable_segment {
        violations.push(PolicyViolation::new(
            "invalid_entry_point",
            format!(
                "ELF64 entry point {:#x} is not mapped inside an executable PT_LOAD segment",
                elf.entry
            ),
        ));
    }
    if elf.has_wx_segment {
        violations.push(PolicyViolation::new(
            "wx_segment_forbidden",
            "linked binary contains forbidden writable+executable (W+X) PT_LOAD segment",
        ));
    }
    if !elf.has_nonexec_stack {
        violations.push(PolicyViolation::new(
            "executable_stack_forbidden",
            "linked binary lacks a non-executable PT_GNU_STACK segment",
        ));
    }
    if elf.defined_text_functions.is_empty() {
        violations.push(PolicyViolation::new(
            "empty_text_symbols",
            "linked binary contains zero defined STT_FUNC symbols in `.text`",
        ));
    }

    // 2. Compiler provenance (.comment) and recorded build flags (.debug_str).
    if !elf.elf_comments.is_empty()
        && !elf
            .elf_comments
            .iter()
            .any(|c| compiler_comment_matches(c, &manifest.compiler))
    {
        violations.push(PolicyViolation::new(
            "compiler_version_mismatch",
            format!(
                "ELF `.comment` entries {:?} do not match declared compiler `{} ({})`",
                elf.elf_comments, manifest.compiler.name, manifest.compiler.version
            ),
        ));
    }

    let mut recorded_build_flags_verified = false;
    if !elf.recorded_compiler_command_lines.is_empty() {
        let mut recorded_tokens: BTreeSet<String> = BTreeSet::new();
        for cmdline in &elf.recorded_compiler_command_lines {
            let tokens = split_command_line_tokens(cmdline);
            for (idx, tok) in tokens.iter().enumerate() {
                recorded_tokens.insert(tok.clone());
                // Clang `-grecord-command-line` splits joined short options like `-DNDEBUG`
                // into `-D NDEBUG` (and similarly `-U`, `-I`, `-L`, `-l`).
                if matches!(tok.as_str(), "-D" | "-U" | "-I" | "-L" | "-l") {
                    if let Some(next) = tokens.get(idx + 1) {
                        recorded_tokens.insert(format!("{tok}{next}"));
                    }
                }
            }
        }
        let mut all_flags_matched = true;
        for flag in &manifest.build_flags {
            if !recorded_tokens.contains(flag) {
                all_flags_matched = false;
                violations.push(PolicyViolation::new(
                    "compiler_flag_mismatch",
                    format!(
                        "declared build flag `{flag}` was not found in ELF DWARF recorded compiler command line"
                    ),
                ));
            }
        }
        recorded_build_flags_verified = all_flags_matched;
    }

    // 3. DT_NEEDED <-> manifest.linked_libraries verification + SHA-256 pinning.
    let dt_needed_set: BTreeSet<&str> = elf.dt_needed.iter().map(String::as_str).collect();
    let declared_sonames: BTreeSet<&str> = manifest
        .linked_libraries
        .iter()
        .map(|l| l.soname.as_str())
        .collect();

    for needed in &elf.dt_needed {
        if !declared_sonames.contains(needed.as_str()) {
            violations.push(
                PolicyViolation::new(
                    "undeclared_dt_needed",
                    format!(
                        "linked binary depends on undeclared DT_NEEDED shared library `{needed}`"
                    ),
                )
                .with_target(needed.clone()),
            );
        }
    }

    let mut audited_libraries = Vec::with_capacity(manifest.linked_libraries.len());
    let mut all_exported_dynsyms: BTreeSet<String> = BTreeSet::new();

    for pinned in &manifest.linked_libraries {
        let resolved_input = resolve_manifest_relative(manifest_dir, &pinned.path);
        let dt_needed_matched = dt_needed_set.contains(pinned.soname.as_str());
        match read_followed_regular_file(&resolved_input) {
            Ok((canonical, so_bytes)) => match inspect_shared_library_elf64(&so_bytes) {
                Ok(so_info) => {
                    let sha256_matched = so_info.elf_sha256 == pinned.elf_sha256;
                    if !sha256_matched {
                        violations.push(
                            PolicyViolation::new(
                                "library_sha256_mismatch",
                                format!(
                                    "pinned shared library `{}` (`{}`) SHA-256 mismatch: expected `{}`, got `{}`",
                                    pinned.soname,
                                    canonical.display(),
                                    pinned.elf_sha256,
                                    so_info.elf_sha256
                                ),
                            )
                            .with_target(pinned.soname.clone()),
                        );
                    }
                    if so_info.machine != expected_machine {
                        violations.push(
                            PolicyViolation::new(
                                "library_arch_mismatch",
                                format!(
                                    "pinned shared library `{}` architecture `{}` does not match manifest target_arch `{}`",
                                    pinned.soname,
                                    arch_name_for_machine(so_info.machine),
                                    manifest.target_arch
                                ),
                            )
                            .with_target(pinned.soname.clone()),
                        );
                    }
                    if let Some(ref actual_soname) = so_info.soname {
                        if actual_soname != &pinned.soname {
                            violations.push(
                                PolicyViolation::new(
                                    "library_soname_mismatch",
                                    format!(
                                        "pinned shared library `{}` has ELF DT_SONAME `{actual_soname}`",
                                        pinned.soname
                                    ),
                                )
                                .with_target(pinned.soname.clone()),
                            );
                        }
                    }
                    let exported_count = so_info.exported_dynsyms.len();
                    all_exported_dynsyms.extend(so_info.exported_dynsyms);
                    audited_libraries.push(AuditedDynamicLibrary {
                        soname: pinned.soname.clone(),
                        path: pinned.path.clone(),
                        resolved_path: Some(canonical.display().to_string()),
                        declared_sha256: pinned.elf_sha256.clone(),
                        actual_sha256: Some(so_info.elf_sha256),
                        sha256_matched,
                        dt_needed_matched,
                        elf_soname: so_info.soname,
                        trust_status: pinned.trust_status,
                        exported_symbol_count: exported_count,
                    });
                }
                Err(e) => {
                    violations.push(
                        PolicyViolation::new(
                            "invalid_library_elf",
                            format!(
                                "pinned shared library `{}` (`{}`) failed ELF64 inspection: {e}",
                                pinned.soname,
                                canonical.display()
                            ),
                        )
                        .with_target(pinned.soname.clone()),
                    );
                    audited_libraries.push(AuditedDynamicLibrary {
                        soname: pinned.soname.clone(),
                        path: pinned.path.clone(),
                        resolved_path: Some(canonical.display().to_string()),
                        declared_sha256: pinned.elf_sha256.clone(),
                        actual_sha256: Some(sha256_bytes(&so_bytes)),
                        sha256_matched: false,
                        dt_needed_matched,
                        elf_soname: None,
                        trust_status: pinned.trust_status,
                        exported_symbol_count: 0,
                    });
                }
            },
            Err(e) => {
                violations.push(
                    PolicyViolation::new(
                        "missing_pinned_library",
                        format!("pinned shared library `{}` could not be read: {e}", pinned.soname),
                    )
                    .with_target(pinned.soname.clone()),
                );
                audited_libraries.push(AuditedDynamicLibrary {
                    soname: pinned.soname.clone(),
                    path: pinned.path.clone(),
                    resolved_path: None,
                    declared_sha256: pinned.elf_sha256.clone(),
                    actual_sha256: None,
                    sha256_matched: false,
                    dt_needed_matched,
                    elf_soname: None,
                    trust_status: pinned.trust_status,
                    exported_symbol_count: 0,
                });
            }
        }
    }

    // Also include PT_INTERP dynamic loader exports (e.g., `_r_debug`, `__tls_get_addr`)
    // when checking dynamic symbol resolution for dynamically linked binaries.
    for interp in &elf.interpreters {
        if let Ok((_, interp_bytes)) = read_followed_regular_file(Path::new(interp)) {
            if let Ok(interp_info) = inspect_shared_library_elf64(&interp_bytes) {
                if interp_info.machine == expected_machine {
                    all_exported_dynsyms.extend(interp_info.exported_dynsyms);
                }
            }
        }
    }

    // 4. Optional pinned static archives (.a).
    let mut audited_archives = Vec::with_capacity(manifest.static_archives.len());
    for pinned in &manifest.static_archives {
        let resolved_input = resolve_manifest_relative(manifest_dir, &pinned.path);
        match read_followed_regular_file(&resolved_input) {
            Ok((canonical, bytes)) => {
                let actual = sha256_bytes(&bytes);
                let sha256_matched = actual == pinned.archive_sha256;
                if !bytes.starts_with(b"!<arch>\n") {
                    violations.push(
                        PolicyViolation::new(
                            "invalid_static_archive",
                            format!(
                                "pinned static archive `{}` (`{}`) is not a regular GNU ar archive",
                                pinned.name,
                                canonical.display()
                            ),
                        )
                        .with_target(pinned.name.clone()),
                    );
                }
                if !sha256_matched {
                    violations.push(
                        PolicyViolation::new(
                            "archive_sha256_mismatch",
                            format!(
                                "pinned static archive `{}` SHA-256 mismatch: expected `{}`, got `{actual}`",
                                pinned.name, pinned.archive_sha256
                            ),
                        )
                        .with_target(pinned.name.clone()),
                    );
                }
                audited_archives.push(AuditedStaticArchive {
                    name: pinned.name.clone(),
                    path: pinned.path.clone(),
                    resolved_path: Some(canonical.display().to_string()),
                    declared_sha256: pinned.archive_sha256.clone(),
                    actual_sha256: Some(actual),
                    sha256_matched,
                    trust_status: pinned.trust_status,
                });
            }
            Err(e) => {
                violations.push(
                    PolicyViolation::new(
                        "missing_pinned_archive",
                        format!("pinned static archive `{}` could not be read: {e}", pinned.name),
                    )
                    .with_target(pinned.name.clone()),
                );
                audited_archives.push(AuditedStaticArchive {
                    name: pinned.name.clone(),
                    path: pinned.path.clone(),
                    resolved_path: None,
                    declared_sha256: pinned.archive_sha256.clone(),
                    actual_sha256: None,
                    sha256_matched: false,
                    trust_status: pinned.trust_status,
                });
            }
        }
    }

    // 5. Whole-binary link closure (`CanLink`): zero unexpected undefined symbols.
    let mut can_link_ok = true;
    let is_static = elf.dt_needed.is_empty() && elf.interpreters.is_empty();
    if is_static {
        for sym in &elf.undefined_global_symtab_symbols {
            can_link_ok = false;
            violations.push(
                PolicyViolation::new(
                    "unresolved_static_symbol",
                    format!("static linked binary has unresolved global symbol `{sym}`"),
                )
                .with_target(sym.clone()),
            );
        }
    } else {
        for sym in &elf.undefined_global_dynamic_symbols {
            if !all_exported_dynsyms.contains(sym) {
                can_link_ok = false;
                violations.push(
                    PolicyViolation::new(
                        "unresolved_dynamic_symbol",
                        format!(
                            "linked binary imports undefined global symbol `{sym}` not exported by any pinned linked library"
                        ),
                    )
                    .with_target(sym.clone()),
                );
            }
        }
    }
    if elf.rela_text_count > 0 {
        can_link_ok = false;
        violations.push(PolicyViolation::new(
            "unresolved_text_relocations",
            format!(
                "linked executable still contains {} unresolved `.rela.text` relocation(s)",
                elf.rela_text_count
            ),
        ));
    }

    // 6. WS-2 Kernel Conformance Receipt verification.
    let effective_receipt_path = opts.kernel_receipt_path.clone().or_else(|| {
        manifest
            .platform
            .kernel_conformance_receipt
            .as_deref()
            .map(|p| resolve_manifest_relative(manifest_dir, p))
    });
    let mut verified_kernel_pin: Option<VerifiedKernelReceiptPin> = None;
    match effective_receipt_path {
        Some(ref receipt_path) => {
            match verify_manifest_kernel_conformance_receipt(&manifest, receipt_path) {
                Ok(pin) => verified_kernel_pin = Some(pin),
                Err(err) => {
                    if err.violations().is_empty() {
                        violations.push(PolicyViolation::new(
                            "kernel_receipt_error",
                            format!(
                                "failed to verify kernel conformance receipt `{}`: {err}",
                                receipt_path.display()
                            ),
                        ));
                    } else {
                        violations.extend(err.violations().iter().cloned());
                    }
                }
            }
        }
        None => {
            if manifest.platform.kernel_conformance_receipt_sha256.is_some() {
                violations.push(PolicyViolation::new(
                    "missing_kernel_receipt",
                    "manifest pins platform.kernel_conformance_receipt_sha256 but no receipt path was supplied",
                ));
            }
        }
    }

    // 7. Enforce `uninstantiated-template-unit == 0` across all linked targets.
    let mut scoped_evidence_checked = false;
    let mut scoped_evidence_sha256 = None;
    let mut linked_target_count = 0usize;
    let mut direct_elf_symbol_count = 0usize;
    let mut inlined_dwarf_subprogram_count = 0usize;
    let mut uninstantiated_template_unit_count = 0usize;

    if let Some(ref scoped_path) = opts.scoped_evidence_path {
        let scoped_bytes = read_regular_bytes(scoped_path)?;
        scoped_evidence_sha256 = Some(sha256_bytes(&scoped_bytes));
        let all_bindings = parse_scoped_linked_evidence(&scoped_bytes)?;
        let has_profile_scoped = all_bindings.iter().any(|b| b.profile_id.is_some());
        let selected: Vec<LinkedTargetBinding> = if has_profile_scoped {
            all_bindings
                .into_iter()
                .filter(|b| b.profile_id.as_deref() == Some(manifest.build_profile.as_str()))
                .collect()
        } else {
            all_bindings
        };

        if selected.is_empty() {
            violations.push(PolicyViolation::new(
                "empty_scoped_evidence_targets",
                format!(
                    "scoped evidence `{}` contains zero targets for build_profile `{}`",
                    scoped_path.display(),
                    manifest.build_profile
                ),
            ));
        } else {
            scoped_evidence_checked = true;
            linked_target_count = selected.len();
            for binding in &selected {
                match binding.symbol_binding_kind.as_deref() {
                    Some("direct-elf-symbol") => {
                        direct_elf_symbol_count += 1;
                        let valid_name = binding
                            .elf_symbol_name
                            .as_deref()
                            .filter(|s| !s.trim().is_empty());
                        let valid_sha = binding
                            .elf_symbol_sha256
                            .as_deref()
                            .is_some_and(is_valid_sha256_hex);
                        if valid_name.is_none() || !valid_sha {
                            violations.push(
                                PolicyViolation::new(
                                    "invalid_direct_elf_binding",
                                    format!(
                                        "target `{}` has direct-elf-symbol without valid elf_symbol_name + elf_symbol_sha256",
                                        binding.target_id
                                    ),
                                )
                                .with_target(binding.target_id.clone()),
                            );
                        } else if let Some(sym_name) = valid_name {
                            if !elf.defined_text_functions.contains_key(sym_name) {
                                violations.push(
                                    PolicyViolation::new(
                                        "missing_linked_elf_symbol",
                                        format!(
                                            "target `{}` binds to direct-elf-symbol `{sym_name}`, which is NOT defined in the linked binary's `.text`",
                                            binding.target_id
                                        ),
                                    )
                                    .with_target(binding.target_id.clone()),
                                );
                            }
                        }
                    }
                    Some("inlined-dwarf-subprogram") => {
                        inlined_dwarf_subprogram_count += 1;
                        if binding.elf_symbol_name.is_some() || binding.elf_symbol_sha256.is_some()
                        {
                            violations.push(
                                PolicyViolation::new(
                                    "fabricated_elf_symbol_for_inlined_target",
                                    format!(
                                        "inlined-dwarf-subprogram target `{}` must not fabricate elf_symbol_name or elf_symbol_sha256",
                                        binding.target_id
                                    ),
                                )
                                .with_target(binding.target_id.clone()),
                            );
                        }
                        if !elf.has_dwarf_debug_info {
                            violations.push(
                                PolicyViolation::new(
                                    "missing_dwarf_for_inlined_target",
                                    format!(
                                        "inlined-dwarf-subprogram target `{}` requires DWARF debug info in the linked binary",
                                        binding.target_id
                                    ),
                                )
                                .with_target(binding.target_id.clone()),
                            );
                        }
                    }
                    Some("uninstantiated-template-unit") => {
                        uninstantiated_template_unit_count += 1;
                        violations.push(
                            PolicyViolation::new(
                                "uninstantiated_template_unit_forbidden",
                                format!(
                                    "linked binary target `{}` is an uninstantiated-template-unit (must be 0 for whole-binary verification)",
                                    binding.target_id
                                ),
                            )
                            .with_target(binding.target_id.clone()),
                        );
                    }
                    other => {
                        violations.push(
                            PolicyViolation::new(
                                "missing_or_invalid_symbol_binding",
                                format!(
                                    "linked binary target `{}` has invalid/missing symbol_binding_kind {:?}",
                                    binding.target_id, other
                                ),
                            )
                            .with_target(binding.target_id.clone()),
                        );
                    }
                }
            }
        }
    } else {
        linked_target_count = elf.defined_text_functions.len();
        direct_elf_symbol_count = elf.defined_text_functions.len();
    }

    // 8. Remaining TCB boundaries & WS-0 honest `unconditional_proved`.
    let mut remaining_tcb_boundaries = Vec::new();
    remaining_tcb_boundaries.push(format!("kernel/linux-abi:{}", manifest.platform.kernel_release));
    for interp in &elf.interpreters {
        remaining_tcb_boundaries.push(format!("loader/pt-interp:{interp}"));
    }
    for lib in &manifest.linked_libraries {
        if lib.trust_status.remains_in_tcb() {
            remaining_tcb_boundaries.push(format!(
                "library/{}:{}",
                lib.trust_status.as_str(),
                lib.soname
            ));
        }
    }
    for arch in &manifest.static_archives {
        if arch.trust_status.remains_in_tcb() {
            remaining_tcb_boundaries.push(format!(
                "archive/{}:{}",
                arch.trust_status.as_str(),
                arch.name
            ));
        }
    }

    let passed = violations.is_empty();
    let can_link_passed = can_link_ok
        && violations.iter().all(|v| {
            !matches!(
                v.code.as_str(),
                "undeclared_dt_needed"
                    | "library_sha256_mismatch"
                    | "library_arch_mismatch"
                    | "library_soname_mismatch"
                    | "invalid_library_elf"
                    | "missing_pinned_library"
                    | "unresolved_static_symbol"
                    | "unresolved_dynamic_symbol"
                    | "unresolved_text_relocations"
            )
        });

    // Strictly honor WS-0: `unconditional_proved` remains `false` whenever any
    // pinned-tcb/external-attested library, loader, or Linux kernel boundary remains.
    let unconditional_proved = false;

    let eliminated_unexamined_boundaries = if passed {
        manifest.eliminated_unexamined_boundaries.clone()
    } else {
        Vec::new()
    };

    let binary_summary = AuditedBinarySummary {
        path: opts.binary_path.display().to_string(),
        sha256: elf.sha256,
        size: elf.size,
        elf_type: elf.elf_type,
        is_pie: elf.is_pie,
        machine: elf.machine,
        arch: arch_name_for_machine(elf.machine).to_string(),
        entry_in_executable_segment: elf.entry_in_executable_segment,
        has_nonexec_stack: elf.has_nonexec_stack,
        has_gnu_relro: elf.has_gnu_relro,
        has_wx_segment: elf.has_wx_segment,
        interpreters: elf.interpreters,
        dt_needed: elf.dt_needed,
        defined_text_function_count: elf.defined_text_functions.len(),
        rela_dyn_count: elf.rela_dyn_count,
        rela_plt_count: elf.rela_plt_count,
        rela_text_count: elf.rela_text_count,
        got_relative_count: elf.got_relative_count,
        plt_import_count: elf.plt_imports.len(),
        undefined_global_dynamic_symbol_count: elf.undefined_global_dynamic_symbols.len(),
        elf_comments: elf.elf_comments,
        recorded_build_flags_verified,
        has_dwarf_debug_info: elf.has_dwarf_debug_info,
    };

    let mut cert = BinaryDeploymentCertificate {
        schema_version: BINARY_DEPLOYMENT_CERTIFICATE_SCHEMA_VERSION,
        kind: BINARY_DEPLOYMENT_CERTIFICATE_KIND.to_string(),
        passed,
        unconditional_proved,
        progress_discharged_by_safety: false,
        manifest_sha256: manifest_summary.manifest_sha256,
        target_arch: manifest.target_arch,
        compiler: manifest.compiler,
        build_profile: manifest.build_profile,
        build_flags: manifest.build_flags,
        build_flags_sha256: manifest_summary.build_flags_sha256,
        platform: manifest.platform,
        binary: binary_summary,
        can_link_passed,
        linked_libraries: audited_libraries,
        static_archives: audited_archives,
        kernel_conformance: verified_kernel_pin,
        scoped_evidence_checked,
        scoped_evidence_sha256,
        linked_target_count,
        direct_elf_symbol_count,
        inlined_dwarf_subprogram_count,
        uninstantiated_template_unit_count,
        eliminated_unexamined_boundaries,
        remaining_tcb_boundaries,
        violations,
        certificate_fingerprint: String::new(),
    };
    cert.certificate_fingerprint = compute_certificate_fingerprint(&cert)?;
    Ok(cert)
}
