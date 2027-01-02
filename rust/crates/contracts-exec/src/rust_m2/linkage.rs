//! Rust M2 `.rlib` GNU `ar` archive inspection, static/runtime link verification,
//! loaded enum tag predicate binding, and ABI/composition boundary assumptions.
//!
//! Re-architects `cpp_contracts/rust_frontend/{rlib,static_link,runtime_link,linked_tag}.py`,
//! `cpp_contracts/verification/loaded_tag.py`, and
//! `cpp_contracts/executable/composition/{assumptions.json,boundaries.py,elf.py}`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, sha256_bytes, ProgressRecord, ProofStatus,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::target_x86_64::elf_obj::{
    parse_elf64_object_bytes, ElfObjectArtifact, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64,
    ET_DYN, ET_EXEC, EV_CURRENT, PF_X, PT_GNU_STACK, PT_LOAD,
};

const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_PHDR: u32 = 6;
const PT_GNU_EH_FRAME: u32 = 0x6474_e550;

const DYNAMIC_EXTERNAL_TAGS: &[i64] = &[
    1,
    12,
    13,
    15,
    25,
    26,
    29,
    32,
    0x7FFF_FFFD,
    0x7FFF_FFFF,
];

/// Canonical open obligations for a dynamically linked Linux Rust binary (`runtime_link.py::OPEN`).
pub const RUNTIME_OPEN_OBLIGATIONS: [(&str, &str); 5] = [
    (
        "entry",
        "Loader, startup objects, libc entry, Rust lang_start, TLS, unwind and process termination.",
    ),
    (
        "providers",
        "All static and dynamic providers, versions, interposition, relocations and ABI refinements.",
    ),
    (
        "allocation",
        "Rust global allocator shim, libc allocation and deallocation including exhaustion.",
    ),
    (
        "runtime",
        "Tokio task dispatch, timers, wake delivery, cancellation and OS I/O progress.",
    ),
    (
        "request",
        "Reachability, control flow and composition of the request with every linked dependency.",
    ),
];

/// Canonical premises for a loaded Rust enum predicate entry proof (`loaded_tag.py::PREMISES`).
pub const LOADED_TAG_PREMISES: [&str; 6] = [
    "Pinned rustc name resolution, standard matches! expansion, typed enum projection, layout and MIR serialization.",
    "Faithful rustc and linker inventories, observed function address and process readback.",
    "Correct scalar lowering, ELF parser, restricted instruction decoder, arithmetic, AnTT elaborator and kernels.",
    "Linux x86-64. Entry at the observed immutable RX mapping with no interference or signals.",
    "RDI points to a valid shared u16 enum outside the private red zone. AL carries the bool result.",
    "Valid return address, private stack and red zone, ordinary instruction and memory service.",
];

/// Embedded backend assumption inventory (`cpp_contracts/executable/composition/assumptions.json`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendAssumptionInventory {
    pub kind: String,
    pub upstream_revision: String,
    pub source: String,
    pub scope: String,
    pub trusted_components: Vec<String>,
    pub environment: Vec<String>,
    pub limits: Vec<String>,
    pub progress_premises: Vec<String>,
    pub foreign_boundary: String,
}

/// Return the pinned backend composition assumptions embedded directly as typed Rust data.
pub fn default_backend_assumptions() -> BackendAssumptionInventory {
    BackendAssumptionInventory {
        kind: "selected-backend-assumption-inventory".to_string(),
        upstream_revision: "3237c1496bb7566637d2bacf51c67d8c984d4e56".to_string(),
        source: "rattle/compiler/backend/refinement/DETAILS.md".to_string(),
        scope: "summary only; retained upstream source is the full statement".to_string(),
        trusted_components: vec![
            "Clang/extraction and source semantic bridges until separately checked".to_string(),
            "AnTT kernels and explicitly enabled native nat/list/char/string extensions"
                .to_string(),
            "Rattle MIR semantics, contract logic and theorem statements".to_string(),
            "x86-64/Linux model and its unproved correspondence to its tested Lean twin"
                .to_string(),
            "compiler/proof driver and exact build invocation/artifact capture".to_string(),
        ],
        environment: vec![
            "x86-64-v3 processor and Linux AVX support; extra AVX-512 requires its exact additional conditions".to_string(),
            "Linux behaves as version 6.18 intends; processor, hypervisor and kernel satisfy the model".to_string(),
            "identified executable bytes remain unchanged during execution; no uprobe".to_string(),
            "launch, memory mapping, file descriptor, signal, seccomp and vDSO conditions in the full upstream statement".to_string(),
            "program avoids the model's excluded process-memory, device and proc/sys interfaces".to_string(),
            "model's newly mapped memory condition and restart-input argument have explicitly unproved bridges".to_string(),
        ],
        limits: vec![
            "stack/table overflow may occur at any call and can satisfy the backend theorem".to_string(),
            "Linux may refuse memory and threads; resource bounds are totals over the run".to_string(),
            "fatal signals may kill the process; main's postcondition does not cover a killed process".to_string(),
            "system-call traces do not establish effects on the outside world".to_string(),
            "no time bound".to_string(),
        ],
        progress_premises: vec![
            "fair scheduling and no starvation".to_string(),
            "the exact required system calls eventually reply under the main/process claim".to_string(),
            "environment/world keeps the full model conditions; bounded safety is insufficient".to_string(),
        ],
        foreign_boundary: "ordinary C++ ABI, glibc, foreign objects and C++ unwinding are outside the selected closed-program theorem".to_string(),
    }
}

// ---------------------------------------------------------------------------
// 1. GNU `ar` `.rlib` Archive Parser (`rlib.py`)
// ---------------------------------------------------------------------------

/// One member inside a regular GNU `ar` `.rlib` archive.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RlibMember {
    pub name: String,
    pub offset: usize,
    pub end: usize,
    pub size: usize,
    pub sha256: String,
}

/// Parsed GNU `ar` `.rlib` archive index.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RlibArchiveIndex {
    pub archive_sha256: String,
    pub workspace_digest: String,
    pub members: BTreeMap<String, RlibMember>,
    pub object_members: Vec<String>,
}

/// Parse a regular GNU `ar` `.rlib` archive (`rlib.py::members`).
///
/// Rejects thin archives (`!<thin>\n`), malformed headers, invalid sizes,
/// missing `\n` odd-length padding, duplicate `//` string tables, slashes inside
/// member names, and duplicate member names.
pub fn parse_rlib_members(data: &[u8]) -> Result<BTreeMap<String, RlibMember>, ExecError> {
    let (members, _) = parse_rlib_members_with_name_offsets(data)?;
    Ok(members)
}

type RlibParseOutput = (BTreeMap<String, RlibMember>, BTreeMap<Vec<u8>, usize>);

fn parse_rlib_members_with_name_offsets(data: &[u8]) -> Result<RlibParseOutput, ExecError> {
    if !data.starts_with(b"!<arch>\n") {
        return Err(ExecError::Linkage(
            "expected an ordinary GNU ar rustc rlib (`!<arch>\\n`)".to_string(),
        ));
    }
    let mut pos = 8usize;
    let mut long_names: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let mut name_offsets: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
    let mut files: BTreeMap<String, RlibMember> = BTreeMap::new();

    while pos < data.len() {
        let header = data
            .get(pos..pos + 60)
            .ok_or_else(|| ExecError::Linkage("truncated rlib member header".to_string()))?;
        if &header[58..60] != b"`\n" {
            return Err(ExecError::Linkage(format!(
                "invalid rlib member header magic at offset {pos}"
            )));
        }
        let start = pos + 60;
        let len_str = std::str::from_utf8(&header[48..58])
            .map_err(|_| ExecError::Linkage("non-ASCII rlib member size".to_string()))?
            .trim();
        let length: usize = len_str
            .parse()
            .map_err(|_| ExecError::Linkage(format!("invalid rlib member length `{len_str}`")))?;
        let end = start
            .checked_add(length)
            .ok_or_else(|| ExecError::Linkage("rlib member length overflow".to_string()))?;
        let pad = length % 2;
        let next_pos = end
            .checked_add(pad)
            .ok_or_else(|| ExecError::Linkage("rlib member padding overflow".to_string()))?;
        if next_pos > data.len() {
            return Err(ExecError::Linkage(
                "rlib member extends past archive EOF".to_string(),
            ));
        }
        if pad == 1 && data[end] != b'\n' {
            return Err(ExecError::Linkage(
                "invalid rlib member odd-length padding byte (expected '\\n')".to_string(),
            ));
        }
        pos = next_pos;

        let raw_name = header[..16]
            .iter()
            .rposition(|&b| b != b' ')
            .map(|idx| &header[..=idx])
            .unwrap_or(&[]);

        if raw_name == b"/" {
            continue;
        }
        if raw_name == b"//" {
            if !long_names.is_empty() {
                return Err(ExecError::Linkage(
                    "duplicate rlib GNU string table (`//`)".to_string(),
                ));
            }
            let table = &data[start..end];
            let mut off = 0usize;
            while off < table.len() {
                if let Some(rel_end) = table[off..].windows(2).position(|w| w == b"/\n") {
                    let entry = &table[off..off + rel_end];
                    if !entry.is_empty() && !entry.contains(&b'/') && !entry.contains(&b'\n') {
                        long_names.insert(off, entry.to_vec());
                        name_offsets.insert(entry.to_vec(), start + off);
                    }
                    off += rel_end + 2;
                } else {
                    break;
                }
            }
            continue;
        }

        let resolved: Vec<u8> = if let Some(rest) = raw_name.strip_prefix(b"/") {
            let idx_str = std::str::from_utf8(rest)
                .map_err(|_| ExecError::Linkage("non-ASCII long-name offset".to_string()))?;
            let idx: usize = idx_str.parse().map_err(|_| {
                ExecError::Linkage(format!("invalid long-name offset `/{idx_str}`"))
            })?;
            long_names
                .get(&idx)
                .ok_or_else(|| {
                    ExecError::Linkage(format!("missing GNU long-name entry at offset {idx}"))
                })?
                .clone()
        } else if let Some(stripped) = raw_name.strip_suffix(b"/") {
            stripped.to_vec()
        } else {
            raw_name.to_vec()
        };

        if !resolved.is_ascii() {
            return Err(ExecError::Linkage(
                "non-ASCII rlib member filename".to_string(),
            ));
        }
        let key = String::from_utf8(resolved)
            .map_err(|_| ExecError::Linkage("invalid UTF-8 rlib member filename".to_string()))?;
        if key.is_empty() || key.contains('/') || files.contains_key(&key) {
            return Err(ExecError::Linkage(format!(
                "unsupported or duplicate rlib member `{key}`"
            )));
        }
        files.insert(
            key.clone(),
            RlibMember {
                name: key,
                offset: start,
                end,
                size: length,
                sha256: sha256_bytes(&data[start..end]),
            },
        );
    }

    Ok((files, name_offsets))
}

/// Compute rustc workspace-stable archive digest (`rlib.py::workspace_archive_digest`),
/// normalizing only paired 7-char per-build CGU suffixes between `//` and `lib.rmeta-link`.
pub fn workspace_archive_digest(data: &[u8]) -> Result<String, ExecError> {
    let (files, name_offsets) = parse_rlib_members_with_name_offsets(data)?;
    Ok(
        normalized_archive_digest(data, &files, &name_offsets)
            .unwrap_or_else(|| sha256_bytes(data)),
    )
}

// None means normalization does not apply and the raw digest should be used.
fn normalized_archive_digest(
    data: &[u8],
    files: &BTreeMap<String, RlibMember>,
    name_offsets: &BTreeMap<Vec<u8>, usize>,
) -> Option<String> {
    let rmeta = files.get("lib.rmeta-link")?;
    let cgu_re = Regex::new(r"^[A-Za-z0-9_]+-[0-9a-f]{16}\.[a-z0-9]{25}\.([a-z0-9]{7})\.rcgu\.o$")
        .expect("valid regex");

    let mut edits = Vec::new();
    let mut suffixes = BTreeSet::new();

    for (raw_name, &name_pos) in name_offsets {
        let Ok(name_str) = std::str::from_utf8(raw_name) else {
            continue;
        };
        let Some(caps) = cgu_re.captures(name_str) else {
            continue;
        };
        if !files.contains_key(name_str) || raw_name.len() > 127 {
            continue;
        }
        let m = caps.get(1).expect("capture group 1");
        let mut needle = Vec::with_capacity(1 + raw_name.len());
        needle.push(raw_name.len() as u8);
        needle.extend_from_slice(raw_name);
        let rmeta_slice = &data[rmeta.offset..rmeta.end];
        let matches: Vec<usize> = rmeta_slice
            .windows(needle.len())
            .enumerate()
            .filter_map(|(idx, w)| (w == needle.as_slice()).then_some(idx))
            .collect();
        if matches.len() != 1 {
            continue;
        }
        suffixes.insert(m.as_str().to_string());
        edits.push(name_pos + m.start());
        edits.push(rmeta.offset + matches[0] + 1 + m.start());
    }

    if suffixes.len() != 1 {
        return None;
    }
    let mut normalized = data.to_vec();
    for off in edits {
        if off + 7 <= normalized.len() {
            normalized[off..off + 7].copy_from_slice(b"_______");
        }
    }
    Some(sha256_bytes(&normalized))
}

/// Inspect a full `.rlib` archive and index all members & `.o` objects.
pub fn inspect_rlib_archive(data: &[u8]) -> Result<RlibArchiveIndex, ExecError> {
    let (members, name_offsets) = parse_rlib_members_with_name_offsets(data)?;
    let object_members: Vec<String> = members
        .keys()
        .filter(|k| k.ends_with(".o"))
        .cloned()
        .collect();
    let archive_sha256 = sha256_bytes(data);
    let workspace_digest = normalized_archive_digest(data, &members, &name_offsets)
        .unwrap_or_else(|| archive_sha256.clone());
    Ok(RlibArchiveIndex {
        archive_sha256,
        workspace_digest,
        members,
        object_members,
    })
}

/// Extract and parse a specific `.o` ELF64 relocatable object member from an `.rlib` archive.
pub fn extract_rlib_object_member(
    archive_bytes: &[u8],
    member_name: &str,
) -> Result<(RlibMember, ElfObjectArtifact), ExecError> {
    let members = parse_rlib_members(archive_bytes)?;
    let member = members.get(member_name).cloned().ok_or_else(|| {
        ExecError::Linkage(format!("rlib archive missing member `{member_name}`"))
    })?;
    let obj = parse_elf64_object_bytes(&archive_bytes[member.offset..member.end], member_name)?;
    Ok((member, obj))
}

// ---------------------------------------------------------------------------
// 2. ELF64 Executable Envelope & Section/Symbol/Reloc Tables (`composition/elf.py` + `runtime_link.py`)
// ---------------------------------------------------------------------------

fn rd_u16(data: &[u8], off: usize) -> Result<u16, ExecError> {
    let s = data
        .get(off..off + 2)
        .ok_or_else(|| ExecError::Linkage(format!("truncated u16 at {off:#x}")))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(data: &[u8], off: usize) -> Result<u32, ExecError> {
    let s = data
        .get(off..off + 4)
        .ok_or_else(|| ExecError::Linkage(format!("truncated u32 at {off:#x}")))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn rd_i32(data: &[u8], off: usize) -> Result<i32, ExecError> {
    Ok(rd_u32(data, off)? as i32)
}

fn rd_u64(data: &[u8], off: usize) -> Result<u64, ExecError> {
    let s = data
        .get(off..off + 8)
        .ok_or_else(|| ExecError::Linkage(format!("truncated u64 at {off:#x}")))?;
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

/// ELF64 program header segment observation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Elf64Segment {
    pub index: usize,
    pub p_type: u32,
    pub flags: u32,
    pub offset: u64,
    pub virtual_address: u64,
    pub file_size: u64,
    pub memory_size: u64,
    pub alignment: u64,
}

/// ELF64 dynamic table entry `(d_tag, d_val)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Elf64DynamicEntry {
    pub tag: i64,
    pub value: u64,
}

/// Static ELF64 envelope observations (`composition/elf.py::inspect_elf`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Elf64Envelope {
    pub sha256: String,
    pub size: usize,
    pub file_type: u16,
    pub entry: u64,
    pub segments: Vec<Elf64Segment>,
    pub interpreters: Vec<String>,
    pub dynamic_tags: Vec<i64>,
    pub entry_in_executable_segment: bool,
    pub has_dynamic_dependencies: bool,
    pub has_eh_frame: bool,
    pub has_gnu_stack: bool,
    pub executable_stack: bool,
    pub correspondence: ProofStatus,
}

/// Inspect a Linux x86-64 ELF64 `ET_EXEC`/`ET_DYN` binary without executing it.
pub fn inspect_elf64_envelope(data: &[u8]) -> Result<Elf64Envelope, ExecError> {
    if data.len() < 64 || &data[..4] != ELF_MAGIC {
        return Err(ExecError::Linkage("not an ELF64 file".to_string()));
    }
    if data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB || data[6] != EV_CURRENT {
        return Err(ExecError::Linkage(
            "only ELF64 little-endian version 1 is supported".to_string(),
        ));
    }
    let file_type = rd_u16(data, 16)?;
    let machine = rd_u16(data, 18)?;
    let version = rd_u32(data, 20)?;
    let entry = rd_u64(data, 24)?;
    let phoff = rd_u64(data, 32)? as usize;
    let ehsize = rd_u16(data, 52)?;
    let phsize = rd_u16(data, 54)? as usize;
    let phnum = rd_u16(data, 56)? as usize;

    if machine != EM_X86_64 || version != 1 || ehsize != 64 || !matches!(file_type, ET_EXEC | ET_DYN)
    {
        return Err(ExecError::Linkage(
            "not a supported x86-64 ELF64 executable envelope".to_string(),
        ));
    }
    if phnum == 0xFFFF || phsize != 56 || phnum == 0 || phoff < 64 {
        return Err(ExecError::Linkage(
            "invalid ELF64 program-header table".to_string(),
        ));
    }
    let ph_end = phoff
        .checked_add(phsize * phnum)
        .ok_or_else(|| ExecError::Linkage("program header table overflow".to_string()))?;
    if ph_end > data.len() {
        return Err(ExecError::Linkage(
            "ELF64 program header table exceeds file".to_string(),
        ));
    }

    let mut segments = Vec::with_capacity(phnum);
    let mut interpreters = Vec::new();
    let mut dynamic_tag_set = BTreeSet::new();

    for idx in 0..phnum {
        let base = phoff + idx * phsize;
        let p_type = rd_u32(data, base)?;
        let flags = rd_u32(data, base + 4)?;
        let offset = rd_u64(data, base + 8)?;
        let virtual_address = rd_u64(data, base + 16)?;
        let file_size = rd_u64(data, base + 32)?;
        let memory_size = rd_u64(data, base + 40)?;
        let alignment = rd_u64(data, base + 48)?;

        let seg_end = (offset as usize)
            .checked_add(file_size as usize)
            .ok_or_else(|| ExecError::Linkage("ELF segment offset overflow".to_string()))?;
        if seg_end > data.len() {
            return Err(ExecError::Linkage("ELF segment exceeds file".to_string()));
        }
        if p_type == PT_LOAD {
            if file_size > memory_size {
                return Err(ExecError::Linkage(
                    "PT_LOAD file_size > memory_size".to_string(),
                ));
            }
            if alignment > 1
                && (!alignment.is_power_of_two()
                    || virtual_address.wrapping_sub(offset) % alignment != 0)
            {
                return Err(ExecError::Linkage(
                    "invalid PT_LOAD alignment or offset congruence".to_string(),
                ));
            }
        }
        if p_type == PT_INTERP {
            let raw = &data[offset as usize..seg_end];
            if raw.is_empty() || *raw.last().unwrap() != 0 || raw[..raw.len() - 1].contains(&0) {
                return Err(ExecError::Linkage(
                    "invalid PT_INTERP string".to_string(),
                ));
            }
            let interp = std::str::from_utf8(&raw[..raw.len() - 1])
                .map_err(|_| ExecError::Linkage("non-UTF-8 PT_INTERP".to_string()))?;
            interpreters.push(interp.to_string());
        }
        if p_type == PT_DYNAMIC {
            if file_size % 16 != 0 {
                return Err(ExecError::Linkage(
                    "invalid PT_DYNAMIC table size".to_string(),
                ));
            }
            let mut terminated = false;
            for at in (offset as usize..seg_end).step_by(16) {
                let tag = rd_i64(data, at)?;
                if tag == 0 {
                    terminated = true;
                    break;
                }
                dynamic_tag_set.insert(tag);
            }
            if !terminated {
                return Err(ExecError::Linkage(
                    "unterminated PT_DYNAMIC table".to_string(),
                ));
            }
        }

        segments.push(Elf64Segment {
            index: idx,
            p_type,
            flags,
            offset,
            virtual_address,
            file_size,
            memory_size,
            alignment,
        });
    }

    let entry_in_executable_segment = segments.iter().any(|s| {
        s.p_type == PT_LOAD
            && (s.flags & PF_X) != 0
            && entry >= s.virtual_address
            && entry < s.virtual_address.saturating_add(s.memory_size)
    });
    let dynamic_tags: Vec<i64> = dynamic_tag_set.into_iter().collect();
    let has_dynamic_dependencies = !interpreters.is_empty()
        || dynamic_tags
            .iter()
            .any(|t| DYNAMIC_EXTERNAL_TAGS.contains(t));
    let has_eh_frame = segments.iter().any(|s| s.p_type == PT_GNU_EH_FRAME);
    let has_gnu_stack = segments.iter().any(|s| s.p_type == PT_GNU_STACK);
    let executable_stack = segments
        .iter()
        .any(|s| s.p_type == PT_GNU_STACK && (s.flags & PF_X) != 0);

    Ok(Elf64Envelope {
        sha256: sha256_bytes(data),
        size: data.len(),
        file_type,
        entry,
        segments,
        interpreters,
        dynamic_tags,
        entry_in_executable_segment,
        has_dynamic_dependencies,
        has_eh_frame,
        has_gnu_stack,
        executable_stack,
        correspondence: ProofStatus::Unproved,
    })
}

/// Parsed `.text` symbol table and relocation tables for a linked ELF64 image (`runtime_link.py::_table`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedElfTables {
    pub text_addr: u64,
    pub text_offset: usize,
    pub text_size: usize,
    /// `.text` symbols: `name -> (vaddr, size)`.
    pub text_symbols: BTreeMap<String, (u64, u64)>,
    /// `.rela.text`: `place -> (r_type, sym_name, sym_shndx, sym_value, addend)`.
    pub text_relocs: BTreeMap<u64, (u32, String, u16, u64, i64)>,
    /// `.rela.dyn` `R_X86_64_RELATIVE` GOT slots: `place -> addend`.
    pub got_relative: BTreeMap<u64, i64>,
    /// `.plt` stub addresses by imported dynamic symbol name.
    pub plt_stubs: BTreeMap<String, u64>,
}

/// Extract `.text` symbols, `.rela.text`, `.rela.dyn` relative slots, and `.plt` stubs from a linked ELF64 image.
pub fn parse_linked_elf_tables(data: &[u8]) -> Result<LinkedElfTables, ExecError> {
    parse_linked_with_owners(data, &BTreeMap::new())
}

/// Internal linkage has no process-wide name uniqueness. Require the
/// selected STB_LOCAL function to follow the matching STT_FILE marker.
pub(crate) fn parse_linked_with_owners(
    data: &[u8],
    owners: &BTreeMap<&str, &str>,
) -> Result<LinkedElfTables, ExecError> {
    if data.len() < 64 || &data[..4] != ELF_MAGIC {
        return Err(ExecError::Linkage("not an ELF64 binary".to_string()));
    }
    let shoff = rd_u64(data, 40)? as usize;
    let shsize = rd_u16(data, 58)? as usize;
    let shnum = rd_u16(data, 60)? as usize;
    let shstrndx = rd_u16(data, 62)? as usize;
    if shsize != 64
        || shstrndx == 0
        || shstrndx >= shnum
        || shoff.checked_add(shsize * shnum).is_none_or(|n| n > data.len())
    {
        return Err(ExecError::Linkage(
            "invalid ELF64 section header table".to_string(),
        ));
    }

    #[derive(Clone, Copy)]
    struct Sh {
        name_off: usize,
        sh_addr: u64,
        sh_offset: usize,
        sh_size: usize,
        sh_link: usize,
        sh_info: usize,
    }

    let mut hdrs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff + i * 64;
        let name_off = rd_u32(data, base)? as usize;
        let sh_addr = rd_u64(data, base + 16)?;
        let sh_offset = rd_u64(data, base + 24)? as usize;
        // SHT_NOBITS (e.g. the sanitizer runtime's large .bss) consumes
        // memory but has no file payload. Never slice the file by its
        // virtual size. Keep only the file-backed extent in this parser.
        let sh_size = if rd_u32(data, base + 4)? == 8 {
            0
        } else {
            rd_u64(data, base + 32)? as usize
        };
        let sh_link = rd_u32(data, base + 40)? as usize;
        let sh_info = rd_u32(data, base + 44)? as usize;
        if sh_offset.checked_add(sh_size).is_none_or(|e| e > data.len()) {
            return Err(ExecError::Linkage("truncated ELF section".to_string()));
        }
        hdrs.push(Sh {
            name_off,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
        });
    }

    let shstr_sec = hdrs[shstrndx];
    let shstr = &data[shstr_sec.sh_offset..shstr_sec.sh_offset + shstr_sec.sh_size];
    let mut by_name: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, h) in hdrs.iter().enumerate() {
        let name = rd_cstr(shstr, h.name_off)?;
        if by_name.insert(name.clone(), idx).is_some() {
            return Err(ExecError::Linkage(format!(
                "ambiguous duplicate ELF section `{name}`"
            )));
        }
    }

    let text_idx = *by_name
        .get(".text")
        .ok_or_else(|| ExecError::Linkage("missing `.text` section".to_string()))?;
    let symtab_idx = *by_name
        .get(".symtab")
        .ok_or_else(|| ExecError::Linkage("missing `.symtab` section".to_string()))?;
    let text_hdr = hdrs[text_idx];
    let sym_hdr = hdrs[symtab_idx];
    let str_hdr = hdrs
        .get(sym_hdr.sh_link)
        .ok_or_else(|| ExecError::Linkage("invalid `.symtab` sh_link".to_string()))?;
    let strtab = &data[str_hdr.sh_offset..str_hdr.sh_offset + str_hdr.sh_size];

    let mut syms = Vec::new();
    let mut text_symbols = BTreeMap::new();
    const STT_FILE: u8 = 4;
    const SHN_ABS: u16 = 0xfff1;
    const STT_FUNC: u8 = 2;
    let mut ambiguous = BTreeSet::new();
    let mut file = String::new();
    let mut files = BTreeMap::new();
    let mut matched = BTreeSet::new();
    if !sym_hdr.sh_size.is_multiple_of(24) {
        return Err(ExecError::Linkage("partial symbol table entry".into()));
    }
    for off in (sym_hdr.sh_offset..sym_hdr.sh_offset + sym_hdr.sh_size).step_by(24) {
        let n_off = rd_u32(data, off)? as usize;
        let shndx = rd_u16(data, off + 6)?;
        let value = rd_u64(data, off + 8)?;
        let size = rd_u64(data, off + 16)?;
        let name = rd_cstr(strtab, n_off)?;
        let info = data[off + 4];
        if !owners.is_empty() && info & 15 == STT_FILE {
            file.clear();
            if info == STT_FILE && shndx == SHN_ABS {
                file.clone_from(&name);
                *files.entry(name.clone()).or_insert(0usize) += 1;
            }
        }
        if let Some(&expected) = owners.get(name.as_str()) {
            // A zero high nibble in st_info denotes STB_LOCAL.
            if info != STT_FUNC
                || shndx as usize != text_idx
                || file != expected
                || !matched.insert(name.clone())
            {
                return Err(ExecError::Linkage(format!("wrong or ambiguous file for local function {name}")));
            }
        }
        if shndx as usize == text_idx && !name.is_empty()
            && text_symbols.insert(name.clone(), (value, size)).is_some()
        {
            ambiguous.insert(name.clone());
        }
        syms.push((name, shndx, value, size));
    }

    if matched.len() != owners.len() || owners.values().any(|f| files.get(*f) != Some(&1)) {
        return Err(ExecError::Linkage("missing or ambiguous local function owner".into()));
    }
    // Other input files may legitimately reuse local names. A checked
    // function or relocation must never silently pick the last occurrence.
    for name in ambiguous {
        text_symbols.remove(&name);
    }
    let mut text_relocs = BTreeMap::new();
    if let Some(&rela_idx) = by_name.get(".rela.text") {
        let rel_hdr = hdrs[rela_idx];
        if rel_hdr.sh_link != symtab_idx || rel_hdr.sh_info != text_idx {
            return Err(ExecError::Linkage(
                "`.rela.text` sh_link/sh_info mismatch".to_string(),
            ));
        }
        for off in (rel_hdr.sh_offset..rel_hdr.sh_offset + rel_hdr.sh_size).step_by(24) {
            let place = rd_u64(data, off)?;
            let info = rd_u64(data, off + 8)?;
            let addend = rd_i64(data, off + 16)?;
            let sym_idx = (info >> 32) as usize;
            let kind = (info & 0xffff_ffff) as u32;
            let (sname, shndx, svalue, _) = syms.get(sym_idx).ok_or_else(|| {
                ExecError::Linkage("`.rela.text` symbol index out of range".to_string())
            })?;
            if text_relocs.insert(place, (kind, sname.clone(), *shndx, *svalue, addend)).is_some() {
                return Err(ExecError::Linkage(format!("duplicate text relocation at {place:#x}")));
            }
        }
    }

    let mut got_relative = BTreeMap::new();
    if let Some(&rela_dyn_idx) = by_name.get(".rela.dyn") {
        let rel_hdr = hdrs[rela_dyn_idx];
        let mut slots = BTreeSet::new();
        for off in (rel_hdr.sh_offset..rel_hdr.sh_offset + rel_hdr.sh_size).step_by(24) {
            let place = rd_u64(data, off)?;
            if !slots.insert(place) {
                return Err(ExecError::Linkage(format!("duplicate dynamic relocation at {place:#x}")));
            }
            let info = rd_u64(data, off + 8)?;
            let addend = rd_i64(data, off + 16)?;
            if info == 8 {
                got_relative.insert(place, addend);
            }
        }
    }

    let mut plt_stubs = BTreeMap::new();
    if let (Some(&dynstr_idx), Some(&dynsym_idx), Some(&rela_plt_idx), Some(&plt_idx)) = (
        by_name.get(".dynstr"),
        by_name.get(".dynsym"),
        by_name.get(".rela.plt"),
        by_name.get(".plt"),
    ) {
        let dynstr_h = hdrs[dynstr_idx];
        let dynstr = &data[dynstr_h.sh_offset..dynstr_h.sh_offset + dynstr_h.sh_size];
        let dynsym_h = hdrs[dynsym_idx];
        let mut dynsyms = Vec::new();
        for off in (dynsym_h.sh_offset..dynsym_h.sh_offset + dynsym_h.sh_size).step_by(24) {
            let n_off = rd_u32(data, off)? as usize;
            dynsyms.push(rd_cstr(dynstr, n_off)?);
        }
        let rela_plt_h = hdrs[rela_plt_idx];
        let mut jumps = BTreeMap::new();
        for off in (rela_plt_h.sh_offset..rela_plt_h.sh_offset + rela_plt_h.sh_size).step_by(24) {
            let place = rd_u64(data, off)?;
            let info = rd_u64(data, off + 8)?;
            let addend = rd_i64(data, off + 16)?;
            if (info & 0xffff_ffff) == 7 && addend == 0 {
                let sidx = (info >> 32) as usize;
                if let Some(sname) = dynsyms.get(sidx) {
                    jumps.insert(place, sname.clone());
                }
            }
        }
        let plt_h = hdrs[plt_idx];
        for off in (16..plt_h.sh_size).step_by(16) {
            let file_pos = plt_h.sh_offset + off;
            if file_pos + 6 > data.len() {
                break;
            }
            if &data[file_pos..file_pos + 2] != b"\xff\x25" {
                return Err(ExecError::Linkage(
                    "unexpected `.plt` stub instruction".to_string(),
                ));
            }
            let disp = rd_i32(data, file_pos + 2)? as i64;
            let addr = plt_h.sh_addr + off as u64;
            let target = (addr as i64 + 6 + disp) as u64;
            if let Some(sname) = jumps.get(&target) {
                plt_stubs.insert(sname.clone(), addr);
            }
        }
    }

    Ok(LinkedElfTables {
        text_addr: text_hdr.sh_addr,
        text_offset: text_hdr.sh_offset,
        text_size: text_hdr.sh_size,
        text_symbols,
        text_relocs,
        got_relative,
        plt_stubs,
    })
}

// ---------------------------------------------------------------------------
// 3. Static-Link One-Request Client Verification (`static_link.py`)
// ---------------------------------------------------------------------------

/// Exchange frame specification for static-link verification (`static_link.py::_frames`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticLinkExchange {
    pub request: Vec<u8>,
    pub prefix: Vec<u8>,
    pub error: Vec<u8>,
}

/// Decoded `_start` startup parameters from a static client (`static_link.py::_start`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticStartupSummary {
    pub cancel_exit_code: u32,
    pub error_exit_code: u32,
    pub response_width: usize,
    pub request_count: usize,
    pub stack_frame_bytes: usize,
}

/// Verified static-link relocation patch reference.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticRelocReference {
    pub place: u64,
    pub target: u64,
    pub kind: u32,
    pub addend: i64,
    pub encoded_disp: u32,
}

/// Sealed static-link verification receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticLinkReceipt {
    pub symbol: String,
    pub executable_sha256: String,
    pub entry_vaddr: u64,
    pub provider_vaddr: u64,
    pub startup: StaticStartupSummary,
    pub references: Vec<StaticRelocReference>,
    pub executable_outcome: ProofStatus,
}

/// Decode and validate the exact 109-byte `_start` startup CFG (`static_link.py::_start`).
pub fn verify_static_startup_code(
    code: &[u8],
    request_size: usize,
    success_size: usize,
) -> Result<StaticStartupSummary, ExecError> {
    if code.len() != 109 {
        return Err(ExecError::Linkage(format!(
            "unexpected static `_start` extent: {} bytes (expected 109)",
            code.len()
        )));
    }
    let expect = |off: usize, hex_bytes: &str| -> Result<(), ExecError> {
        let want = hex::decode(hex_bytes).expect("valid hex literal");
        if code.get(off..off + want.len()) != Some(want.as_slice()) {
            return Err(ExecError::Linkage(format!(
                "unexpected startup instruction at offset {off}"
            )));
        }
        Ok(())
    };
    expect(0, "b801000000bf01000000488d35")?;
    expect(17, "ba")?;
    let count = rd_u32(code, 18)? as usize;
    if count != request_size {
        return Err(ExecError::Linkage(format!(
            "wrong startup request length: {count} != {request_size}"
        )));
    }
    expect(22, "0f054883ec4031c031ff4889e6ba400000000f05")?;
    expect(42, "bf")?;
    let cancel = rd_u32(code, 43)?;
    expect(47, "4885c07432bf")?;
    let error = rd_u32(code, 53)?;
    expect(57, "4883f8")?;
    let width = code[60] as usize;
    expect(61, "7527488b7c24")?;
    let word_off = code[67] as usize;
    if word_off == 0 || word_off + 8 != width || width > 64 || width != success_size {
        return Err(ExecError::Linkage(
            "invalid response word offset or width in static startup".to_string(),
        ));
    }
    expect(68, "480fcfe8")?;
    expect(76, "48890424b801000000bf010000004889e6ba080000000f0531ff")?;
    expect(102, "b83c0000000f05")?;
    Ok(StaticStartupSummary {
        cancel_exit_code: cancel,
        error_exit_code: error,
        response_width: width,
        request_count: count,
        stack_frame_bytes: 64,
    })
}

/// Validate exchange frames (`static_link.py::_frames`).
pub fn validate_static_exchange(exchange: &StaticLinkExchange) -> Result<usize, ExecError> {
    let width = exchange.prefix.len() + 8;
    if exchange.request.is_empty()
        || exchange.request.len() > 128
        || width <= 8
        || width > 64
        || exchange.error.is_empty()
        || exchange.error.len() > 64
        || exchange.error.len() == width
    {
        return Err(ExecError::Linkage(
            "ambiguous or oversized static peer exchange frame".to_string(),
        ));
    }
    Ok(width)
}

/// Verify a static-linked `ET_EXEC` one-request Linux client image (`static_link.py::_image`).
pub fn verify_static_link_image(
    elf_bytes: &[u8],
    provider_symbol: &str,
    exchange: &StaticLinkExchange,
    provider_bytes: &[u8],
) -> Result<StaticLinkReceipt, ExecError> {
    let width = validate_static_exchange(exchange)?;
    let env = inspect_elf64_envelope(elf_bytes)?;
    if env.file_type != ET_EXEC
        || !env.entry_in_executable_segment
        || !env.interpreters.is_empty()
        || !env.dynamic_tags.is_empty()
    {
        return Err(ExecError::Linkage(
            "unexpected static loader or dynamic tags".to_string(),
        ));
    }
    if env.segments.len() != 4 {
        return Err(ExecError::Linkage(format!(
            "expected 4 static segments, got {}",
            env.segments.len()
        )));
    }
    let seg_sigs: Vec<(u32, u32)> = env.segments.iter().map(|s| (s.p_type, s.flags)).collect();
    if seg_sigs != vec![(PT_PHDR, 4), (PT_LOAD, 4), (PT_LOAD, 5), (PT_GNU_STACK, 6)] {
        return Err(ExecError::Linkage(
            "unexpected static segment types or permissions".to_string(),
        ));
    }
    let tables = parse_linked_elf_tables(elf_bytes)?;
    let (start_addr, start_len) = tables
        .text_symbols
        .get("_start")
        .copied()
        .ok_or_else(|| ExecError::Linkage("missing `_start` symbol".to_string()))?;
    let (prov_addr, prov_len) = tables
        .text_symbols
        .get(provider_symbol)
        .copied()
        .ok_or_else(|| {
            ExecError::Linkage(format!("missing provider symbol `{provider_symbol}`"))
        })?;
    if start_addr != env.entry || start_len != 109 || prov_addr != env.entry + 112 || prov_len as usize != provider_bytes.len() {
        return Err(ExecError::Linkage(
            "wrong static entry or provider placement".to_string(),
        ));
    }
    let text_slice = &elf_bytes[tables.text_offset..tables.text_offset + tables.text_size];
    if text_slice.len() < 112 + provider_bytes.len()
        || &text_slice[109..112] != b"\xcc\xcc\xcc"
        || &text_slice[112..112 + provider_bytes.len()] != provider_bytes
    {
        return Err(ExecError::Linkage(
            "changed loaded provider bytes or INT3 padding".to_string(),
        ));
    }
    let startup = verify_static_startup_code(&text_slice[..109], exchange.request.len(), width)?;

    let mut references = Vec::new();
    for (&place, &(kind, ref sym_name, _, target_addr, addend)) in &tables.text_relocs {
        let offset = (place - env.entry) as usize;
        let encoded = rd_u32(text_slice, offset)?;
        let disp = encoded as i32 as i64;
        let computed = (place as i64 + disp - addend) as u64;
        if computed != target_addr {
            return Err(ExecError::Linkage(format!(
                "relocation displacement mismatch for `{sym_name}` at {place:#x}"
            )));
        }
        references.push(StaticRelocReference {
            place,
            target: target_addr,
            kind,
            addend,
            encoded_disp: encoded,
        });
    }

    Ok(StaticLinkReceipt {
        symbol: provider_symbol.to_string(),
        executable_sha256: env.sha256,
        entry_vaddr: env.entry,
        provider_vaddr: prov_addr,
        startup,
        references,
        executable_outcome: ProofStatus::Conditional,
    })
}

// ---------------------------------------------------------------------------
// 4. Runtime-Link Dynamic Inventory & Loaded Enum Tag Predicate (`runtime_link.py`, `linked_tag.py`, `loaded_tag.py`)
// ---------------------------------------------------------------------------

/// Build profile for loaded enum tag predicate decoding (`linked_tag.py::decode`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LoadedTagProfile {
    Dev,
    Release,
}

/// Decoded x86-64 enum tag predicate semantics.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "profile", rename_all = "lowercase")]
pub enum DecodedTagPredicate {
    Dev {
        bias: u16,
        threshold: u16,
        true_result: u8,
        false_result: u8,
        antt_expression: String,
    },
    Release {
        mask: u16,
        expected: u16,
        antt_expression: String,
    },
}

impl DecodedTagPredicate {
    /// Evaluate the decoded machine predicate on a concrete 16-bit enum discriminant.
    pub fn evaluate(&self, tag: u16) -> bool {
        match self {
            Self::Dev {
                bias,
                threshold,
                true_result,
                false_result,
                ..
            } => {
                let shifted = tag.wrapping_add(*bias);
                let bit = if shifted < *threshold {
                    *true_result
                } else {
                    *false_result
                };
                (bit & 1) == 1
            }
            Self::Release { mask, expected, .. } => (tag & *mask) == *expected,
        }
    }

    pub fn antt_expression(&self) -> &str {
        match self {
            Self::Dev {
                antt_expression, ..
            }
            | Self::Release {
                antt_expression, ..
            } => antt_expression,
        }
    }
}

/// Decode a closed Linux x86-64 enum tag predicate's exact machine bytes (`linked_tag.py::decode`).
pub fn decode_loaded_tag_predicate(
    code: &[u8],
    profile: LoadedTagProfile,
) -> Result<DecodedTagPredicate, ExecError> {
    if code.len() < 3 || &code[..3] != b"\x0f\xb7\x07" {
        return Err(ExecError::Linkage(
            "expected `movzwl (%rdi), %eax` (`0f b7 07`) prefix".to_string(),
        ));
    }
    match profile {
        LoadedTagProfile::Dev => {
            if code.len() != 33
                || &code[3..5] != b"\x83\xc0"
                || &code[6..9] != b"\x66\x83\xe8"
                || &code[10..18] != b"\x72\x09\xeb\x00\xc6\x44\x24\xff"
                || &code[19..25] != b"\xeb\x05\xc6\x44\x24\xff"
                || &code[26..] != b"\x8a\x44\x24\xff\x24\x01\xc3"
            {
                return Err(ExecError::Linkage(
                    "unsupported dev enum predicate machine CFG".to_string(),
                ));
            }
            let bias = (code[5] as i8 as i32).rem_euclid(65536) as u16;
            let threshold = (code[9] as i8 as i32).rem_euclid(65536) as u16;
            let false_result = code[18] & 1;
            let true_result = code[25] & 1;
            let antt_expression = format!(
                "cond (ltb ((tag + {bias}) % 65536) {threshold}) {true_result} {false_result}"
            );
            Ok(DecodedTagPredicate::Dev {
                bias,
                threshold,
                true_result,
                false_result,
                antt_expression,
            })
        }
        LoadedTagProfile::Release => {
            if code.len() != 14
                || &code[3..5] != b"\x83\xe0"
                || &code[6..9] != b"\x66\x83\xf8"
                || &code[10..] != b"\x0f\x94\xc0\xc3"
            {
                return Err(ExecError::Linkage(
                    "unsupported release enum predicate machine CFG".to_string(),
                ));
            }
            let mask = (code[5] as i8 as i32).rem_euclid(65536) as u16;
            let expected = (code[9] as i8 as i32).rem_euclid(65536) as u16;
            let antt_expression = format!("cond (eqb (bit_and tag {mask}) {expected}) 1 0");
            Ok(DecodedTagPredicate::Release {
                mask,
                expected,
                antt_expression,
            })
        }
    }
}

/// Runtime placement of a single verified provider symbol inside a dynamically linked binary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeLinkPlacement {
    pub symbol: String,
    pub address: u64,
    pub length: usize,
    pub file_offset: usize,
    pub code_hex: String,
    pub patch_count: usize,
}

/// Sealed dynamic runtime-link inventory receipt (`runtime_link.py::observe`).
///
/// NEVER promotes a dynamically linked executable beyond `ProofStatus::Unproved`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RuntimeLinkInventoryReceipt {
    pub kind: String,
    pub executable_outcome: ProofStatus,
    pub executable_sha256: String,
    pub interpreter: String,
    pub open_obligations: BTreeMap<String, String>,
    pub placements: BTreeMap<String, RuntimeLinkPlacement>,
    pub runtime_providers: BTreeMap<String, String>,
    pub loaded_libraries: BTreeMap<String, String>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RuntimeLinkInventoryReceiptWire {
    kind: String,
    executable_outcome: ProofStatus,
    executable_sha256: String,
    interpreter: String,
    open_obligations: BTreeMap<String, String>,
    placements: BTreeMap<String, RuntimeLinkPlacement>,
    runtime_providers: BTreeMap<String, String>,
    loaded_libraries: BTreeMap<String, String>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for RuntimeLinkInventoryReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RuntimeLinkInventoryReceiptWire::deserialize(deserializer)?;
        if raw.executable_outcome != ProofStatus::Unproved {
            return Err(serde::de::Error::custom(
                "RuntimeLinkInventoryReceipt must keep executable_outcome=unproved (never whole-program proved)",
            ));
        }
        Ok(Self {
            kind: raw.kind,
            executable_outcome: raw.executable_outcome,
            executable_sha256: raw.executable_sha256,
            interpreter: raw.interpreter,
            open_obligations: raw.open_obligations,
            placements: raw.placements,
            runtime_providers: raw.runtime_providers,
            loaded_libraries: raw.loaded_libraries,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl RuntimeLinkInventoryReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            executable_outcome: ProofStatus,
            executable_sha256: &'a str,
            interpreter: &'a str,
            kind: &'a str,
            loaded_libraries: &'a BTreeMap<String, String>,
            open_obligations: &'a BTreeMap<String, String>,
            placements: &'a BTreeMap<String, RuntimeLinkPlacement>,
            runtime_providers: &'a BTreeMap<String, String>,
        }
        Ok(canonical_json_sha256(&Seal {
            executable_outcome: self.executable_outcome,
            executable_sha256: &self.executable_sha256,
            interpreter: &self.interpreter,
            kind: &self.kind,
            loaded_libraries: &self.loaded_libraries,
            open_obligations: &self.open_obligations,
            placements: &self.placements,
            runtime_providers: &self.runtime_providers,
        })?)
    }
}

/// Verify a loaded dynamic ELF64 binary and extract exact RX file-offset placements for
/// selected provider symbols, enforcing `LD_DEBUG=bindings` provider coverage.
pub fn verify_runtime_link_inventory(
    elf_bytes: &[u8],
    selected_providers: &BTreeMap<String, (String, Vec<u8>)>,
    ld_bindings_text: &str,
    loaded_libraries: BTreeMap<String, String>,
) -> Result<RuntimeLinkInventoryReceipt, ExecError> {
    let env = inspect_elf64_envelope(elf_bytes)?;
    if env.file_type != ET_DYN
        || env.interpreters != vec!["/lib64/ld-linux-x86-64.so.2".to_string()]
        || !env.entry_in_executable_segment
        || env.executable_stack
        || !env.has_eh_frame
    {
        return Err(ExecError::Linkage(
            "unexpected dynamic ELF image (requires ET_DYN, ld-linux-x86-64.so.2, NX stack, EH frame)"
                .to_string(),
        ));
    }

    let tables = parse_linked_elf_tables(elf_bytes)?;
    let mut placements = BTreeMap::new();
    for (role, (symbol, expected_bytes)) in selected_providers {
        let &(vaddr, sym_len) = tables.text_symbols.get(symbol).ok_or_else(|| {
            ExecError::Linkage(format!("linked image missing selected symbol `{symbol}`"))
        })?;
        if sym_len as usize != expected_bytes.len() {
            return Err(ExecError::Linkage(format!(
                "linked symbol `{symbol}` length {} != expected {}",
                sym_len,
                expected_bytes.len()
            )));
        }
        let seg = env
            .segments
            .iter()
            .find(|s| {
                s.p_type == PT_LOAD
                    && vaddr >= s.virtual_address
                    && vaddr < s.virtual_address.saturating_add(s.memory_size)
            })
            .ok_or_else(|| {
                ExecError::Linkage(format!("symbol `{symbol}` not mapped in any PT_LOAD segment"))
            })?;
        if seg.flags != 5 {
            return Err(ExecError::Linkage(format!(
                "symbol `{symbol}` segment flags {} != RX (5)",
                seg.flags
            )));
        }
        let pos_in_seg = (vaddr - seg.virtual_address) as usize;
        if pos_in_seg + expected_bytes.len() > seg.file_size as usize {
            return Err(ExecError::Linkage(format!(
                "symbol `{symbol}` exceeds PT_LOAD file_size"
            )));
        }
        let file_offset = seg.offset as usize + pos_in_seg;
        let actual_bytes = &elf_bytes[file_offset..file_offset + expected_bytes.len()];
        if actual_bytes != expected_bytes.as_slice() {
            return Err(ExecError::Linkage(format!(
                "loaded machine bytes for `{symbol}` differ from archive object"
            )));
        }
        let patch_count = tables
            .text_relocs
            .keys()
            .filter(|&&p| p >= vaddr && p < vaddr + sym_len)
            .count();
        placements.insert(
            role.clone(),
            RuntimeLinkPlacement {
                symbol: symbol.clone(),
                address: vaddr,
                length: expected_bytes.len(),
                file_offset,
                code_hex: hex::encode(actual_bytes),
                patch_count,
            },
        );
    }

    // Parse LD_DEBUG=bindings lines
    let bind_re = Regex::new(
        r"binding file \./session \[0\] to (\S+) \[0\]: normal symbol `([^']+)'(?: \[(\S+)\])?",
    )
    .expect("valid regex");
    let mut runtime_providers = BTreeMap::new();
    for cap in bind_re.captures_iter(ld_bindings_text) {
        let lib_path = cap[1].to_string();
        let sym = cap[2].to_string();
        let ver = cap.get(3).map(|m| m.as_str()).unwrap_or("");
        if !ver.is_empty() {
            runtime_providers.insert(sym, format!("{lib_path}@{ver}"));
        }
    }
    for req_sym in [
        "malloc",
        "free",
        "calloc",
        "realloc",
        "__libc_start_main",
        "_Unwind_Resume",
    ] {
        let expected_lib = if req_sym == "_Unwind_Resume" {
            "libgcc_s.so.1"
        } else {
            "libc.so.6"
        };
        let prov = runtime_providers.get(req_sym).ok_or_else(|| {
            ExecError::Linkage(format!(
                "missing versioned runtime provider for `{req_sym}` in LD_DEBUG=bindings"
            ))
        })?;
        let lib_part = prov.split('@').next().unwrap_or("");
        if !lib_part.ends_with(expected_lib) {
            return Err(ExecError::Linkage(format!(
                "wrong runtime provider `{lib_part}` for `{req_sym}` (expected `{expected_lib}`)"
            )));
        }
    }

    let open_obligations: BTreeMap<String, String> = RUNTIME_OPEN_OBLIGATIONS
        .iter()
        .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
        .collect();

    let mut receipt = RuntimeLinkInventoryReceipt {
        kind: "rust-dynamic-inventory".to_string(),
        executable_outcome: ProofStatus::Unproved,
        executable_sha256: env.sha256,
        interpreter: "/lib64/ld-linux-x86-64.so.2".to_string(),
        open_obligations,
        placements,
        runtime_providers,
        loaded_libraries,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}

/// Input specifying a closed Rust enum tag predicate to verify at its loaded entry (`loaded_tag.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoadedTagEntryInput {
    pub profile: LoadedTagProfile,
    pub definition_id: String,
    pub instance_id: String,
    pub qualified_name: String,
    pub symbol: String,
    pub enum_name: String,
    pub source_snippet: String,
    pub source_sha256: String,
    /// Map of `variant_name -> discriminant (u16)`. Must contain 1..=64 unique discriminants.
    pub variants: BTreeMap<String, u16>,
    /// Observed readback line `serial <file_offset> <code_hex>`.
    pub observed_readback: String,
}

/// Sealed loaded-entry verification receipt (`loaded_tag.py`).
///
/// Strictly keeps `entry_outcome == Conditional` and `executable_outcome == Unproved` —
/// proving a single loaded entry NEVER promotes the whole executable!
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LoadedTagReceipt {
    pub kind: String,
    pub profile: LoadedTagProfile,
    pub definition_id: String,
    pub instance_id: String,
    pub symbol: String,
    pub executable_sha256: String,
    pub file_offset: usize,
    pub vaddr: u64,
    pub code_hex: String,
    pub decoded: DecodedTagPredicate,
    pub checked_variants: Vec<u16>,
    pub accepted_variants: Vec<u16>,
    pub entry_outcome: ProofStatus,
    pub executable_outcome: ProofStatus,
    pub progress: ProgressRecord,
    pub premises: Vec<String>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LoadedTagReceiptWire {
    kind: String,
    profile: LoadedTagProfile,
    definition_id: String,
    instance_id: String,
    symbol: String,
    executable_sha256: String,
    file_offset: usize,
    vaddr: u64,
    code_hex: String,
    decoded: DecodedTagPredicate,
    checked_variants: Vec<u16>,
    accepted_variants: Vec<u16>,
    entry_outcome: ProofStatus,
    executable_outcome: ProofStatus,
    progress: ProgressRecord,
    premises: Vec<String>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for LoadedTagReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = LoadedTagReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.executable_outcome != ProofStatus::Unproved {
            return Err(serde::de::Error::custom(
                "LoadedTagReceipt cannot promote a single loaded entry to whole-executable proof (executable_outcome must remain unproved)",
            ));
        }
        if raw.entry_outcome == ProofStatus::Proved {
            return Err(serde::de::Error::custom(
                "LoadedTagReceipt entry_outcome is conditional on loader/ABI premises, never unconditional proved",
            ));
        }
        Ok(Self {
            kind: raw.kind,
            profile: raw.profile,
            definition_id: raw.definition_id,
            instance_id: raw.instance_id,
            symbol: raw.symbol,
            executable_sha256: raw.executable_sha256,
            file_offset: raw.file_offset,
            vaddr: raw.vaddr,
            code_hex: raw.code_hex,
            decoded: raw.decoded,
            checked_variants: raw.checked_variants,
            accepted_variants: raw.accepted_variants,
            entry_outcome: raw.entry_outcome,
            executable_outcome: raw.executable_outcome,
            progress: raw.progress,
            premises: raw.premises,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl LoadedTagReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            accepted_variants: &'a [u16],
            checked_variants: &'a [u16],
            code_hex: &'a str,
            decoded: &'a DecodedTagPredicate,
            definition_id: &'a str,
            entry_outcome: ProofStatus,
            executable_outcome: ProofStatus,
            executable_sha256: &'a str,
            file_offset: usize,
            instance_id: &'a str,
            kind: &'a str,
            premises: &'a [String],
            profile: LoadedTagProfile,
            progress: &'a ProgressRecord,
            symbol: &'a str,
            vaddr: u64,
        }
        Ok(canonical_json_sha256(&Seal {
            accepted_variants: &self.accepted_variants,
            checked_variants: &self.checked_variants,
            code_hex: &self.code_hex,
            decoded: &self.decoded,
            definition_id: &self.definition_id,
            entry_outcome: self.entry_outcome,
            executable_outcome: self.executable_outcome,
            executable_sha256: &self.executable_sha256,
            file_offset: self.file_offset,
            instance_id: &self.instance_id,
            kind: &self.kind,
            premises: &self.premises,
            profile: self.profile,
            progress: &self.progress,
            symbol: &self.symbol,
            vaddr: self.vaddr,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.kind != "loaded-rust-predicate"
            || self.executable_outcome != ProofStatus::Unproved
            || self.entry_outcome != ProofStatus::Conditional
        {
            return Err(ExecError::ReceiptIntegrity(
                "LoadedTagReceipt kind or outcome invariant violated".to_string(),
            ));
        }
        self.progress.validate()?;
        if !is_valid_sha256_hex(&self.receipt_sha256)
            || self.compute_sha256()? != self.receipt_sha256
        {
            return Err(ExecError::ReceiptIntegrity(
                "LoadedTagReceipt SHA-256 mismatch".to_string(),
            ));
        }
        Ok(())
    }
}

/// Verify a closed Rust `matches!(self, E::A | E::B)` enum predicate against its loaded
/// ELF64 placement and observed process readback (`linked_tag.py` + `loaded_tag.py`).
pub fn verify_loaded_tag_entry(
    input: &LoadedTagEntryInput,
    runtime: &RuntimeLinkInventoryReceipt,
    role_key: &str,
) -> Result<LoadedTagReceipt, ExecError> {
    if sha256_bytes(input.source_snippet.as_bytes()) != input.source_sha256 {
        return Err(ExecError::Linkage(
            "enum predicate source snippet SHA-256 mismatch".to_string(),
        ));
    }
    let fn_short = input
        .qualified_name
        .rsplit("::")
        .next()
        .unwrap_or(&input.qualified_name);
    let src_re = Regex::new(
        r"^pub fn (\w+)\(&self\) -> bool \{\s*matches!\(self, (\w+)::(\w+) \| (\w+)::(\w+)\)\s*\}$",
    )
    .expect("valid regex");
    let caps = src_re.captures(input.source_snippet.trim()).ok_or_else(|| {
        ExecError::Linkage("unsupported enum predicate source syntax".to_string())
    })?;
    if &caps[1] != fn_short || caps[2] != input.enum_name || caps[4] != input.enum_name {
        return Err(ExecError::Linkage(
            "enum predicate source function or enum name mismatch".to_string(),
        ));
    }
    if input.variants.is_empty() || input.variants.len() > 64 {
        return Err(ExecError::Linkage(
            "invalid fieldless enum variant count (must be 1..=64)".to_string(),
        ));
    }
    let unique_tags: BTreeSet<u16> = input.variants.values().copied().collect();
    if unique_tags.len() != input.variants.len() {
        return Err(ExecError::Linkage(
            "duplicate u16 enum variant discriminants".to_string(),
        ));
    }
    let acc1 = *input.variants.get(&caps[3]).ok_or_else(|| {
        ExecError::Linkage(format!("unknown enum variant `{}`", &caps[3]))
    })?;
    let acc2 = *input.variants.get(&caps[5]).ok_or_else(|| {
        ExecError::Linkage(format!("unknown enum variant `{}`", &caps[5]))
    })?;

    let placement = runtime.placements.get(role_key).ok_or_else(|| {
        ExecError::Linkage(format!(
            "runtime inventory missing placement role `{role_key}`"
        ))
    })?;
    if placement.symbol != input.symbol || placement.patch_count != 0 {
        return Err(ExecError::Linkage(
            "loaded enum predicate symbol mismatch or unexpected relocations".to_string(),
        ));
    }
    let expected_readback = format!("serial {} {}", placement.file_offset, placement.code_hex);
    if input.observed_readback.trim() != expected_readback {
        return Err(ExecError::Linkage(format!(
            "process readback mismatch: expected `{expected_readback}`, got `{}`",
            input.observed_readback.trim()
        )));
    }
    let code = hex::decode(&placement.code_hex)
        .map_err(|_| ExecError::Linkage("invalid code hex in runtime placement".to_string()))?;
    let decoded = decode_loaded_tag_predicate(&code, input.profile)?;

    // Exhaustive finite verification over every legal enum discriminant
    for &tag in &unique_tags {
        let expected_bool = tag == acc1 || tag == acc2;
        let machine_bool = decoded.evaluate(tag);
        if expected_bool != machine_bool {
            return Err(ExecError::Linkage(format!(
                "loaded machine predicate disagrees with source on variant tag {tag}: source={expected_bool}, machine={machine_bool}"
            )));
        }
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "Loaded entry safety refinement never discharges scheduler/process liveness".to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = LoadedTagReceipt {
        kind: "loaded-rust-predicate".to_string(),
        profile: input.profile,
        definition_id: input.definition_id.clone(),
        instance_id: input.instance_id.clone(),
        symbol: input.symbol.clone(),
        executable_sha256: runtime.executable_sha256.clone(),
        file_offset: placement.file_offset,
        vaddr: placement.address,
        code_hex: placement.code_hex.clone(),
        decoded,
        checked_variants: unique_tags.into_iter().collect(),
        accepted_variants: vec![acc1, acc2],
        entry_outcome: ProofStatus::Conditional,
        executable_outcome: ProofStatus::Unproved,
        progress,
        premises: LOADED_TAG_PREMISES.iter().map(|s| (*s).to_string()).collect(),
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}

// ---------------------------------------------------------------------------
// 5. ABI & 4-Category Composition Boundary Validator (`composition/boundaries.py`)
// ---------------------------------------------------------------------------

/// ABI type passing class.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum AbiClass {
    Integer,
    Sse,
    Memory,
    Void,
}

/// Explicit ABI-classified parameter or return type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbiType {
    pub name: String,
    pub abi_class: AbiClass,
    pub size_bytes: usize,
    pub align_bytes: usize,
}

impl AbiType {
    pub fn validate(&self) -> Result<(), ExecError> {
        if self.name.trim().is_empty() {
            return Err(ExecError::Linkage("AbiType name must be non-empty".to_string()));
        }
        if self.abi_class == AbiClass::Void {
            if self.size_bytes != 0 || self.align_bytes != 0 {
                return Err(ExecError::Linkage("void AbiType must have size=0, align=0".to_string()));
            }
            return Ok(());
        }
        if self.size_bytes == 0
            || !self.align_bytes.is_power_of_two()
            || !self.size_bytes.is_multiple_of(self.align_bytes)
        {
            return Err(ExecError::Linkage(format!(
                "invalid AbiType `{}` size/align ({}/{})",
                self.name, self.size_bytes, self.align_bytes
            )));
        }
        if matches!(self.abi_class, AbiClass::Integer | AbiClass::Sse) && self.size_bytes > 16 {
            return Err(ExecError::Linkage(
                "integer/sse ABI class cannot exceed 16 bytes; use memory class".to_string(),
            ));
        }
        Ok(())
    }

    pub fn u64_type() -> Self {
        Self {
            name: "u64".to_string(),
            abi_class: AbiClass::Integer,
            size_bytes: 8,
            align_bytes: 8,
        }
    }

    pub fn ptr_type() -> Self {
        Self {
            name: "ptr".to_string(),
            abi_class: AbiClass::Integer,
            size_bytes: 8,
            align_bytes: 8,
        }
    }

    pub fn void_type() -> Self {
        Self {
            name: "void".to_string(),
            abi_class: AbiClass::Void,
            size_bytes: 0,
            align_bytes: 0,
        }
    }
}

/// Target calling-convention ABI profile (`composition/boundaries.py::AbiProfile`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbiProfile {
    pub profile_name: String,
    pub target: String,
    pub endianness: String,
    pub word_bits: u8,
    pub pointer_size_bytes: usize,
    pub calling_convention: String,
    pub int_arg_registers: Vec<String>,
    pub fp_arg_registers: Vec<String>,
    pub int_return_registers: Vec<String>,
    pub fp_return_registers: Vec<String>,
    pub callee_saved_registers: Vec<String>,
    pub caller_saved_registers: Vec<String>,
    pub stack_alignment_bytes: usize,
    pub entry_stack_mod_alignment: usize,
    pub red_zone_bytes: usize,
}

impl AbiProfile {
    pub fn linux_x86_64_sysv() -> Self {
        Self {
            profile_name: "linux-x86_64-sysv".to_string(),
            target: "x86_64-linux".to_string(),
            endianness: "little".to_string(),
            word_bits: 64,
            pointer_size_bytes: 8,
            calling_convention: "sysv-amd64".to_string(),
            int_arg_registers: ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            fp_arg_registers: ["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            int_return_registers: vec!["rax".to_string(), "rdx".to_string()],
            fp_return_registers: vec!["xmm0".to_string(), "xmm1".to_string()],
            callee_saved_registers: ["rbx", "rbp", "r12", "r13", "r14", "r15"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            caller_saved_registers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            stack_alignment_bytes: 16,
            entry_stack_mod_alignment: 8,
            red_zone_bytes: 128,
        }
    }

    pub fn validate_sysv(&self) -> Result<(), ExecError> {
        let canonical = Self::linux_x86_64_sysv();
        if self.target != canonical.target
            || self.endianness != "little"
            || self.word_bits != 64
            || self.pointer_size_bytes != 8
            || self.calling_convention != "sysv-amd64"
            || self.int_arg_registers != canonical.int_arg_registers
            || self.fp_arg_registers != canonical.fp_arg_registers
            || self.int_return_registers != canonical.int_return_registers
            || self.fp_return_registers != canonical.fp_return_registers
            || self.callee_saved_registers != canonical.callee_saved_registers
            || self.stack_alignment_bytes != 16
            || self.entry_stack_mod_alignment != 8
            || !matches!(self.red_zone_bytes, 0 | 128)
        {
            return Err(ExecError::Linkage(
                "Linux x86-64 System V AMD64 ABI violation".to_string(),
            ));
        }
        Ok(())
    }

    pub fn fingerprint(&self) -> Result<String, ExecError> {
        Ok(canonical_json_sha256(self)?)
    }
}

/// Typed function call signature for ABI lowering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallSignature {
    pub parameters: Vec<AbiType>,
    pub return_type: AbiType,
    pub variadic: bool,
    pub noexcept: bool,
}

/// Lowered parameter passing location.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "passing", rename_all = "snake_case")]
pub enum LoweredParamLocation {
    Registers {
        index: usize,
        type_name: String,
        registers: Vec<String>,
    },
    Stack {
        index: usize,
        type_name: String,
        stack_offset_from_entry_rsp: usize,
        stack_size_bytes: usize,
    },
}

/// Lowered return value passing location.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "passing", rename_all = "snake_case")]
pub enum LoweredReturnLocation {
    Void,
    Registers {
        registers: Vec<String>,
    },
    HiddenSret {
        sret_arg_register: String,
        return_register: String,
        size_bytes: usize,
        align_bytes: usize,
    },
}

/// Exact register/stack call lowering result (`boundaries.py::lower_call_signature`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoweredCallSignature {
    pub abi_fingerprint: String,
    pub parameters: Vec<LoweredParamLocation>,
    pub return_location: LoweredReturnLocation,
    pub stack_arg_bytes: usize,
    pub call_site_alignment_pad: usize,
    pub sse_register_args_used: usize,
    pub requires_al_sse_count: bool,
}

/// Lower a `CallSignature` into exact registers and stack slots under `abi`.
pub fn lower_call_signature(
    sig: &CallSignature,
    abi: &AbiProfile,
) -> Result<LoweredCallSignature, ExecError> {
    sig.return_type.validate()?;
    for p in &sig.parameters {
        if p.abi_class == AbiClass::Void {
            return Err(ExecError::Linkage(
                "CallSignature parameters cannot contain void".to_string(),
            ));
        }
        p.validate()?;
    }

    let mut int_idx = 0usize;
    let mut fp_idx = 0usize;
    let mut stack_off = abi.entry_stack_mod_alignment;

    let return_location = match sig.return_type.abi_class {
        AbiClass::Void => LoweredReturnLocation::Void,
        AbiClass::Memory => {
            if abi.int_arg_registers.is_empty() || abi.int_return_registers.is_empty() {
                return Err(ExecError::Linkage(
                    "ABI lacks integer registers for hidden sret".to_string(),
                ));
            }
            int_idx = 1;
            LoweredReturnLocation::HiddenSret {
                sret_arg_register: abi.int_arg_registers[0].clone(),
                return_register: abi.int_return_registers[0].clone(),
                size_bytes: sig.return_type.size_bytes,
                align_bytes: sig.return_type.align_bytes,
            }
        }
        AbiClass::Integer => {
            let slots = sig.return_type.size_bytes.div_ceil(8);
            if slots > abi.int_return_registers.len() {
                return Err(ExecError::Linkage(
                    "ABI lacks integer return registers".to_string(),
                ));
            }
            LoweredReturnLocation::Registers {
                registers: abi.int_return_registers[..slots].to_vec(),
            }
        }
        AbiClass::Sse => {
            let slots = sig.return_type.size_bytes.div_ceil(8);
            if slots > abi.fp_return_registers.len() {
                return Err(ExecError::Linkage(
                    "ABI lacks FP return registers".to_string(),
                ));
            }
            LoweredReturnLocation::Registers {
                registers: abi.fp_return_registers[..slots].to_vec(),
            }
        }
    };

    let mut parameters = Vec::with_capacity(sig.parameters.len());
    for (idx, param) in sig.parameters.iter().enumerate() {
        match param.abi_class {
            AbiClass::Integer => {
                let slots = param.size_bytes.div_ceil(8);
                if int_idx + slots <= abi.int_arg_registers.len() {
                    parameters.push(LoweredParamLocation::Registers {
                        index: idx,
                        type_name: param.name.clone(),
                        registers: abi.int_arg_registers[int_idx..int_idx + slots].to_vec(),
                    });
                    int_idx += slots;
                    continue;
                }
            }
            AbiClass::Sse => {
                let slots = param.size_bytes.div_ceil(8);
                if fp_idx + slots <= abi.fp_arg_registers.len() {
                    parameters.push(LoweredParamLocation::Registers {
                        index: idx,
                        type_name: param.name.clone(),
                        registers: abi.fp_arg_registers[fp_idx..fp_idx + slots].to_vec(),
                    });
                    fp_idx += slots;
                    continue;
                }
            }
            AbiClass::Memory | AbiClass::Void => {}
        }
        let slot_align = param.align_bytes.max(8);
        let rel = stack_off - abi.entry_stack_mod_alignment;
        let aligned_rel = rel.div_ceil(slot_align) * slot_align;
        let slot_start = abi.entry_stack_mod_alignment + aligned_rel;
        let slot_size = param.size_bytes.div_ceil(8) * 8;
        stack_off = slot_start + slot_size;
        parameters.push(LoweredParamLocation::Stack {
            index: idx,
            type_name: param.name.clone(),
            stack_offset_from_entry_rsp: slot_start,
            stack_size_bytes: slot_size,
        });
    }

    let stack_arg_bytes = stack_off - abi.entry_stack_mod_alignment;
    let rem = stack_arg_bytes % abi.stack_alignment_bytes;
    let call_site_alignment_pad = if rem == 0 {
        0
    } else {
        abi.stack_alignment_bytes - rem
    };
    Ok(LoweredCallSignature {
        abi_fingerprint: abi.fingerprint()?,
        parameters,
        return_location,
        stack_arg_bytes,
        call_site_alignment_pad,
        sse_register_args_used: fp_idx,
        requires_al_sse_count: sig.variadic,
    })
}

/// The four mandatory ABI/runtime boundary categories (`boundaries.py::REQUIRED_BOUNDARY_CATEGORIES`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryCategory {
    Unwinding,
    Allocation,
    Assembly,
    SystemInterfaces,
}

impl BoundaryCategory {
    pub const ALL: [Self; 4] = [
        Self::Unwinding,
        Self::Allocation,
        Self::Assembly,
        Self::SystemInterfaces,
    ];
}

/// Allowed statuses for a boundary category (NEVER unconditional `proved`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryCategoryStatus {
    Checked,
    Conditional,
    Unsupported,
}

/// Classification for one boundary category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundaryClassification {
    pub category: BoundaryCategory,
    pub status: BoundaryCategoryStatus,
    pub treatment: String,
    #[serde(default)]
    pub model_name: Option<String>,
    #[serde(default)]
    pub checked_obligation: Option<String>,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub reason: Option<String>,
}

impl BoundaryClassification {
    pub fn validate(&self) -> Result<(), ExecError> {
        if self.treatment.trim().is_empty() {
            return Err(ExecError::Linkage(
                "boundary classification requires non-empty treatment".to_string(),
            ));
        }
        match self.status {
            BoundaryCategoryStatus::Checked => {
                if self
                    .model_name
                    .as_deref()
                    .map(str::trim)
                    .unwrap_or("")
                    .is_empty()
                    || self
                        .checked_obligation
                        .as_deref()
                        .map(str::trim)
                        .unwrap_or("")
                        .is_empty()
                {
                    return Err(ExecError::Linkage(
                        "checked boundary requires model_name and checked_obligation".to_string(),
                    ));
                }
            }
            BoundaryCategoryStatus::Conditional => {
                if self.assumptions.is_empty() {
                    return Err(ExecError::Linkage(
                        "conditional boundary requires non-empty assumptions".to_string(),
                    ));
                }
            }
            BoundaryCategoryStatus::Unsupported => {
                if self
                    .reason
                    .as_deref()
                    .map(str::trim)
                    .unwrap_or("")
                    .is_empty()
                {
                    return Err(ExecError::Linkage(
                        "unsupported boundary requires a non-empty reason".to_string(),
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Fail-closed default 4-category boundary classification (`boundaries.py::default_closed_boundaries`).
pub fn default_closed_boundaries() -> BTreeMap<BoundaryCategory, BoundaryClassification> {
    let mut map = BTreeMap::new();
    map.insert(
        BoundaryCategory::Unwinding,
        BoundaryClassification {
            category: BoundaryCategory::Unwinding,
            status: BoundaryCategoryStatus::Unsupported,
            treatment: "C++ stack unwinding and EH tables are outside the closed route".to_string(),
            model_name: None,
            checked_obligation: None,
            assumptions: Vec::new(),
            reason: Some("ordinary C++ unwinding has no checked adapter".to_string()),
        },
    );
    map.insert(
        BoundaryCategory::Allocation,
        BoundaryClassification {
            category: BoundaryCategory::Allocation,
            status: BoundaryCategoryStatus::Conditional,
            treatment: "bounded by pinned runtime allocator wrappers and overflow/memory-refusal model".to_string(),
            model_name: None,
            checked_obligation: None,
            assumptions: vec![
                "pinned runtime allocator wrappers preserve declared object layout".to_string(),
                "Linux may refuse memory; resource bounds are totals over the run".to_string(),
            ],
            reason: None,
        },
    );
    map.insert(
        BoundaryCategory::Assembly,
        BoundaryClassification {
            category: BoundaryCategory::Assembly,
            status: BoundaryCategoryStatus::Unsupported,
            treatment: "user inline assembly is outside the closed route".to_string(),
            model_name: None,
            checked_obligation: None,
            assumptions: Vec::new(),
            reason: Some("user inline assembly has no checked semantic adapter".to_string()),
        },
    );
    map.insert(
        BoundaryCategory::SystemInterfaces,
        BoundaryClassification {
            category: BoundaryCategory::SystemInterfaces,
            status: BoundaryCategoryStatus::Conditional,
            treatment: "bounded by pinned Linux x86-64 syscall, loader, and environment model".to_string(),
            model_name: None,
            checked_obligation: None,
            assumptions: vec![
                "Linux x86-64 kernel and hardware satisfy the pinned x86-model conditions".to_string(),
                "program avoids excluded process-memory, device, and proc/sys interfaces".to_string(),
            ],
            reason: None,
        },
    );
    map
}

/// Result of validating ABI & composition boundary completeness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompositionBoundaryAssessment {
    pub abi_fingerprint: String,
    pub assumptions: BackendAssumptionInventory,
    pub boundaries: BTreeMap<BoundaryCategory, BoundaryClassification>,
    pub active_unsupported_categories: Vec<BoundaryCategory>,
    pub outcome: ProofStatus,
    pub assessment_sha256: String,
}

/// Assess ABI + 4-category boundary classification + embedded backend assumptions fail-closed.
pub fn assess_composition_boundaries(
    abi: &AbiProfile,
    boundaries: &BTreeMap<BoundaryCategory, BoundaryClassification>,
    used_categories: &[BoundaryCategory],
    require_sysv: bool,
) -> Result<CompositionBoundaryAssessment, ExecError> {
    if require_sysv {
        abi.validate_sysv()?;
    }
    for cat in BoundaryCategory::ALL {
        let cls = boundaries.get(&cat).ok_or_else(|| {
            ExecError::Linkage(format!("missing required boundary category `{cat:?}`"))
        })?;
        if cls.category != cat {
            return Err(ExecError::Linkage(
                "mismatched boundary category key".to_string(),
            ));
        }
        cls.validate()?;
    }
    let mut active_unsupported = Vec::new();
    for &cat in used_categories {
        if boundaries[&cat].status == BoundaryCategoryStatus::Unsupported {
            active_unsupported.push(cat);
        }
    }
    active_unsupported.sort();
    active_unsupported.dedup();

    // Never fabricates unconditional Proved: conditional at best, unsupported if an unsupported boundary is used.
    let outcome = if !active_unsupported.is_empty() {
        ProofStatus::Unsupported
    } else {
        ProofStatus::Conditional
    };

    let mut assessment = CompositionBoundaryAssessment {
        abi_fingerprint: abi.fingerprint()?,
        assumptions: default_backend_assumptions(),
        boundaries: boundaries.clone(),
        active_unsupported_categories: active_unsupported,
        outcome,
        assessment_sha256: String::new(),
    };
    assessment.assessment_sha256 = canonical_json_sha256(&assessment)?;
    Ok(assessment)
}
