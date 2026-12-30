//! Direct raw-byte ELF64/x86-64 relocatable object (`.o`, `ET_REL`) parser
//! and hardened executable (`ET_DYN`/`ET_EXEC`) boundary inspector (#203).
//!
//! Never trusts `objdump` or `readelf` text output. Enforces fail-closed bounds
//! checking on all headers, sections, symbols, string tables, relocations,
//! non-executable `.note.GNU-stack`, and zero `SHF_WRITE | SHF_EXECINSTR`
//! sections/segments.

use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

use crate::error::ExecError;

// ELF64 constants
pub const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
pub const ELFCLASS64: u8 = 2;
pub const ELFDATA2LSB: u8 = 1;
pub const EV_CURRENT: u8 = 1;
pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_X86_64: u16 = 62;

// Section header types
pub const SHT_NULL: u32 = 0;
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_NOTE: u32 = 7;
pub const SHT_NOBITS: u32 = 8;
pub const SHT_REL: u32 = 9;

// Section header flags
pub const SHF_WRITE: u64 = 0x1;
pub const SHF_ALLOC: u64 = 0x2;
pub const SHF_EXECINSTR: u64 = 0x4;

// Program header types & flags
pub const PT_LOAD: u32 = 1;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PF_X: u32 = 0x1;
pub const PF_W: u32 = 0x2;

// Symbol types
pub const STT_FUNC: u8 = 2;
pub const STT_SECTION: u8 = 3;
pub const SHN_UNDEF: u16 = 0;

// GNU property note constants
const NT_GNU_PROPERTY_TYPE_0: u32 = 5;
const GNU_PROPERTY_X86_ISA_1_NEEDED: u32 = 0xC000_8002;
const GNU_PROPERTY_X86_FEATURE_1_AND: u32 = 0xC000_0002;
const GNU_PROPERTY_X86_FEATURE_1_IBT: u32 = 0x1;
const GNU_PROPERTY_X86_FEATURE_1_SHSTK: u32 = 0x2;

fn reloc_info(r_type: u32) -> Option<(&'static str, usize)> {
    match r_type {
        0 => Some(("R_X86_64_NONE", 0)),
        1 => Some(("R_X86_64_64", 8)),
        2 => Some(("R_X86_64_PC32", 4)),
        3 => Some(("R_X86_64_GOT32", 4)),
        4 => Some(("R_X86_64_PLT32", 4)),
        9 => Some(("R_X86_64_GOTPCREL", 4)),
        10 => Some(("R_X86_64_32", 4)),
        11 => Some(("R_X86_64_32S", 4)),
        19 => Some(("R_X86_64_TLSGD", 4)),
        20 => Some(("R_X86_64_TLSLD", 4)),
        21 => Some(("R_X86_64_DTPOFF32", 4)),
        22 => Some(("R_X86_64_GOTTPOFF", 4)),
        23 => Some(("R_X86_64_TPOFF32", 4)),
        24 => Some(("R_X86_64_PC64", 8)),
        26 => Some(("R_X86_64_GOTPC32", 4)),
        41 => Some(("R_X86_64_GOTPCRELX", 4)),
        42 => Some(("R_X86_64_REX_GOTPCRELX", 4)),
        _ => None,
    }
}

fn read_u16(data: &[u8], off: usize) -> Result<u16, ExecError> {
    let slice = data
        .get(off..off + 2)
        .ok_or_else(|| ExecError::Elf(format!("truncated u16 at offset {off:#x}")))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32(data: &[u8], off: usize) -> Result<u32, ExecError> {
    let slice = data
        .get(off..off + 4)
        .ok_or_else(|| ExecError::Elf(format!("truncated u32 at offset {off:#x}")))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64(data: &[u8], off: usize) -> Result<u64, ExecError> {
    let slice = data
        .get(off..off + 8)
        .ok_or_else(|| ExecError::Elf(format!("truncated u64 at offset {off:#x}")))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_i64(data: &[u8], off: usize) -> Result<i64, ExecError> {
    Ok(read_u64(data, off)? as i64)
}

fn read_cstr(table: &[u8], offset: usize) -> Result<String, ExecError> {
    if offset >= table.len() {
        return Err(ExecError::Elf(format!(
            "ELF string table offset {offset} out of bounds (len={})",
            table.len()
        )));
    }
    let tail = &table[offset..];
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| ExecError::Elf(format!("unterminated ELF string at offset {offset}")))?;
    std::str::from_utf8(&tail[..nul])
        .map(ToString::to_string)
        .map_err(|_| ExecError::Elf(format!("non-UTF-8 ELF string at offset {offset}")))
}

/// Parsed ELF64 section header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfSection {
    pub index: usize,
    pub name: String,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: usize,
    pub sh_size: usize,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_addralign: u64,
    pub sh_entsize: usize,
}

impl ElfSection {
    pub const fn is_executable(&self) -> bool {
        (self.sh_flags & SHF_EXECINSTR) != 0
    }

    pub const fn is_writable(&self) -> bool {
        (self.sh_flags & SHF_WRITE) != 0
    }
}

// ELF relocations into a compressed debug section use offsets in the
// uncompressed section. Never interpret compressed bytes as machine code.
const SHF_COMPRESSED: u64 = 0x800;
fn debug_metadata(section: &ElfSection) -> bool {
    section.sh_type == SHT_PROGBITS
        && section.sh_flags & (SHF_EXECINSTR | SHF_ALLOC | SHF_WRITE) == 0
        && section.name.starts_with(".debug_")
}

fn relocation_extent(section: &ElfSection, data: &[u8]) -> Result<usize, ExecError> {
    use flate2::{Decompress, FlushDecompress, Status};
    if section.sh_flags & SHF_COMPRESSED == 0 {
        return Ok(section.sh_size);
    }
    let invalid = || {
        ExecError::Elf(format!(
            "invalid compressed debug section `{}`",
            section.name
        ))
    };
    let start = section.sh_offset;
    let raw = data
        .get(start..start.checked_add(section.sh_size).ok_or_else(invalid)?)
        .ok_or_else(invalid)?;
    // Elf64_Chdr with ELFCOMPRESS_ZLIB, zero reserved word and valid alignment.
    if !debug_metadata(section) || raw.len() < 24 || read_u64(raw, 0)? != 1 {
        return Err(invalid());
    }
    let len = read_u64(raw, 8)?;
    let align = read_u64(raw, 16)?;
    if len > 512 * 1024 * 1024 || (align != 0 && !align.is_power_of_two()) {
        return Err(invalid());
    }
    // Check the entire stream including its checksum without allocating
    // the advertised uncompressed size or retaining any DWARF contents.
    let mut decoder = Decompress::new(true);
    let mut buffer = [0; 16384];
    let payload = &raw[24..];
    loop {
        let start = decoder.total_in() as usize;
        let before = decoder.total_out();
        let status = decoder
            .decompress(&payload[start..], &mut buffer, FlushDecompress::None)
            .map_err(|_| invalid())?;
        if decoder.total_out() > len {
            return Err(invalid());
        }
        if status == Status::StreamEnd {
            break;
        }
        if decoder.total_in() as usize == start && decoder.total_out() == before {
            return Err(invalid());
        }
    }
    if decoder.total_out() != len || decoder.total_in() != payload.len() as u64 {
        return Err(invalid());
    }
    Ok(len as usize)
}

/// Parsed ELF64 `SHT_RELA` relocation bound to a function symbol.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfRelocation {
    pub offset_in_function: usize,
    pub section_offset: usize,
    pub r_type: u32,
    pub r_type_name: String,
    pub patch_width: usize,
    pub symbol_index: usize,
    pub symbol_name: String,
    pub symbol_bind: String,
    pub symbol_type: String,
    pub symbol_section: Option<String>,
    pub is_undefined: bool,
    pub addend: i64,
}

/// Parsed `STT_FUNC` symbol with raw `.text` machine-code bytes and attached relocations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfFunctionSymbol {
    pub name: String,
    pub section_name: String,
    pub section_index: usize,
    pub offset_in_section: usize,
    pub file_offset: usize,
    pub size: usize,
    pub binding: String,
    pub visibility: String,
    #[serde(skip_serializing)]
    pub raw_bytes: Vec<u8>,
    pub bytes_sha256: String,
    pub relocations: Vec<ElfRelocation>,
}

/// Parsed ELF64 little-endian `EM_X86_64` relocatable object (`ET_REL`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfObjectArtifact {
    pub file_path: String,
    pub object_sha256: String,
    pub file_size: usize,
    pub elf_type: u16,
    pub machine: u16,
    pub executable_stack: bool,
    pub has_gnu_stack_note: bool,
    pub gnu_property_features: Vec<String>,
    pub gnu_isa_needed: Vec<String>,
    pub sections: Vec<ElfSection>,
    pub functions: BTreeMap<String, ElfFunctionSymbol>,
    pub all_undefined_symbols: Vec<String>,
}

impl ElfObjectArtifact {
    pub fn get_function(&self, name: &str) -> Result<&ElfFunctionSymbol, ExecError> {
        self.functions.get(name).ok_or_else(|| {
            ExecError::Elf(format!(
                "function symbol `{name}` not found in `{}`",
                self.file_path
            ))
        })
    }
}

fn parse_gnu_property_note(
    data: &[u8],
    seen: &mut std::collections::BTreeSet<u32>,
) -> Result<(Vec<String>, Vec<String>), ExecError> {
    let mut features = Vec::new();
    let mut isa_needed = Vec::new();
    let mut pos = 0usize;
    while pos < data.len() {
        let namesz = read_u32(data, pos)? as usize;
        let descsz = read_u32(data, pos + 4)? as usize;
        let ntype = read_u32(data, pos + 8)?;
        pos += 12;
        let desc_aligned = descsz
            .checked_add(7)
            .ok_or_else(|| ExecError::Elf(".note.gnu.property descsz overflow".to_string()))?
            & !7;
        let name_end = pos
            .checked_add(namesz)
            .ok_or_else(|| ExecError::Elf(".note.gnu.property name offset overflow".to_string()))?;
        if name_end > data.len() {
            return Err(ExecError::Elf(
                "truncated .note.gnu.property name".to_string(),
            ));
        }
        let name = &data[pos..name_end];
        // ELF64 aligns the descriptor offset, including the 12-byte header.
        pos = name_end.checked_add(7).ok_or_else(|| {
            ExecError::Elf(".note.gnu.property name alignment overflow".to_string())
        })? & !7;
        let desc_end = pos
            .checked_add(descsz)
            .ok_or_else(|| ExecError::Elf(".note.gnu.property desc offset overflow".to_string()))?;
        if desc_end > data.len() {
            return Err(ExecError::Elf(
                "truncated .note.gnu.property descriptor".to_string(),
            ));
        }
        let desc = &data[pos..desc_end];
        pos = pos.checked_add(desc_aligned).ok_or_else(|| {
            ExecError::Elf(".note.gnu.property desc_aligned overflow".to_string())
        })?;
        if pos > data.len() {
            return Err(ExecError::Elf("truncated GNU note padding".to_string()));
        }
        if ntype != NT_GNU_PROPERTY_TYPE_0 {
            continue;
        }
        if name != b"GNU\0" {
            return Err(ExecError::Elf("invalid GNU property owner".to_string()));
        }
        if desc.len() < 8 {
            return Err(ExecError::Elf("missing GNU property entry".to_string()));
        }
        // Relocatable objects from GNU as can contain non-monotonic ISA and
        // feature usage notes. Reject duplicates without assuming link order.
        let mut dpos = 0usize;
        while dpos < desc.len() {
            let pr_type = read_u32(desc, dpos)?;
            if !seen.insert(pr_type) {
                return Err(ExecError::Elf("duplicate GNU property type".to_string()));
            }
            let pr_datasz = read_u32(desc, dpos + 4)? as usize;
            dpos += 8;
            let pdata_end = dpos
                .checked_add(pr_datasz)
                .ok_or_else(|| ExecError::Elf("GNU property entry offset overflow".to_string()))?;
            if pdata_end > desc.len() {
                return Err(ExecError::Elf("truncated GNU property entry".to_string()));
            }
            let pdata = &desc[dpos..pdata_end];
            let pdata_aligned = pr_datasz
                .checked_add(7)
                .ok_or_else(|| ExecError::Elf("GNU property align overflow".to_string()))?
                & !7;
            dpos = dpos
                .checked_add(pdata_aligned)
                .ok_or_else(|| ExecError::Elf("GNU property cursor overflow".to_string()))?;
            if dpos > desc.len() {
                return Err(ExecError::Elf("truncated GNU property padding".to_string()));
            }
            if matches!(
                pr_type,
                GNU_PROPERTY_X86_FEATURE_1_AND | GNU_PROPERTY_X86_ISA_1_NEEDED
            ) && pr_datasz != 4
            {
                return Err(ExecError::Elf("invalid x86 property size".to_string()));
            }
            if pr_type == GNU_PROPERTY_X86_FEATURE_1_AND {
                let bits = read_u32(pdata, 0)?;
                if (bits & GNU_PROPERTY_X86_FEATURE_1_IBT) != 0 {
                    features.push("ibt".to_string());
                }
                if (bits & GNU_PROPERTY_X86_FEATURE_1_SHSTK) != 0 {
                    features.push("shstk".to_string());
                }
            } else if pr_type == GNU_PROPERTY_X86_ISA_1_NEEDED {
                let bits = read_u32(pdata, 0)?;
                if (bits & 0x1) != 0 {
                    isa_needed.push("x86-64-baseline".to_string());
                }
                if (bits & 0x2) != 0 {
                    isa_needed.push("x86-64-v2".to_string());
                }
                if (bits & 0x4) != 0 {
                    isa_needed.push("x86-64-v3".to_string());
                }
                if (bits & 0x8) != 0 {
                    isa_needed.push("x86-64-v4".to_string());
                }
            }
        }
    }
    features.sort();
    features.dedup();
    isa_needed.sort();
    isa_needed.dedup();
    Ok((features, isa_needed))
}

/// Parse an ELF64 little-endian x86-64 relocatable object (`.o`, `ET_REL`) directly from bytes.
pub fn parse_elf64_object_bytes(data: &[u8], file_path: &str) -> Result<ElfObjectArtifact, ExecError> {
    if data.len() < 64 {
        return Err(ExecError::Elf(format!(
            "ELF file too small ({} bytes < 64)",
            data.len()
        )));
    }
    if &data[0..4] != ELF_MAGIC {
        return Err(ExecError::Elf("missing ELF magic header".to_string()));
    }
    let (ei_class, ei_data, ei_version) = (data[4], data[5], data[6]);
    if (ei_class, ei_data, ei_version) != (ELFCLASS64, ELFDATA2LSB, EV_CURRENT) {
        return Err(ExecError::Elf(format!(
            "expected ELF64 little-endian v1, got class={ei_class} data={ei_data} ver={ei_version}"
        )));
    }

    let e_type = read_u16(data, 16)?;
    let e_machine = read_u16(data, 18)?;
    let e_version = read_u32(data, 20)?;
    let e_shoff = read_u64(data, 40)? as usize;
    let e_flags = read_u32(data, 48)?;
    let e_ehsize = read_u16(data, 52)?;
    let e_shentsize = read_u16(data, 58)? as usize;
    let e_shnum = read_u16(data, 60)? as usize;
    let e_shstrndx = read_u16(data, 62)? as usize;

    if e_type != ET_REL {
        return Err(ExecError::Elf(format!(
            "expected relocatable ELF object (ET_REL=1), got e_type={e_type}"
        )));
    }
    if e_machine != EM_X86_64 {
        return Err(ExecError::Elf(format!(
            "expected EM_X86_64 (62), got e_machine={e_machine}"
        )));
    }
    if e_version != EV_CURRENT as u32 || e_flags != 0 || e_ehsize != 64 || e_shentsize != 64 {
        return Err(ExecError::Elf(
            "unsupported ELF64 header version, flags, or section header size".to_string(),
        ));
    }
    let sh_table_end = e_shoff
        .checked_add(
            e_shnum
                .checked_mul(e_shentsize)
                .ok_or_else(|| ExecError::Elf("section table size overflow".to_string()))?,
        )
        .ok_or_else(|| ExecError::Elf("section table offset overflow".to_string()))?;
    if e_shnum == 0 || e_shoff == 0 || sh_table_end > data.len() {
        return Err(ExecError::Elf(
            "ELF section header table out of bounds".to_string(),
        ));
    }
    if e_shstrndx >= e_shnum {
        return Err(ExecError::Elf(
            "ELF section header string table index out of bounds".to_string(),
        ));
    }

    struct RawSec {
        sh_name: usize,
        sh_type: u32,
        sh_flags: u64,
        sh_addr: u64,
        sh_offset: usize,
        sh_size: usize,
        sh_link: u32,
        sh_info: u32,
        sh_align: u64,
        sh_entsize: usize,
    }

    let mut raw_sections = Vec::with_capacity(e_shnum);
    for idx in 0..e_shnum {
        let base = e_shoff + idx * e_shentsize;
        raw_sections.push(RawSec {
            sh_name: read_u32(data, base)? as usize,
            sh_type: read_u32(data, base + 4)?,
            sh_flags: read_u64(data, base + 8)?,
            sh_addr: read_u64(data, base + 16)?,
            sh_offset: read_u64(data, base + 24)? as usize,
            sh_size: read_u64(data, base + 32)? as usize,
            sh_link: read_u32(data, base + 40)?,
            sh_info: read_u32(data, base + 44)?,
            sh_align: read_u64(data, base + 48)?,
            sh_entsize: read_u64(data, base + 56)? as usize,
        });
    }

    let shstr_hdr = &raw_sections[e_shstrndx];
    let shstr_end = shstr_hdr
        .sh_offset
        .checked_add(shstr_hdr.sh_size)
        .ok_or_else(|| ExecError::Elf("shstrtab overflow".to_string()))?;
    if shstr_hdr.sh_type != SHT_STRTAB || shstr_end > data.len() {
        return Err(ExecError::Elf(
            "invalid section header string table".to_string(),
        ));
    }
    let shstrtab = &data[shstr_hdr.sh_offset..shstr_end];

    let mut sections = Vec::with_capacity(e_shnum);
    for (idx, r) in raw_sections.iter().enumerate() {
        if r.sh_type != SHT_NOBITS {
            let end = r
                .sh_offset
                .checked_add(r.sh_size)
                .ok_or_else(|| ExecError::Elf(format!("section {idx} offset overflow")))?;
            if end > data.len() {
                return Err(ExecError::Elf(format!(
                    "section {idx} extends past end of ELF file"
                )));
            }
        }
        let name = read_cstr(shstrtab, r.sh_name)?;
        let sec = ElfSection {
            index: idx,
            name,
            sh_type: r.sh_type,
            sh_flags: r.sh_flags,
            sh_addr: r.sh_addr,
            sh_offset: r.sh_offset,
            sh_size: r.sh_size,
            sh_link: r.sh_link,
            sh_info: r.sh_info,
            sh_addralign: r.sh_align,
            sh_entsize: r.sh_entsize,
        };
        if sec.is_writable() && sec.is_executable() {
            return Err(ExecError::Elf(format!(
                "writable+executable section forbidden: `{}`",
                sec.name
            )));
        }
        if sec.sh_type == SHT_REL && sec.sh_size > 0 {
            return Err(ExecError::Elf(format!(
                "unsupported SHT_REL relocation section on x86-64: `{}`",
                sec.name
            )));
        }
        sections.push(sec);
    }

    let mut has_gnu_stack = false;
    let mut executable_stack = false;
    let mut gnu_features = Vec::new();
    let mut gnu_isa_needed = Vec::new();
    let mut property_types = std::collections::BTreeSet::new();

    for sec in &sections {
        if sec.name == ".note.GNU-stack" {
            has_gnu_stack = true;
            if sec.is_executable() {
                executable_stack = true;
            }
        } else if sec.name == ".note.gnu.property" && sec.sh_type == SHT_NOTE {
            let (f, isa) = parse_gnu_property_note(
                &data[sec.sh_offset..sec.sh_offset + sec.sh_size],
                &mut property_types,
            )?;
            gnu_features.extend(f);
            gnu_isa_needed.extend(isa);
        }
    }
    if !has_gnu_stack {
        return Err(ExecError::Elf(
            "missing `.note.GNU-stack` section (Linux ld defaults to executable stack)".to_string(),
        ));
    }
    if executable_stack {
        return Err(ExecError::Elf(
            "executable `.note.GNU-stack` is forbidden".to_string(),
        ));
    }

    // Parse SHT_SYMTAB
    let symtabs: Vec<&ElfSection> = sections.iter().filter(|s| s.sh_type == SHT_SYMTAB).collect();
    if symtabs.len() != 1 {
        return Err(ExecError::Elf(format!(
            "expected exactly 1 SHT_SYMTAB section, found {}",
            symtabs.len()
        )));
    }
    let symtab = symtabs[0];
    if symtab.sh_entsize != 24
        || !symtab.sh_size.is_multiple_of(24)
        || (symtab.sh_link as usize) >= sections.len()
    {
        return Err(ExecError::Elf("malformed ELF64 symbol table".to_string()));
    }
    let strtab_sec = &sections[symtab.sh_link as usize];
    if strtab_sec.sh_type != SHT_STRTAB {
        return Err(ExecError::Elf(
            "symbol table sh_link does not point to SHT_STRTAB".to_string(),
        ));
    }
    let strtab = &data[strtab_sec.sh_offset..strtab_sec.sh_offset + strtab_sec.sh_size];

    struct RawSym {
        name: String,
        bind: String,
        type_id: u8,
        stype: String,
        visibility: String,
        shndx: u16,
        section_name: Option<String>,
        value: usize,
        size: usize,
        is_undefined: bool,
    }

    let num_syms = symtab.sh_size / 24;
    let mut raw_symbols = Vec::with_capacity(num_syms);
    let mut undefined_names = Vec::new();
    for i in 0..num_syms {
        let off = symtab.sh_offset + i * 24;
        let st_name = read_u32(data, off)? as usize;
        let st_info = data[off + 4];
        let st_other = data[off + 5];
        let st_shndx = read_u16(data, off + 6)?;
        let st_value = read_u64(data, off + 8)? as usize;
        let st_size = read_u64(data, off + 16)? as usize;

        let bind_id = st_info >> 4;
        let type_id = st_info & 0xF;
        let vis_id = st_other & 0x3;
        let bind = match bind_id {
            0 => "LOCAL".to_string(),
            1 => "GLOBAL".to_string(),
            2 => "WEAK".to_string(),
            other => format!("STB_{other}"),
        };
        let stype = match type_id {
            0 => "NOTYPE".to_string(),
            1 => "OBJECT".to_string(),
            2 => "FUNC".to_string(),
            3 => "SECTION".to_string(),
            4 => "FILE".to_string(),
            other => format!("STT_{other}"),
        };
        let visibility = match vis_id {
            0 => "DEFAULT".to_string(),
            1 => "INTERNAL".to_string(),
            2 => "HIDDEN".to_string(),
            3 => "PROTECTED".to_string(),
            _ => "DEFAULT".to_string(),
        };
        let sym_name = if st_name == 0 && type_id == STT_SECTION && (st_shndx as usize) < sections.len() {
            sections[st_shndx as usize].name.clone()
        } else if st_name == 0 {
            String::new()
        } else {
            read_cstr(strtab, st_name)?
        };
        let section_name = if st_shndx > 0 && (st_shndx as usize) < sections.len() {
            Some(sections[st_shndx as usize].name.clone())
        } else {
            None
        };
        let is_undefined = st_shndx == SHN_UNDEF && i > 0;
        if is_undefined && !sym_name.is_empty() {
            undefined_names.push(sym_name.clone());
        }
        raw_symbols.push(RawSym {
            name: sym_name,
            bind,
            type_id,
            stype,
            visibility,
            shndx: st_shndx,
            section_name,
            value: st_value,
            size: st_size,
            is_undefined,
        });
    }

    // Parse SHT_RELA sections indexed by target section (sh_info)
    type RawRelaEntry = (usize, usize, u32, i64, usize);
    #[derive(Default)]
    struct SectionRelocations {
        entries: Vec<RawRelaEntry>,
        max_width: usize,
        sorted: bool,
    }
    let mut relas_by_target: BTreeMap<usize, SectionRelocations> = BTreeMap::new();
    for sec in &sections {
        if sec.sh_type != SHT_RELA {
            continue;
        }
        if sec.sh_entsize != 24 || !sec.sh_size.is_multiple_of(24) {
            return Err(ExecError::Elf(format!(
                "malformed SHT_RELA section `{}`",
                sec.name
            )));
        }
        if sec.sh_link as usize != symtab.index {
            return Err(ExecError::Elf(format!(
                "SHT_RELA `{}` references unknown symtab {}",
                sec.name, sec.sh_link
            )));
        }
        let target_idx = sec.sh_info as usize;
        if target_idx >= sections.len() {
            return Err(ExecError::Elf(format!(
                "SHT_RELA `{}` targets invalid section {target_idx}",
                sec.name
            )));
        }
        let target_sec = &sections[target_idx];
        let extent = relocation_extent(target_sec, data)?;
        let mut pos = sec.sh_offset;
        let end = sec.sh_offset + sec.sh_size;
        while pos < end {
            let r_offset = read_u64(data, pos)? as usize;
            let r_info = read_u64(data, pos + 8)?;
            let r_addend = read_i64(data, pos + 16)?;
            pos += 24;

            let r_sym = (r_info >> 32) as usize;
            let r_type = (r_info & 0xFFFF_FFFF) as u32;
            if r_sym >= raw_symbols.len() {
                return Err(ExecError::Elf(format!(
                    "relocation in `{}` references out-of-range symbol {r_sym}",
                    sec.name
                )));
            }
            let info = if r_type == 17 && debug_metadata(target_sec) {
                Some(("R_X86_64_DTPOFF64", 8))
            } else {
                reloc_info(r_type)
            };
            let Some((_, patch_w)) = info else {
                return Err(ExecError::Elf(format!(
                    "unsupported x86-64 relocation type {r_type} in `{}`",
                    sec.name
                )));
            };
            let rel_end = r_offset
                .checked_add(patch_w)
                .ok_or_else(|| ExecError::Elf("relocation offset overflow".to_string()))?;
            if rel_end > extent {
                return Err(ExecError::Elf(format!(
                    "relocation [{r_offset:#x}, {rel_end:#x}) extends past target section `{}` (size={:#x})",
                    target_sec.name, extent
                )));
            }
            let group = relas_by_target.entry(target_idx).or_default();
            group.max_width = group.max_width.max(patch_w);
            group
                .entries
                .push((r_offset, r_sym, r_type, r_addend, patch_w));
        }
    }

    let mut functions = BTreeMap::new();
    for sym in &raw_symbols {
        if sym.type_id != STT_FUNC || sym.shndx == SHN_UNDEF || sym.name.is_empty() {
            continue;
        }
        let sec_idx = sym.shndx as usize;
        if sec_idx >= sections.len() {
            return Err(ExecError::Elf(format!(
                "function symbol `{}` has invalid section index {sec_idx}",
                sym.name
            )));
        }
        let sec = &sections[sec_idx];
        if !sec.is_executable() || sec.sh_type != SHT_PROGBITS {
            return Err(ExecError::Elf(format!(
                "function symbol `{}` not in executable PROGBITS section",
                sym.name
            )));
        }
        let start = sym.value;
        let size = sym.size;
        let fn_end = start
            .checked_add(size)
            .ok_or_else(|| ExecError::Elf("function span overflow".to_string()))?;
        if size == 0 || fn_end > sec.sh_size {
            return Err(ExecError::Elf(format!(
                "function symbol `{}` span [{start:#x}, {fn_end:#x}) outside `{}` (size={:#x})",
                sym.name, sec.name, sec.sh_size
            )));
        }
        let file_offset = sec.sh_offset + start;
        let fn_bytes = data[file_offset..file_offset + size].to_vec();

        let mut fn_relocs = Vec::new();
        if let Some(group) = relas_by_target.get_mut(&sec.index) {
            // Sort only on the first validated function. Keep equal offsets in
            // input order, including records from different RELA sections.
            if !group.sorted {
                group.entries.sort_by_key(|entry| entry.0);
                group.sorted = true;
            }
            // Include patches starting before the function that can straddle its
            // start. Search independently for aliases and overlapping functions.
            let earliest = start.saturating_sub(group.max_width.saturating_sub(1));
            let first = group.entries.partition_point(|entry| entry.0 < earliest);
            for &(r_offset, r_sym, r_type, r_addend, patch_w) in &group.entries[first..] {
                if r_offset >= fn_end {
                    break;
                }
                let rel_end = r_offset + patch_w;
                let overlaps = if patch_w > 0 {
                    rel_end > start
                } else {
                    r_offset >= start
                };
                if !overlaps {
                    continue;
                }
                if r_offset < start || rel_end > fn_end {
                    return Err(ExecError::Elf(format!(
                        "relocation [{r_offset:#x}, {rel_end:#x}) straddles function `{}` boundary [{start:#x}, {fn_end:#x})",
                        sym.name
                    )));
                }
                let target_sym = &raw_symbols[r_sym];
                let (r_type_name, _) = reloc_info(r_type).expect("validated above");
                fn_relocs.push(ElfRelocation {
                    offset_in_function: r_offset - start,
                    section_offset: r_offset,
                    r_type,
                    r_type_name: r_type_name.to_string(),
                    patch_width: patch_w,
                    symbol_index: r_sym,
                    symbol_name: target_sym.name.clone(),
                    symbol_bind: target_sym.bind.clone(),
                    symbol_type: target_sym.stype.clone(),
                    symbol_section: target_sym.section_name.clone(),
                    is_undefined: target_sym.is_undefined,
                    addend: r_addend,
                });
            }
        }

        if functions.contains_key(&sym.name) {
            return Err(ExecError::Elf(format!(
                "duplicate function symbol `{}` in `{file_path}`",
                sym.name
            )));
        }
        let bytes_sha256 = sha256_bytes(&fn_bytes);
        functions.insert(
            sym.name.clone(),
            ElfFunctionSymbol {
                name: sym.name.clone(),
                section_name: sec.name.clone(),
                section_index: sec.index,
                offset_in_section: start,
                file_offset,
                size,
                binding: sym.bind.clone(),
                visibility: sym.visibility.clone(),
                raw_bytes: fn_bytes,
                bytes_sha256,
                relocations: fn_relocs,
            },
        );
    }

    undefined_names.sort();
    undefined_names.dedup();
    gnu_features.sort();
    gnu_features.dedup();
    gnu_isa_needed.sort();
    gnu_isa_needed.dedup();

    Ok(ElfObjectArtifact {
        file_path: file_path.to_string(),
        object_sha256: sha256_bytes(data),
        file_size: data.len(),
        elf_type: e_type,
        machine: e_machine,
        executable_stack,
        has_gnu_stack_note: has_gnu_stack,
        gnu_property_features: gnu_features,
        gnu_isa_needed,
        sections,
        functions,
        all_undefined_symbols: undefined_names,
    })
}

/// Read and parse an ELF64/x86-64 relocatable object file (`.o`), refusing symlinks.
pub fn parse_elf64_object(path: &Path) -> Result<ElfObjectArtifact, ExecError> {
    let bytes = read_regular_bytes(path)?;
    parse_elf64_object_bytes(&bytes, &path.display().to_string())
}

/// Summary of hardened ELF64 executable (`ET_DYN`/`ET_EXEC`) security boundaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfExecutableInspection {
    pub file_path: String,
    pub sha256: String,
    pub size: usize,
    pub elf_type: u16,
    pub machine: u16,
    pub is_pie: bool,
    pub has_nonexec_stack: bool,
    pub has_gnu_relro: bool,
    pub has_wx_segment: bool,
}

/// Inspect a compiled ELF64 x86-64 executable binary fail-closed on W+X segments or exec stack.
pub fn inspect_elf64_executable_bytes(
    data: &[u8],
    file_path: &str,
) -> Result<ElfExecutableInspection, ExecError> {
    if data.len() < 64 || &data[0..4] != ELF_MAGIC {
        return Err(ExecError::Elf(
            "executable artifact does not begin with valid ELF64 header".to_string(),
        ));
    }
    if (data[4], data[5], data[6]) != (ELFCLASS64, ELFDATA2LSB, EV_CURRENT) {
        return Err(ExecError::Elf("expected ELF64 LE executable".to_string()));
    }
    let e_type = read_u16(data, 16)?;
    let e_machine = read_u16(data, 18)?;
    if e_type != ET_DYN && e_type != ET_EXEC {
        return Err(ExecError::Elf(format!(
            "expected ET_DYN or ET_EXEC executable, got e_type={e_type}"
        )));
    }
    if e_machine != EM_X86_64 {
        return Err(ExecError::Elf(format!(
            "expected EM_X86_64 (62), got e_machine={e_machine}"
        )));
    }
    let e_phoff = read_u64(data, 32)? as usize;
    let e_phentsize = read_u16(data, 54)? as usize;
    let e_phnum = read_u16(data, 56)? as usize;
    let ph_table_size = e_phnum
        .checked_mul(e_phentsize)
        .ok_or_else(|| ExecError::Elf("ELF program header table size overflow".to_string()))?;
    let ph_table_end = e_phoff
        .checked_add(ph_table_size)
        .ok_or_else(|| ExecError::Elf("ELF program header table offset overflow".to_string()))?;
    if e_phentsize < 56 || ph_table_end > data.len() {
        return Err(ExecError::Elf(
            "ELF program header table out of bounds".to_string(),
        ));
    }

    let mut has_gnu_stack = false;
    let mut stack_exec = false;
    let mut has_gnu_relro = false;
    let mut has_wx_segment = false;

    for i in 0..e_phnum {
        let base = e_phoff
            .checked_add(
                i.checked_mul(e_phentsize)
                    .ok_or_else(|| ExecError::Elf("program header index overflow".to_string()))?,
            )
            .ok_or_else(|| ExecError::Elf("program header offset overflow".to_string()))?;
        let p_type = read_u32(data, base)?;
        let p_flags = read_u32(data, base + 4)?;
        if p_type == PT_LOAD && (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
            has_wx_segment = true;
        }
        if p_type == PT_GNU_STACK {
            has_gnu_stack = true;
            if (p_flags & PF_X) != 0 {
                stack_exec = true;
            }
        }
        if p_type == PT_GNU_RELRO {
            has_gnu_relro = true;
        }
    }

    if has_wx_segment {
        return Err(ExecError::Elf(
            "executable contains forbidden writable+executable PT_LOAD segment".to_string(),
        ));
    }
    if !has_gnu_stack || stack_exec {
        return Err(ExecError::Elf(
            "executable lacks non-executable PT_GNU_STACK segment".to_string(),
        ));
    }

    Ok(ElfExecutableInspection {
        file_path: file_path.to_string(),
        sha256: sha256_bytes(data),
        size: data.len(),
        elf_type: e_type,
        machine: e_machine,
        is_pie: e_type == ET_DYN,
        has_nonexec_stack: has_gnu_stack && !stack_exec,
        has_gnu_relro,
        has_wx_segment,
    })
}

/// Read and inspect an ELF64 executable file from disk, refusing symlinks.
pub fn inspect_elf64_executable(path: &Path) -> Result<ElfExecutableInspection, ExecError> {
    let bytes = read_regular_bytes(path)?;
    inspect_elf64_executable_bytes(&bytes, &path.display().to_string())
}

#[test]
fn gnu_property_descriptor_alignment_includes_note_header() {
    // The four-byte GNU name follows the twelve-byte note header.
    let note = [
        4,
        16,
        NT_GNU_PROPERTY_TYPE_0,
        u32::from_le_bytes(*b"GNU\0"),
        GNU_PROPERTY_X86_FEATURE_1_AND,
        4,
        GNU_PROPERTY_X86_FEATURE_1_IBT,
        0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let parse = |data: &[u8]| parse_gnu_property_note(data, &mut Default::default());
    let (features, _) = parse(&note).unwrap();
    assert_eq!(features, ["ibt"]);
    assert!(parse(&note[..note.len() - 1]).is_err());

    let mut malformed = note.clone();
    malformed[4] = 12;
    assert!(parse(&malformed[..28]).is_err());
    assert!(parse(&malformed).is_err());
    malformed = note.clone();
    malformed[0] = 3;
    assert!(parse(&malformed).is_err());
    malformed = note.clone();
    malformed[20] = 3;
    assert!(parse(&malformed).is_err());
    malformed = note[..16].to_vec();
    malformed[4] = 0;
    assert!(parse(&malformed).is_err());

    malformed = note.clone();
    malformed[4] = 32;
    malformed.extend_from_slice(&note[16..]);
    malformed[40] = 2;
    assert!(parse(&malformed).is_err());

    // GNU as 2.46.1 with -mx86-used-note=yes emits these in descending order.
    let mut usage = malformed;
    usage[16..20].copy_from_slice(&0xc001_0002u32.to_le_bytes());
    usage[32..36].copy_from_slice(&0xc001_0001u32.to_le_bytes());
    usage[40] = 1;
    let (features, needed) = parse(&usage).unwrap();
    assert!(features.is_empty() && needed.is_empty());

    let mut second = note.clone();
    second[24..28].copy_from_slice(&GNU_PROPERTY_X86_FEATURE_1_SHSTK.to_le_bytes());
    assert!(parse(&[note.as_slice(), second.as_slice()].concat()).is_err());
    let mut property_types = Default::default();
    parse_gnu_property_note(&note, &mut property_types).unwrap();
    assert!(parse_gnu_property_note(&second, &mut property_types).is_err());

    malformed = note;
    malformed.push(0);
    assert!(parse(&malformed).is_err());
}

#[cfg(test)]
mod compressed_debug_tests {
    use super::*;
    use flate2::{write::ZlibEncoder, Compression};
    use std::io::Write;

    #[test]
    fn relocation_extent_requires_complete_non_loaded_dwarf() {
        let len = 100_000u64;
        let mut encoder = ZlibEncoder::new(Vec::new(), Compression::default());
        encoder.write_all(&vec![7; len as usize]).unwrap();
        let mut data = [1u64, len, 8]
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>();
        data.extend(encoder.finish().unwrap());
        let mut section = ElfSection {
            index: 1,
            name: ".debug_info".into(),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_COMPRESSED,
            sh_addr: 0,
            sh_offset: 0,
            sh_size: data.len(),
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 8,
            sh_entsize: 0,
        };
        assert!(section.sh_size < len as usize);
        assert_eq!(relocation_extent(&section, &data).unwrap(), len as usize);
        for flag in [SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE] {
            section.sh_flags = SHF_COMPRESSED | flag;
            assert!(relocation_extent(&section, &data).is_err());
        }
        section.sh_flags = SHF_COMPRESSED;
        for index in [0, 4, 8, 16, data.len() - 1] {
            let mut bad = data.clone();
            bad[index] ^= 1;
            assert!(relocation_extent(&section, &bad).is_err());
        }
        section.sh_size -= 1;
        assert!(relocation_extent(&section, &data).is_err());
        section.sh_size += 2;
        data.push(0);
        assert!(relocation_extent(&section, &data).is_err());
    }
}
