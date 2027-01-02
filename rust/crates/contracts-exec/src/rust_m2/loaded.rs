//! Cargo binary composition for relocation-free, independently proved
//! object functions. A reference from the Rust entry is only conditional
//! on reaching that instruction and satisfying the callee's ABI.
mod loader;
use super::{
    inspect_elf64_envelope, parse_linked_elf_tables, Elf64Envelope, LinkedElfTables, RlibMember,
    RUST_BASELINE_X86_FEATURES,
};
use crate::deployment::inspect_linked_elf64_binary;
use crate::linked::{mapped_code, mapped_function};
use crate::target_x86_64::{
    decode_x86_64_function,
    elf_obj::{parse_elf64_object_bytes, ElfFunctionSymbol, PT_GNU_RELRO},
};
use contracts_schema::{read_regular_bytes, sha256_bytes, ProofStatus};
pub use loader::LoadManifest;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

pub const PREMISES: [&str; 4] = [
    "The compiler and linker report the actual partitions, section placements and discarded inputs.",
    "The Linux x86-64 loader preserves file-backed RX bytes and applies recorded relative relocations in immutable RELRO.",
    "The deployment uses these providers, versions and eager bindings, without interposition or later rebinding.",
    "Control enters at the declared address with valid ABI inputs. Earlier straight-line instructions complete and earlier calls return normally.",
];

type Result<T> = std::result::Result<T, String>;
fn check(ok: bool, error: impl FnOnce() -> String) -> Result<()> {
    ok.then_some(()).ok_or_else(error)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub unit: String,
    pub definition: String,
    pub symbol: String,
    pub inlined: Vec<String>,
    pub dependencies: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub place: u64,
    pub displacement: i32,
    pub got: Option<u64>,
    pub destination: u64,
    /// Lengths of straight-line instructions preceding this call. Absent
    /// means that the relocation is checked only at the call instruction.
    pub from_entry: Option<Vec<usize>>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Placement {
    pub address: u64,
    pub file_offset: usize,
    pub segment: super::Elf64Segment,
    pub bytes: Vec<u8>,
    pub calls: Vec<Call>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Outcome {
    Open,
    Discarded {
        member: RlibMember,
        section: String,
    },
    Conditional {
        member: RlibMember,
        section: String,
        placement: Box<Placement>,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    pub definition: String,
    pub unit: String,
    pub symbol: String,
    pub outcome: Outcome,
}

pub struct Fragment<'a> {
    pub definition: &'a str,
    pub unit: &'a str,
    pub symbol: &'a str,
    pub proved: Option<(&'a RlibMember, &'a ElfFunctionSymbol, &'a [u8])>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Image {
    pub path: PathBuf,
    pub premises: Vec<String>,
    pub executable_sha256: String,
    pub elf_entry: u64,
    pub compiler_sha256: String,
    pub binary_items: Vec<(String, String, String)>,
    pub entry: Entry,
    pub entry_object_sha256: String,
    pub entry_address: u64,
    pub entry_code: Vec<u8>,
    pub link_map_sha256: String,
    pub garbage_collection_sha256: String,
    pub load: LoadManifest,
    pub instances: Vec<Instance>,
    pub executable: ProofStatus,
}

pub struct Inputs<'a> {
    pub binary: &'a Path,
    pub target: &'a Path,
    pub archive: &'a Path,
    pub dependencies: &'a str,
    pub map: &'a str,
    pub discarded: &'a str,
}

/// Decode from the start of the linked entry, independently of relocation
/// positions. The straight-line rule assumes normal service for each
/// instruction, including return from any preceding calls.
pub fn linear_path(code: &[u8], at: usize, indirect: bool) -> Option<Vec<usize>> {
    let features = RUST_BASELINE_X86_FEATURES
        .iter()
        .map(|s| s.to_string())
        .collect::<Vec<_>>();
    let decoded = decode_x86_64_function(code, &[], &features, false).ok()?;
    if !decoded.unadvertised_features.is_empty() {
        return None;
    }
    let mut path = Vec::new();
    for i in decoded.instructions.into_iter().take(128) {
        if i.offset + i.length == at.checked_add(4)? {
            let opcode = if indirect {
                &[0xff, 0x15][..]
            } else {
                &[0xe8][..]
            };
            return (i.mnemonic == "call" && code.get(i.offset..at) == Some(opcode))
                .then_some(path);
        }
        if !matches!(
            i.mnemonic.as_str(),
            "push" | "pop" | "mov" | "lea" | "and" | "or" | "xor" | "add" | "sub" | "nop" | "call"
        ) {
            return None;
        }
        path.push(i.length);
    }
    None
}

/// Parse the four numeric fields of lld's input-section records. Keep the
/// entire input path and section, including any spaces in the path.
fn sections(map: &str) -> Result<BTreeMap<&str, (u64, u64)>> {
    let mut sections = BTreeMap::new();
    for line in map.lines() {
        let Some((fields, record)) = line.split_once('/') else {
            continue;
        };
        if !record.contains(":(.text.") {
            continue;
        }
        let cols = fields.split_ascii_whitespace().collect::<Vec<_>>();
        let [address, lma, size, _] = cols.as_slice() else {
            continue;
        };
        let hex = |s: &str| u64::from_str_radix(s, 16).map_err(|e| e.to_string());
        let key = &line[fields.len()..];
        let location = (hex(address)?, hex(size)?);
        check(
            address == lma && sections.insert(key, location).is_none(),
            || format!("ambiguous link map placement {key}"),
        )?;
    }
    Ok(sections)
}

struct Link<'a> {
    data: &'a [u8],
    tables: LinkedElfTables,
    envelope: Elf64Envelope,
    sections: BTreeMap<&'a str, (u64, u64)>,
    inputs: &'a Inputs<'a>,
}

impl Link<'_> {
    fn location(&self, key: &str, f: &ElfFunctionSymbol) -> Result<u64> {
        let &(address, size) = self
            .sections
            .get(key)
            .ok_or_else(|| format!("missing link map section {key}"))?;
        check(
            f.offset_in_section == 0
                && f.size as u64 == size
                && size > 0
                && self.tables.text_symbols.get(&f.name) == Some(&(address, size)),
            || format!("wrong section or symbol extent for {}", f.name),
        )?;
        Ok(address)
    }

    fn placement(
        &self,
        fragment: &Fragment<'_>,
        entry: &Entry,
        caller: &ElfFunctionSymbol,
        base: u64,
        linked: &[u8],
    ) -> Result<Outcome> {
        let Some((member, f, bytes)) = fragment.proved else {
            return Ok(Outcome::Open);
        };
        check(
            f.name == fragment.symbol
                && member.name.ends_with(&format!(".{}.rcgu.o", fragment.unit))
                && f.section_name == format!(".text.{}", f.name)
                && f.bytes_sha256 == sha256_bytes(bytes)
                && f.size == bytes.len(),
            || format!("wrong archive identity for {}", fragment.definition),
        )?;
        let key = format!(
            "{}({}):({})",
            self.inputs.archive.display(),
            member.name,
            f.section_name
        );
        let removed = format!("removing unused section {key}");
        let count = self
            .inputs
            .discarded
            .lines()
            .filter(|line| *line == removed)
            .count();
        if count > 0 {
            check(
                count == 1
                    && !self.sections.contains_key(key.as_str())
                    && !self.tables.text_symbols.contains_key(&f.name)
                    && !self
                        .tables
                        .text_relocs
                        .values()
                        .any(|(_, name, _, _, _)| name == &f.name)
                    && !caller.relocations.iter().any(|r| r.symbol_name == f.name),
                || format!("discarded section still referenced: {}", f.name),
            )?;
            return Ok(Outcome::Discarded {
                member: member.clone(),
                section: f.section_name.clone(),
            });
        }
        if !self.sections.contains_key(key.as_str())
            && !self.tables.text_symbols.contains_key(&f.name)
        {
            // An unextracted member is not a GC proof.
            return Ok(Outcome::Open);
        }
        if !f.relocations.is_empty() {
            return Ok(Outcome::Open);
        }
        let address = self.location(&key, f)?;
        let (file_offset, index, code) =
            mapped_function(self.data, &self.envelope, &self.tables, &f.name)
                .map_err(|e| e.to_string())?;
        check(code == bytes, || {
            format!("substituted linked bytes for {}", f.name)
        })?;
        let calls = self.calls(entry, caller, linked, base, fragment, address)?;
        Ok(Outcome::Conditional {
            member: member.clone(),
            section: f.section_name.clone(),
            placement: Box::new(Placement {
                address,
                file_offset,
                segment: self.envelope.segments[index].clone(),
                bytes: code.to_vec(),
                calls,
            }),
        })
    }

    fn calls(
        &self,
        entry: &Entry,
        caller: &ElfFunctionSymbol,
        linked: &[u8],
        base: u64,
        fragment: &Fragment<'_>,
        address: u64,
    ) -> Result<Vec<Call>> {
        if !entry.dependencies.iter().any(|d| d == fragment.definition) {
            return Ok(vec![]);
        }
        let features = RUST_BASELINE_X86_FEATURES
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>();
        let Ok(decoded) =
            decode_x86_64_function(&caller.raw_bytes, &caller.relocations, &features, false)
        else {
            return Ok(vec![]);
        };
        let mut calls = Vec::new();
        for insn in decoded.instructions {
            let Some(r) = insn.relocation else { continue };
            if r.symbol_name != fragment.symbol || insn.mnemonic != "call" {
                continue;
            }
            let bad = || {
                format!(
                    "relocation to {} at entry offset {:#x} differs",
                    fragment.symbol, r.offset_in_function
                )
            };
            let offset = r.offset_in_function;
            let place = base.checked_add(offset as u64).ok_or_else(bad)?;
            let (kind, name, section, symbol, addend) =
                self.tables.text_relocs.get(&place).ok_or_else(bad)?;
            let opcode = match r.r_type {
                4 => &[0xe8][..],
                9 => &[0xff, 0x15][..],
                _ => continue,
            };
            check(
                r.addend == -4
                    && r.patch_width == 4
                    && r.is_undefined
                    && *kind == r.r_type
                    && *addend == r.addend
                    && *name == r.symbol_name
                    && *section != 0
                    && *symbol == address
                    && insn.offset + opcode.len() == offset
                    && insn.length == opcode.len() + 4
                    && caller.raw_bytes.get(insn.offset..offset) == Some(opcode)
                    && caller.raw_bytes.get(offset..offset + 4) == Some(&[0; 4])
                    && linked.get(insn.offset..offset) == Some(opcode),
                bad,
            )?;
            let patch = linked.get(offset..offset + 4).ok_or_else(bad)?;
            let displacement = i32::from_le_bytes(patch.try_into().map_err(|_| bad())?);
            let value = place
                .checked_add(4)
                .and_then(|p| p.checked_add_signed(displacement as i64))
                .ok_or_else(bad)?;
            let (got, destination) = if *kind == 9 {
                let addend = self
                    .tables
                    .got_relative
                    .get(&value)
                    .and_then(|v| u64::try_from(*v).ok())
                    .ok_or_else(bad)?;
                check(
                    value.is_multiple_of(8)
                        && self.envelope.segments.iter().any(|s| {
                            s.p_type == PT_GNU_RELRO
                                && value >= s.virtual_address
                                && value.checked_add(8).is_some_and(|end| {
                                    end <= s.virtual_address.saturating_add(s.file_size)
                                })
                        })
                        && addend == address,
                    bad,
                )?;
                (Some(value), addend)
            } else {
                check(value == address, bad)?;
                (None, value)
            };
            calls.push(Call {
                place,
                displacement,
                got,
                destination,
                from_entry: linear_path(linked, offset, got.is_some()),
            });
        }
        Ok(calls)
    }
}

pub fn capture(
    inputs: &Inputs<'_>,
    compiler_sha256: String,
    binary_items: Vec<(String, String, String)>,
    entry: Entry,
    fragments: &[Fragment<'_>],
) -> Result<Image> {
    let read = |p: &Path| read_regular_bytes(p).map_err(|e| e.to_string());
    let data = read(inputs.binary)?;
    let image = inspect_linked_elf64_binary(&data).map_err(|e| e.to_string())?;
    let deps = loader::dependencies(inputs.binary, inputs.dependencies)?;
    check(deps.contains(inputs.archive), || {
        format!(
            "the exact checked archive {} is absent from the link inputs",
            inputs.archive.display()
        )
    })?;
    let link = Link {
        data: &data,
        tables: parse_linked_elf_tables(&data).map_err(|e| e.to_string())?,
        envelope: inspect_elf64_envelope(&data).map_err(|e| e.to_string())?,
        sections: sections(inputs.map)?,
        inputs,
    };
    check(
        image.rela_text_count > 0
            && image.rela_text_count == link.tables.text_relocs.len()
            && image.got_relative_count == link.tables.got_relative.len()
            && !link.envelope.dynamic_tags.contains(&22),
        || "expected distinct retained relocations and immutable text".into(),
    )?;
    let mut candidates = deps.iter().filter(|p| {
        p.parent() == inputs.binary.parent()
            && p.file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|name| name.ends_with(&format!(".{}.rcgu.o", entry.unit)))
    });
    let path = candidates.next().ok_or("missing entry object")?;
    check(candidates.next().is_none(), || {
        "ambiguous entry object".into()
    })?;
    let object = parse_elf64_object_bytes(&read(path)?, path.to_str().ok_or("non-UTF8 input")?)
        .map_err(|e| e.to_string())?;
    let caller = object
        .get_function(&entry.symbol)
        .map_err(|e| e.to_string())?;
    let key = format!("{}:({})", path.display(), caller.section_name);
    let entry_address = link.location(&key, caller)?;
    let (_, _, code) = mapped_code(&data, &link.envelope, &link.tables, &entry.symbol)
        .map_err(|e| e.to_string())?;
    let instances = fragments
        .iter()
        .map(|f| {
            Ok(Instance {
                definition: f.definition.into(),
                unit: f.unit.into(),
                symbol: f.symbol.into(),
                outcome: link.placement(f, &entry, caller, entry_address, code)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let load = loader::observe(inputs.binary, &image, &deps)?;
    Ok(Image {
        path: inputs
            .binary
            .strip_prefix(inputs.target)
            .map_err(|e| e.to_string())?
            .to_owned(),
        premises: PREMISES.iter().map(|s| s.to_string()).collect(),
        executable_sha256: image.sha256,
        elf_entry: image.entry,
        compiler_sha256,
        binary_items,
        entry,
        entry_object_sha256: object.object_sha256,
        entry_address,
        entry_code: code.to_vec(),
        link_map_sha256: sha256_bytes(inputs.map.as_bytes()),
        garbage_collection_sha256: sha256_bytes(inputs.discarded.as_bytes()),
        load,
        instances,
        executable: ProofStatus::Unproved,
    })
}
