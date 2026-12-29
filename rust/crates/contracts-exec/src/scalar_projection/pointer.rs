//! A complete x86-64 method returning a null pointer or the address of
//! an immutable string. Inline selections share the same relocation checks.
use super::{bad, read_header, record_layout, target, Body, Record};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners, Elf64Envelope},
    target_x86_64::{
        elf_obj::{
            ElfFunctionSymbol, ElfObjectArtifact, ET_DYN, ET_EXEC, PT_LOAD, SHF_ALLOC,
            SHT_PROGBITS, SHT_SYMTAB,
        },
        parse_elf64_object_bytes,
    },
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const PF_R: u32 = 4;

pub(super) fn literal(ir: &str, global: &str, text: &str) -> Result<()> {
    if text.contains('\0')
        || text.len() > 4096
        || !global.starts_with('@')
        || !global[1..]
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_'))
    {
        return Err("unsupported literal or symbol".into());
    }
    let value = initializer(text);
    let expected = format!(
        "{global} = private unnamed_addr constant [{} x i8] {value}, align 1",
        text.len() + 1
    );
    if ir.lines().filter(|l| *l == expected).count() != 1 {
        return Err("selected LLVM string differs from rule".into());
    }
    Ok(())
}

pub(super) fn initializer(text: &str) -> String {
    let mut init = String::new();
    for b in text.bytes() {
        if (32..=126).contains(&b) && !matches!(b, b'"' | b'\\') {
            init.push(char::from(b));
        } else {
            init.push_str(&format!("\\{b:02X}"));
        }
    }
    if text.is_empty() {
        "zeroinitializer".to_string()
    } else {
        format!("c\"{init}\\00\"")
    }
}

pub(super) fn string_at(data: &[u8], offset: usize, text: &str) -> bool {
    data.get(offset..)
        .and_then(|s| s.strip_prefix(text.as_bytes()))
        .is_some_and(|tail| tail.first() == Some(&0))
}

pub(super) struct LiteralMap<'a> {
    pub symbol: &'a ElfFunctionSymbol,
    pub object: &'a ElfObjectArtifact,
    pub raw: &'a [u8],
    pub image: &'a [u8],
    pub envelope: &'a Elf64Envelope,
}

impl LiteralMap<'_> {
    pub fn check(&self, patch: usize, address: u32, text: &str) -> Result<Value> {
        self.storage(patch, address, text, None)
    }

    pub(super) fn storage(
        &self,
        patch: usize,
        address: u32,
        text: &str,
        padded: Option<(&str, usize)>,
    ) -> Result<Value> {
        if address == 0 || self.envelope.file_type != ET_EXEC {
            return Err("expected a nonzero fixed literal address".into());
        }
        let r = self
            .symbol
            .relocations
            .iter()
            .find(|r| r.offset_in_function == patch)
            .ok_or("missing literal relocation")?;
        let (relocation, width) = if padded.is_some() { (1, 8) } else { (10, 4) };
        if r.r_type != relocation
            || r.patch_width != width
            || r.is_undefined
            || r.symbol_type != "SECTION"
            || r.symbol_bind != "LOCAL"
            || r.symbol_section.as_ref() != Some(&r.symbol_name)
        {
            return Err("expected an absolute relocation against a local string section".into());
        }
        let mut sections = self
            .object
            .sections
            .iter()
            .filter(|s| s.name == r.symbol_name);
        let section = sections.next().ok_or("missing string section")?;
        // The object parser already checked the relocation's symbol index.
        // Use the addend alone only for a zero-valued section symbol.
        let symbols = self
            .object
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .ok_or("missing symbol table")?;
        let value = symbols.sh_offset + r.symbol_index * 24 + 8;
        if self.raw.get(value..value + 8) != Some(&[0; 8]) {
            return Err("nonzero base on literal section relocation".into());
        }
        let off = usize::try_from(r.addend)?;
        if sections.next().is_some()
            || section.sh_type != SHT_PROGBITS
            || !string_at(
                &self.raw[section.sh_offset..section.sh_offset + section.sh_size],
                off,
                text,
            )
        {
            return Err("object relocation does not name the expected string".into());
        }
        let bytes = if let Some((name, total)) = padded {
            const SHF_GROUP: u64 = 0x200;
            if section.name != name
                || off != 0
                || section.sh_flags != (SHF_ALLOC | SHF_GROUP)
                || section.sh_addralign != 32
                || section.sh_entsize != 0
                || section.sh_size != total
                || address & 31 != 0
                || total <= text.len()
                || self.raw[section.sh_offset + text.len()..section.sh_offset + total]
                    .iter()
                    .any(|v| *v != 0)
            {
                return Err("invalid padded literal section".into());
            }
            total
        } else {
            if section.sh_flags != (SHF_ALLOC | SHF_MERGE | SHF_STRINGS) || section.sh_entsize != 1
            {
                return Err("invalid merged string section".into());
            }
            text.len() + 1
        };
        let address = u64::from(address);
        let end = address + bytes as u64;
        let mut mappings = self.envelope.segments.iter().filter(|s| {
            s.p_type == PT_LOAD
                && s.virtual_address < end
                && s.virtual_address.saturating_add(s.memory_size) > address
        });
        let seg = mappings.next().ok_or("unmapped literal pointer")?;
        let delta = address.checked_sub(seg.virtual_address).ok_or_else(bad)?;
        let file_offset = usize::try_from(seg.offset.checked_add(delta).ok_or_else(bad)?)?;
        if mappings.next().is_some()
            || seg.flags != PF_R
            || end - seg.virtual_address > seg.file_size.min(seg.memory_size)
            || self
                .image
                .get(file_offset..file_offset.checked_add(bytes).ok_or_else(bad)?)
                != Some(&self.raw[section.sh_offset + off..section.sh_offset + off + bytes])
        {
            return Err("linked literal does not match a unique read-only mapping".into());
        }
        Ok(
            json!({"text":text,"address":address,"file_offset":file_offset,"segment":seg.index,
            "section":section.name,"addend":off}),
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Returned {
    Null,
    Literal(String),
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Method {
    pub symbol: String,
    pub receiver: String,
    pub inline: bool,
    pub value: Returned,
}

impl Method {
    pub fn body(&self, address: u32) -> Result<Body> {
        let bytes = match &self.value {
            Returned::Null if address == 0 => vec![0x31, 0xc0, 0xc3],
            Returned::Literal(_) if address != 0 => {
                let mut code = vec![0xb8];
                code.extend(address.to_le_bytes());
                code.push(0xc3);
                code
            }
            _ => return Err(bad().into()),
        };
        Ok(Body::leaf(&self.symbol, &bytes))
    }
}

fn llvm(f: &Method, record: &Record, ir: &str) -> Result<()> {
    let mut lines = if f.inline {
        read_header(ir, &f.symbol, "ptr", true, false, record)?
    } else {
        // A fully optimized method need not use the receiver at all.
        let result = if f.value == Returned::Null {
            "ptr"
        } else {
            "nonnull ptr"
        };
        let prefix = format!(
            "define hidden noundef {result} @{}(ptr nonnull readnone align {} captures(none) %0) ",
            f.symbol, record.record_align
        );
        let mut lines = ir.lines();
        let attrs = lines
            .find_map(|line| line.strip_prefix(&prefix))
            .ok_or("missing constant pointer method")?;
        attrs
            .strip_prefix("unnamed_addr #")
            .or_else(|| attrs.strip_prefix("local_unnamed_addr #"))
            .and_then(|a| a.strip_suffix(" align 2 {"))
            .ok_or("unexpected pointer method attributes")?
            .parse::<usize>()?;
        lines
    };
    let value = lines
        .next()
        .and_then(|l| l.strip_prefix("  ret ptr "))
        .ok_or("expected direct pointer return")?;
    if lines.next() != Some("}") {
        return Err(bad().into());
    }
    match &f.value {
        Returned::Null if value == "null" => Ok(()),
        Returned::Literal(text) => literal(ir, value, text),
        _ => Err(bad().into()),
    }
}

pub fn check(f: &Method, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let (record, _) = record_layout(layout, &f.receiver, None)?;
    llvm(f, &record, ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "pointer object")?;
    let symbol = obj.get_function(&f.symbol)?;
    if symbol.binding != if f.inline { "WEAK" } else { "GLOBAL" } {
        return Err("unexpected pointer method linkage".into());
    }
    let data = read_regular_bytes(image)?;
    let envelope = inspect_elf64_envelope(&data)?;
    if !matches!(envelope.file_type, ET_EXEC | ET_DYN) {
        return Err(bad().into());
    }
    let tables = parse_linked_with_owners(&data, &BTreeMap::new())?;
    let (file_offset, segment, code) = mapped_function(&data, &envelope, &tables, &f.symbol)?;
    let (address, storage) = match &f.value {
        Returned::Null => {
            f.body(0)?.check_object(&obj)?;
            (0, Value::Null)
        }
        Returned::Literal(text) => {
            let [0xb8, a, b, c, d, 0xc3] = code else {
                return Err("expected mov eax, imm32 and ret".into());
            };
            if symbol.raw_bytes != [0xb8, 0, 0, 0, 0, 0xc3] || symbol.relocations.len() != 1 {
                return Err("unexpected literal function or relocation count".into());
            }
            let address = u32::from_le_bytes([*a, *b, *c, *d]);
            let map = LiteralMap {
                symbol,
                object: &obj,
                raw: &raw,
                image: &data,
                envelope: &envelope,
            };
            (address, map.check(1, address, text)?)
        }
    };
    let body = f.body(address)?;
    if body.code != hex::encode(code) {
        return Err("linked pointer return changed".into());
    }
    let location = json!({"symbol":f.symbol,"address":tables.text_symbols[&f.symbol].0,
        "size":code.len(),"calls":body.calls,"file_offset":file_offset,"segment":segment});
    Ok(
        json!({"projection":f,"record":record,"body":body,"returned_address":address,"literal":storage,
        "object_sha256":obj.object_sha256,"layout_sha256":sha256_bytes(layout.as_bytes()),
        "llvm_sha256":sha256_bytes(ir.as_bytes()),"linked_image":{"sha256":envelope.sha256,"locations":[location]}}),
    )
}
