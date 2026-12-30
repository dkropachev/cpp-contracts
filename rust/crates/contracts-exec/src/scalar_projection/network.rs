//! A single System V argument passed to a C byte-order conversion.
//! Check the resolved PLT entry and its dynamic relocation independently
//! of section names. Resolution by the running loader is a premise.
use super::{bad, sanitizer, target, Body, Result};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_elf_tables, Elf64Envelope},
    target_x86_64::{
        elf_obj::{ET_EXEC, PT_LOAD},
        parse_elf64_object_bytes,
    },
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Conversion {
    pub symbol: String,
    pub parameter: String,
    pub bits: u8,
    pub callee: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Import {
    address: u64,
    slot: u64,
    symbol_index: u32,
    stub: String,
}

fn mapping<'a>(
    image: &'a [u8],
    elf: &Elf64Envelope,
    addr: u64,
    n: u64,
    flags: u32,
) -> Option<&'a [u8]> {
    let end = addr.checked_add(n)?;
    let mut matches = elf.segments.iter().filter(|s| {
        s.p_type == PT_LOAD
            && s.virtual_address < end
            && addr < s.virtual_address.saturating_add(s.memory_size)
    });
    let seg = matches.next()?;
    let delta = addr.checked_sub(seg.virtual_address)?;
    if matches.next().is_some()
        || seg.flags != flags
        || delta.checked_add(n)? > seg.file_size
        || seg.file_size > seg.memory_size
    {
        return None;
    }
    let off = seg.offset.checked_add(delta)?;
    image.get(usize::try_from(off).ok()?..usize::try_from(off.checked_add(n)?).ok()?)
}
fn word(bytes: &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?))
}
fn jump_slot(pc: u64, bytes: &[u8]) -> Option<u64> {
    let [0xff, 0x25, disp @ ..] = bytes else {
        return None;
    };
    pc.checked_add(6)?
        .checked_add_signed(i64::from(i32::from_le_bytes(disp.try_into().ok()?)))
}

fn import(image: &[u8], elf: &Elf64Envelope, address: u64, name: &str) -> Option<Import> {
    let stub = mapping(image, elf, address, 6, 5)?;
    let slot = jump_slot(address, stub)?;
    if !slot.is_multiple_of(8) {
        return None;
    }
    mapping(image, elf, slot, 8, 6)?;
    let mut dynamic = elf.segments.iter().filter(|s| s.p_type == 2);
    let seg = dynamic.next()?;
    if dynamic.next().is_some() || !seg.file_size.is_multiple_of(16) {
        return None;
    }
    let entries = mapping(image, elf, seg.virtual_address, seg.file_size, 6)?;
    let mut tags = BTreeMap::new();
    let mut terminated = false;
    for entry in entries.as_chunks::<16>().0 {
        let tag = word(entry)?;
        if tag == 0 {
            terminated = true;
            break;
        }
        // PLTRELSZ, STRTAB, SYMTAB, STRSZ, SYMENT, PLTREL, JMPREL
        if matches!(tag, 2 | 5 | 6 | 10 | 11 | 20 | 23)
            && tags.insert(tag, word(&entry[8..])?).is_some()
        {
            return None;
        }
    }
    let size = *tags.get(&2)?;
    if !terminated || !size.is_multiple_of(24) || *tags.get(&11)? != 24 || *tags.get(&20)? != 7 {
        return None;
    }
    let table = mapping(image, elf, *tags.get(&23)?, size, 4)?;
    let mut jumps = table.as_chunks::<24>().0.iter().filter(|&row| word(row) == Some(slot));
    let row = jumps.next()?;
    let info = word(&row[8..])?;
    // Exactly one R_X86_64_JUMP_SLOT with zero addend.
    if jumps.next().is_some() || info as u32 != 7 || word(&row[16..])? != 0 {
        return None;
    }
    let index = info >> 32;
    let sym = mapping(
        image,
        elf,
        tags.get(&6)?.checked_add(index.checked_mul(24)?)?,
        24,
        4,
    )?;
    // STB_GLOBAL, STT_FUNC, default visibility, undefined, no local value.
    if index == 0 || sym[4..8] != [0x12, 0, 0, 0] || word(&sym[8..])? != 0 || word(&sym[16..])? != 0
    {
        return None;
    }
    let names = mapping(image, elf, *tags.get(&5)?, *tags.get(&10)?, 4)?;
    let offset = u32::from_le_bytes(sym[..4].try_into().ok()?) as usize;
    if names.get(offset..)?.split(|b| *b == 0).next()? != name.as_bytes()
        || *names.get(offset.checked_add(name.len())?)? != 0
    {
        return None;
    }
    Some(Import {
        address,
        slot,
        symbol_index: index as u32,
        stub: hex::encode(stub),
    })
}

impl Conversion {
    fn encoding(&self) -> Result<(Vec<u8>, usize)> {
        // PUSH RBP, establish frame, reserve 16 bytes. The 16-bit
        // argument is spilled through AX and reloaded with MOVZX.
        let spill = match (self.bits, self.callee.as_str()) {
            (16, "ntohs" | "htons") => "6689f8668945fe0fb77dfe",
            (32, "ntohl" | "htonl") => "897dfc8b7dfc",
            _ => return Err(bad()),
        };
        let bytes = hex::decode(format!("554889e54883ec10{spill}e8000000004883c4105dc3"))
            .map_err(|_| bad())?;
        let call = bytes.len() - 10;
        Ok((bytes, call))
    }
    fn bind(&self, pc: u64, import: &Import) -> Result<Body> {
        let (mut bytes, call) = self.encoding()?;
        if import.address == 0
            || import.slot == 0
            || !import.slot.is_multiple_of(8)
            || import.symbol_index == 0
            || jump_slot(
                import.address,
                &hex::decode(&import.stub).map_err(|_| bad())?,
            ) != Some(import.slot)
        {
            return Err(bad());
        }
        let next = pc.checked_add(call as u64 + 4).ok_or_else(bad)?;
        let rel =
            i32::try_from(i128::from(import.address) - i128::from(next)).map_err(|_| bad())?;
        bytes[call..call + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(Body {
            symbol: self.symbol.clone(),
            code: hex::encode(bytes),
            calls: BTreeMap::from([(call, self.callee.clone())]),
        })
    }
    fn llvm(&self, ir: &str) -> Result<()> {
        let p = &self.parameter;
        if p.is_empty() || !p.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Err(bad());
        }
        let (ext, width, alignment) = match self.bits {
            16 => ("zeroext ", "i16", 2),
            32 => ("", "i32", 4),
            _ => return Err(bad()),
        };
        let c = &self.callee;
        let declaration = format!(
            "declare dso_local {ext}{width} @{c}({width} noundef{}) #",
            if self.bits == 16 { " zeroext" } else { "" }
        );
        let head = format!(
            "define linkonce_odr hidden noundef {ext}{width} @{}({width} noundef {ext}%{p}) #",
            self.symbol
        );
        let mut defs = ir.lines().filter_map(|line| line.strip_prefix(&head));
        let id = defs
            .next()
            .and_then(|line| line.split_once(' '))
            .ok_or_else(bad)?
            .0;
        let attrs = format!("attributes #{id} = {{ mustprogress noinline nounwind optnone sanitize_address uwtable \"frame-pointer\"=\"all\" ");
        if defs.next().is_some()
            || id.parse::<u32>().is_err()
            || !ir.lines().any(|l| l.starts_with(&attrs))
            || ir.lines().filter(|l| l.starts_with(&declaration)).count() != 1
        {
            return Err(bad());
        }
        let body = ir
            .split_once(&format!("\n{head}"))
            .and_then(|(_, tail)| tail.split_once("\n}"))
            .ok_or_else(bad)?
            .0;
        let expected = format!(
            "{id} comdat !dbg !N !func_sanitize !N {{
entry:
  %{p}.addr = alloca {width}, align {alignment}, !annotation !N
  store {width} %{p}, ptr %{p}.addr, align {alignment}
    #dbg_declare(ptr %{p}.addr, !N, !DIExpression(), !N)
  %0 = load {width}, ptr %{p}.addr, align {alignment}, !dbg !N
  %call = call {ext}{width} @{c}({width} noundef {ext}%0) #N, !dbg !N
  ret {width} %call, !dbg !N"
        );
        if regex::Regex::new(r"([!#])[0-9]+")
            .unwrap()
            .replace_all(body, "${1}N")
            != expected
        {
            return Err(bad());
        }
        Ok(())
    }
}

pub fn validate(b: &Value) -> Result<()> {
    let f: Conversion = serde_json::from_value(b["projection"].clone()).map_err(|_| bad())?;
    let link: Import = serde_json::from_value(b["import"].clone()).map_err(|_| bad())?;
    let [loc] = b["linked_image"]["locations"]
        .as_array()
        .ok_or_else(bad)?
        .as_slice()
    else {
        return Err(bad());
    };
    let body = f.bind(loc["address"].as_u64().ok_or_else(bad)?, &link)?;
    if b["body"] != json!(body)
        || loc["size"] != body.code.len() / 2
        || loc["symbol"] != f.symbol
        || loc["calls"] != json!(body.calls)
    {
        return Err(bad());
    }
    Ok(())
}

pub fn check(f: Conversion, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let (bytes, call) = f.encoding()?;
    f.llvm(ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "network conversion")?;
    let function = obj.get_function(&f.symbol)?;
    let [rel] = function.relocations.as_slice() else {
        return Err(bad());
    };
    if function.binding != "WEAK" || function.raw_bytes != bytes {
        return Err(bad());
    }
    sanitizer::runtime_call(rel, call, &f.callee)?;
    let image = read_regular_bytes(image)?;
    let elf = inspect_elf64_envelope(&image)?;
    if elf.file_type != ET_EXEC {
        return Err(bad());
    }
    let tables = parse_linked_elf_tables(&image)?;
    let (offset, segment, linked) = mapped_function(&image, &elf, &tables, &f.symbol)?;
    let pc = tables.text_symbols[&f.symbol].0;
    let plt = *tables.plt_stubs.get(&f.callee).ok_or_else(bad)?;
    let link = import(&image, &elf, plt, &f.callee).ok_or_else(bad)?;
    let body = f.bind(pc, &link)?;
    if body.code != hex::encode(linked) {
        return Err(bad());
    }
    let loc = json!({"symbol":f.symbol,"address":pc,"size":linked.len(),"calls":body.calls,"file_offset":offset,"segment":segment});
    let report = json!({"projection":f,"import":link,"body":body,"object_sha256":obj.object_sha256,
        "llvm_sha256":sha256_bytes(ir.as_bytes()),"linked_image":{"sha256":elf.sha256,"locations":[loc]}});
    validate(&report)?;
    Ok(report)
}
