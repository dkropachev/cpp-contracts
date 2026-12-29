//! Sanitized inline word getters on aligned records of 64-bit fields.
//! The receiver and shadow branches are independent. Both must bypass
//! their handlers before the machine can read the selected field.
use super::{
    access, bad,
    receiver::{receiver_prefix, Method, HANDLER},
    sanitizer, target, Access, Body, Field, Record, Result,
};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners},
    target_x86_64::{elf_obj::ET_EXEC, parse_elf64_object_bytes},
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

pub const PREMISE: &str = "The non-null receiver in RDI denotes the live eight-byte-aligned record. The field address does not wrap. The ASan byte at (field address >> 3) + 2147450880 is readable, stable and zero. The return address is valid and the 40 bytes below it are private writable stack. Neither sanitizer handler runs on this domain.";
const ASAN: &str = "__asan_report_load8";

fn offset(f: &Field, a: &Access) -> Result<u8> {
    let n = u8::try_from(a.offset).map_err(|_| bad())?;
    if f.write
        || !f.inline
        || f.boolean
        || f.bits != 64
        || f.signed
        || f.value_type.is_some()
        || f.nested_record.is_some()
        || f.local_file.is_some()
        || a.bits != 64
        || a.record_align != 8
        || a.dsize != a.size
        || !a.size.is_multiple_of(8)
        || n > 127
        || !n.is_multiple_of(8)
        || usize::from(n) + 8 > a.dsize
    {
        return Err(bad());
    }
    Ok(n)
}

pub(super) fn operation(f: &Field, layout: &str, ir: &str) -> Result<String> {
    let a = access(layout, f)?;
    let index = offset(f, &a)? / 8;
    let mut types = ["class", "struct"]
        .into_iter()
        .map(|tag| format!("%\"{tag}.{}\"", f.receiver))
        .filter(|ty| {
            let head = format!("{ty} = type {{ ");
            let mut defs = ir.lines().filter_map(|l| l.strip_prefix(&head));
            let Some(fields) = defs.next().and_then(|v| v.strip_suffix(" }")) else {
                return false;
            };
            defs.next().is_none()
                && fields.split(", ").count() == a.size / 8
                && fields.split(", ").all(|t| t == "i64")
        });
    let ty = types.next().ok_or_else(bad)?;
    if types.next().is_some() {
        return Err(bad());
    }
    let field = &f.name;
    Ok(format!(
        "  %{field} = getelementptr inbounds nuw {ty}, ptr %this1, i32 0, i32 {index}, !dbg !N
  %5 = ptrtoint ptr %{field} to i64, !dbg !N
  %6 = lshr i64 %5, 3, !dbg !N
  %7 = add i64 %6, 2147450880, !dbg !N
  %8 = inttoptr i64 %7 to ptr, !dbg !N
  %9 = load i8, ptr %8, align 1, !dbg !N
  %10 = icmp ne i8 %9, 0, !dbg !N
  br i1 %10, label %11, label %12, !dbg !N

11:                                               ; preds = %cont
  call void @{ASAN}(i64 %5) #N, !dbg !N
  unreachable, !dbg !N

12:                                               ; preds = %cont
  %13 = load i64, ptr %{field}, align 8, !dbg !N
"
    ))
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Guard {
    descriptor: u64,
    receiver_handler: u64,
    shadow_handler: u64,
}

fn encoding(n: u8) -> Result<(Vec<u8>, usize)> {
    let (stack, slot) = if n == 0 { (16, 0xf0) } else { (32, 0xe8) };
    let (mut code, data) = receiver_prefix(false, stack, 8)?;
    if data != 50 {
        return Err(bad());
    }
    code.extend([0x48, 0x8b, 0x45, 0xf0]);
    if n != 0 {
        // ADD imm8 sign-extends. The checked positive offset fits i8.
        code.extend([0x48, 0x83, 0xc0, n, 0x48, 0x89, 0x45, slot]);
    }
    // SHR 3, compare [RAX + 0x7fff8000] with zero, JE past the call.
    code.extend(hex::decode("48c1e80380b80080ff7f007409").map_err(|_| bad())?);
    code.extend([0x48, 0x8b, 0x7d, slot, 0xe8]);
    let call = code.len();
    code.extend([0; 4]);
    code.extend([
        0x48, 0x8b, 0x45, slot, 0x48, 0x8b, 0x00, 0x48, 0x83, 0xc4, stack, 0x5d, 0xc3,
    ]);
    Ok((code, call))
}

impl Guard {
    fn bind(&self, symbol: &str, pc: u64, n: u8) -> Result<Body> {
        let (mut code, call) = encoding(n)?;
        if self.descriptor == 0
            || self.receiver_handler == 0
            || self.shadow_handler == 0
            || self.receiver_handler == self.shadow_handler
        {
            return Err(bad());
        }
        code[50..58].copy_from_slice(&self.descriptor.to_le_bytes());
        for (site, handler) in [(59, self.receiver_handler), (call, self.shadow_handler)] {
            let next = pc.checked_add(site as u64 + 4).ok_or_else(bad)?;
            let disp = i32::try_from(i128::from(handler) - i128::from(next)).map_err(|_| bad())?;
            code[site..site + 4].copy_from_slice(&disp.to_le_bytes());
        }
        Ok(Body {
            symbol: symbol.into(),
            code: hex::encode(code),
            calls: BTreeMap::from([(59, HANDLER.into()), (call, ASAN.into())]),
        })
    }
}

pub fn validate(b: &Value, name: &str) -> Result<u8> {
    let f: Field = serde_json::from_value(b["projection"].clone()).map_err(|_| bad())?;
    let a: Access = serde_json::from_value(b["access"].clone()).map_err(|_| bad())?;
    let g: Guard = serde_json::from_value(b["shadow_guard"].clone()).map_err(|_| bad())?;
    let n = offset(&f, &a)?;
    let [loc] = b["linked_image"]["locations"]
        .as_array()
        .ok_or_else(bad)?
        .as_slice()
    else {
        return Err(bad());
    };
    let body = g.bind(&f.symbol, loc["address"].as_u64().ok_or_else(bad)?, n)?;
    if f.name != name
        || b["body"] != json!(body)
        || loc["size"] != body.code.len() / 2
        || loc["symbol"] != f.symbol
        || loc["calls"] != json!(body.calls)
    {
        return Err(bad());
    }
    Ok(n)
}

pub fn check(
    fields: &[Field],
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Vec<Value>> {
    target(ir)?;
    if fields.is_empty() {
        return Err(bad());
    }
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "sanitized field")?;
    let image = read_regular_bytes(image)?;
    let elf = inspect_elf64_envelope(&image)?;
    if elf.file_type != ET_EXEC {
        return Err(bad());
    }
    let tables = parse_linked_with_owners(&image, &BTreeMap::new())?;
    for name in [HANDLER, ASAN] {
        mapped_function(&image, &elf, &tables, name)?;
    }
    let layout_sha = sha256_bytes(layout.as_bytes());
    let ir_sha = sha256_bytes(ir.as_bytes());
    let mut reports = Vec::with_capacity(fields.len());
    for f in fields {
        let a = access(layout, f)?;
        let n = offset(f, &a)?;
        let record = Record {
            size: a.size,
            dsize: a.dsize,
            record_align: a.record_align,
        };
        Method::Load(f.clone()).llvm(layout, &record, ir)?;
        let function = obj.get_function(&f.symbol)?;
        let (code, call) = encoding(n)?;
        let [data, receiver, shadow] = function.relocations.as_slice() else {
            return Err(bad());
        };
        if function.binding != "WEAK" || function.raw_bytes != code {
            return Err(bad());
        }
        sanitizer::relocations(&obj, data, receiver, 50, 59, HANDLER)?;
        sanitizer::runtime_call(shadow, call, ASAN)?;
        let (file_offset, segment, linked) = mapped_function(&image, &elf, &tables, &f.symbol)?;
        let address = tables.text_symbols[&f.symbol].0;
        let g = Guard {
            descriptor: sanitizer::descriptor(&elf, linked, 50)?,
            receiver_handler: tables.text_symbols[HANDLER].0,
            shadow_handler: tables.text_symbols[ASAN].0,
        };
        let body = g.bind(&f.symbol, address, n)?;
        if body.code != hex::encode(linked) {
            return Err(bad());
        }
        let loc = json!({"symbol":f.symbol,"address":address,"size":linked.len(),"calls":body.calls,"file_offset":file_offset,"segment":segment});
        let b = json!({"projection":f,"access":a,"body":body,"shadow_guard":g,"layout_sha256":layout_sha,"llvm_sha256":ir_sha,"object_sha256":obj.object_sha256,"linked_image":{"sha256":elf.sha256,"locations":[loc]}});
        validate(&b, &f.name)?;
        reports.push(b);
    }
    Ok(reports)
}
