//! Debug non-static leaves with one Clang UBSan receiver check. Only a
//! live, aligned receiver skips the external call. The invalid path is
//! identified and bound, without assuming any behavior for its handler.
use super::{bad, pointer, record_layout, target, Body, Constant, Empty, Record, Result};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners},
    target_x86_64::{
        elf_obj::{ET_EXEC, PT_LOAD},
        parse_elf64_object_bytes,
    },
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

const HANDLER: &str = "__ubsan_handle_type_mismatch_v1";
pub const PREMISE: &str = "The selected Debug symbol receives a live non-null receiver aligned to eight bytes. The System V return address is valid and the 40 bytes below it are private writable stack storage. Invalid receivers and sanitizer runtime behavior are outside the proof.";

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum Method {
    Boolean(Constant),
    Pointer(pointer::Method),
    Empty(Empty),
}

impl Method {
    fn definition(&self) -> Result<(&str, &str, bool)> {
        match self {
            Self::Boolean(f) => Ok((&f.symbol, &f.receiver, true)),
            Self::Pointer(f) if f.inline && f.value == pointer::Returned::Null => {
                Ok((&f.symbol, &f.receiver, true))
            }
            Self::Empty(f)
                if !(f.entry_conditions.is_empty() || f.inline && f.parameter.is_some()) =>
            {
                Ok((&f.symbol, &f.receiver, f.inline))
            }
            _ => Err(bad()),
        }
    }
    fn parameter(&self) -> Option<&super::arguments::Parameter> {
        if let Self::Empty(f) = self {
            f.parameter.as_ref()
        } else {
            None
        }
    }

    fn llvm(&self, layout: &str, record: &Record, ir: &str) -> Result<()> {
        let (symbol, _, inline) = self.definition()?;
        let (result, ret) = match self {
            Self::Boolean(f) => ("noundef zeroext i1", format!("i1 {}", f.value)),
            Self::Pointer(_) => ("noundef ptr", "ptr null".into()),
            Self::Empty(_) => ("void", "void".into()),
        };
        let linkage = if inline {
            "linkonce_odr hidden"
        } else {
            "hidden"
        };
        let comdat = if inline { " comdat" } else { "" };
        let mut params = format!(
            "ptr noundef nonnull align 8 dereferenceable({}) %this",
            record.dsize
        );
        let mut allocas = String::new();
        let mut stores = String::new();
        let mut spill = |name: &str| {
            allocas.push_str(&format!(
                "  %{name}.addr = alloca ptr, align 8, !annotation !N\n"
            ));
            stores.push_str(&format!("  store ptr %{name}, ptr %{name}.addr, align 8\n    #dbg_declare(ptr %{name}.addr, !N, !DIExpression(), !N)\n"));
        };
        spill("this");
        let addr = if let Some(arg) = self.parameter() {
            let (r, _) = record_layout(layout, arg.ty.strip_suffix(" &").ok_or_else(bad)?, None)?;
            params.push_str(&format!(
                ", ptr noundef nonnull align {} dereferenceable({}) %{}",
                r.record_align, r.dsize, arg.name
            ));
            spill(&arg.name);
            ""
        } else {
            " unnamed_addr"
        };
        let head = format!("define {linkage} {result} @{symbol}({params}){addr} #");
        let mut defs = ir.lines().filter_map(|l| l.strip_prefix(&head));
        let (id, _) = defs
            .next()
            .and_then(|line| line.split_once(' '))
            .ok_or_else(bad)?;
        let attrs = format!("attributes #{id} = {{ mustprogress noinline nounwind optnone sanitize_address uwtable \"frame-pointer\"=\"all\" ");
        if defs.next().is_some()
            || id.parse::<u32>().is_err()
            || !ir.lines().any(|l| l.starts_with(&attrs))
        {
            return Err(bad());
        }
        let tail = ir.split_once(&format!("\n{head}")).ok_or_else(bad)?.1;
        let (body, _) = tail.split_once("\n}").ok_or_else(bad)?;
        let want = format!(
            "{id}{comdat} align 2 !dbg !N {{
entry:
{allocas}{stores}  %this1 = load ptr, ptr %this.addr, align 8
  %0 = icmp ne ptr %this1, null, !nosanitize !N
  %1 = ptrtoint ptr %this1 to i64, !nosanitize !N
  %2 = and i64 %1, 7, !nosanitize !N
  %3 = icmp eq i64 %2, 0, !nosanitize !N
  %4 = and i1 %0, %3, !nosanitize !N
  br i1 %4, label %cont, label %handler.type_mismatch, !prof !N, !nosanitize !N

handler.type_mismatch:                            ; preds = %entry
  call void @{HANDLER}(ptr @N, i64 %1) #N, !dbg !N, !nosanitize !N
  br label %cont, !dbg !N, !nosanitize !N

cont:                                             ; preds = %handler.type_mismatch, %entry
  ret {ret}, !dbg !N"
        );
        if Regex::new(r"([!#@])[0-9]+")
            .unwrap()
            .replace_all(body, "${1}N")
            != want
        {
            return Err(bad());
        }
        Ok(())
    }

    // Both encodings save RBP, allocate the frame, store the receiver
    // and copy it via RCX. SETNE checks for non-null. AND 7, SETE, AND,
    // TEST 1 and JNE +19 skip precisely the descriptor load and call.
    fn encoding(&self) -> Result<(Vec<u8>, usize)> {
        let extra = self.parameter().is_some();
        let stack = if extra { 32 } else { 16 };
        let saved = if extra { 0xe8 } else { 0xf0 };
        let mut bytes = vec![
            0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, stack, 0x48, 0x89, 0x7d, 0xf8,
        ];
        if extra {
            bytes.extend([0x48, 0x89, 0x75, 0xf0]);
        }
        bytes.extend([0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x89, 0x4d, saved]);
        bytes.extend(
            hex::decode("4883f9000f95c04883e1074883f9000f94c120c8a8017513").map_err(|_| bad())?,
        );
        bytes.extend([0x48, 0x8b, 0x75, saved, 0x48, 0xbf]);
        let data = bytes.len();
        bytes.extend([0; 8]);
        bytes.push(0xe8);
        bytes.extend([0; 4]);
        match self {
            Self::Boolean(c) => {
                bytes.extend(if c.value { [0xb0, 1] } else { [0x31, 0xc0] });
                bytes.extend([0x24, 1]);
            }
            Self::Pointer(_) => bytes.extend([0x31, 0xc0]),
            Self::Empty(_) => (),
        }
        bytes.extend([0x48, 0x83, 0xc4, stack, 0x5d, 0xc3]);
        Ok((bytes, data))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Guard {
    descriptor: u64,
    handler: u64,
    data_offset: usize,
    call_offset: usize,
    continuation: usize,
    stack_bytes: usize,
}

impl Guard {
    fn bind(&self, method: &Method, address: u64) -> Result<Body> {
        let (symbol, _, _) = method.definition()?;
        let (mut code, data) = method.encoding()?;
        let call = data + 9;
        if self.descriptor == 0
            || self.handler == 0
            || self.data_offset != data
            || self.call_offset != call
            || self.continuation != call + 4
            || self.stack_bytes != if method.parameter().is_some() { 40 } else { 24 }
        {
            return Err(bad());
        }
        let next = address
            .checked_add(self.continuation as u64)
            .ok_or_else(bad)?;
        let rel = i32::try_from(i128::from(self.handler) - i128::from(next)).map_err(|_| bad())?;
        code[data..data + 8].copy_from_slice(&self.descriptor.to_le_bytes());
        code[call..call + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(Body {
            symbol: symbol.to_owned(),
            code: hex::encode(code),
            calls: BTreeMap::from([(call, HANDLER.to_owned())]),
        })
    }
}

pub fn validate(backend: &Value) -> Result<()> {
    let method: Method =
        serde_json::from_value(backend["projection"].clone()).map_err(|_| bad())?;
    let guard: Guard =
        serde_json::from_value(backend["receiver_guard"].clone()).map_err(|_| bad())?;
    let [loc] = backend["linked_image"]["locations"]
        .as_array()
        .ok_or_else(bad)?
        .as_slice()
    else {
        return Err(bad());
    };
    let body = guard.bind(&method, loc["address"].as_u64().ok_or_else(bad)?)?;
    if backend["body"] != json!(body)
        || loc["symbol"] != body.symbol
        || loc["calls"] != json!(body.calls)
        || loc["size"] != body.code.len() / 2
        || backend["record"]["record_align"] != 8
    {
        return Err(bad());
    }
    Ok(())
}

pub fn check(method: Method, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let (symbol, receiver, inline) = method.definition()?;
    let (r, _) = record_layout(layout, receiver, None)?;
    if r.record_align != 8 {
        return Err(bad());
    }
    method.llvm(layout, &r, ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "guarded object")?;
    let function = obj.get_function(symbol)?;
    let (bytes, data) = method.encoding()?;
    let call = data + 9;
    let [location, runtime] = function.relocations.as_slice() else {
        return Err(bad());
    };
    if function.binding != if inline { "WEAK" } else { "GLOBAL" }
        || function.raw_bytes != bytes
        || location.r_type != 1
        || location.patch_width != 8
        || location.offset_in_function != data
        || location.is_undefined
        || location.symbol_name != ".data"
        || location.symbol_type != "SECTION"
        || location.addend < 0
        || !obj.sections.iter().any(|s| {
            s.name == ".data"
                && s.is_writable()
                && !s.is_executable()
                && (location.addend as usize) < s.sh_size
        })
        || runtime.r_type != 4
        || runtime.offset_in_function != call
        || runtime.patch_width != 4
        || runtime.symbol_name != HANDLER
        || !runtime.is_undefined
        || runtime.addend != -4
    {
        return Err(bad());
    }
    let image = read_regular_bytes(image)?;
    let elf = inspect_elf64_envelope(&image)?;
    if elf.file_type != ET_EXEC {
        return Err(bad());
    }
    let tables = parse_linked_with_owners(&image, &BTreeMap::new())?;
    let (file_offset, segment, linked) = mapped_function(&image, &elf, &tables, symbol)?;
    let (address, _) = tables.text_symbols[symbol];
    mapped_function(&image, &elf, &tables, HANDLER)?;
    let (handler, _) = tables.text_symbols[HANDLER];
    let descriptor = u64::from_le_bytes(
        linked
            .get(data..data + 8)
            .ok_or_else(bad)?
            .try_into()
            .unwrap(),
    );
    let mut mappings = elf.segments.iter().filter(|s| {
        s.p_type == PT_LOAD
            && descriptor
                .checked_sub(s.virtual_address)
                .is_some_and(|d| d < s.memory_size)
    });
    let s = mappings.next().ok_or_else(bad)?;
    if mappings.next().is_some() || s.flags != 6 || descriptor - s.virtual_address >= s.file_size {
        return Err(bad());
    }
    let guard = Guard {
        descriptor,
        handler,
        data_offset: data,
        call_offset: call,
        continuation: call + 4,
        stack_bytes: if method.parameter().is_some() { 40 } else { 24 },
    };
    let body = guard.bind(&method, address)?;
    if body.code != hex::encode(linked) {
        return Err(bad());
    }
    let loc = json!({"symbol":symbol,"address":address,"size":linked.len(),"calls":body.calls,"file_offset":file_offset,"segment":segment});
    let mut report = json!({"projection":method,"record":r,"body":body,"receiver_guard":guard,
        "object_sha256":obj.object_sha256,"layout_sha256":sha256_bytes(layout.as_bytes()),
        "llvm_sha256":sha256_bytes(ir.as_bytes()),"linked_image":{"sha256":elf.sha256,"locations":[loc]}});
    if matches!(method, Method::Pointer(_)) {
        report["returned_address"] = json!(0);
        report["literal"] = Value::Null;
    }
    validate(&report)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn llvm_requires_exact_guard_and_continuation() {
        let method = Method::Boolean(Constant {
            symbol: "flag".into(),
            receiver: "demo".into(),
            value: false,
        });
        let record = Record {
            size: 8,
            dsize: 8,
            record_align: 8,
        };
        let ir = r#"
define linkonce_odr hidden noundef zeroext i1 @flag(ptr noundef nonnull align 8 dereferenceable(8) %this) unnamed_addr #0 comdat align 2 !dbg !1 {
entry:
  %this.addr = alloca ptr, align 8, !annotation !2
  store ptr %this, ptr %this.addr, align 8
    #dbg_declare(ptr %this.addr, !3, !DIExpression(), !4)
  %this1 = load ptr, ptr %this.addr, align 8
  %0 = icmp ne ptr %this1, null, !nosanitize !5
  %1 = ptrtoint ptr %this1 to i64, !nosanitize !5
  %2 = and i64 %1, 7, !nosanitize !5
  %3 = icmp eq i64 %2, 0, !nosanitize !5
  %4 = and i1 %0, %3, !nosanitize !5
  br i1 %4, label %cont, label %handler.type_mismatch, !prof !6, !nosanitize !5

handler.type_mismatch:                            ; preds = %entry
  call void @__ubsan_handle_type_mismatch_v1(ptr @12, i64 %1) #2, !dbg !4, !nosanitize !5
  br label %cont, !dbg !4, !nosanitize !5

cont:                                             ; preds = %handler.type_mismatch, %entry
  ret i1 false, !dbg !7
}
attributes #0 = { mustprogress noinline nounwind optnone sanitize_address uwtable "frame-pointer"="all" }
"#;
        method.llvm("", &record, ir).unwrap();
        for (old, new) in [
            ("icmp ne", "icmp eq"),
            ("and i64 %1, 7", "and i64 %1, 3"),
            ("and i1", "or i1"),
            (
                "label %cont, label %handler.type_mismatch",
                "label %handler.type_mismatch, label %cont",
            ),
            (HANDLER, "unrelated"),
            ("ret i1 false", "store i8 0, ptr %this\n  ret i1 false"),
            ("ret i1 false", "ret i1 true"),
        ] {
            assert!(
                method.llvm("", &record, &ir.replace(old, new)).is_err(),
                "{old}"
            );
        }
    }
}
