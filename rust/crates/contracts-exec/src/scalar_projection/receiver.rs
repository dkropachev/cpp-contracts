//! Debug non-static leaves with one Clang UBSan receiver check. Only a
//! live, aligned receiver skips the external call. The invalid path is
//! identified and bound, without assuming any behavior for its handler.
use super::{
    bad, pointer, record_layout, reference, target, unsigned, Body, Constant, Empty, Record, Result,
};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners},
    target_x86_64::{elf_obj::ET_EXEC, parse_elf64_object_bytes},
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

pub(super) const HANDLER: &str = "__ubsan_handle_type_mismatch_v1";
pub const PREMISE: &str = "The selected Debug symbol receives a live non-null receiver aligned to eight bytes. The System V return address is valid and the 40 bytes below it are private writable stack storage. Invalid receivers and sanitizer runtime behavior are outside the proof.";

pub const ALIGNED_EMPTY_PREMISE: &str = "The selected Debug symbol receives a live non-null receiver aligned to sixteen bytes. The System V return address is valid and the 24 bytes below it are private writable stack storage. Invalid receivers and sanitizer runtime behavior are outside the proof.";

pub const STORAGE_PREMISE: &str = "The selected Debug symbol receives a live non-null receiver aligned to four bytes. The System V return address is valid and the 24 bytes below it are private writable stack storage. Invalid receivers and sanitizer runtime behavior are outside the proof.";

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum Method {
    Storage(reference::Reference),
    Boolean(Constant),
    Unsigned(unsigned::Literal),
    Pointer(pointer::Method),
    Empty(Empty),
    Load(super::Field),
}

impl Method {
    fn alignment(&self, actual: usize) -> Result<u8> {
        match (self, actual) {
            (Self::Storage(_), 4) => Ok(4),
            (Self::Storage(_), _) => Err(bad()),
            (Self::Empty(f), 16) if f.inline && f.parameter.is_none() => Ok(16),
            (_, 8) => Ok(8),
            _ => Err(bad()),
        }
    }

    fn definition(&self) -> Result<(&str, &str, bool)> {
        match self {
            Self::Storage(f)
                if f.anonymous_union.is_some()
                    && !f.inline
                    && f.local_file.is_none()
                    && f.parameter.is_none() =>
            {
                Ok((&f.symbol, &f.receiver, false))
            }
            Self::Unsigned(unsigned::Literal {
                symbol,
                entry: unsigned::Entry::Method(name),
                ..
            }) => Ok((symbol, name, true)),
            Self::Load(f) => Ok((&f.symbol, &f.receiver, f.inline)),
            Self::Boolean(f) => Ok((&f.symbol, &f.receiver, true)),
            Self::Pointer(f) if f.inline || matches!(f.value, pointer::Returned::Literal(_)) => {
                Ok((&f.symbol, &f.receiver, f.inline))
            }
            Self::Empty(f)
                if (f.inline && f.parameter.is_none())
                    || (!f.inline && !f.entry_conditions.is_empty()) =>
            {
                Ok((&f.symbol, &f.receiver, f.inline))
            }
            _ => Err(bad()),
        }
    }
    fn literal(&self) -> Option<&str> {
        match self {
            Self::Pointer(pointer::Method {
                value: pointer::Returned::Literal(text),
                ..
            }) => Some(text),
            _ => None,
        }
    }
    fn parameter(&self) -> Option<&super::arguments::Parameter> {
        if let Self::Empty(f) = self {
            f.parameter.as_ref()
        } else {
            None
        }
    }

    pub(super) fn llvm(
        &self,
        layout: &str,
        record: &Record,
        ir: &str,
    ) -> Result<Option<(String, usize)>> {
        let (symbol, _, inline) = self.definition()?;
        let integer;
        let mut operation = String::new();
        let align = self.alignment(record.record_align)?;
        let mask = align - 1;
        let (result, mut ret) = match self {
            Self::Boolean(f) => ("noundef zeroext i1", format!("i1 {}", f.value)),
            Self::Unsigned(f) => {
                let (ext, width) = f.abi()?;
                integer = format!("noundef {ext}{width}");
                (integer.as_str(), format!("{width} {}", f.value))
            }
            Self::Storage(f) => {
                let ty = storage_type(f, layout, ir)?;
                operation = format!(
                    "  %5 = getelementptr inbounds nuw {ty}, ptr %this1, i32 0, i32 1, !dbg !N\n"
                );
                ("noundef ptr", "ptr %5".into())
            }
            Self::Pointer(_) => ("noundef ptr", "ptr null".into()),
            Self::Load(f) => {
                operation = super::load::operation(f, layout, ir)?;
                ("noundef i64", "i64 %13".into())
            }
            Self::Empty(_) => ("void", "void".into()),
        };
        let linkage = if inline {
            "linkonce_odr hidden"
        } else {
            "hidden"
        };
        let comdat = if inline { " comdat" } else { "" };
        let mut params = format!(
            "ptr noundef nonnull align {align} dereferenceable({}) %this",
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
        } else if matches!(self, Self::Storage(_) | Self::Load(_)) {
            ""
        } else {
            " unnamed_addr"
        };
        // Clang omits unnamed_addr on address-significant inline
        // methods. Neither operation observes its own function address.
        let prefix = format!("define {linkage} {result} @{symbol}({params})");
        let mut headers = ir.lines().filter_map(|line| line.strip_prefix(&prefix));
        let header = headers.next().ok_or_else(bad)?;
        if headers.next().is_some() {
            return Err(bad());
        }
        let addr = if inline
            && matches!(self, Self::Boolean(_) | Self::Empty(_))
            && header.starts_with(" #")
        {
            ""
        } else {
            addr
        };
        let head = format!("{prefix}{addr} #");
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
        let storage = if let Some(text) = self.literal() {
            let global = body
                .lines()
                .find_map(|l| l.strip_prefix("  ret ptr ")?.split_once(", ").map(|p| p.0))
                .ok_or_else(bad)?;
            let storage = padded_literal(ir, global, text)?;
            ret = format!("ptr {global}");
            Some(storage)
        } else {
            None
        };
        let want = format!(
            "{id}{comdat} align 2 !dbg !N {{
entry:
{allocas}{stores}  %this1 = load ptr, ptr %this.addr, align 8
  %0 = icmp ne ptr %this1, null, !nosanitize !N
  %1 = ptrtoint ptr %this1 to i64, !nosanitize !N
  %2 = and i64 %1, {mask}, !nosanitize !N
  %3 = icmp eq i64 %2, 0, !nosanitize !N
  %4 = and i1 %0, %3, !nosanitize !N
  br i1 %4, label %cont, label %handler.type_mismatch, !prof !N, !nosanitize !N

handler.type_mismatch:                            ; preds = %entry
  call void @{HANDLER}(ptr @N, i64 %1) #N, !dbg !N, !nosanitize !N
  br label %cont, !dbg !N, !nosanitize !N

cont:                                             ; preds = %handler.type_mismatch, %entry
{operation}  ret {ret}, !dbg !N"
        );
        if Regex::new(r"([!#@])[0-9]+")
            .unwrap()
            .replace_all(body, "${1}N")
            != want
        {
            return Err(bad());
        }
        Ok(storage)
    }

    // The encodings save RBP, allocate the frame, store the receiver
    // and copy it via RCX. SETNE checks for non-null. AND (alignment - 1), SETE, AND,
    // TEST 1 and JNE +19 skip precisely the descriptor load and call.
    fn encoding(&self, alignment: u8) -> Result<(Vec<u8>, usize)> {
        let extra = self.parameter().is_some();
        let stack = if extra { 32 } else { 16 };
        let (mut bytes, data) = receiver_prefix(extra, stack, alignment)?;
        match self {
            Self::Unsigned(f) => bytes.extend(f.return_bytes()?),
            Self::Boolean(c) => {
                bytes.extend(if c.value { [0xb0, 1] } else { [0x31, 0xc0] });
                bytes.extend([0x24, 1]);
            }
            Self::Pointer(_) if self.literal().is_some() => {
                bytes.extend([0x48, 0xb8]);
                bytes.extend([0; 8]);
            }
            Self::Pointer(_) => bytes.extend([0x31, 0xc0]),
            // Reload the checked receiver from the second spill slot and
            // add the independently checked byte displacement.
            Self::Storage(_) => bytes.extend([0x48, 0x8b, 0x45, 0xf0, 0x48, 0x83, 0xc0, 4]),
            Self::Empty(_) => (),
            Self::Load(_) => return Err(bad()),
        }
        bytes.extend([0x48, 0x83, 0xc4, stack, 0x5d, 0xc3]);
        Ok((bytes, data))
    }
}

pub(super) fn receiver_prefix(extra: bool, stack: u8, alignment: u8) -> Result<(Vec<u8>, usize)> {
    let saved = if extra { 0xe8 } else { 0xf0 };
    let mut bytes = vec![
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, stack, 0x48, 0x89, 0x7d, 0xf8,
    ];
    if extra {
        bytes.extend([0x48, 0x89, 0x75, 0xf0]);
    }
    bytes.extend([0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x89, 0x4d, saved]);
    bytes.extend(hex::decode("4883f9000f95c04883e1").map_err(|_| bad())?);
    bytes.push(alignment - 1);
    bytes.extend(hex::decode("4883f9000f94c120c8a8017513").map_err(|_| bad())?);
    bytes.extend([0x48, 0x8b, 0x75, saved, 0x48, 0xbf]);
    let data = bytes.len();
    bytes.extend([0; 8]);
    bytes.push(0xe8);
    bytes.extend([0; 4]);
    Ok((bytes, data))
}

// For this typed GEP the first field is an integer of at most four
// bytes. The next is an unpacked union with four-byte alignment, so
// System V places it at byte four. Recompute that alignment from LLVM
// types independently of the two Clang layout lookups.
fn storage_type(f: &reference::Reference, layout: &str, ir: &str) -> Result<String> {
    let union = f.anonymous_union.as_ref().ok_or_else(bad)?;
    let (storage, _) = super::record_layout_for(layout, union, None, true)?;
    let class = format!("0 | class {}", f.receiver);
    let tag = if layout.lines().any(|l| l.trim() == class) {
        "class"
    } else {
        "struct"
    };
    let owner = format!(r#"%"{tag}.{}""#, f.receiver);
    let fields = unpacked(ir, &owner)?;
    let mut fields = fields.split(", ");
    if !matches!(fields.next(), Some("i8" | "i16" | "i32")) || storage.record_align != 4 {
        return Err(bad());
    }
    let mut name = fields.next().ok_or_else(bad)?;
    if !name.starts_with("%union.") {
        return Err(bad());
    }
    // Clang may represent the union by nested single-field records.
    // Only accept an i32 or a fixed array of i32 at the leaf.
    for _ in 0..8 {
        let inner = unpacked(ir, name)?;
        let words = if inner == "i32" {
            1
        } else if let Some(n) = inner
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(" x i32]"))
        {
            n.parse::<usize>().map_err(|_| bad())?
        } else if inner.starts_with('%') && !inner.contains(',') {
            name = inner;
            continue;
        } else {
            return Err(bad());
        };
        return (words.checked_mul(4) == Some(storage.size))
            .then_some(owner)
            .ok_or_else(bad);
    }
    Err(bad())
}

fn unpacked<'a>(ir: &'a str, name: &str) -> Result<&'a str> {
    let start = format!("{name} = type ");
    let mut lines = ir.lines().filter_map(|l| l.strip_prefix(&start));
    let fields = lines
        .next()
        .and_then(|s| s.strip_prefix("{ "))
        .and_then(|s| s.strip_suffix(" }"))
        .ok_or_else(bad)?;
    if lines.next().is_some() {
        return Err(bad());
    }
    Ok(fields)
}

// ASan wraps a short constant in a zero-padded COMDAT. Require the
// exact LLVM initializer, including its terminator and red zone.
fn padded_literal(ir: &str, global: &str, text: &str) -> Result<(String, usize)> {
    let len = text.len() + 1;
    if len > 32
        || text.contains('\0')
        || !Regex::new(r"^@\.str(?:\.[0-9]+)?$")
            .unwrap()
            .is_match(global)
    {
        return Err(bad());
    }
    let total = if len <= 16 { 32 } else { 64 };
    let pad = total - len;
    let init = pointer::initializer(text);
    let name = &global[1..];
    let prefix = format!("{global} = internal constant {{ [{len} x i8], [{pad} x i8] }} {{ [{len} x i8] {init}, [{pad} x i8] zeroinitializer }}, comdat(${name}.");
    let definition = format!("{global} = ");
    let mut defs = ir.lines().filter(|l| l.starts_with(&definition));
    let (hash, dbg) = defs
        .next()
        .and_then(|l| l.strip_prefix(&prefix))
        .and_then(|tail| tail.split_once("), align 32, !dbg !"))
        .ok_or_else(bad)?;
    if defs.next().is_some()
        || hash.len() != 32
        || !hash.bytes().all(|c| c.is_ascii_hexdigit())
        || dbg.parse::<u32>().is_err()
    {
        return Err(bad());
    }
    Ok((format!(".rodata.{name}"), total))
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
    fn bind(
        &self,
        method: &Method,
        address: u64,
        literal: Option<u32>,
        alignment: u8,
    ) -> Result<Body> {
        let (symbol, _, _) = method.definition()?;
        let (mut code, data) = method.encoding(alignment)?;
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
        match (method.literal(), literal) {
            (Some(_), Some(ptr)) if ptr != 0 => {
                code[call + 6..call + 14].copy_from_slice(&u64::from(ptr).to_le_bytes())
            }
            (None, None) => (),
            _ => return Err(bad()),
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
    let literal = method
        .literal()
        .map(|_| serde_json::from_value(backend["returned_address"].clone()))
        .transpose()
        .map_err(|_| bad())?;
    if let Some(address) = literal {
        let data = &backend["literal"];
        if address & 31 != 0
            || data["address"] != address
            || data["addend"] != 0
            || data["text"] != method.literal().ok_or_else(bad)?
            || !data["section"]
                .as_str()
                .is_some_and(|s| s.starts_with(".rodata..str"))
        {
            return Err(bad());
        }
    }
    let actual: usize =
        serde_json::from_value(backend["record"]["record_align"].clone()).map_err(|_| bad())?;
    let alignment = method.alignment(actual)?;
    let body = guard.bind(
        &method,
        loc["address"].as_u64().ok_or_else(bad)?,
        literal,
        alignment,
    )?;
    if backend["body"] != json!(body)
        || loc["symbol"] != body.symbol
        || loc["calls"] != json!(body.calls)
        || loc["size"] != body.code.len() / 2
        || (matches!(method, Method::Storage(_)) && backend["address"]["offset"] != 4)
    {
        return Err(bad());
    }
    Ok(())
}

pub fn check(method: Method, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let (symbol, receiver, inline) = method.definition()?;
    let (r, _) = record_layout(layout, receiver, None)?;
    let alignment = method.alignment(r.record_align)?;
    let storage = method.llvm(layout, &r, ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "guarded object")?;
    let function = obj.get_function(symbol)?;
    let (bytes, data) = method.encoding(alignment)?;
    let call = data + 9;
    let [location, runtime, more @ ..] = function.relocations.as_slice() else {
        return Err(bad());
    };
    if more.len() != usize::from(storage.is_some())
        || function.binding != if inline { "WEAK" } else { "GLOBAL" }
        || function.raw_bytes != bytes
    {
        return Err(bad());
    }
    super::sanitizer::relocations(&obj, location, runtime, data, call, HANDLER)?;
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
    let descriptor = super::sanitizer::descriptor(&elf, linked, data)?;
    let guard = Guard {
        descriptor,
        handler,
        data_offset: data,
        call_offset: call,
        continuation: call + 4,
        stack_bytes: if method.parameter().is_some() { 40 } else { 24 },
    };
    let (literal, record) = if let (Some((name, size)), Some(text)) = (storage, method.literal()) {
        let bytes = linked.get(call + 6..call + 14).ok_or_else(bad)?;
        // Match the complete 64-bit immediate before using the existing
        // bounded-address bridge. High bits must be zero.
        let ptr =
            u32::try_from(u64::from_le_bytes(bytes.try_into().unwrap())).map_err(|_| bad())?;
        let map = pointer::LiteralMap {
            symbol: function,
            object: &obj,
            raw: &raw,
            image: &image,
            envelope: &elf,
        };
        (
            Some(ptr),
            map.storage(call + 6, ptr, text, Some((&name, size)))
                .map_err(|_| bad())?,
        )
    } else {
        (None, Value::Null)
    };
    let body = guard.bind(&method, address, literal, alignment)?;
    if body.code != hex::encode(linked) {
        return Err(bad());
    }
    let loc = json!({"symbol":symbol,"address":address,"size":linked.len(),"calls":body.calls,"file_offset":file_offset,"segment":segment});
    let mut report = json!({"projection":method,"record":r,"body":body,"receiver_guard":guard,
        "object_sha256":obj.object_sha256,"layout_sha256":sha256_bytes(layout.as_bytes()),
        "llvm_sha256":sha256_bytes(ir.as_bytes()),"linked_image":{"sha256":elf.sha256,"locations":[loc]}});
    if let Method::Storage(f) = &method {
        let (_, addr) = reference::location(f, layout)?;
        if addr.offset != 4 {
            return Err(bad());
        }
        report["address"] = json!(addr);
    }
    if matches!(method, Method::Pointer(_)) {
        report["returned_address"] = json!(literal.unwrap_or_default());
        report["literal"] = record;
    }
    validate(&report)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn storage_gep_requires_a_unique_aligned_union_after_the_integer() {
        let field = reference::Reference {
            symbol: "get".into(),
            receiver: "demo::holder".into(),
            name: "item".into(),
            referent: "int".into(),
            spelling: "int".into(),
            inline: false,
            anonymous_union: Some("demo::holder::(anonymous at main.cc:3:2)".into()),
            parameter: None,
            local_file: None,
        };
        let layout = "0 | union demo::holder::(anonymous at main.cc:3:2)
  | [sizeof=16, dsize=16, align=4,";
        let ir = r#"%"struct.demo::holder" = type { i16, %union.anon, i32 }
%union.anon = type { %struct.wrap }
%struct.wrap = type { [4 x i32] }"#;
        assert_eq!(
            storage_type(&field, layout, ir).unwrap(),
            r#"%"struct.demo::holder""#
        );
        for changed in [
            ir.replace("i16", "i64"),
            ir.replace("[4 x i32]", "[2 x i64]"),
            ir.replace("[4 x i32]", "[2 x i32]"),
            ir.replace("[4 x i32]", "%union.anon"),
            ir.replace("{ %struct.wrap }", "<{ %struct.wrap }>"),
            ir.replace("%union.anon, i32", "i32, %union.anon"),
            format!("{ir}\\n%union.anon = type {{ i32 }}"),
        ] {
            assert!(storage_type(&field, layout, &changed).is_err());
        }
    }

    #[test]
    fn sanitized_string_needs_unique_initializer_and_zero_padding() {
        let line = r#"@.str.5 = internal constant { [4 x i8], [28 x i8] } { [4 x i8] c"abc\00", [28 x i8] zeroinitializer }, comdat($.str.5.031a24bb59000d79b69199720373d433), align 32, !dbg !7"#;
        assert_eq!(
            padded_literal(line, "@.str.5", "abc").unwrap(),
            (".rodata..str.5".to_owned(), 32)
        );
        for bad in [
            line.replace("abc", "abd"),
            line.replace("zeroinitializer", "undef"),
            line.replace("28 x", "27 x"),
            line.replace("align 32", "align 1"),
            format!("{line}\n{line}"),
        ] {
            assert!(padded_literal(&bad, "@.str.5", "abc").is_err());
        }
        assert!(padded_literal(line, "@.str.6", "abc").is_err());
    }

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
        let significant = ir.replace(" unnamed_addr", "");
        method.llvm("", &record, &significant).unwrap();
        assert!(method
            .llvm("", &record, &format!("{ir}\n{significant}"))
            .is_err());
        for (old, new) in [
            (" unnamed_addr", " unknown_attr"),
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
