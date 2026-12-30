//! Exact x86-64 SysV projections for small C++ functions. Each rule
//! checks the full instruction stream. The receiver rule also binds the
//! two relocations in Clang's conditional sanitizer call.
pub mod arguments;
pub mod inline;
pub mod load;
pub mod pair;
pub mod pointer;
pub mod receiver;
pub mod reference;
mod sanitizer;
pub mod unsigned;
pub mod network;
pub mod zeros;
use crate::{linked::Body, target_x86_64::parse_elf64_object_bytes, ExecError};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::Serialize;
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Clone, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub symbol: String,
    pub receiver: String,
    pub name: String,
    pub spelling: String,
    /// Canonical C++ type for a record copy or an object pointer load.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value_type: Option<String>,
    /// An unsigned int subobject widened to a 64-bit unsigned result.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub nested_record: Option<String>,
    pub boolean: bool,
    pub bits: u32,
    pub signed: bool,
    pub inline: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_file: Option<String>,
    pub write: bool,
}

#[derive(Debug, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Access {
    size: usize,
    offset: i32,
    dsize: usize,
    record_align: usize,
    bits: u32,
}

type Result<T> = std::result::Result<T, ExecError>;
fn bad() -> ExecError {
    ExecError::Extraction("unsupported scalar projection".into())
}

#[derive(Debug, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Constant {
    pub symbol: String,
    pub receiver: String,
    pub value: bool,
}

#[derive(Debug, Serialize)]
struct Record {
    size: usize,
    dsize: usize,
    record_align: usize,
}

fn record_layout(
    layout: &str,
    receiver: &str,
    field: Option<&str>,
) -> Result<(Record, Option<i32>)> {
    record_layout_for(layout, receiver, field, false)
}

fn record_layout_for(
    layout: &str,
    receiver: &str,
    field: Option<&str>,
    union: bool,
) -> Result<(Record, Option<i32>)> {
    let class = format!("0 | class {receiver}");
    let tag = if union { "union" } else { "struct" };
    let record = format!("0 | {tag} {receiver}");
    let mut lines = layout.lines();
    let mut found = None;
    while let Some(line) = lines.next() {
        if (union || line.trim() != class) && line.trim() != record {
            continue;
        }
        if found.is_some() {
            return Err(bad());
        }
        let mut pos = None;
        for row in lines.by_ref() {
            let (offset, member) = row.split_once(" | ").ok_or_else(bad)?;
            if Some(member) == field {
                if pos.is_some() {
                    return Err(bad());
                }
                pos = Some(offset.trim().parse::<i32>().map_err(|_| bad())?);
            }
            if let Some(rest) = member.strip_prefix("[sizeof=") {
                let (size, tail) = rest.split_once(", dsize=").ok_or_else(bad)?;
                let (dsize, align) = tail.split_once(", align=").ok_or_else(bad)?;
                let parse = |n: &str| n.parse::<usize>().map_err(|_| bad());
                let size = parse(size)?;
                let dsize = parse(dsize)?;
                let record_align = parse(align.strip_suffix(',').ok_or_else(bad)?)?;
                if !record_align.is_power_of_two() || dsize == 0 || dsize > size {
                    return Err(bad());
                }
                found = Some((
                    Record {
                        size,
                        dsize,
                        record_align,
                    },
                    pos,
                ));
                break;
            }
        }
    }
    found.ok_or_else(bad)
}

// Only a chain of single-member records ending in one unsigned word.
// Offsets are relative to the outer record. Reject bases, siblings,
// pointers, bitfields, unions, volatile members and padding at any level.
pub fn word_layout(layout: &str, name: &str) -> Result<(String, u32)> {
    let (record, _) = record_layout(layout, name, None)?;
    let spellings = [format!("struct {name}"), format!("class {name}")];
    let mut lines = layout.lines();
    let spelling = lines
        .find_map(|line| {
            let tag = line.trim().strip_prefix("0 | ")?;
            spellings.iter().find(|s| s.as_str() == tag)
        })
        .ok_or_else(bad)?;
    let mut indent = 2;
    loop {
        let line = lines
            .next()
            .ok_or_else(bad)?
            .trim()
            .strip_prefix("0 | ")
            .ok_or_else(bad)?;
        if line.len() - line.trim_start().len() != indent {
            return Err(bad());
        }
        let (ty, field) = line.trim_start().rsplit_once(' ').ok_or_else(bad)?;
        if field.is_empty()
            || !field
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(bad());
        }
        let bits = match ty {
            "unsigned int" => 32,
            "unsigned long" | "unsigned long long" => 64,
            _ if ty.starts_with("struct ") || ty.starts_with("class ") => {
                indent += 2;
                continue;
            }
            _ => return Err(bad()),
        };
        if !lines
            .next()
            .is_some_and(|l| l.trim().starts_with("| [sizeof="))
            || record.size != record.dsize
            || record.size != bits / 8
        {
            return Err(bad());
        }
        return Ok((spelling.clone(), bits as u32));
    }
}

impl Field {
    fn check_value_type(&self, ty: &str) -> Result<()> {
        let base = ty.strip_suffix(" *").unwrap_or(ty);
        if self.write
            || self.nested_record.is_some()
            || self.boolean
            || self.signed
            || (self.inline && !ty.ends_with(" *"))
            || self.local_file.is_some()
            || !base.split("::").all(|part| {
                !part.is_empty()
                    && !part.as_bytes()[0].is_ascii_digit()
                    && part.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            })
        {
            return Err(bad());
        }
        let valid = if ty.ends_with(" *") {
            self.bits == 64
                && (self.spelling == ty || Some(self.spelling.as_str()) == ty.rsplit("::").next())
        } else {
            matches!(self.bits, 32 | 64)
                && ["struct ", "class "]
                    .iter()
                    .any(|p| self.spelling.strip_prefix(p) == Some(ty))
        };
        valid.then_some(()).ok_or_else(bad)
    }

    /// Reconstruct the complete load and return when replaying a typed getter.
    pub fn check_read(&self, ty: &str, backend: &Value) -> Result<()> {
        self.check_value_type(ty)?;
        if self.value_type.as_deref() != Some(ty) {
            return Err(bad());
        }
        self.check_load(backend)
    }

    pub fn check_nested(&self, backend: &Value) -> Result<()> {
        self.nested_parts()?;
        self.check_load(backend)
    }

    fn nested_parts(&self) -> Result<(&str, &str, &str)> {
        let record = self.nested_record.as_deref().ok_or_else(bad)?;
        let (outer, inner) = self.name.split_once('.').ok_or_else(bad)?;
        let ident = |s: &str| {
            !s.is_empty()
                && !s.as_bytes()[0].is_ascii_digit()
                && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        };
        if self.write
            || !self.inline
            || self.boolean
            || self.signed
            || self.bits != 32
            || self.spelling != "unsigned int"
            || self.value_type.is_some()
            || self.local_file.is_some()
            || !ident(outer)
            || !ident(inner)
            || !record.split("::").all(ident)
        {
            return Err(bad());
        }
        Ok((record, outer, inner))
    }

    fn check_load(&self, backend: &Value) -> Result<()> {
        let a: Access = serde_json::from_value(backend["access"].clone()).map_err(|_| bad())?;
        let width = (self.bits / 8) as usize;
        let offset = usize::try_from(a.offset).map_err(|_| bad())?;
        if self.bits != a.bits
            || !a.record_align.is_power_of_two()
            || a.record_align < width
            || !offset.is_multiple_of(width)
            || offset + width > a.dsize
            || a.dsize > a.size
        {
            return Err(bad());
        }
        let code = bytes(&a, false)?;
        let locations = backend["linked_image"]["locations"]
            .as_array()
            .ok_or_else(bad)?;
        let mut matching = locations.iter().filter(|loc| loc["symbol"] == self.symbol);
        let loc = matching.next().ok_or_else(bad)?;
        if matching.next().is_some()
            || loc["size"] != code.len()
            || backend["body"] != json!(Body::leaf(&self.symbol, &code))
        {
            return Err(bad());
        }
        Ok(())
    }
}

// The embedded struct and its unsigned member must both be direct,
// addressable subobjects. Clang indents a direct member by two spaces.
// A union, a base, or a bitfield cannot match the two rows.
fn nested_layout(layout: &str, f: &Field) -> Result<(Record, Option<i32>)> {
    let (name, outer, inner) = f.nested_parts()?;
    let (parent, base) = record_layout(
        layout,
        &f.receiver,
        Some(&format!("  struct {name} {outer}")),
    )?;
    let (child, member) = record_layout(layout, name, Some(&format!("  unsigned int {inner}")))?;
    let base = base.ok_or_else(bad)?;
    let relative = member.ok_or_else(bad)?;
    if base < 0
        || relative < 0
        || child.record_align < 4
        || child.record_align > parent.record_align
        || !(base as usize).is_multiple_of(child.record_align)
        || relative as usize + 4 > child.dsize
        || (base as usize)
            .checked_add(child.size)
            .is_none_or(|end| end > parent.dsize)
    {
        return Err(bad());
    }
    Ok((parent, base.checked_add(relative)))
}

fn access(layout: &str, f: &Field) -> Result<Access> {
    if !matches!(f.bits, 8 | 16 | 32 | 64) || (f.boolean && (f.bits != 8 || f.signed)) {
        return Err(bad());
    }
    if let Some(ty) = &f.value_type {
        f.check_value_type(ty)?;
        if !ty.ends_with(" *") && word_layout(layout, ty)? != (f.spelling.clone(), f.bits) {
            return Err(bad());
        }
    }
    let byte_width = (f.bits / 8) as usize;
    let ty = match (f.boolean, f.spelling.as_str()) {
        (true, "const bool") if !f.write => "const _Bool",
        (true, _) => "_Bool",
        (false, name) => name,
    };
    let field = format!("  {ty} {}", f.name);
    let (
        Record {
            size,
            dsize,
            record_align,
        },
        offset,
    ) = if f.nested_record.is_some() {
        nested_layout(layout, f)?
    } else {
        record_layout(layout, &f.receiver, Some(&field))?
    };
    let offset = offset.ok_or_else(bad)?;
    if offset < 0
        || record_align < byte_width
        || !(offset as usize).is_multiple_of(byte_width)
        || offset as usize + byte_width > dsize
    {
        return Err(bad());
    }
    Ok(Access {
        size,
        dsize,
        record_align,
        offset,
        bits: f.bits,
    })
}

fn bytes(a: &Access, write: bool) -> Result<Vec<u8>> {
    // The return register is rax. The first explicit argument follows
    // this in rdi, so a store must source rsi (REX is required for sil).
    let mut code = match (write, a.bits) {
        (false, 8) => vec![0x0f, 0xb6],
        (false, 16) => vec![0x0f, 0xb7],
        (false, 32) => vec![0x8b],
        (false, 64) => vec![0x48, 0x8b],
        (true, 8) => vec![0x40, 0x88],
        (true, 16) => vec![0x66, 0x89],
        (true, 32) => vec![0x89],
        (true, 64) => vec![0x48, 0x89],
        _ => return Err(bad()),
    };
    let reg_rdi = if write { 0x37 } else { 0x07 };
    if a.offset == 0 {
        code.push(reg_rdi);
    } else if let Ok(small) = i8::try_from(a.offset) {
        code.extend([reg_rdi | 0x40, small as u8]);
    } else {
        code.push(reg_rdi | 0x80);
        code.extend(a.offset.to_le_bytes());
    }
    code.push(0xc3);
    Ok(code)
}

fn store(ir: &str, f: &Field, a: &Access, align: usize) -> Result<()> {
    if f.inline {
        return Err(bad());
    }
    let arg = match (f.boolean, f.signed, a.bits) {
        (true, _, _) => "i1 noundef zeroext".into(),
        (_, true, 8 | 16) => format!("i{} noundef signext", a.bits),
        (_, false, 8 | 16) => format!("i{} noundef zeroext", a.bits),
        _ => format!("i{} noundef", a.bits),
    };
    let head=format!("define hidden void @{}(ptr noundef nonnull writeonly align {} captures(none) dereferenceable(",f.symbol,a.record_align);
    let end = i64::from(a.offset) + i64::from(a.bits / 8);
    let sep = format!(
        ") initializes(({}, {end})) %0, {arg} %1) local_unnamed_addr #",
        a.offset
    );
    let mut lines = ir.lines().skip_while(|s| !s.starts_with(&head));
    let (span, attrs) = lines
        .next()
        .and_then(|s| s.strip_prefix(&head))
        .and_then(|s| s.strip_suffix(" align 2 {"))
        .and_then(|s| s.split_once(&sep))
        .ok_or_else(bad)?;
    attrs.parse::<usize>().map_err(|_| bad())?;
    if ![a.size, a.dsize].contains(&span.parse::<usize>().map_err(|_| bad())?) {
        return Err(bad());
    }
    let (value, gep) = if f.boolean {
        if lines.next() != Some("  %3 = zext i1 %1 to i8") {
            return Err(bad());
        }
        (3, 4)
    } else {
        (1, 3)
    };
    let ptr = if a.offset == 0 {
        0
    } else {
        if lines.next()
            != Some(&format!(
                "  %{gep} = getelementptr inbounds nuw i8, ptr %0, i64 {}",
                a.offset
            ))
        {
            return Err(bad());
        }
        gep
    };
    let instruction = format!(
        "  store i{} %{value}, ptr %{ptr}, align {align}, !tbaa !",
        a.bits
    );
    lines
        .next()
        .and_then(|s| s.strip_prefix(&instruction))
        .ok_or_else(bad)?
        .parse::<usize>()
        .map_err(|_| bad())?;
    if lines.next() != Some("  ret void") || lines.next() != Some("}") {
        return Err(bad());
    }
    Ok(())
}

fn read_header<'a>(
    ir: &'a str,
    symbol: &str,
    result: &str,
    inline: bool,
    local: bool,
    record: &Record,
) -> Result<std::str::Lines<'a>> {
    let defined = if result == "void" { "" } else { "noundef " };
    abi_header(
        ir,
        symbol,
        &format!("{defined}{result}"),
        inline,
        local,
        record,
    )
}

fn abi_header<'a>(
    ir: &'a str,
    symbol: &str,
    result: &str,
    inline: bool,
    local: bool,
    record: &Record,
) -> Result<std::str::Lines<'a>> {
    let (linkage, read, attrs, separator, end) = if local {
        (
            "internal",
            "readonly ",
            "captures(none) ",
            ") %0) unnamed_addr #",
            " align 2 {",
        )
    } else if inline {
        (
            "linkonce_odr hidden",
            "",
            "",
            ") %0) unnamed_addr #",
            " comdat align 2 {",
        )
    } else {
        (
            "hidden",
            "readonly ",
            "captures(none) ",
            ") %0) local_unnamed_addr #",
            " align 2 {",
        )
    };
    let head = format!("define {linkage} {result} @{symbol}(ptr noundef nonnull {read}align {} {attrs}dereferenceable(",record.record_align);
    let mut lines = ir.lines();
    let number = |s: &str| s.parse::<usize>().map_err(|_| bad());
    let header = lines
        .find(|line| line.starts_with(&head))
        .and_then(|s| s.strip_prefix(&head))
        .and_then(|s| s.strip_suffix(end))
        .ok_or_else(bad)?;
    // Clang can omit local_unnamed_addr when a method address is
    // significant. The ABI, instruction sequence and symbol still match.
    let (span, attrs) = header
        .split_once(separator)
        .or_else(|| header.split_once(") %0) #"))
        .ok_or_else(bad)?;
    number(attrs)?;
    if ![record.size, record.dsize].contains(&number(span)?) {
        return Err(bad());
    }
    Ok(lines)
}

fn llvm(ir: &str, f: &Field, a: &Access) -> Result<()> {
    let align = 1usize
        << a.record_align
            .trailing_zeros()
            .min(a.offset.trailing_zeros());
    if f.write {
        return store(ir, f, a, align);
    }
    let result = match (f.boolean, f.signed, a.bits) {
        (true, _, _) => "zeroext i1".into(),
        (_, true, 8 | 16) => format!("signext i{}", a.bits),
        (_, false, 8 | 16) => format!("zeroext i{}", a.bits),
        _ => format!("i{}", a.bits),
    };
    let record = Record {
        size: a.size,
        dsize: a.dsize,
        record_align: a.record_align,
    };
    let pointer = f.value_type.as_ref().is_some_and(|t| t.ends_with(" *"));
    let mut lines = if f.nested_record.is_some() {
        read_header(ir, &f.symbol, "i64", true, false, &record)?
    } else if pointer {
        read_header(ir, &f.symbol, "ptr", f.inline, false, &record)?
    } else if f.value_type.is_some() {
        abi_header(ir, &f.symbol, &result, false, false, &record)?
    } else {
        read_header(
            ir,
            &f.symbol,
            &result,
            f.inline,
            f.local_file.is_some(),
            &record,
        )?
    };
    let number = |s: &str| s.parse::<usize>().map_err(|_| bad());
    let (dest, ptr) = if a.offset == 0 {
        (2, 0)
    } else {
        let gep = format!(
            "  %2 = getelementptr inbounds nuw i8, ptr %0, i64 {}",
            a.offset
        );
        if lines.next() != Some(&gep) {
            return Err(bad());
        }
        (3, 2)
    };
    let loaded = if pointer {
        "ptr".to_owned()
    } else {
        format!("i{}", a.bits)
    };
    let load = format!("  %{dest} = load {loaded}, ptr %{ptr}, align {align}, !tbaa !");
    let meta = lines
        .next()
        .and_then(|s| s.strip_prefix(&load))
        .ok_or_else(bad)?;
    if f.boolean {
        let (tbaa, tail) = meta.split_once(", !range !").ok_or_else(bad)?;
        let (range, defined) = tail.split_once(", !noundef !").ok_or_else(bad)?;
        number(tbaa)?;
        let range = format!("!{} = !{{i8 0, i8 2}}", number(range)?);
        let defined = format!("!{} = !{{}}", number(defined)?);
        if !ir.lines().any(|s| s == range)
            || !ir.lines().any(|s| s == defined)
            || lines.next() != Some(&format!("  %{} = trunc nuw i8 %{dest} to i1", dest + 1))
            || lines.next() != Some(&format!("  ret i1 %{}", dest + 1))
        {
            return Err(bad());
        }
    } else if f.nested_record.is_some() {
        number(meta)?;
        if lines.next() != Some(&format!("  %{} = zext i32 %{dest} to i64", dest + 1))
            || lines.next() != Some(&format!("  ret i64 %{}", dest + 1))
        {
            return Err(bad());
        }
    } else {
        number(meta)?;
        if lines.next() != Some(&format!("  ret {loaded} %{dest}")) {
            return Err(bad());
        }
    }
    if lines.next() != Some("}") {
        return Err(bad());
    }
    Ok(())
}

fn target(ir: &str) -> Result<()> {
    if !ir.lines().any(|s|s==r#"target triple = "x86_64-unknown-linux-gnu""#)
        || !ir.lines().any(|s|s==r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128""#) {
        return Err(bad());
    }
    Ok(())
}

// In the SysV ABI a bool result occupies AL. Returning true via MOV
// need not initialize the upper bits. XOR EAX,EAX returns false.
impl Constant {
    pub fn body(&self) -> Body {
        let bytes = if self.value {
            [0xb0, 1, 0xc3]
        } else {
            [0x31, 0xc0, 0xc3]
        };
        Body::leaf(&self.symbol, &bytes)
    }
}

fn literal_body(f: &Constant, record: &Record, ir: &str) -> Result<Body> {
    let mut lines = read_header(ir, &f.symbol, "zeroext i1", true, false, record)?;
    if lines.next() != Some(&format!("  ret i1 {}", f.value)) || lines.next() != Some("}") {
        return Err(bad());
    }
    Ok(f.body())
}

pub fn check_constant(
    f: &Constant,
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    target(ir)?;
    let (record, _) = record_layout(layout, &f.receiver, None)?;
    let body = literal_body(f, &record, ir)?;
    check_leaf(json!(f), record, body, layout, ir, object, image)
}

#[derive(Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Empty {
    pub inline: bool,
    pub entry_conditions: Vec<String>,
    pub parameter: Option<arguments::Parameter>,
    pub symbol: String,
    pub receiver: String,
    pub preserves: Vec<String>,
}

fn empty_llvm(f: &Empty, layout: &str, ir: &str, record: &Record) -> Result<()> {
    let mut lines = if f.inline {
        if f.parameter.is_some() {
            return Err(bad());
        }
        read_header(ir, &f.symbol, "void", true, false, record)?
    } else {
        // Clang infers readnone on both pointers. An address-significant
        // virtual receiver may lack noundef and dereferenceable attributes.
        let ptr = |r: &Record, index| {
            format!(
                "ptr noundef nonnull readnone align {} captures(none) dereferenceable({}) %{index}",
                r.record_align, r.dsize
            )
        };
        let params = if let Some(param) = &f.parameter {
            let name = param.ty.strip_suffix(" &").ok_or_else(bad)?;
            let (arg, _) = record_layout(layout, name, None)?;
            format!("{}, {}) local_unnamed_addr", ptr(record, 0), ptr(&arg, 1))
        } else {
            format!(
                "ptr nonnull readnone align {} captures(none) %0) unnamed_addr",
                record.record_align
            )
        };
        let head = format!("define hidden void @{}({params} #", f.symbol);
        let mut lines = ir.lines();
        lines
            .find_map(|line| line.strip_prefix(&head))
            .and_then(|tail| tail.strip_suffix(" align 2 {"))
            .and_then(|attr| attr.parse::<usize>().ok())
            .ok_or_else(bad)?;
        lines
    };
    if lines.next() != Some("  ret void") || lines.next() != Some("}") {
        return Err(bad());
    }
    Ok(())
}

pub fn check_empty(
    f: &Empty,
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    target(ir)?;
    let (record, _) = record_layout(layout, &f.receiver, None)?;
    empty_llvm(f, layout, ir, &record)?;
    check_leaf(
        json!(f),
        record,
        Body::leaf(&f.symbol, &[0xc3]),
        layout,
        ir,
        object,
        image,
    )
}

fn check_leaf(
    f: Value,
    record: impl Serialize,
    body: Body,
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    check_bound_leaf(f, record, (body, None), layout, ir, object, image)
}

fn check_bound_leaf(
    f: Value,
    record: impl Serialize,
    (body, owner): (Body, Option<&str>),
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, &object.to_string_lossy())?;
    body.check_object(&obj)?;
    let mut owners = std::collections::BTreeMap::new();
    if let Some(file) = owner {
        if file.is_empty() || obj.get_function(&body.symbol)?.binding != "LOCAL" {
            return Err(bad());
        }
        owners.insert(body.symbol.as_str(), file);
    }
    let data = read_regular_bytes(image)?;
    let linked = crate::linked::check_owned_executable(
        &data,
        &sha256_bytes(&data),
        std::slice::from_ref(&body),
        &owners,
    )?;
    Ok(json!({
        "projection":f,"record":record,"body":body,"linked_image":linked,
        "layout_sha256":sha256_bytes(layout.as_bytes()),"llvm_sha256":sha256_bytes(ir.as_bytes()),"object_sha256":sha256_bytes(&raw)
    }))
}

pub fn check(
    fields: &[Field],
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Vec<Value>> {
    if fields.is_empty() {
        return Err(bad());
    }
    target(ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, &object.to_string_lossy())?;
    let mut accesses = Vec::new();
    let mut bodies = Vec::new();
    let mut owners = std::collections::BTreeMap::new();
    for f in fields {
        if let Some(file) = &f.local_file {
            if file.is_empty()
                || f.write
                || !f.inline
                || obj.get_function(&f.symbol)?.binding != "LOCAL"
            {
                return Err(bad());
            }
            owners.insert(f.symbol.as_str(), file.as_str());
        }
        let a = access(layout, f)?;
        llvm(ir, f, &a)?;
        let body = Body::leaf(&f.symbol, &bytes(&a, f.write)?);
        body.check_object(&obj)?;
        bodies.push(body);
        accesses.push(a);
    }
    let data = read_regular_bytes(image)?;
    let linked =
        crate::linked::check_owned_executable(&data, &sha256_bytes(&data), &bodies, &owners)?;
    let layout_sha = sha256_bytes(layout.as_bytes());
    let ir_sha = sha256_bytes(ir.as_bytes());
    let obj_sha = sha256_bytes(&raw);
    Ok(fields
        .iter()
        .zip(accesses)
        .zip(bodies)
        .map(|((f, a), body)| {
            json!({
                "projection":f,"access":a,"body":body,"linked_image":linked,
                "layout_sha256":layout_sha,"llvm_sha256":ir_sha,"object_sha256":obj_sha
            })
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_requires_the_exact_abi_and_return() {
        let layout = "0 | struct demo::flags
 | [sizeof=16, dsize=9, align=8,";
        let (record, _) = record_layout(layout, "demo::flags", None).unwrap();
        let ir = "define linkonce_odr hidden noundef zeroext i1 @yes(ptr noundef nonnull align 8 dereferenceable(9) %0) unnamed_addr #1 comdat align 2 {
  ret i1 true
}";
        let mut f = Constant {
            symbol: "yes".into(),
            receiver: "demo::flags".into(),
            value: true,
        };
        assert_eq!(literal_body(&f, &record, ir).unwrap().code, "b001c3");
        for (from, to) in [
            ("@yes", "@other"),
            ("true", "false"),
            (
                "i1 true",
                "i1 true
  unreachable",
            ),
            ("zeroext i1", "i8"),
            ("align 8", "align 4"),
            ("dereferenceable(9)", "dereferenceable(8)"),
            (
                "ret i1 true",
                "store i8 0, ptr %0
  ret i1 true",
            ),
        ] {
            assert!(
                literal_body(&f, &record, &ir.replace(from, to)).is_err(),
                "{to}"
            );
        }
        f.value = false;
        assert_eq!(
            literal_body(&f, &record, &ir.replace("true", "false"))
                .unwrap()
                .code,
            "31c0c3"
        );
    }

    #[test]
    fn copied_records_must_cover_exactly_one_unsigned_word() {
        let text = "0 | struct demo::word
0 |   struct demo::inner x
0 |     unsigned int raw
  | [sizeof=4, dsize=4, align=1,";
        assert_eq!(
            word_layout(text, "demo::word").unwrap(),
            ("struct demo::word".into(), 32)
        );
        for (from, to) in [
            ("raw", "raw\n0 |   unsigned int other"),
            ("unsigned int", "volatile unsigned int"),
            ("unsigned int", "int"),
            ("struct demo::inner", "union demo::inner"),
            ("struct demo::inner x", "struct demo::inner (base)"),
            ("0 |     ", "1 |     "),
            ("0 |     ", "0:0-31 |     "),
            ("sizeof=4", "sizeof=8"),
            ("dsize=4", "dsize=3"),
        ] {
            assert!(
                word_layout(&text.replace(from, to), "demo::word").is_err(),
                "{to}"
            );
        }
    }

    #[test]
    fn nested_read_checks_both_layouts_and_the_unsigned_conversion() {
        let f = Field {
            symbol: "get".into(),
            receiver: "demo::view".into(),
            name: "options.limit".into(),
            spelling: "unsigned int".into(),
            nested_record: Some("demo::config".into()),
            value_type: None,
            boolean: false,
            bits: 32,
            signed: false,
            inline: true,
            local_file: None,
            write: false,
        };
        let layout = "0 | struct demo::config
4 |   unsigned int limit
  | [sizeof=8, dsize=8, align=4,
0 | class demo::view
8 |   struct demo::config options
  | [sizeof=16, dsize=16, align=8,";
        let a = access(layout, &f).unwrap();
        assert_eq!(a.offset, 12);
        assert_eq!(bytes(&a, false).unwrap(), [0x8b, 0x47, 12, 0xc3]);
        for bad in [
            layout.replace("4 |", "4:0-3 |"),
            layout.replace("4 |", "8 |"),
            layout.replace("8 |", "16 |"),
            layout.replace("unsigned int", "int"),
            layout.replace("struct demo::config options", "union demo::config options"),
            layout.replace("   unsigned int", "     unsigned int"),
            layout.repeat(2),
        ] {
            assert!(access(&bad, &f).is_err());
        }
        let ir = "define linkonce_odr hidden noundef i64 @get(ptr noundef nonnull align 8 dereferenceable(16) %0) unnamed_addr #4 comdat align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 12
  %3 = load i32, ptr %2, align 4, !tbaa !123
  %4 = zext i32 %3 to i64
  ret i64 %4
}";
        llvm(ir, &f, &a).unwrap();
        for wrong in [
            ir.replace("zext", "sext"),
            ir.replace("12\n", "4\n"),
            ir.replace("load i32", "load i64"),
            ir.replace("align 4", "align 8"),
            ir.replace("ret i64 %4", "ret i64 0"),
        ] {
            assert!(llvm(&wrong, &f, &a).is_err());
        }
    }

    #[test]
    fn pointer_reads_bind_the_pointer_load_and_complete_body() {
        let mut f = Field {
            symbol: "get".into(),
            receiver: "demo::view".into(),
            name: "ptr".into(),
            spelling: "item *".into(),
            nested_record: None,
            value_type: Some("demo::item *".into()),
            boolean: false,
            bits: 64,
            signed: false,
            inline: false,
            local_file: None,
            write: false,
        };
        let layout = "0 | struct demo::view\n8 |   item * ptr\n  | [sizeof=16, dsize=16, align=8,";
        let a = access(layout, &f).unwrap();
        let ir="define hidden noundef ptr @get(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(16) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8, !tbaa !2
  ret ptr %3
}";
        llvm(ir, &f, &a).unwrap();
        for (from, to) in [
            ("load ptr", "load i64"),
            ("ret ptr %3", "ret ptr %0"),
            ("i64 8", "i64 4"),
        ] {
            assert!(llvm(&ir.replace(from, to), &f, &a).is_err());
        }
        let mut in_class = f.clone();
        in_class.inline = true;
        let inline_ir = ir
            .replace("define hidden", "define linkonce_odr hidden")
            .replace("readonly ", "")
            .replace("captures(none) ", "")
            .replace(
                "local_unnamed_addr #0 align",
                "unnamed_addr #0 comdat align",
            );
        let inline_access = access(layout, &in_class).unwrap();
        llvm(&inline_ir, &in_class, &inline_access).unwrap();
        assert!(llvm(ir, &in_class, &inline_access).is_err());
        assert!(llvm(&inline_ir, &f, &a).is_err());
        assert!(llvm(
            &inline_ir.replace("load ptr", "load i64"),
            &in_class,
            &inline_access
        )
        .is_err());

        let ty = "demo::item *";
        let mut backend = json!({"access":a,"body":Body::leaf("get",&[0x48,0x8b,0x47,8,0xc3]),
            "linked_image":{"locations":[{"symbol":"get","size":5}]}});
        f.check_read(ty, &backend).unwrap();
        assert!(f.check_read("other::item *", &backend).is_err());
        backend["access"]["offset"] = json!(0);
        assert!(f.check_read(ty, &backend).is_err());
        f.write = true;
        assert!(access(layout, &f).is_err());
    }

    #[test]
    fn boolean_is_a_canonical_byte_at_the_exact_field_offset() {
        let field = Field {
            symbol: "read".into(),
            receiver: "demo::view".into(),
            name: "enabled".into(),
            nested_record: None,
            value_type: None,
            spelling: "bool".into(),
            boolean: true,
            bits: 8,
            signed: false,
            inline: false,
            local_file: None,
            write: false,
        };
        let layout =
            "0 | struct demo::view\n8 |   _Bool enabled\n  | [sizeof=16, dsize=16, align=8,";
        let a = access(layout, &field).unwrap();
        assert_eq!(bytes(&a, false).unwrap(), [0x0f, 0xb6, 0x47, 8, 0xc3]);
        let ir="define hidden noundef zeroext i1 @read(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(16) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load i8, ptr %2, align 8, !tbaa !2, !range !3, !noundef !4
  %4 = trunc nuw i8 %3 to i1
  ret i1 %4
}
!3 = !{i8 0, i8 2}
!4 = !{}";
        llvm(ir, &field, &a).unwrap();
        llvm(&ir.replace(" local_unnamed_addr", ""), &field, &a).unwrap();
        assert!(llvm(&ir.replace("local_unnamed_addr", "unexpected"), &field, &a).is_err());
        for (from, to) in [
            ("i64 8", "i64 0"),
            ("i8 2", "i8 3"),
            ("trunc nuw", "trunc"),
            ("ret i1 %4", "ret i1 0"),
        ] {
            assert!(llvm(&ir.replace(from, to), &field, &a).is_err());
        }
        assert!(access(&layout.replace("8 |", "16 |"), &field).is_err());
        assert!(access(&[layout, layout].join("\n"), &field).is_err());
    }

    #[test]
    fn narrow_loads_require_a_direct_aligned_field_within_the_data_size() {
        let field = Field {
            symbol: "get".into(),
            receiver: "demo::packet".into(),
            name: "value".into(),
            nested_record: None,
            value_type: None,
            spelling: "short".into(),
            boolean: false,
            bits: 16,
            signed: true,
            inline: false,
            local_file: None,
            write: false,
        };
        let layout="0 | class demo::packet\n2 |   short value\n4 |     short value\n  | [sizeof=8, dsize=6, align=4,";
        let access_info = access(layout, &field).unwrap();
        assert_eq!(
            bytes(&access_info, false).unwrap(),
            [0x0f, 0xb7, 0x47, 2, 0xc3]
        );
        for (from, to) in [
            ("2 |", "1 |"),
            ("2 |", "6 |"),
            ("   short value", "     short value"),
            ("align=4", "align=1"),
            ("dsize=6", "dsize=9"),
            ("short", "volatile short"),
        ] {
            assert!(access(&layout.replace(from, to), &field).is_err());
        }
    }

    #[test]
    fn store_requires_one_write_of_the_exact_argument_and_byte_range() {
        let f = Field {
            symbol: "set".into(),
            receiver: "demo::packet".into(),
            name: "flag".into(),
            nested_record: None,
            value_type: None,
            spelling: "bool".into(),
            boolean: true,
            bits: 8,
            signed: false,
            inline: false,
            local_file: None,
            write: true,
        };
        let a = access(
            "0 | struct demo::packet\n8 |   _Bool flag\n  | [sizeof=16, dsize=16, align=8,",
            &f,
        )
        .unwrap();
        assert_eq!(bytes(&a, true).unwrap(), [0x40, 0x88, 0x77, 8, 0xc3]);
        let ir="define hidden void @set(ptr noundef nonnull writeonly align 8 captures(none) dereferenceable(16) initializes((8, 9)) %0, i1 noundef zeroext %1) local_unnamed_addr #0 align 2 {
  %3 = zext i1 %1 to i8
  %4 = getelementptr inbounds nuw i8, ptr %0, i64 8
  store i8 %3, ptr %4, align 8, !tbaa !3
  ret void
}";
        llvm(ir, &f, &a).unwrap();
        for (before, after) in [
            ("8, 9", "8, 10"),
            ("zeroext", "signext"),
            ("zext", "sext"),
            ("i64 8", "i64 7"),
            ("store i8", "store volatile i8"),
            ("%3, ptr", "0, ptr"),
            ("ptr %4", "ptr %0"),
            ("ret void", "store i8 0, ptr %0\n  ret void"),
        ] {
            assert!(llvm(&ir.replace(before, after), &f, &a).is_err(), "{after}");
        }
    }

    #[test]
    fn wide_offsets_are_not_truncated() {
        let a = Access {
            size: 512,
            offset: 288,
            dsize: 512,
            record_align: 8,
            bits: 64,
        };
        assert_eq!(
            bytes(&a, false).unwrap(),
            [0x48, 0x8b, 0x87, 0x20, 1, 0, 0, 0xc3]
        );
    }
}

#[cfg(test)]
mod empty_tests {
    use super::*;

    #[test]
    fn require_the_complete_receiver_and_reference_abi() {
        let mut method = Empty {
            inline: false,
            entry_conditions: vec!["valid(self)".into()],
            receiver: "lib::Q".into(),
            symbol: "_ZN3lib1Q4stopERNS_1RE".into(),
            preserves: vec!["x".into()],
            parameter: Some(arguments::Parameter {
                name: "arg".into(),
                ty: "lib::R &".into(),
            }),
        };
        let layout = "0 | struct lib::R\n  | [sizeof=8, dsize=5, align=4,\n";
        let record = Record {
            size: 16,
            dsize: 16,
            record_align: 8,
        };
        let ir = "define hidden void @_ZN3lib1Q4stopERNS_1RE(ptr noundef nonnull readnone align 8 captures(none) dereferenceable(16) %0, ptr noundef nonnull readnone align 4 captures(none) dereferenceable(5) %1) local_unnamed_addr #1 align 2 {\n  ret void\n}";
        empty_llvm(&method, layout, ir, &record).unwrap();
        for changed in [
            ir.replace("align 4", "align 8"),
            ir.replace("(16)", "(15)"),
            ir.replace("(5)", "(8)"),
            ir.replace("%1", "%2"),
            ir.replace("readnone", "readonly"),
            ir.replace("  ret", "  call void @other()\n  ret"),
        ] {
            assert!(empty_llvm(&method, layout, &changed, &record).is_err());
        }
        method.parameter = None;
        assert!(empty_llvm(&method, layout, ir, &record).is_err());
        let ir = "define hidden void @_ZN3lib1Q4stopEv(ptr nonnull readnone align 8 captures(none) %0) unnamed_addr #6 align 2 {\n  ret void\n}";
        method.symbol = "_ZN3lib1Q4stopEv".into();
        empty_llvm(&method, layout, ir, &record).unwrap();
        method.inline = true;
        assert!(empty_llvm(&method, layout, ir, &record).is_err());
    }
}
