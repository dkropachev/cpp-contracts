//! Exact x86-64 SysV leaf projections. A single compilation can supply many
//! methods. Each is empty, returns a Boolean literal or accesses one field at its
//! Clang layout offset, with no other instructions or relocations.
pub mod arguments;
pub mod inline;
pub mod pair;
pub mod pointer;
pub mod reference;
use crate::{
    linked::{check_executable, Body},
    target_x86_64::parse_elf64_object_bytes,
    ExecError,
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::Serialize;
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Clone, Serialize)]
pub struct Field {
    pub symbol: String,
    pub receiver: String,
    pub name: String,
    pub spelling: String,
    pub boolean: bool,
    pub bits: u32,
    pub signed: bool,
    pub inline: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_file: Option<String>,
    pub write: bool,
}

#[derive(Debug, Serialize)]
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
    let class = format!("0 | class {receiver}");
    let record = format!("0 | struct {receiver}");
    let mut lines = layout.lines();
    let mut found = None;
    while let Some(line) = lines.next() {
        if line.trim() != class && line.trim() != record {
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

fn access(layout: &str, f: &Field) -> Result<Access> {
    if !matches!(f.bits, 8 | 16 | 32 | 64) || (f.boolean && (f.bits != 8 || f.signed)) {
        return Err(bad());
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
    ) = record_layout(layout, &f.receiver, Some(&field))?;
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
    let defined = if result == "void" { "" } else { "noundef " };
    let head = format!("define {linkage} {defined}{result} @{symbol}(ptr noundef nonnull {read}align {} {attrs}dereferenceable(",record.record_align);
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
    let mut lines = read_header(
        ir,
        &f.symbol,
        &result,
        f.inline,
        f.local_file.is_some(),
        &record,
    )?;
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
    let load = format!(
        "  %{dest} = load i{}, ptr %{ptr}, align {align}, !tbaa !",
        a.bits
    );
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
    } else {
        number(meta)?;
        if lines.next() != Some(&format!("  ret i{} %{dest}", a.bits)) {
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

#[derive(Serialize)]
pub struct Empty {
    pub symbol: String,
    pub receiver: String,
    pub preserves: Vec<String>,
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
    let mut lines = read_header(ir, &f.symbol, "void", true, false, &record)?;
    if lines.next() != Some("  ret void") || lines.next() != Some("}") {
        return Err(bad());
    }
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
    let raw = read_regular_bytes(object)?;
    body.check_object(&parse_elf64_object_bytes(&raw, &object.to_string_lossy())?)?;
    let data = read_regular_bytes(image)?;
    let linked = check_executable(&data, &sha256_bytes(&data), std::slice::from_ref(&body))?;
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
    fn boolean_is_a_canonical_byte_at_the_exact_field_offset() {
        let field = Field {
            symbol: "read".into(),
            receiver: "demo::view".into(),
            name: "enabled".into(),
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
