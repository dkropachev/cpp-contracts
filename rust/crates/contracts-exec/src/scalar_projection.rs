//! Exact x86-64 SysV leaf projections. A single compilation can supply many
//! getters. Each must return the declared field at the independently read
//! Clang layout offset, with no other instructions or relocations.
use crate::{
    linked::{check_executable, Body},
    target_x86_64::parse_elf64_object_bytes,
    ExecError,
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::Serialize;
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Serialize)]
pub struct Field {
    pub symbol: String,
    pub receiver: String,
    pub name: String,
    pub spelling: String,
    pub boolean: bool,
    pub bits: u32,
    pub signed: bool,
    pub inline: bool,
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

fn access(layout: &str, f: &Field) -> Result<Access> {
    if !matches!(f.bits, 8 | 16 | 32 | 64) || (f.boolean && (f.bits != 8 || f.signed)) {
        return Err(bad());
    }
    let byte_width = (f.bits / 8) as usize;
    let class = format!("0 | class {}", f.receiver);
    let record = format!("0 | struct {}", f.receiver);
    let ty = if f.boolean { "_Bool" } else { &f.spelling };
    let field = format!("  {ty} {}", f.name);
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
            if member == field {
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
                let offset = pos.ok_or_else(bad)?;
                if offset < 0
                    || !record_align.is_power_of_two()
                    || record_align < byte_width
                    || !(offset as usize).is_multiple_of(byte_width)
                    || dsize > size
                    || offset as usize + byte_width > dsize
                {
                    return Err(bad());
                }
                found = Some(Access {
                    size,
                    dsize,
                    record_align,
                    offset,
                    bits: f.bits,
                });
                break;
            }
        }
    }
    found.ok_or_else(bad)
}

fn bytes(a: &Access) -> Result<Vec<u8>> {
    // A narrow return uses the low bits of eax. Validate the whole instruction.
    let mut code = match a.bits {
        8 => vec![0x0f, 0xb6],
        16 => vec![0x0f, 0xb7],
        32 => vec![0x8b],
        64 => vec![0x48, 0x8b],
        _ => return Err(bad()),
    };
    if a.offset == 0 {
        code.push(0x07);
    } else if let Ok(small) = i8::try_from(a.offset) {
        code.extend([0x47, small as u8]);
    } else {
        code.push(0x87);
        code.extend(a.offset.to_le_bytes());
    }
    code.push(0xc3);
    Ok(code)
}

fn llvm(ir: &str, f: &Field, a: &Access) -> Result<()> {
    let result = match (f.boolean, f.signed, a.bits) {
        (true, _, _) => "zeroext i1".into(),
        (_, true, 8 | 16) => format!("signext i{}", a.bits),
        (_, false, 8 | 16) => format!("zeroext i{}", a.bits),
        _ => format!("i{}", a.bits),
    };
    let (linkage, read, attrs, separator, end) = if f.inline {
        (
            "linkonce_odr hidden",
            "",
            "",
            ") %0) #",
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
    let head=format!("define {linkage} noundef {result} @{}(ptr noundef nonnull {read}align {} {attrs}dereferenceable(",f.symbol,a.record_align);
    let mut lines = ir.lines().skip_while(|s| !s.starts_with(&head));
    let number = |s: &str| s.parse::<usize>().map_err(|_| bad());
    let header = lines
        .next()
        .and_then(|s| s.strip_prefix(&head))
        .and_then(|s| s.strip_suffix(end))
        .ok_or_else(bad)?;
    let (span, attrs) = header.split_once(separator).ok_or_else(bad)?;
    number(attrs)?;
    if ![a.size, a.dsize].contains(&number(span)?) {
        return Err(bad());
    }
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
    let align = 1usize
        << a.record_align
            .trailing_zeros()
            .min(a.offset.trailing_zeros());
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

pub fn check(
    fields: &[Field],
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Vec<Value>> {
    if fields.is_empty() || !ir.lines().any(|s|s==r#"target triple = "x86_64-unknown-linux-gnu""#)
        || !ir.lines().any(|s|s==r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128""#) {
        return Err(bad());
    }
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, &object.to_string_lossy())?;
    let mut accesses = Vec::new();
    let mut bodies = Vec::new();
    for f in fields {
        let a = access(layout, f)?;
        llvm(ir, f, &a)?;
        let body = Body::leaf(&f.symbol, &bytes(&a)?);
        body.check_object(&obj)?;
        bodies.push(body);
        accesses.push(a);
    }
    let data = read_regular_bytes(image)?;
    let linked = check_executable(&data, &sha256_bytes(&data), &bodies)?;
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
        };
        let layout =
            "0 | struct demo::view\n8 |   _Bool enabled\n  | [sizeof=16, dsize=16, align=8,";
        let a = access(layout, &field).unwrap();
        assert_eq!(bytes(&a).unwrap(), [0x0f, 0xb6, 0x47, 8, 0xc3]);
        let ir="define hidden noundef zeroext i1 @read(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(16) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load i8, ptr %2, align 8, !tbaa !2, !range !3, !noundef !4
  %4 = trunc nuw i8 %3 to i1
  ret i1 %4
}
!3 = !{i8 0, i8 2}
!4 = !{}";
        llvm(ir, &field, &a).unwrap();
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
        };
        let layout="0 | class demo::packet\n2 |   short value\n4 |     short value\n  | [sizeof=8, dsize=6, align=4,";
        let access_info = access(layout, &field).unwrap();
        assert_eq!(bytes(&access_info).unwrap(), [0x0f, 0xb7, 0x47, 2, 0xc3]);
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
    fn wide_offsets_are_not_truncated() {
        let a = Access {
            size: 512,
            offset: 288,
            dsize: 512,
            record_align: 8,
            bits: 64,
        };
        assert_eq!(bytes(&a).unwrap(), [0x48, 0x8b, 0x87, 0x20, 1, 0, 0, 0xc3]);
    }
}
