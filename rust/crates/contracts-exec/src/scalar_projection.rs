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
}

#[derive(Debug, Serialize)]
struct Access {
    size: usize,
    offset: i32,
}

type Result<T> = std::result::Result<T, ExecError>;
fn bad() -> ExecError {
    ExecError::Extraction("unsupported scalar projection".into())
}

fn access(layout: &str, f: &Field) -> Result<Access> {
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
                let size = rest
                    .split_once(',')
                    .ok_or_else(bad)?
                    .0
                    .parse::<usize>()
                    .map_err(|_| bad())?;
                let offset = pos.ok_or_else(bad)?;
                if !rest.ends_with(", align=8,")
                    || offset <= 0
                    || offset % 8 != 0
                    || offset as usize + if f.boolean { 1 } else { 8 } > size
                {
                    return Err(bad());
                }
                found = Some(Access { size, offset });
                break;
            }
        }
    }
    found.ok_or_else(bad)
}

fn bytes(a: &Access, boolean: bool) -> Vec<u8> {
    let mut code = if boolean {
        vec![0x0f, 0xb6]
    } else {
        vec![0x48, 0x8b]
    };
    // movzbl disp(%rdi),%eax or mov disp(%rdi),%rax.
    if let Ok(small) = i8::try_from(a.offset) {
        code.extend([0x47, small as u8]);
    } else {
        code.push(0x87);
        code.extend(a.offset.to_le_bytes());
    }
    code.push(0xc3);
    code
}

fn llvm(ir: &str, f: &Field, a: &Access) -> Result<()> {
    let result = if f.boolean { "zeroext i1" } else { "i64" };
    let head = format!("define hidden noundef {result} @{}(ptr noundef nonnull readonly align 8 captures(none) dereferenceable({}) %0) local_unnamed_addr #",f.symbol,a.size);
    let mut lines = ir.lines().skip_while(|s| !s.starts_with(&head));
    let number = |s: &str| s.parse::<usize>().map_err(|_| bad());
    let _ = number(
        lines
            .next()
            .and_then(|s| s.strip_prefix(&head))
            .and_then(|s| s.strip_suffix(" align 2 {"))
            .ok_or_else(bad)?,
    )?;
    let gep = format!(
        "  %2 = getelementptr inbounds nuw i8, ptr %0, i64 {}",
        a.offset
    );
    if lines.next() != Some(&gep) {
        return Err(bad());
    }
    let ty = if f.boolean { "i8" } else { "i64" };
    let load = format!("  %3 = load {ty}, ptr %2, align 8, !tbaa !");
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
            || lines.next() != Some("  %4 = trunc nuw i8 %3 to i1")
            || lines.next() != Some("  ret i1 %4")
        {
            return Err(bad());
        }
    } else {
        number(meta)?;
        if lines.next() != Some("  ret i64 %3") {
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
        let body = Body::leaf(&f.symbol, &bytes(&a, f.boolean));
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
        };
        let layout =
            "0 | struct demo::view\n8 |   _Bool enabled\n  | [sizeof=16, dsize=16, align=8,";
        let a = access(layout, &field).unwrap();
        assert_eq!(bytes(&a, true), [0x0f, 0xb6, 0x47, 8, 0xc3]);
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
    fn wide_offsets_are_not_truncated() {
        let a = Access {
            size: 512,
            offset: 288,
        };
        assert_eq!(bytes(&a, false), [0x48, 0x8b, 0x87, 0x20, 1, 0, 0, 0xc3]);
    }
}
