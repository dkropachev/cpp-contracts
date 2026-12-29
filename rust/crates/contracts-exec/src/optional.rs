//! Translation check for a nullable unique_ptr to a two-byte record.
//! Check a complete leaf including the null edge, before and after linking.
use crate::{
    bitfield,
    linked::{check_executable, Body},
    target_x86_64::parse_elf64_object_bytes,
    ExecError,
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

type Result<T> = std::result::Result<T, ExecError>;
fn bad() -> ExecError {
    ExecError::Extraction("unsupported nullable field projection".into())
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Projection {
    pub symbol: String,
    pub receiver: String,
    pub pointer: String,
    pub pointee: String,
    pub field: String,
    pub width: u32,
    pub absent: u8,
}

#[derive(Debug, PartialEq, Serialize)]
struct Access {
    size: usize,
    offset: u8,
    shift: u32,
    mask: u8,
    absent: u8,
}

fn access(layout: &str, spec: &Projection) -> Result<Access> {
    let (shift, width) = bitfield::layout(layout, &spec.pointee, &spec.field)?;
    if width != spec.width || !(1..=7).contains(&width) || shift == 0 || shift + width > 16 {
        return Err(bad());
    }
    let wanted = format!(
        "  class std::unique_ptr<struct {}> {}",
        spec.pointee, spec.pointer
    );
    let raw = format!("struct {} * _M_head_impl", spec.pointee);
    let mut lines = layout.lines();
    let mut matches = Vec::new();
    while let Some(line) = lines.next() {
        if line.trim() != format!("0 | class {}", spec.receiver) {
            continue;
        }
        let mut at = None;
        let mut storage = false;
        for row in lines.by_ref() {
            let (pos, member) = row.split_once(" | ").ok_or_else(bad)?;
            if let Some(tail) = member.strip_prefix("[sizeof=") {
                let size = tail
                    .split_once(',')
                    .ok_or_else(bad)?
                    .0
                    .parse::<usize>()
                    .map_err(|_| bad())?;
                let offset = at.ok_or_else(bad)?;
                if !storage
                    || !member.ends_with(", align=8,")
                    || offset % 8 != 0
                    || offset > 127
                    || usize::from(offset) + 8 > size
                {
                    return Err(bad());
                }
                matches.push(Access {
                    size,
                    offset,
                    shift,
                    mask: (1u8 << width) - 1,
                    absent: spec.absent,
                });
                break;
            }
            if member == wanted {
                if at.is_some() {
                    return Err(bad());
                }
                at = Some(pos.trim().parse::<u8>().map_err(|_| bad())?);
            } else if at.is_some() && member.trim() == raw && pos.trim().parse::<u8>().ok() == at {
                if storage {
                    return Err(bad());
                }
                storage = true;
            }
        }
    }
    if matches.len() != 1 {
        return Err(bad());
    }
    Ok(matches.remove(0))
}

// These are the only instructions admitted. The jump must skip precisely
// the nonnull block, including its return. The zero extensions and mask
// bound both results to the declared enum representation.
fn machine(code: &[u8], expected: &Access) -> Result<()> {
    let [0x48, 0x8b, 0x47, off, 0x48, 0x85, 0xc0, 0x74, 10, 0x0f, 0xb7, 0x00, 0xc1, 0xe8, shift, 0x83, 0xe0, mask, 0xc3, 0xb8, absent, 0, 0, 0, 0xc3] =
        code
    else {
        return Err(bad());
    };
    if (*off, u32::from(*shift), *mask, *absent)
        != (
            expected.offset,
            expected.shift,
            expected.mask,
            expected.absent,
        )
    {
        return Err(bad());
    }
    Ok(())
}

fn llvm(ir: &str, symbol: &str, a: &Access) -> Result<()> {
    if !ir
        .lines()
        .any(|s| s == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !ir
            .lines()
            .any(|s| s == r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128""#)
    {
        return Err(bad());
    }
    let head=format!("define hidden noundef range(i32 0, 256) i32 @{symbol}(ptr noundef nonnull readonly align 8 captures(none) dereferenceable({}) %0) local_unnamed_addr #",a.size);
    let mut bodies = ir.split_terminator("\n}").filter_map(|block| {
        let (_, def) = block.rsplit_once("\ndefine ")?;
        def.strip_prefix(head.strip_prefix("define ")?)
    });
    let (attrs, body) = bodies
        .next()
        .ok_or_else(bad)?
        .split_once('\n')
        .ok_or_else(bad)?;
    if bodies.next().is_some()
        || attrs
            .strip_suffix(" align 2 {")
            .and_then(|s| s.parse::<usize>().ok())
            .is_none()
    {
        return Err(bad());
    }
    let instructions = body
        .lines()
        .map(|line| line.split(';').next().unwrap().trim())
        .filter(|s| !s.is_empty())
        .map(|s| {
            if let Some((load, id)) = s.split_once(", !tbaa !") {
                if load.starts_with("%3 = load ") && id.parse::<usize>().is_ok() {
                    return load;
                }
            }
            s
        })
        .collect::<Vec<_>>()
        .join("\n");
    let expected = format!(
        "%2 = getelementptr inbounds nuw i8, ptr %0, i64 {}
%3 = load ptr, ptr %2, align 8
%4 = icmp eq ptr %3, null
br i1 %4, label %10, label %5
5:
%6 = load i16, ptr %3, align 1
%7 = lshr i16 %6, {}
%8 = and i16 %7, {}
%9 = zext nneg i16 %8 to i32
br label %10
10:
%11 = phi i32 [ %9, %5 ], [ {}, %1 ]
ret i32 %11",
        a.offset, a.shift, a.mask, a.absent
    );
    if expected != instructions {
        return Err(bad());
    }
    Ok(())
}

pub fn check(
    spec: &Projection,
    layout: &str,
    ir: &str,
    object: &Path,
    executable: &Path,
) -> Result<Value> {
    let a = access(layout, spec)?;
    llvm(ir, &spec.symbol, &a)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, &object.to_string_lossy())?;
    let bytes = &obj.get_function(&spec.symbol)?.raw_bytes;
    machine(bytes, &a)?;
    let body = Body::leaf(&spec.symbol, bytes);
    body.check_object(&obj)?;
    let data = read_regular_bytes(executable)?;
    let linked = check_executable(&data, &sha256_bytes(&data), std::slice::from_ref(&body))?;
    Ok(
        json!({"projection":spec,"access":a,"body":body,"linked_image":linked,
        "layout_sha256":sha256_bytes(layout.as_bytes()),"llvm_sha256":sha256_bytes(ir.as_bytes()),
        "object_sha256":sha256_bytes(&raw)}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn both_edges_are_exact() {
        let a = Access {
            size: 32,
            offset: 8,
            shift: 3,
            mask: 7,
            absent: 255,
        };
        let code = hex::decode("488b47084885c0740a0fb700c1e80383e007c3b8ff000000c3").unwrap();
        machine(&code, &a).unwrap();
        for i in 0..code.len() {
            let mut wrong = code.clone();
            wrong[i] ^= 1;
            assert!(machine(&wrong, &a).is_err());
        }
        let ir = r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define hidden noundef range(i32 0, 256) i32 @tag(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(32) %0) local_unnamed_addr #1 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8, !tbaa !12
  %4 = icmp eq ptr %3, null
  br i1 %4, label %10, label %5
5:
  %6 = load i16, ptr %3, align 1
  %7 = lshr i16 %6, 3
  %8 = and i16 %7, 7
  %9 = zext nneg i16 %8 to i32
  br label %10
10:
  %11 = phi i32 [ %9, %5 ], [ 255, %1 ]
  ret i32 %11
}"#;
        llvm(ir, "tag", &a).unwrap();
        for change in [
            ("eq ptr", "ne ptr"),
            ("i64 8", "i64 9"),
            ("255,", "42,"),
            ("lshr", "ashr"),
            ("%7, 7", "%7, 6"),
            ("ret i32", "call void @unexpected()\nret i32"),
        ] {
            assert!(llvm(&ir.replace(change.0, change.1), "tag", &a).is_err());
        }
    }
}
