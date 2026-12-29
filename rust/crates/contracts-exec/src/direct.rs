//! Translation check for a direct non-volatile scalar field getter on a C++
//! record. Checks Clang layout, optimized LLVM IR, ELF64 object bytes, and
//! linked executable bytes before accepting a leaf projection.
use crate::{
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
    ExecError::Extraction("unsupported direct scalar field projection".into())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectProjection {
    pub symbol: String,
    pub receiver: String,
    pub field: String,
    pub bits: u32,
    pub is_bool: bool,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Access {
    pub size: usize,
    pub dsize: usize,
    pub record_align: usize,
    pub offset: u32,
    pub bits: u32,
    pub is_bool: bool,
}

fn field_type_matches(decl_ty: &str, bits: u32, is_bool: bool) -> bool {
    let t = decl_ty.trim().trim_start_matches("const ").trim();
    let t = t.strip_prefix("std::").unwrap_or(t);
    if t.contains("volatile") || t.contains(':') {
        return false;
    }
    if is_bool {
        return bits == 8 && matches!(t, "_Bool" | "bool");
    }
    match bits {
        8 => matches!(
            t,
            "unsigned char" | "signed char" | "char" | "uint8_t" | "int8_t"
        ),
        16 => matches!(t, "unsigned short" | "short" | "uint16_t" | "int16_t"),
        32 => matches!(t, "unsigned int" | "int" | "uint32_t" | "int32_t"),
        64 => matches!(
            t,
            "unsigned long"
                | "long"
                | "unsigned long long"
                | "long long"
                | "uint64_t"
                | "int64_t"
                | "size_t"
                | "ssize_t"
        ),
        _ => false,
    }
}

pub fn access(layout: &str, spec: &DirectProjection) -> Result<Access> {
    if !matches!(spec.bits, 8 | 16 | 32 | 64) || (spec.is_bool && spec.bits != 8) {
        return Err(bad());
    }
    let byte_width = (spec.bits / 8) as usize;
    let class_hdr = format!("0 | class {}", spec.receiver);
    let struct_hdr = format!("0 | struct {}", spec.receiver);
    let mut lines = layout.lines();
    let mut matches = Vec::new();
    while let Some(line) = lines.next() {
        let trimmed = line.trim();
        if trimmed != class_hdr && trimmed != struct_hdr {
            continue;
        }
        let mut found_offset: Option<u32> = None;
        for row in lines.by_ref() {
            let (pos, member) = row.split_once(" | ").ok_or_else(bad)?;
            if let Some(tail) = member.strip_prefix("[sizeof=") {
                let size = tail
                    .split_once(',')
                    .ok_or_else(bad)?
                    .0
                    .parse::<usize>()
                    .map_err(|_| bad())?;
                let dsize = tail
                    .split_once("dsize=")
                    .ok_or_else(bad)?
                    .1
                    .split(',')
                    .next()
                    .ok_or_else(bad)?
                    .parse::<usize>()
                    .map_err(|_| bad())?;
                let align_str = tail
                    .split_once("align=")
                    .ok_or_else(bad)?
                    .1
                    .split(',')
                    .next()
                    .ok_or_else(bad)?;
                let record_align = align_str.parse::<usize>().map_err(|_| bad())?;
                let offset = found_offset.ok_or_else(bad)?;
                if !record_align.is_power_of_two()
                    || record_align < byte_width
                    || !(offset as usize).is_multiple_of(byte_width)
                    || dsize > size
                    || (offset as usize) + byte_width > dsize
                {
                    return Err(bad());
                }
                matches.push(Access {
                    size,
                    dsize,
                    record_align,
                    offset,
                    bits: spec.bits,
                    is_bool: spec.is_bool,
                });
                break;
            }
            // Match only direct fields of this record (two leading spaces after ` | `).
            if member.starts_with("  ") && !member.starts_with("   ") {
                let decl = member.trim();
                if let Some((ty_part, name_part)) = decl.rsplit_once(' ') {
                    if name_part == spec.field {
                        if found_offset.is_some()
                            || !field_type_matches(ty_part, spec.bits, spec.is_bool)
                        {
                            return Err(bad());
                        }
                        found_offset = Some(pos.trim().parse::<u32>().map_err(|_| bad())?);
                    }
                }
            }
        }
    }
    if matches.len() != 1 {
        return Err(bad());
    }
    Ok(matches.remove(0))
}

fn check_displacement(tail: &[u8], offset: u32) -> Result<()> {
    if offset == 0 {
        return (tail == [0x07, 0xc3]).then_some(()).ok_or_else(bad);
    }
    if offset <= 127 {
        return (tail == [0x47, offset as u8, 0xc3])
            .then_some(())
            .ok_or_else(bad);
    }
    let disp = offset.to_le_bytes();
    (tail == [0x87, disp[0], disp[1], disp[2], disp[3], 0xc3])
        .then_some(())
        .ok_or_else(bad)
}

/// Only single-load leaf instructions from `%rdi + offset` followed immediately
/// by `ret` are admitted.
pub fn machine(code: &[u8], expected: &Access) -> Result<()> {
    match expected.bits {
        8 => {
            if let Some(tail) = code.strip_prefix(&[0x0f, 0xb6]) {
                return check_displacement(tail, expected.offset);
            }
            if let Some(tail) = code.strip_prefix(&[0x8a]) {
                return check_displacement(tail, expected.offset);
            }
            Err(bad())
        }
        16 => {
            let tail = code.strip_prefix(&[0x0f, 0xb7]).ok_or_else(bad)?;
            check_displacement(tail, expected.offset)
        }
        32 => {
            let tail = code.strip_prefix(&[0x8b]).ok_or_else(bad)?;
            check_displacement(tail, expected.offset)
        }
        64 => {
            let tail = code.strip_prefix(&[0x48, 0x8b]).ok_or_else(bad)?;
            check_displacement(tail, expected.offset)
        }
        _ => Err(bad()),
    }
}

fn strip_load_metadata(line: &str) -> Result<&str> {
    let mut rest = line;
    loop {
        let mut stripped = false;
        for tag in [", !tbaa !", ", !range !", ", !noundef !"] {
            if let Some((prefix, id)) = rest.rsplit_once(tag) {
                if !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()) {
                    rest = prefix;
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            return Ok(rest);
        }
    }
}

pub fn llvm(ir: &str, symbol: &str, a: &Access) -> Result<()> {
    if !ir
        .lines()
        .any(|s| s == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !ir
            .lines()
            .any(|s| s == r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128""#)
    {
        return Err(bad());
    }
    let ret_ir = if a.is_bool {
        "noundef zeroext i1".to_string()
    } else if a.bits == 8 {
        "noundef zeroext i8".to_string()
    } else if a.bits == 16 {
        "noundef zeroext i16".to_string()
    } else {
        format!("noundef i{}", a.bits)
    };
    let ret_ir_plain = format!("noundef i{}", a.bits);
    let sig_tail_size = format!(
        "@{symbol}(ptr noundef nonnull readonly align {} captures(none) dereferenceable({}) %0) local_unnamed_addr #",
        a.record_align, a.size
    );
    let sig_tail_dsize = format!(
        "@{symbol}(ptr noundef nonnull readonly align {} captures(none) dereferenceable({}) %0) local_unnamed_addr #",
        a.record_align, a.dsize
    );
    let mut matching_bodies = Vec::new();
    for block in ir.split_terminator("\n}") {
        let Some((_, def)) = block.rsplit_once("\ndefine ") else {
            continue;
        };
        let rest = def.strip_prefix("dso_local ").unwrap_or(def);
        let rest = rest.strip_prefix("hidden ").unwrap_or(rest);
        let after_ret = rest
            .strip_prefix(&format!("{ret_ir} "))
            .or_else(|| {
                (!a.is_bool && a.bits <= 16)
                    .then(|| rest.strip_prefix(&format!("{ret_ir_plain} ")))
                    .flatten()
            })
            .or_else(|| {
                (!a.is_bool && a.bits <= 16)
                    .then(|| rest.strip_prefix(&format!("noundef signext i{} ", a.bits)))
                    .flatten()
            });
        let Some(after_ret) = after_ret else {
            continue;
        };
        if let Some(after_sig) = after_ret
            .strip_prefix(&sig_tail_size)
            .or_else(|| after_ret.strip_prefix(&sig_tail_dsize))
        {
            matching_bodies.push(after_sig);
        }
    }
    if matching_bodies.len() != 1 {
        return Err(bad());
    }
    let (attrs, body) = matching_bodies[0].split_once('\n').ok_or_else(bad)?;
    if attrs
        .strip_suffix(" align 2 {")
        .and_then(|s| s.parse::<usize>().ok())
        .is_none()
    {
        return Err(bad());
    }
    let lines: Vec<&str> = body
        .lines()
        .map(|l| l.split(';').next().unwrap().trim())
        .filter(|s| !s.is_empty())
        .collect();

    let byte_width = (a.bits / 8) as usize;
    let load_ty = format!("i{}", a.bits);
    let check_load = |line: &str, dst: &str, ptr_reg: &str| -> Result<()> {
        let clean = strip_load_metadata(line)?;
        let prefix = format!("{dst} = load {load_ty}, ptr {ptr_reg}, align ");
        let align_str = clean.strip_prefix(&prefix).ok_or_else(bad)?;
        let align = align_str.parse::<usize>().map_err(|_| bad())?;
        if !align.is_power_of_two()
            || align < byte_width
            || !(a.offset as usize).is_multiple_of(align)
        {
            return Err(bad());
        }
        Ok(())
    };

    if a.offset == 0 {
        if a.is_bool {
            let [l0, l1, l2] = lines.as_slice() else {
                return Err(bad());
            };
            check_load(l0, "%2", "%0")?;
            if *l1 != "%3 = trunc nuw i8 %2 to i1" || *l2 != "ret i1 %3" {
                return Err(bad());
            }
        } else {
            let [l0, l1] = lines.as_slice() else {
                return Err(bad());
            };
            check_load(l0, "%2", "%0")?;
            if *l1 != format!("ret {load_ty} %2") {
                return Err(bad());
            }
        }
    } else {
        let expected_gep = format!(
            "%2 = getelementptr inbounds nuw i8, ptr %0, i64 {}",
            a.offset
        );
        if a.is_bool {
            let [l0, l1, l2, l3] = lines.as_slice() else {
                return Err(bad());
            };
            if *l0 != expected_gep {
                return Err(bad());
            }
            check_load(l1, "%3", "%2")?;
            if *l2 != "%4 = trunc nuw i8 %3 to i1" || *l3 != "ret i1 %4" {
                return Err(bad());
            }
        } else {
            let [l0, l1, l2] = lines.as_slice() else {
                return Err(bad());
            };
            if *l0 != expected_gep {
                return Err(bad());
            }
            check_load(l1, "%3", "%2")?;
            if *l2 != format!("ret {load_ty} %3") {
                return Err(bad());
            }
        }
    }
    Ok(())
}

pub fn check(
    spec: &DirectProjection,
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
    Ok(json!({
        "projection": spec,
        "access": a,
        "body": body,
        "linked_image": linked,
        "layout_sha256": sha256_bytes(layout.as_bytes()),
        "llvm_sha256": sha256_bytes(ir.as_bytes()),
        "object_sha256": sha256_bytes(&raw)
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_scalar_layout_ir_and_machine_checks_reject_mutations() {
        let layout = r#"
*** Dumping AST Record Layout
         0 | struct demo::server
         0 |   uint64_t pad0
         8 |   uint64_t total
        16 |   uint32_t count
        20 |   _Bool flag
        24 |   struct demo::inner nested
        24 |     uint64_t total
       264 |   uint64_t far_total
           | [sizeof=272, dsize=272, align=8,
           |  nvsize=272, nvalign=8]
"#;
        let ir = r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define hidden noundef i64 @get_pad0(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(272) %0) local_unnamed_addr #0 align 2 {
  %2 = load i64, ptr %0, align 8, !tbaa !7
  ret i64 %2
}
define hidden noundef i64 @get_total(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(272) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  %3 = load i64, ptr %2, align 8, !tbaa !7
  ret i64 %3
}
define hidden noundef i32 @get_count(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(272) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 16
  %3 = load i32, ptr %2, align 8, !tbaa !11
  ret i32 %3
}
define hidden noundef zeroext i1 @get_flag(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(272) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 20
  %3 = load i8, ptr %2, align 4, !tbaa !12, !range !13, !noundef !14
  %4 = trunc nuw i8 %3 to i1
  ret i1 %4
}
define noundef i64 @get_far(ptr noundef nonnull readonly align 8 captures(none) dereferenceable(272) %0) local_unnamed_addr #0 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 264
  %3 = load i64, ptr %2, align 8, !tbaa !15
  ret i64 %3
}"#;
        let cases = [
            ("get_pad0", "pad0", 64, false, 0u32, "488b07c3"),
            ("get_total", "total", 64, false, 8u32, "488b4708c3"),
            ("get_count", "count", 32, false, 16u32, "8b4710c3"),
            ("get_flag", "flag", 8, true, 20u32, "0fb64714c3"),
            (
                "get_far",
                "far_total",
                64,
                false,
                264u32,
                "488b8708010000c3",
            ),
        ];
        for (sym, field, bits, is_bool, expected_off, hex_bytes) in cases {
            let spec = DirectProjection {
                symbol: sym.into(),
                receiver: "demo::server".into(),
                field: field.into(),
                bits,
                is_bool,
            };
            let a = access(layout, &spec).unwrap();
            assert_eq!(a.offset, expected_off);
            llvm(ir, sym, &a).unwrap();
            let code = hex::decode(hex_bytes).unwrap();
            machine(&code, &a).unwrap();
            for i in 0..code.len() {
                let mut mutated = code.clone();
                mutated[i] ^= 1;
                assert!(machine(&mutated, &a).is_err(), "{sym} byte {i}");
            }
            let wrong_off = Access {
                offset: expected_off + 8,
                ..a
            };
            assert!(llvm(ir, sym, &wrong_off).is_err());
            assert!(machine(&code, &wrong_off).is_err());
        }
        // Wrong width in layout must fail.
        let wrong_bits = DirectProjection {
            symbol: "get_total".into(),
            receiver: "demo::server".into(),
            field: "total".into(),
            bits: 32,
            is_bool: false,
        };
        assert!(access(layout, &wrong_bits).is_err());
    }
}
