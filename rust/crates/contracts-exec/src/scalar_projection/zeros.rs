//! Debug Clang zero-count intrinsics. On the positive domain the input
//! check and (for adjusted counts) the overflow check bypass the runtime.
use super::{bad, sanitizer, target, Body, Result};
use crate::{
    linked::mapped_function,
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners},
    target_x86_64::{elf_obj::ET_EXEC, parse_elf64_object_bytes},
};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Count {
    pub symbol: String,
    pub parameter: String,
    pub leading: bool,
    pub adjust: bool,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Guard {
    descriptor: u64,
    handler: u64,
}

impl Count {
    fn sites(&self) -> &'static [(usize, usize, &'static str)] {
        let sites = &[
            (28, 37, "__ubsan_handle_invalid_builtin"),
            (76, 90, "__ubsan_handle_sub_overflow"),
        ];
        &sites[..if self.adjust { 2 } else { 1 }]
    }
    fn encoding(&self) -> Result<Vec<u8>> {
        if self.adjust && !self.leading {
            return Err(bad());
        }
        // Save RBP, spill the argument twice, test it and jump 15 bytes
        // past the handler. Reload the second copy before LZCNT or TZCNT.
        let frame = if self.adjust { "20" } else { "10" };
        let opcode = if self.leading { "bd" } else { "bc" };
        // DEC EAX, SETO, invert, test bit zero, skip the overflow call
        // and reload the saved 32-bit result. CLTQ extends it to RAX.
        let tail = if self.adjust {
            "8945e8ffc88945ec0f90c034ffa801751b8b45e889c089c648bf0000000000000000ba01000000e8000000008b45ec"
        } else {
            ""
        };
        hex::decode(format!("554889e54883ec{frame}48897df8488b45f8488945f04883f800750f48bf0000000000000000e800000000488b45f0f3480f{opcode}c0{tail}48984883c4{frame}5dc3")).map_err(|_|bad())
    }

    fn bind(&self, pc: u64, guards: &[Guard]) -> Result<Body> {
        let mut bytes = self.encoding()?;
        let mut calls = BTreeMap::new();
        if guards.len() != self.sites().len() {
            return Err(bad());
        }
        for (&(data, call, name), g) in self.sites().iter().zip(guards) {
            if g.handler == 0 || g.descriptor == 0 {
                return Err(bad());
            }
            let next = pc.checked_add(call as u64 + 4).ok_or_else(bad)?;
            let rel = i32::try_from(i128::from(g.handler) - i128::from(next)).map_err(|_| bad())?;
            bytes[data..data + 8].copy_from_slice(&g.descriptor.to_le_bytes());
            bytes[call..call + 4].copy_from_slice(&rel.to_le_bytes());
            calls.insert(call, name.to_owned());
        }
        Ok(Body {
            symbol: self.symbol.clone(),
            code: hex::encode(bytes),
            calls,
        })
    }
}

pub fn validate(b: &Value) -> Result<()> {
    let f: Count = serde_json::from_value(b["projection"].clone()).map_err(|_| bad())?;
    let guards: Vec<Guard> = serde_json::from_value(b["guards"].clone()).map_err(|_| bad())?;
    let [loc] = b["linked_image"]["locations"]
        .as_array()
        .ok_or_else(bad)?
        .as_slice()
    else {
        return Err(bad());
    };
    let body = f.bind(loc["address"].as_u64().ok_or_else(bad)?, &guards)?;
    if b["body"] != json!(body)
        || loc["calls"] != json!(body.calls)
        || loc["symbol"] != f.symbol
        || loc["size"] != body.code.len() / 2
    {
        return Err(bad());
    }
    Ok(())
}

pub fn check(f: Count, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    f.llvm(ir)?;
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, "zero count")?;
    let function = obj.get_function(&f.symbol)?;
    if function.binding != "WEAK"
        || function.raw_bytes != f.encoding()?
        || function.relocations.len() != f.sites().len() * 2
    {
        return Err(bad());
    }
    let image = read_regular_bytes(image)?;
    let elf = inspect_elf64_envelope(&image)?;
    if elf.file_type != ET_EXEC {
        return Err(bad());
    }
    let tables = parse_linked_with_owners(&image, &BTreeMap::new())?;
    let (file_offset, segment, linked) = mapped_function(&image, &elf, &tables, &f.symbol)?;
    let address = tables.text_symbols[&f.symbol].0;
    let mut guards = vec![];
    let (pairs, _) = function.relocations.as_chunks::<2>();
    for ([descriptor, handler], &(data, call, name)) in pairs.iter().zip(f.sites()) {
        sanitizer::relocations(&obj, descriptor, handler, data, call, name)?;
        mapped_function(&image, &elf, &tables, name)?;
        guards.push(Guard {
            descriptor: sanitizer::descriptor(&elf, linked, data)?,
            handler: tables.text_symbols[name].0,
        });
    }
    let body = f.bind(address, &guards)?;
    if body.code != hex::encode(linked) {
        return Err(bad());
    }
    let loc = json!({"symbol":f.symbol,"address":address,"size":linked.len(),"calls":body.calls,"file_offset":file_offset,"segment":segment});
    let report = json!({"projection":f,"guards":guards,"body":body,"object_sha256":obj.object_sha256,
        "llvm_sha256":sha256_bytes(ir.as_bytes()),"linked_image":{"sha256":elf.sha256,"locations":[loc]}});
    validate(&report)?;
    Ok(report)
}

impl Count {
    fn llvm(&self, ir: &str) -> Result<()> {
        let p = &self.parameter;
        if p.is_empty() || !p.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
            return Err(bad());
        }
        let head = format!(
            "define linkonce_odr hidden noundef i64 @{}(i64 noundef %{p}) #",
            self.symbol
        );
        let mut defs = ir.lines().filter_map(|l| l.strip_prefix(&head));
        let (attr, _) = defs
            .next()
            .and_then(|s| s.split_once(' '))
            .ok_or_else(bad)?;
        let attrs = format!("attributes #{attr} = {{ mustprogress noinline nounwind optnone sanitize_address uwtable \"frame-pointer\"=\"all\" ");
        if defs.next().is_some()
            || attr.parse::<u32>().is_err()
            || !ir.lines().any(|l| l.starts_with(&attrs))
        {
            return Err(bad());
        }
        let (body, _) = ir
            .split_once(&format!("\n{head}"))
            .and_then(|(_, tail)| tail.split_once("\n}"))
            .ok_or_else(bad)?;
        let op = if self.leading { "ctlz" } else { "cttz" };
        let adjust = if self.adjust {
            r#"  %3 = call { i32, i1 } @llvm.ssub.with.overflow.i32(i32 %cast, i32 1), !dbg !N, !nosanitize !N
  %4 = extractvalue { i32, i1 } %3, 0, !dbg !N, !nosanitize !N
  %5 = extractvalue { i32, i1 } %3, 1, !dbg !N, !nosanitize !N
  %6 = xor i1 %5, true, !dbg !N, !nosanitize !N
  br i1 %6, label %cont1, label %handler.sub_overflow, !dbg !N, !prof !N, !nosanitize !N

handler.sub_overflow:                             ; preds = %cont
  %7 = zext i32 %cast to i64, !dbg !N, !nosanitize !N
  call void @__ubsan_handle_sub_overflow(ptr @N, i64 %7, i64 1) #N, !dbg !N, !nosanitize !N
  br label %cont1, !dbg !N, !nosanitize !N

cont1:                                            ; preds = %handler.sub_overflow, %cont
"#
        } else {
            ""
        };
        let result = if self.adjust { "%4" } else { "%cast" };
        let want = format!(
            "{attr} comdat !dbg !N !func_sanitize !N {{
entry:
  %{p}.addr = alloca i64, align 8, !annotation !N
  store i64 %{p}, ptr %{p}.addr, align 8
    #dbg_declare(ptr %{p}.addr, !N, !DIExpression(), !N)
  %0 = load i64, ptr %{p}.addr, align 8, !dbg !N
  %1 = icmp ne i64 %0, 0, !dbg !N, !nosanitize !N
  br i1 %1, label %cont, label %handler.invalid_builtin, !dbg !N, !prof !N, !nosanitize !N

handler.invalid_builtin:                          ; preds = %entry
  call void @__ubsan_handle_invalid_builtin(ptr @N) #N, !dbg !N, !nosanitize !N
  br label %cont, !dbg !N, !nosanitize !N

cont:                                             ; preds = %handler.invalid_builtin, %entry
  %2 = call i64 @llvm.{op}.i64(i64 %0, i1 true), !dbg !N
  %cast = trunc i64 %2 to i32, !dbg !N
{adjust}  %conv = sext i32 {result} to i64, !dbg !N
  ret i64 %conv, !dbg !N"
        );
        if regex::Regex::new(r"([!#@])[0-9]+")
            .unwrap()
            .replace_all(body, "${1}N")
            != want
        {
            return Err(bad());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intrinsic_guard_and_argument_must_match() {
        let f = Count {
            symbol: "count".into(),
            parameter: "x".into(),
            leading: false,
            adjust: false,
        };
        let ir = r#"
define linkonce_odr hidden noundef i64 @count(i64 noundef %x) #2 comdat !dbg !3 !func_sanitize !4 {
entry:
  %x.addr = alloca i64, align 8, !annotation !1
  store i64 %x, ptr %x.addr, align 8
    #dbg_declare(ptr %x.addr, !1, !DIExpression(), !1)
  %0 = load i64, ptr %x.addr, align 8, !dbg !2
  %1 = icmp ne i64 %0, 0, !dbg !2, !nosanitize !1
  br i1 %1, label %cont, label %handler.invalid_builtin, !dbg !2, !prof !3, !nosanitize !1

handler.invalid_builtin:                          ; preds = %entry
  call void @__ubsan_handle_invalid_builtin(ptr @12) #3, !dbg !2, !nosanitize !1
  br label %cont, !dbg !2, !nosanitize !1

cont:                                             ; preds = %handler.invalid_builtin, %entry
  %2 = call i64 @llvm.cttz.i64(i64 %0, i1 true), !dbg !2
  %cast = trunc i64 %2 to i32, !dbg !2
  %conv = sext i32 %cast to i64, !dbg !2
  ret i64 %conv, !dbg !2
}
attributes #2 = { mustprogress noinline nounwind optnone sanitize_address uwtable "frame-pointer"="all" }
"#;
        f.llvm(ir).unwrap();
        for (from, to) in [
            ("icmp ne", "icmp eq"),
            ("i64 %0, i1 true", "i64 1, i1 true"),
            ("cttz", "ctlz"),
            ("sext", "zext"),
            ("__ubsan_handle_invalid_builtin", "other"),
            ("br i1 %1, label %cont", "br i1 %1, label %entry"),
        ] {
            assert!(f.llvm(&ir.replace(from, to)).is_err(), "{from}");
        }
        assert!(f.llvm(&ir.repeat(2)).is_err());
    }

    #[test]
    fn relative_calls_are_signed_and_bound_to_their_sites() {
        let mut f = Count {
            symbol: "count".into(),
            parameter: "x".into(),
            leading: true,
            adjust: true,
        };
        let guards = [
            Guard {
                descriptor: 0x1122,
                handler: 0x1000,
            },
            Guard {
                descriptor: 0x3344,
                handler: 0x3000,
            },
        ];
        let body = f.bind(0x2000, &guards).unwrap();
        let code = hex::decode(body.code).unwrap();
        assert_eq!(&code[28..36], &0x1122u64.to_le_bytes());
        assert_eq!(&code[37..41], &(-0x1029i32).to_le_bytes());
        assert_eq!(&code[90..94], &0xfa2i32.to_le_bytes());
        assert!(f.bind(u64::MAX, &guards).is_err());
        assert!(f.bind(1 << 40, &guards).is_err());
        assert!(f.bind(0x2000, &guards[..1]).is_err());
        f.leading = false;
        assert!(f.encoding().is_err());
    }
}
