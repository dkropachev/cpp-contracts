//! Exhaustively check two methods on a two-byte record against independent
//! field policies. Callers select all C++ names and protocol values.

use super::{invalid, layout, Result};
use crate::{
    linked::{check_pie, Body},
    target_x86_64::parse_elf64_object,
    ExecError,
};
use contracts_schema::{read_regular_bytes, read_regular_to_string, sha256_bytes};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

/// A flag contributes a fixed cost. Two distinguished tag values add
/// a further cost. All other tags contribute zero.
#[derive(Debug, Clone, Copy, serde::Serialize)]
pub struct LengthPolicy {
    pub flag_cost: u64,
    pub additions: [(u16, u64); 2],
}

pub struct RecordMethods<'a> {
    pub header: &'a str,
    pub record: &'a str,
    pub predicate: &'a str,
    pub decision: super::Decision<'a>,
    pub length_method: &'a str,
    pub flag: &'a str,
    pub tag: &'a str,
    pub length: LengthPolicy,
}

#[derive(Debug, Clone, Copy)]
struct RestLenModel {
    masked_shift: u32,
    masked_mask: u16,
    length_shift: u32,
    case_a: (u16, u64),
    case_b: (u16, u64),
    require_disjoint: bool,
    return_limit: Option<u64>,
}

impl RestLenModel {
    fn eval(&self, word: u16) -> Result<u64> {
        let base = u64::from((word >> self.masked_shift) & self.masked_mask);
        let len = word >> self.length_shift;
        let extra = if len == self.case_a.0 {
            self.case_a.1
        } else if len == self.case_b.0 {
            self.case_b.1
        } else {
            0
        };
        if self.require_disjoint && (base & extra) != 0 {
            return Err(invalid());
        }
        let value = base | extra;
        if self.return_limit.is_some_and(|upper| value >= upper) {
            return Err(invalid());
        }
        Ok(value)
    }
}

fn check_target_header(module: &str) -> Result<()> {
    if !module
        .lines()
        .any(|s| s == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !module
            .lines()
            .any(|s| s.starts_with("target datalayout = \"e-"))
    {
        return Err(invalid());
    }
    Ok(())
}

fn extract_ir_function<'a>(module: &'a str, symbol: &str) -> Result<Vec<&'a str>> {
    let marker = format!("@{symbol}(");
    let mut lines = module.lines().peekable();
    let mut found = None;
    while let Some(line) = lines.next() {
        if line.starts_with("define ") && line.contains(&marker) && line.ends_with('{') {
            if found.is_some() {
                return Err(invalid());
            }
            let mut body = vec![line];
            for l in lines.by_ref() {
                body.push(l);
                if l == "}" {
                    break;
                }
            }
            if body.last().copied() != Some("}") {
                return Err(invalid());
            }
            found = Some(body);
        }
    }
    found.ok_or_else(invalid)
}

fn parse_rest_len_ir(module: &str, symbol: &str) -> Result<RestLenModel> {
    check_target_header(module)?;
    let raw = extract_ir_function(module, symbol)?;
    let lines: Vec<&str> = raw
        .iter()
        .map(|l| l.split(';').next().unwrap().trim_end())
        .filter(|l| !l.trim().is_empty())
        .collect();
    if lines.len() < 16 {
        return Err(invalid());
    }
    // A result outside an LLVM range attribute is poison. Only accept
    // the ABI and the optional zero-based interval that we model.
    let signature = format!(
        "i64 @{symbol}(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {{"
    );
    let attrs = lines[0]
        .strip_prefix("define hidden ")
        .and_then(|line| line.strip_suffix(&signature))
        .ok_or_else(invalid)?;
    let return_limit = if attrs.is_empty() {
        None
    } else {
        Some(
            attrs
                .strip_prefix("range(i64 0, ")
                .and_then(|s| s.strip_suffix(") "))
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|&n| n > 0)
                .ok_or_else(invalid)?,
        )
    };
    if lines[1] != "  %2 = load i16, ptr %0, align 1" {
        return Err(invalid());
    }
    let masked_shift = lines[2]
        .strip_prefix("  %3 = lshr i16 %2, ")
        .ok_or_else(invalid)?
        .parse::<u32>()
        .map_err(|_| invalid())?;
    if masked_shift >= 16 {
        return Err(invalid());
    }
    let masked_mask = lines[3]
        .strip_prefix("  %4 = and i16 %3, ")
        .ok_or_else(invalid)?
        .parse::<u16>()
        .map_err(|_| invalid())?;
    if lines[4] != "  %5 = zext nneg i16 %4 to i64" && lines[4] != "  %5 = zext i16 %4 to i64" {
        return Err(invalid());
    }
    if lines[4].contains("nneg") && masked_mask >= 32768 {
        return Err(invalid());
    }
    let length_shift = lines[5]
        .strip_prefix("  %6 = lshr i16 %2, ")
        .ok_or_else(invalid)?
        .parse::<u32>()
        .map_err(|_| invalid())?;
    if length_shift >= 16 {
        return Err(invalid());
    }
    let def_label = lines[6]
        .strip_prefix("  switch i16 %6, label %")
        .and_then(|s| s.strip_suffix(" ["))
        .ok_or_else(invalid)?;
    let mut cases: Vec<(u16, &str)> = Vec::new();
    let mut idx = 7;
    while idx < lines.len() && lines[idx] != "  ]" {
        let rest = lines[idx].strip_prefix("    i16 ").ok_or_else(invalid)?;
        let (val_s, lbl) = rest.split_once(", label %").ok_or_else(invalid)?;
        let val = val_s.parse::<u16>().map_err(|_| invalid())?;
        cases.push((val, lbl));
        idx += 1;
    }
    if idx >= lines.len() || lines[idx] != "  ]" || cases.len() != 2 {
        return Err(invalid());
    }
    idx += 1;

    // Parse the two case blocks and the merge block.
    let mut branch_vals: BTreeMap<&str, (&str, u64, bool)> = BTreeMap::new();
    for _ in 0..2 {
        if idx + 2 >= lines.len() {
            return Err(invalid());
        }
        let lbl = lines[idx].strip_suffix(':').ok_or_else(invalid)?;
        let (var, rhs) = lines[idx + 1]
            .strip_prefix("  ")
            .and_then(|s| s.split_once(" = "))
            .ok_or_else(invalid)?;
        let (disjoint, val_s) = if let Some(v) = rhs.strip_prefix("or disjoint i64 %5, ") {
            (true, v)
        } else if let Some(v) = rhs.strip_prefix("or i64 %5, ") {
            (false, v)
        } else {
            return Err(invalid());
        };
        let val = val_s.parse::<u64>().map_err(|_| invalid())?;
        if lines[idx + 2] != format!("  br label %{def_label}") {
            return Err(invalid());
        }
        if branch_vals.insert(lbl, (var, val, disjoint)).is_some() || lbl == def_label {
            return Err(invalid());
        }
        idx += 3;
    }

    if idx + 3 != lines.len() - 1 {
        return Err(invalid());
    }
    if lines[idx] != format!("{def_label}:") {
        return Err(invalid());
    }
    let (phi_var, phi_rhs) = lines[idx + 1]
        .strip_prefix("  ")
        .and_then(|s| s.split_once(" = phi i64 "))
        .ok_or_else(invalid)?;
    let (v0, val0, d0) = *branch_vals.get(cases[0].1).ok_or_else(invalid)?;
    let (v1, val1, d1) = *branch_vals.get(cases[1].1).ok_or_else(invalid)?;
    if cases[0].0 == cases[1].0 || cases[0].1 == cases[1].1 || v0 == v1 {
        return Err(invalid());
    }
    let expected_incoming: BTreeMap<&str, &str> =
        BTreeMap::from([(cases[0].1, v0), (cases[1].1, v1), ("1", "%5")]);
    let mut actual_incoming = BTreeMap::new();
    let trimmed_phi = phi_rhs
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(invalid)?;
    for part in trimmed_phi.split("], [") {
        let (v, pred) = part.trim().split_once(", %").ok_or_else(invalid)?;
        if actual_incoming.insert(pred.trim(), v.trim()).is_some() {
            return Err(invalid());
        }
    }
    if actual_incoming != expected_incoming {
        return Err(invalid());
    }
    if lines[idx + 2] != format!("  ret i64 {phi_var}") || lines[idx + 3] != "}" {
        return Err(invalid());
    }

    Ok(RestLenModel {
        masked_shift,
        masked_mask,
        length_shift,
        case_a: (cases[0].0, val0),
        case_b: (cases[1].0, val1),
        require_disjoint: d0 || d1,
        return_limit,
    })
}

fn parse_rest_len_x86(code: &[u8]) -> Result<RestLenModel> {
    // Expected exact leaf body (34 bytes):
    //  0: 0f b7 0f             movzwl (%rdi), %ecx
    //  3: 89 c8                mov    %ecx, %eax
    //  5: c1 e8 <sh_m>         shr    $sh_m, %eax
    //  8: 83 e0 <mask_m>       and    $mask_m, %eax
    // 11: c1 e9 <sh_l>         shr    $sh_l, %ecx
    // 14: 83 f9 <c_a>          cmp    $c_a, %ecx
    // 17: 74 <rel_a>           je     target_a (offset 19 + rel_a)
    // 19: 83 f9 <c_b>          cmp    $c_b, %ecx
    // 22: 75 <rel_def>         jne    target_def (offset 24 + rel_def)
    // 24: 48 83 c8 <val_b>     or     $val_b, %rax
    // 28: c3                   ret
    // 29: 48 83 c8 <val_a>     or     $val_a, %rax
    // 33: c3                   ret
    match code {
        [0x0f, 0xb7, 0x0f, 0x89, 0xc8, 0xc1, 0xe8, sh_m, 0x83, 0xe0, mask_m, 0xc1, 0xe9, sh_l, 0x83, 0xf9, c_a, 0x74, rel_a, 0x83, 0xf9, c_b, 0x75, rel_def, 0x48, 0x83, 0xc8, val_b, 0xc3, 0x48, 0x83, 0xc8, val_a, 0xc3]
            if *sh_m < 16
            && *mask_m < 128
            && *sh_l < 16
            && *c_a < 128
            && *c_b < 128
            && *val_a < 128
            && *val_b < 128
            // je at offset 17..19 must land on offset 29 (rel = 10).
            && *rel_a == 10
            // jne at offset 22..24 must land on offset 33 (rel = 9).
            && *rel_def == 9 =>
        {
            Ok(RestLenModel {
                masked_shift: u32::from(*sh_m),
                masked_mask: u16::from(*mask_m),
                length_shift: u32::from(*sh_l),
                case_a: (u16::from(*c_a), u64::from(*val_a)),
                case_b: (u16::from(*c_b), u64::from(*val_b)),
                require_disjoint: false,
                return_limit: None,
            })
        }
        _ => Err(invalid()),
    }
}

fn compare_rest_len(
    policy: LengthPolicy,
    masked_bits: (u32, u32),
    length_bits: (u32, u32),
    ir: RestLenModel,
    x86: RestLenModel,
) -> Result<()> {
    if masked_bits.1 != 1
        || policy.additions[0].0 == policy.additions[1].0
        || policy
            .additions
            .iter()
            .any(|(tag, _)| *tag >= 1u16 << length_bits.1)
    {
        return Err(invalid());
    }
    for word in 0..=u16::MAX {
        let masked = (word >> masked_bits.0) & ((1u16 << masked_bits.1) - 1);
        let length = (word >> length_bits.0) & ((1u16 << length_bits.1) - 1);
        let base = if masked != 0 { policy.flag_cost } else { 0 };
        let extra = policy
            .additions
            .iter()
            .find(|(tag, _)| *tag == length)
            .map_or(0, |(_, n)| *n);
        let expected = base.checked_add(extra).ok_or_else(invalid)?;
        if ir.eval(word)? != expected || x86.eval(word)? != expected {
            return Err(ExecError::Extraction(format!(
                "length disagreement on input {word:#06x}"
            )));
        }
    }
    Ok(())
}

/// Compile both public methods together and validate their complete bodies.
pub fn compile_record_methods(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
    spec: &RecordMethods<'_>,
) -> Result<Value> {
    let debug = flags.iter().any(|f| f.starts_with("-fsanitize="));
    if debug {
        for sanitizer in ["address", "undefined", "vptr"] {
            if !flags.contains(&format!("-fsanitize={sanitizer}")) {
                return Err(invalid());
            }
        }
    }
    let (header, record, predicate, length_method) =
        (spec.header, spec.record, spec.predicate, spec.length_method);
    if !header
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"_./-".contains(&c))
        || header.split('/').any(|s| matches!(s, "" | "." | ".."))
        || !record.split("::").all(super::valid_ident)
        || ![
            predicate,
            length_method,
            spec.flag,
            spec.tag,
            spec.decision.field,
        ]
        .into_iter()
        .all(super::valid_ident)
        || predicate == length_method
        || spec.flag == spec.tag
    {
        return Err(invalid());
    }
    let mut source = format!(
        "#include <{header}>\n\
         #include <cstdint>\n\
         extern \"C\" bool check_predicate({record} &x) {{ return x.{predicate}(); }}\n\
         extern \"C\" uint64_t check_length({record} &x) {{ return x.{length_method}(); }}\n"
    );
    if debug {
        source.push_str("int main() {return 0;}\n");
    }
    std::fs::create_dir_all(work).map_err(|e| ExecError::Extraction(e.to_string()))?;
    contracts_schema::atomic_write_bytes(&work.join("methods.cc"), source.as_bytes())?;

    let invoke = |args: &[&str], initial: bool| -> Result<String> {
        let mut cmd = crate::llvm_ir::compiler_command(compiler);
        if initial {
            cmd.args(flags).arg("-I").arg(include);
        }
        let out = cmd
            .current_dir(work)
            .args(args)
            .output()
            .map_err(|e| ExecError::Extraction(e.to_string()))?;
        if !out.status.success() {
            return Err(ExecError::Extraction(
                String::from_utf8_lossy(&out.stderr).into(),
            ));
        }
        String::from_utf8(out.stdout).map_err(|_| invalid())
    };

    if debug {
        let dump = invoke(
            &[
                "-fPIE",
                "-g0",
                "-Xclang",
                "-fdump-record-layouts",
                "-S",
                "-emit-llvm",
                "methods.cc",
                "-o",
                "methods.ll",
            ],
            true,
        )?;
        invoke(&["-fPIE", "-c", "-O2", "methods.ll", "-o", "methods.o"], false)?;
        invoke(
            &[
                "-pie",
                "-fsanitize=address,undefined,vptr",
                "methods.o",
                "-o",
                "methods.pie",
            ],
            false,
        )?;
        let mut result = super::sanitized::verify_methods(work, &dump, spec)?;
        if read_regular_to_string(&work.join("methods.cc"))? != source {
            return Err(invalid());
        }
        result["probe"] = json!(source);
        result["compiler"] = json!(compiler);
        result["flags"] = json!(flags);
        return Ok(result);
    }

    let dump = invoke(
        &[
            "-g0",
            "-Xclang",
            "-fdump-record-layouts",
            "-S",
            "-emit-llvm",
            "methods.cc",
            "-o",
            "methods.ll",
        ],
        true,
    )?;
    invoke(&["-c", "-O2", "methods.ll", "-o", "methods.o"], false)?;
    invoke(
        &[
            "-nostdlib",
            "-pie",
            "-Wl,-e,check_predicate,-u,check_length,--gc-sections",
            "methods.o",
            "-o",
            "methods.pie",
        ],
        false,
    )?;

    let opcode_bits = layout(&dump, record, spec.decision.field)?;
    let masked_bits = layout(&dump, record, spec.flag)?;
    let length_bits = layout(&dump, record, spec.tag)?;
    let ir = read_regular_to_string(&work.join("methods.ll"))?;
    let obj = parse_elf64_object(&work.join("methods.o"))?;

    let sym_opcode = obj.get_function("check_predicate")?;
    let body_opcode = Body::leaf("check_predicate", &sym_opcode.raw_bytes);
    body_opcode.check_object(&obj)?;
    let decision = super::decision::verify(
        "check_predicate",
        &spec.decision,
        opcode_bits,
        &ir,
        &sym_opcode.raw_bytes,
    )?;
    let sym_rest = obj.get_function("check_length")?;
    let body_rest = Body::leaf("check_length", &sym_rest.raw_bytes);
    body_rest.check_object(&obj)?;
    compare_rest_len(
        spec.length,
        masked_bits,
        length_bits,
        parse_rest_len_ir(&ir, "check_length")?,
        parse_rest_len_x86(&sym_rest.raw_bytes)?,
    )?;

    let data = read_regular_bytes(&work.join("methods.pie"))?;
    let image = check_pie(&data, &sha256_bytes(&data), &[body_opcode, body_rest])?;
    if read_regular_to_string(&work.join("methods.cc"))? != source {
        return Err(invalid());
    }

    Ok(json!({
        "record": record,
        "header": header,
        "methods": [
            {
                "symbol": "check_predicate",
                "method": format!("{record}::{predicate}"),"decision":decision,
                "fields": [{"field":spec.decision.field, "offset": opcode_bits.0, "width": opcode_bits.1}],
                "inputs": 65536,
            },
            {
                "symbol": "check_length",
                "method": format!("{record}::{length_method}"),"length":spec.length,
                "fields": [
                    {"field":spec.flag, "offset": masked_bits.0, "width": masked_bits.1},
                    {"field":spec.tag, "offset": length_bits.0, "width": length_bits.1},
                ],
                "inputs": 65536,
            },
        ],
        "llvm_ir_sha256": sha256_bytes(ir.as_bytes()),
        "object_sha256": obj.object_sha256,
        "linked_image": image,
        "probe": source,
        "compiler": compiler,
        "flags": flags,
        "layout_sha256": sha256_bytes(dump.as_bytes()),
        "assumptions": [
            "The Clang layout denotes this live, initialized two-byte record in the selected include context.",
            "System V AMD64 borrowed argument, ordinary return, readable stable memory and no concurrent writes.",
            "The loader preserves the checked bytes. Entry is a callable probe, not process startup."
        ]
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_IR: &str = r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define hidden zeroext i1 @check_predicate(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
  %2 = load i16, ptr %0, align 1
  %3 = and i16 %2, 112
  %4 = icmp samesign ult i16 %3, 48
  ret i1 %4
}

define hidden range(i64 0, 16) i64 @check_length(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
  %2 = load i16, ptr %0, align 1
  %3 = lshr i16 %2, 6
  %4 = and i16 %3, 4
  %5 = zext nneg i16 %4 to i64
  %6 = lshr i16 %2, 9
  switch i16 %6, label %11 [
    i16 126, label %7
    i16 127, label %9
  ]

7:                                                ; preds = %1
  %8 = or disjoint i64 %5, 2
  br label %11

9:                                                ; preds = %1
  %10 = or disjoint i64 %5, 8
  br label %11

11:                                               ; preds = %1, %7, %9
  %12 = phi i64 [ %8, %7 ], [ %10, %9 ], [ %5, %1 ]
  ret i64 %12
}"#;

    const OPCODE_X86: &[u8] = &[
        0x0f, 0xb7, 0x07, 0x83, 0xe0, 0x70, 0x66, 0x83, 0xf8, 0x30, 0x0f, 0x92, 0xc0, 0xc3,
    ];
    const REST_X86: &[u8] = &[
        0x0f, 0xb7, 0x0f, 0x89, 0xc8, 0xc1, 0xe8, 0x06, 0x83, 0xe0, 0x04, 0xc1, 0xe9, 0x09, 0x83,
        0xf9, 0x7f, 0x74, 0x0a, 0x83, 0xf9, 0x7e, 0x75, 0x09, 0x48, 0x83, 0xc8, 0x02, 0xc3, 0x48,
        0x83, 0xc8, 0x08, 0xc3,
    ];

    #[test]
    fn record_methods_accept_exact_ir_and_x86_and_reject_mutants() {
        let rule = super::super::Decision {
            field: "code",
            width: 4,
            accepted: &[0, 1, 2, 8, 9, 10],
        };
        let check = |ir: &str, bytes: &[u8]| {
            super::super::decision::verify("check_predicate", &rule, (4, 4), ir, bytes)
        };
        check(SAMPLE_IR, OPCODE_X86).unwrap();
        assert!(check(
            &SAMPLE_IR.replace("load i16", "load volatile i16"),
            OPCODE_X86
        )
        .is_err());
        assert!(check(&SAMPLE_IR.replace(", 48", ", 64"), OPCODE_X86).is_err());
        let mut bad = OPCODE_X86.to_vec();
        bad[5] = 0x60;
        assert!(check(SAMPLE_IR, &bad).is_err());
        let policy = LengthPolicy {
            flag_cost: 4,
            additions: [(126, 2), (127, 8)],
        };
        let ir_rest = parse_rest_len_ir(SAMPLE_IR, "check_length").unwrap();
        let x86_rest = parse_rest_len_x86(REST_X86).unwrap();
        compare_rest_len(policy, (8, 1), (9, 7), ir_rest, x86_rest).unwrap();

        for upper in [1, 8, 12, 13, 16] {
            let module = SAMPLE_IR.replace("range(i64 0, 16)", &format!("range(i64 0, {upper})"));
            let model = parse_rest_len_ir(&module, "check_length").unwrap();
            assert_eq!(
                compare_rest_len(policy, (8, 1), (9, 7), model, x86_rest).is_ok(),
                upper > 12
            );
        }
        for attr in ["range(i64 1, 16) ", "range(i64 0, 0) ", "fastcc "] {
            let module = SAMPLE_IR.replace("range(i64 0, 16) ", attr);
            assert!(parse_rest_len_ir(&module, "check_length").is_err());
        }
        let module = SAMPLE_IR.replace("range(i64 0, 16) ", "");
        let model = parse_rest_len_ir(&module, "check_length").unwrap();
        compare_rest_len(policy, (8, 1), (9, 7), model, x86_rest).unwrap();

        let other = LengthPolicy {
            flag_cost: 2,
            ..policy
        };
        assert!(compare_rest_len(other, (8, 1), (9, 7), ir_rest, x86_rest).is_err());
        assert!(parse_rest_len_ir(
            &SAMPLE_IR.replace("load i16", "load volatile i16"),
            "check_length"
        )
        .is_err());
        let bad_rest_ir = parse_rest_len_ir(
            &SAMPLE_IR.replace("or disjoint i64 %5, 2", "or disjoint i64 %5, 4"),
            "check_length",
        )
        .unwrap();
        assert!(compare_rest_len(policy, (8, 1), (9, 7), bad_rest_ir, x86_rest).is_err());
        let mut bad_jump = REST_X86.to_vec();
        bad_jump[18] = 0x09;
        assert!(parse_rest_len_x86(&bad_jump).is_err());
        let mut bad_const = REST_X86.to_vec();
        bad_const[27] = 0x04;
        let bad_const_m = parse_rest_len_x86(&bad_const).unwrap();
        assert!(compare_rest_len(policy, (8, 1), (9, 7), ir_rest, bad_const_m).is_err());
    }
}
