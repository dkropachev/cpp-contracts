//! Exhaustive LLVM IR, x86-64 object, and linked PIE verification for
//! non-trivial pure methods on Seastar's two-byte `frame_header` bitfield
//! record (`is_opcode_known` and `get_rest_of_header_length`).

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

#[derive(Debug, Clone, Copy)]
struct OpcodeKnownModel {
    mask: u16,
    bound: u16,
}

impl OpcodeKnownModel {
    fn eval(&self, word: u16) -> bool {
        (word & self.mask) < self.bound
    }
}

#[derive(Debug, Clone, Copy)]
struct RestLenModel {
    masked_shift: u32,
    masked_mask: u16,
    length_shift: u32,
    case_a: (u16, u64),
    case_b: (u16, u64),
    require_disjoint: bool,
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
        Ok(base | extra)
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

fn parse_opcode_known_ir(module: &str, symbol: &str) -> Result<OpcodeKnownModel> {
    check_target_header(module)?;
    let lines = extract_ir_function(module, symbol)?;
    if lines.len() != 6 {
        return Err(invalid());
    }
    if !lines[0].contains("zeroext i1 @")
        || !lines[0].contains("ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0)")
    {
        return Err(invalid());
    }
    if lines[1] != "  %2 = load i16, ptr %0, align 1" {
        return Err(invalid());
    }
    let mask = lines[2]
        .strip_prefix("  %3 = and i16 %2, ")
        .ok_or_else(invalid)?
        .parse::<u16>()
        .map_err(|_| invalid())?;
    let cmp_rhs = lines[3]
        .strip_prefix("  %4 = icmp samesign ult i16 %3, ")
        .or_else(|| lines[3].strip_prefix("  %4 = icmp ult i16 %3, "))
        .ok_or_else(invalid)?;
    let bound = cmp_rhs.parse::<u16>().map_err(|_| invalid())?;
    // For `icmp samesign ult`, both operands must be non-negative as i16 (< 32768).
    if lines[3].contains("samesign") && (mask >= 32768 || bound >= 32768) {
        return Err(invalid());
    }
    if lines[4] != "  ret i1 %4" || lines[5] != "}" {
        return Err(invalid());
    }
    Ok(OpcodeKnownModel { mask, bound })
}

fn parse_opcode_known_x86(code: &[u8]) -> Result<OpcodeKnownModel> {
    match code {
        // movzwl (%rdi), %eax ; and $imm8, %eax ; cmp $imm8, %ax ; setb %al ; ret
        [0x0f, 0xb7, 0x07, 0x83, 0xe0, mask, 0x66, 0x83, 0xf8, bound, 0x0f, 0x92, 0xc0, 0xc3]
            if *mask < 128 && *bound < 128 =>
        {
            Ok(OpcodeKnownModel {
                mask: u16::from(*mask),
                bound: u16::from(*bound),
            })
        }
        _ => Err(invalid()),
    }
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
    if !lines[0].contains(" i64 @")
        || !lines[0].contains("ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0)")
    {
        return Err(invalid());
    }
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
        branch_vals.insert(lbl, (var, val, disjoint));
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
    let expected_incoming: BTreeMap<&str, &str> = BTreeMap::from([
        (cases[0].1, v0),
        (cases[1].1, v1),
        ("1", "%5"),
    ]);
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
        [
            0x0f, 0xb7, 0x0f,
            0x89, 0xc8,
            0xc1, 0xe8, sh_m,
            0x83, 0xe0, mask_m,
            0xc1, 0xe9, sh_l,
            0x83, 0xf9, c_a,
            0x74, rel_a,
            0x83, 0xf9, c_b,
            0x75, rel_def,
            0x48, 0x83, 0xc8, val_b,
            0xc3,
            0x48, 0x83, 0xc8, val_a,
            0xc3,
        ] if *sh_m < 16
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
            })
        }
        _ => Err(invalid()),
    }
}

fn compare_opcode_known(
    opcode_bits: (u32, u32),
    ir: OpcodeKnownModel,
    x86: OpcodeKnownModel,
) -> Result<()> {
    for word in 0..=u16::MAX {
        let opcode = (word >> opcode_bits.0) & ((1u16 << opcode_bits.1) - 1);
        let expected = matches!(opcode, 0 | 1 | 2 | 8 | 9 | 10);
        if ir.eval(word) != expected || x86.eval(word) != expected {
            return Err(ExecError::Extraction(format!(
                "is_opcode_known disagreement on input {word:#06x}"
            )));
        }
    }
    Ok(())
}

fn compare_rest_len(
    masked_bits: (u32, u32),
    length_bits: (u32, u32),
    ir: RestLenModel,
    x86: RestLenModel,
) -> Result<()> {
    for word in 0..=u16::MAX {
        let masked = (word >> masked_bits.0) & ((1u16 << masked_bits.1) - 1);
        let length = (word >> length_bits.0) & ((1u16 << length_bits.1) - 1);
        let expected = (if masked != 0 { 4u64 } else { 0 })
            + match length {
                126 => 2,
                127 => 8,
                _ => 0,
            };
        if ir.eval(word)? != expected || x86.eval(word)? != expected {
            return Err(ExecError::Extraction(format!(
                "get_rest_of_header_length disagreement on input {word:#06x}"
            )));
        }
    }
    Ok(())
}

/// Compile and exhaustively verify `frame_header::is_opcode_known()` and
/// `frame_header::get_rest_of_header_length()` in a single translation unit
/// and linked PIE image against live Clang record layout, LLVM IR, and x86-64
/// object bytes over all 65,536 two-byte header inputs.
pub fn compile_frame_header_methods(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
) -> Result<Value> {
    if flags.iter().any(|f| f.starts_with("-fsanitize=")) {
        return Err(invalid());
    }
    let header = "seastar/websocket/parser.hh";
    let record = "seastar::experimental::websocket::frame_header";
    let source = format!(
        "#include <{header}>\n\
         #include <cstdint>\n\
         extern \"C\" bool check_opcode_known({record} &x) {{ return x.is_opcode_known(); }}\n\
         extern \"C\" uint64_t check_rest_len({record} &x) {{ return x.get_rest_of_header_length(); }}\n"
    );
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
            "-Wl,-e,check_opcode_known,-u,check_rest_len,--gc-sections",
            "methods.o",
            "-o",
            "methods.pie",
        ],
        false,
    )?;

    let opcode_bits = layout(&dump, record, "opcode")?;
    let masked_bits = layout(&dump, record, "masked")?;
    let length_bits = layout(&dump, record, "length")?;
    let ir = read_regular_to_string(&work.join("methods.ll"))?;
    let obj = parse_elf64_object(&work.join("methods.o"))?;

    let sym_opcode = obj.get_function("check_opcode_known")?;
    let body_opcode = Body::leaf("check_opcode_known", &sym_opcode.raw_bytes);
    body_opcode.check_object(&obj)?;
    compare_opcode_known(
        opcode_bits,
        parse_opcode_known_ir(&ir, "check_opcode_known")?,
        parse_opcode_known_x86(&sym_opcode.raw_bytes)?,
    )?;

    let sym_rest = obj.get_function("check_rest_len")?;
    let body_rest = Body::leaf("check_rest_len", &sym_rest.raw_bytes);
    body_rest.check_object(&obj)?;
    compare_rest_len(
        masked_bits,
        length_bits,
        parse_rest_len_ir(&ir, "check_rest_len")?,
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
                "symbol": "check_opcode_known",
                "method": format!("{record}::is_opcode_known"),
                "fields": [{"field": "opcode", "offset": opcode_bits.0, "width": opcode_bits.1}],
                "inputs": 65536,
            },
            {
                "symbol": "check_rest_len",
                "method": format!("{record}::get_rest_of_header_length"),
                "fields": [
                    {"field": "masked", "offset": masked_bits.0, "width": masked_bits.1},
                    {"field": "length", "offset": length_bits.0, "width": length_bits.1},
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

define hidden zeroext i1 @check_opcode_known(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
  %2 = load i16, ptr %0, align 1
  %3 = and i16 %2, 112
  %4 = icmp samesign ult i16 %3, 48
  ret i1 %4
}

define hidden range(i64 0, 16) i64 @check_rest_len(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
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
    fn frame_header_methods_accept_exact_ir_and_x86_and_reject_mutants() {
        let ir_op = parse_opcode_known_ir(SAMPLE_IR, "check_opcode_known").unwrap();
        let x86_op = parse_opcode_known_x86(OPCODE_X86).unwrap();
        compare_opcode_known((4, 4), ir_op, x86_op).unwrap();

        // Negative controls for is_opcode_known.
        assert!(parse_opcode_known_ir(&SAMPLE_IR.replace("load i16", "load volatile i16"), "check_opcode_known").is_err());
        let bad_ir = parse_opcode_known_ir(&SAMPLE_IR.replace(", 48", ", 64"), "check_opcode_known").unwrap();
        assert!(compare_opcode_known((4, 4), bad_ir, x86_op).is_err());
        let mut bad_x86 = OPCODE_X86.to_vec();
        bad_x86[5] = 0x60;
        let bad_x86_m = parse_opcode_known_x86(&bad_x86).unwrap();
        assert!(compare_opcode_known((4, 4), ir_op, bad_x86_m).is_err());

        let ir_rest = parse_rest_len_ir(SAMPLE_IR, "check_rest_len").unwrap();
        let x86_rest = parse_rest_len_x86(REST_X86).unwrap();
        compare_rest_len((8, 1), (9, 7), ir_rest, x86_rest).unwrap();

        // Negative controls for get_rest_of_header_length.
        assert!(parse_rest_len_ir(&SAMPLE_IR.replace("load i16", "load volatile i16"), "check_rest_len").is_err());
        let bad_rest_ir = parse_rest_len_ir(&SAMPLE_IR.replace("or disjoint i64 %5, 2", "or disjoint i64 %5, 4"), "check_rest_len").unwrap();
        assert!(compare_rest_len((8, 1), (9, 7), bad_rest_ir, x86_rest).is_err());
        let mut bad_jump = REST_X86.to_vec();
        bad_jump[18] = 0x09;
        assert!(parse_rest_len_x86(&bad_jump).is_err());
        let mut bad_const = REST_X86.to_vec();
        bad_const[27] = 0x04;
        let bad_const_m = parse_rest_len_x86(&bad_const).unwrap();
        assert!(compare_rest_len((8, 1), (9, 7), ir_rest, bad_const_m).is_err());
    }
}
