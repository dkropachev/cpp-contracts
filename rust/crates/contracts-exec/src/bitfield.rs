//! Exhaustive return-bit correspondence for a two-byte little-endian
//! record. Only the complete, side-effect-free instruction forms below are
//! admitted. The caller supplies a fresh Clang record layout and IR module.
mod decision;
pub use decision::Decision;
mod methods;
mod sanitized;
use crate::{
    linked::{check_pie, Body},
    target_x86_64::parse_elf64_object,
    ExecError,
};
use contracts_schema::{read_regular_bytes, read_regular_to_string, sha256_bytes};
pub use methods::{compile_record_methods, LengthPolicy, RecordMethods};
use serde_json::{json, Value};
use std::path::Path;

type Result<T> = std::result::Result<T, ExecError>;
fn invalid() -> ExecError {
    ExecError::Extraction("unsupported or inconsistent bitfield representation".into())
}

pub(crate) fn layout(dump: &str, record: &str, field: &str) -> Result<(u32, u32)> {
    let mut lines = dump.lines();
    let mut locations = Vec::new();
    while let Some(line) = lines.next() {
        if line.trim() != format!("0 | struct {record}") {
            continue;
        }
        let mut selected = None;
        for row in lines.by_ref() {
            let (position, member) = row.split_once(" | ").ok_or_else(invalid)?;
            if member.starts_with("[sizeof=") {
                if !member.starts_with("[sizeof=2, dsize=2, align=1,") {
                    return Err(invalid());
                }
                locations.push(selected.ok_or_else(invalid)?);
                break;
            }
            if member != format!("  uint8_t {field}")
                && member != format!("  unsigned char {field}")
            {
                continue;
            }
            if selected.is_some() {
                return Err(invalid());
            }
            let (byte, range) = position.trim().split_once(':').ok_or_else(invalid)?;
            let (lo, hi) = range.split_once('-').ok_or_else(invalid)?;
            let number = |x: &str| x.parse::<u32>().map_err(|_| invalid());
            let (byte, lo, hi) = (number(byte)?, number(lo)?, number(hi)?);
            if byte > 1 || lo > hi || hi > 7 || hi - lo >= 7 {
                return Err(invalid());
            }
            selected = Some((8 * byte + lo, hi + 1 - lo));
        }
    }
    let [bits] = locations.as_slice() else {
        return Err(invalid());
    };
    Ok(*bits)
}

#[derive(Debug)]
enum Op {
    LowByte,
    Shift(u32),
    Mask(u16),
}
fn evaluate(ops: &[Op], value: u16) -> u16 {
    ops.iter().fold(value, |x, op| match op {
        Op::LowByte => x & 255,
        Op::Shift(n) => x >> n,
        Op::Mask(n) => x & n,
    })
}

fn machine(mut code: &[u8]) -> Result<Vec<Op>> {
    let mut ops = match code {
        [0x0f, 0xb6, 0x07, tail @ ..] => {
            code = tail;
            vec![Op::LowByte]
        }
        [0x0f, 0xb6, 0x47, 1, tail @ ..] => {
            code = tail;
            vec![Op::Shift(8)]
        }
        [0x0f, 0xb7, 0x07, 0xc1, 0xe8, n, tail @ ..] if (8..16).contains(n) => {
            code = tail;
            vec![Op::Shift(*n as u32)]
        }
        _ => return Err(invalid()),
    };
    loop {
        match code {
            [0xd0, 0xe8, rest @ ..] => {
                ops.push(Op::Shift(1));
                code = rest;
            }
            [0xc0, 0xe8, n, rest @ ..] if *n < 8 => {
                ops.push(Op::Shift(*n as u32));
                code = rest;
            }
            [0x24, n, rest @ ..] => {
                ops.push(Op::Mask(*n as u16));
                code = rest;
            }
            [0xc3] => return Ok(ops),
            _ => return Err(invalid()),
        }
    }
}

fn llvm(module: &str, width: u32) -> Result<Vec<Op>> {
    llvm_named(module, "read_value", width)
}

fn llvm_named(module: &str, symbol: &str, width: u32) -> Result<Vec<Op>> {
    if !module
        .lines()
        .any(|s| s == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !module
            .lines()
            .any(|s| s.starts_with("target datalayout = \"e-"))
    {
        return Err(invalid());
    }
    let header = format!(
        "define hidden zeroext range(i8 0, {}) i8 @{symbol}(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {{",
        (1u16 << width) as i8
    );
    let mut lines = module.lines().skip_while(|s| *s != header);
    if lines.next().is_none() || lines.next() != Some("  %2 = load i16, ptr %0, align 1") {
        return Err(invalid());
    }
    let mut ops = Vec::new();
    let (mut size, mut index, mut bound) = (16u32, 2, 65535u16);
    while let Some(line) = lines.next() {
        if line == format!("  ret i8 %{index}") && size == 8 && lines.next() == Some("}") {
            return Ok(ops);
        }
        let rhs = line
            .strip_prefix(&format!("  %{} = ", index + 1))
            .ok_or_else(invalid)?;
        if let Some(amount) = rhs.strip_prefix(&format!("lshr i{size} %{index}, ")) {
            let n = amount.parse::<u32>().map_err(|_| invalid())?;
            if n >= size {
                return Err(invalid());
            }
            ops.push(Op::Shift(n));
            bound >>= n;
        } else if size == 16
            && ["", "nuw ", "nuw nsw "].iter().any(|flags| {
                (flags.is_empty() || bound <= 255)
                    && (!flags.contains("nsw") || bound <= 127)
                    && rhs == format!("trunc {flags}i16 %{index} to i8")
            })
        {
            ops.push(Op::LowByte);
            size = 8;
            bound = bound.min(255);
        } else if let Some(mask) = rhs
            .strip_prefix(&format!("and i8 %{index}, "))
            .filter(|_| size == 8)
        {
            let m = mask.parse::<u8>().map_err(|_| invalid())? as u16;
            ops.push(Op::Mask(m));
            bound = bound.min(m);
        } else {
            return Err(invalid());
        }
        index += 1;
    }
    Err(invalid())
}

fn compare(bits: (u32, u32), ir: &[Op], x86: &[Op]) -> Result<()> {
    for word in 0..=u16::MAX {
        let expected = (word >> bits.0) & ((1 << bits.1) - 1);
        if evaluate(ir, word) != expected || evaluate(x86, word) != expected {
            return Err(ExecError::Extraction(format!(
                "bitfield disagreement on input {word:#06x}"
            )));
        }
    }
    Ok(())
}

pub fn verify(work: &Path, dump: &str, record: &str, field: &str) -> Result<Value> {
    verify_output(work, dump, record, Output::Getter(field))
}

enum Output<'a> {
    Getter(&'a str),
    Predicate(Decision<'a>),
}

fn verify_output(work: &Path, dump: &str, record: &str, kind: Output<'_>) -> Result<Value> {
    let field = match &kind {
        Output::Getter(f) => *f,
        Output::Predicate(d) => d.field,
    };
    let bits = layout(dump, record, field)?;
    let ir = read_regular_to_string(&work.join("getter.ll"))?;
    let obj = parse_elf64_object(&work.join("getter.o"))?;
    let symbol = obj.get_function("read_value")?;
    let body = Body::leaf("read_value", &symbol.raw_bytes);
    body.check_object(&obj)?;
    let predicate = match kind {
        Output::Getter(_) => {
            compare(bits, &llvm(&ir, bits.1)?, &machine(&symbol.raw_bytes)?)?;
            None
        }
        Output::Predicate(rule) => Some(decision::verify(
            "read_value",
            &rule,
            bits,
            &ir,
            &symbol.raw_bytes,
        )?),
    };
    let data = read_regular_bytes(&work.join("getter.pie"))?;
    let image = check_pie(&data, &sha256_bytes(&data), &[body])?;
    let mut report = json!({"record":record,"field":field,"offset":bits.0,"width":bits.1,"inputs":65536,
        "llvm_ir_sha256":sha256_bytes(ir.as_bytes()),"object_sha256":obj.object_sha256,"linked_image":image});
    if let Some(check) = predicate {
        report["decision"] = check;
    }
    Ok(report)
}

/// Compile the public getter on a borrowed record in a separate translation
/// unit. The link entry labels the callable function, not process startup.
pub fn compile(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
    header: &str,
    method: &str,
    field: &str,
) -> Result<Value> {
    compile_probe(
        work,
        compiler,
        flags,
        include,
        header,
        method,
        Output::Getter(field),
    )
}

/// Compile the public Boolean classifier and compare both representations
/// against the supplied field policy for every possible two-byte input.
pub fn compile_decision(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
    header: &str,
    method: &str,
    rule: Decision<'_>,
) -> Result<Value> {
    compile_probe(
        work,
        compiler,
        flags,
        include,
        header,
        method,
        Output::Predicate(rule),
    )
}

fn compile_probe(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
    header: &str,
    method: &str,
    kind: Output<'_>,
) -> Result<Value> {
    let (record, member) = method.rsplit_once("::").ok_or_else(invalid)?;
    if !header
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"_./-".contains(&c))
        || header
            .split('/')
            .any(|p| p.is_empty() || p == "." || p == "..")
        || method.split("::").any(|part| {
            part.is_empty() || !part.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        })
    {
        return Err(invalid());
    }
    let result_type = match &kind {
        Output::Getter(_) => "unsigned char",
        Output::Predicate(_) => "bool",
    };
    let source=format!("#include <{header}>\nextern \"C\" {result_type} read_value({record} &x) {{ return x.{member}(); }}\n");
    contracts_schema::atomic_write_bytes(&work.join("getter.cc"), source.as_bytes())?;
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
            "getter.cc",
            "-o",
            "getter.ll",
        ],
        true,
    )?;
    invoke(&["-c", "-O2", "getter.ll", "-o", "getter.o"], false)?;
    invoke(
        &[
            "-nostdlib",
            "-pie",
            "-Wl,-e,read_value,--gc-sections",
            "getter.o",
            "-o",
            "getter.pie",
        ],
        false,
    )?;
    let result = verify_output(work, &dump, record, kind)?;
    if read_regular_to_string(&work.join("getter.cc"))? != source {
        return Err(invalid());
    }
    Ok(
        json!({"projection":result,"probe":source,"compiler":compiler,"flags":flags,
        "layout_sha256":sha256_bytes(dump.as_bytes()),"assumptions":[
            "The Clang layout denotes this live, initialized two-byte record in the selected include context.",
            "System V AMD64 borrowed argument, ordinary return, readable stable memory and no concurrent writes.",
            "The loader preserves the checked bytes. Entry is a callable probe, not process startup."
        ]}),
    )
}

/// Batched specification of one public byte bitfield getter on a two-byte record.
#[derive(Debug, Clone)]
pub struct GetterSpec<'a> {
    pub symbol: &'a str,
    pub method: &'a str,
    pub field: &'a str,
}

fn valid_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Compile and exhaustively verify a batch of public byte getters on the same
/// two-byte record in a single translation unit and linked PIE image.
pub fn compile_batch(
    work: &Path,
    compiler: &crate::llvm_ir::CompilerIdentity,
    flags: &[String],
    include: &Path,
    header: &str,
    record: &str,
    specs: &[GetterSpec<'_>],
) -> Result<Value> {
    if specs.is_empty()
        || !header
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_./-".contains(&c))
        || header
            .split('/')
            .any(|p| p.is_empty() || p == "." || p == "..")
        || record.split("::").any(|part| !valid_ident(part))
    {
        return Err(invalid());
    }
    let mut source = format!("#include <{header}>\n");
    let mut seen_symbols = std::collections::BTreeSet::new();
    for spec in specs {
        if !valid_ident(spec.symbol)
            || !valid_ident(spec.method)
            || !valid_ident(spec.field)
            || !seen_symbols.insert(spec.symbol)
        {
            return Err(invalid());
        }
        source.push_str(&format!(
            "extern \"C\" unsigned char {}({record} &x) {{ return x.{}(); }}\n",
            spec.symbol, spec.method
        ));
    }
    let debug = flags.iter().any(|f| f.starts_with("-fsanitize="));
    if debug {
        for sanitizer in ["address", "undefined", "vptr"] {
            if !flags.contains(&format!("-fsanitize={sanitizer}")) {
                return Err(invalid());
            }
        }
        source.push_str("int main() {return 0;}\n");
    }
    std::fs::create_dir_all(work).map_err(|e| ExecError::Extraction(e.to_string()))?;
    contracts_schema::atomic_write_bytes(&work.join("getters.cc"), source.as_bytes())?;
    let invoke = |args: &[String], initial: bool| -> Result<String> {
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
                "getters.cc",
                "-o",
                "getters.ll",
            ]
            .map(String::from),
            true,
        )?;
        invoke(
            &["-fPIE", "-c", "-O2", "getters.ll", "-o", "getters.o"].map(String::from),
            false,
        )?;
        invoke(
            &[
                "-pie",
                "-fsanitize=address,undefined,vptr",
                "getters.o",
                "-o",
                "getters.pie",
            ]
            .map(String::from),
            false,
        )?;
        let mut result = sanitized::verify(work, &dump, record, specs)?;
        if read_regular_to_string(&work.join("getters.cc"))? != source {
            return Err(invalid());
        }
        result["header"] = json!(header);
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
            "getters.cc",
            "-o",
            "getters.ll",
        ]
        .map(String::from),
        true,
    )?;
    invoke(
        &["-c", "-O2", "getters.ll", "-o", "getters.o"].map(String::from),
        false,
    )?;
    let mut link_args = vec![
        "-nostdlib".to_string(),
        "-pie".to_string(),
        format!("-Wl,-e,{},--gc-sections", specs[0].symbol),
    ];
    for spec in &specs[1..] {
        link_args.push(format!("-Wl,-u,{}", spec.symbol));
    }
    link_args.extend(["getters.o".into(), "-o".into(), "getters.pie".into()]);
    invoke(&link_args, false)?;

    let ir = read_regular_to_string(&work.join("getters.ll"))?;
    let obj = parse_elf64_object(&work.join("getters.o"))?;
    let mut bodies = Vec::with_capacity(specs.len());
    let mut projections = Vec::with_capacity(specs.len());
    for spec in specs {
        let bits = layout(&dump, record, spec.field)?;
        let symbol = obj.get_function(spec.symbol)?;
        let body = Body::leaf(spec.symbol, &symbol.raw_bytes);
        body.check_object(&obj)?;
        compare(
            bits,
            &llvm_named(&ir, spec.symbol, bits.1)?,
            &machine(&symbol.raw_bytes)?,
        )?;
        bodies.push(body);
        projections.push(json!({
            "symbol": spec.symbol,
            "method": format!("{record}::{}", spec.method),
            "field": spec.field,
            "offset": bits.0,
            "width": bits.1,
            "inputs": 65536,
        }));
    }
    let data = read_regular_bytes(&work.join("getters.pie"))?;
    let image = check_pie(&data, &sha256_bytes(&data), &bodies)?;
    if read_regular_to_string(&work.join("getters.cc"))? != source {
        return Err(invalid());
    }
    Ok(json!({
        "record": record,
        "header": header,
        "projections": projections,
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
    #[test]
    fn llvm_requires_a_defined_shift_and_no_poison_flags() {
        let ir = r#"target datalayout = "e-x"
target triple = "x86_64-unknown-linux-gnu"
define hidden zeroext range(i8 0, 2) i8 @read_value(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
  %2 = load i16, ptr %0, align 1
  %3 = lshr i16 %2, 8
  %4 = trunc nuw i16 %3 to i8
  %5 = and i8 %4, 1
  ret i8 %5
}"#;
        let ops = llvm(ir, 1).unwrap();
        let object = machine(&[0x0f, 0xb6, 0x47, 1, 0x24, 1, 0xc3]).unwrap();
        compare((8, 1), &ops, &object).unwrap();
        for mutant in [
            ir.replace("%2, 8", "%2, 16"),
            ir.replace("nuw", "nuw nsw"),
            ir.replace("load i16", "load volatile i16"),
        ] {
            assert!(llvm(&mutant, 1).is_err());
        }
        let changed = llvm(&ir.replace("%4, 1", "%4, 2"), 1).unwrap();
        assert!(compare((8, 1), &changed, &object).is_err());
    }

    #[test]
    fn require_complete_body_and_correct_high_byte() {
        let valid = machine(&[0x0f, 0xb7, 7, 0xc1, 0xe8, 9, 0xc3]).unwrap();
        assert!(machine(&[0x0f, 0xb6, 7, 0xc3, 0x90]).is_err());
        compare((9, 7), &[Op::Shift(9), Op::LowByte], &valid).unwrap();
        assert!(compare((9, 7), &[Op::Shift(8)], &valid).is_err());
        assert!(compare((9, 7), &valid, &[Op::LowByte]).is_err());
        let dump="  0 | struct x::packet\n  1:1-7 |   uint8_t length\n    | [sizeof=2, dsize=2, align=1,\n";
        assert_eq!(layout(dump, "x::packet", "length").unwrap(), (9, 7));
        assert!(layout(&dump.repeat(2), "x::packet", "length").is_err());
        assert!(layout(dump, "x::other", "length").is_err());
    }

    #[test]
    fn batch_rejects_empty_duplicate_or_traversal_inputs() {
        let dummy = crate::llvm_ir::CompilerIdentity {
            name: "clang++".into(),
            binary_path: "/usr/bin/clang++".into(),
            binary_sha256: "0".repeat(64),
            version_line: "clang version 22.1.8".into(),
        };
        let p = Path::new("unused");
        assert!(compile_batch(p, &dummy, &[], p, "a.hh", "x::y", &[]).is_err());
        let dup = [
            GetterSpec {
                symbol: "s",
                method: "m",
                field: "f",
            },
            GetterSpec {
                symbol: "s",
                method: "m2",
                field: "f2",
            },
        ];
        assert!(compile_batch(p, &dummy, &[], p, "a.hh", "x::y", &dup).is_err());
        assert!(compile_batch(p, &dummy, &[], p, "../a.hh", "x::y", &dup[..1]).is_err());
    }
}
