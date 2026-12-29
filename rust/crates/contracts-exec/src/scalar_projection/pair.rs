//! Exhaust the four inputs of a retained two-field Boolean implementation.
//! Each field must be initialized, even if the C++ expression short circuits.
use super::{access, bad, bytes, read_header, target, Access, Body, Field, Record, Result};
use crate::{linked::check_executable, target_x86_64::parse_elf64_object_bytes};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pair {
    pub receiver: String,
    pub symbol: String,
    pub fields: [String; 2],
    pub table: [bool; 4],
}

impl Pair {
    fn layout(&self, layout: &str, index: usize) -> Result<Access> {
        access(
            layout,
            &Field {
                receiver: self.receiver.clone(),
                symbol: self.symbol.clone(),
                name: self.fields[index].clone(),
                spelling: "bool".into(),
                value_type: None,
                nested_record: None,
                boolean: true,
                bits: 8,
                signed: false,
                inline: true,
                local_file: None,
                write: false,
            },
        )
    }
}

// Exact GEP, canonical byte load and lossless i1 conversion. A conditional
// source read can be speculated without tbaa/noundef on the second load.
fn load(ir: &str, lines: &mut std::str::Lines<'_>, a: &Access, n: usize) -> Result<()> {
    let align = 1usize
        << a.record_align
            .trailing_zeros()
            .min(a.offset.trailing_zeros());
    if a.offset == 0
        || lines.next()
            != Some(&format!(
                "  %{n} = getelementptr inbounds nuw i8, ptr %0, i64 {}",
                a.offset
            ))
    {
        return Err(bad());
    }
    let meta = lines
        .next()
        .and_then(|s| {
            s.strip_prefix(&format!(
                "  %{} = load i8, ptr %{n}, align {align}, ",
                n + 1
            ))
        })
        .ok_or_else(bad)?;
    let mut range = false;
    let mut seen = std::collections::BTreeSet::new();
    for item in meta.split(", ") {
        let (key, val) = item.split_once(" !").ok_or_else(bad)?;
        let id = val.parse::<usize>().map_err(|_| bad())?;
        if !seen.insert(key) {
            return Err(bad());
        }
        let has_metadata = |value: &str| {
            let expected = format!("!{id} = {value}");
            ir.lines().any(|s| s == expected)
        };
        match key {
            "!range" if has_metadata("!{i8 0, i8 2}") => range = true,
            "!noundef" if has_metadata("!{}") => (),
            "!tbaa" => (),
            _ => return Err(bad()),
        }
    }
    if !range || lines.next() != Some(&format!("  %{} = trunc nuw i8 %{} to i1", n + 2, n + 1)) {
        return Err(bad());
    }
    Ok(())
}

// One bit per input pair, in 00, 01, 10, 11 order. Only defined i1
// values are admitted. References must be to previously checked registers.
fn logic(lines: std::str::Lines<'_>) -> Result<u8> {
    let mut vars = std::collections::BTreeMap::from([
        ("%4".to_string(), 0b1100u8),
        ("%7".to_string(), 0b1010),
        ("true".to_string(), 15),
        ("false".to_string(), 0),
    ]);
    let mut lines = lines.enumerate();
    while let Some((i, line)) = lines.next() {
        let get = |s: &str| vars.get(s).copied().ok_or_else(bad);
        if let Some(ret) = line.strip_prefix("  ret i1 ") {
            if lines.next().map(|(_, s)| s) != Some("}") {
                return Err(bad());
            }
            return get(ret);
        }
        let dest = format!("%{}", i + 8);
        let rhs = line.strip_prefix(&format!("  {dest} = ")).ok_or_else(bad)?;
        let value = if let Some(args) = rhs.strip_prefix("select i1 ") {
            let mut args = args.split(", i1 ");
            let c = get(args.next().ok_or_else(bad)?)?;
            let t = get(args.next().ok_or_else(bad)?)?;
            let f = get(args.next().ok_or_else(bad)?)?;
            if args.next().is_some() {
                return Err(bad());
            }
            (c & t) | (!c & f)
        } else {
            let (op, args) = rhs.split_once(" i1 ").ok_or_else(bad)?;
            let (l, r) = args.split_once(", ").ok_or_else(bad)?;
            let (x, y) = (get(l)?, get(r)?);
            match op {
                "and" => x & y,
                "or" => x | y,
                "xor" => x ^ y,
                _ => return Err(bad()),
            }
        };
        vars.insert(dest, value);
    }
    Err(bad())
}

// Match complete operands, including the full displacement, before
// interpreting each instruction. No unconsumed bytes are permitted.
fn machine(code: &[u8], left: &Access, right: &Access) -> Result<[bool; 4]> {
    let first = bytes(left, false)?;
    let mut rest = code
        .strip_prefix(&first[..first.len() - 1])
        .ok_or_else(bad)?;
    let mut al = [0u8, 0, 1, 1];
    if let Some(tail) = rest.strip_prefix(&[0xf6, 0xd0]) {
        al = al.map(|x| !x);
        rest = tail;
    }
    let second = bytes(right, false)?;
    // AL op r/m8 uses the same ModR/M and displacement as movzx EAX, r/m8.
    let (opcode, tail) = rest.split_first().ok_or_else(bad)?;
    rest = tail
        .strip_prefix(&second[2..second.len() - 1])
        .ok_or_else(bad)?;
    for (x, y) in al.iter_mut().zip([0, 1, 0, 1]) {
        *x = match opcode {
            0x0a => *x | y,
            0x22 => *x & y,
            0x32 => *x ^ y,
            _ => return Err(bad()),
        };
    }
    if let Some(tail) = rest.strip_prefix(&[0x24, 1]) {
        al = al.map(|x| x & 1);
        rest = tail;
    }
    if rest != [0xc3] || al.iter().any(|&x| x > 1) {
        return Err(bad());
    }
    Ok(al.map(|x| x == 1))
}

pub fn check(pair: &Pair, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let a = pair.layout(layout, 0)?;
    let b = pair.layout(layout, 1)?;
    if a.offset == b.offset {
        return Err(bad());
    }
    let record = Record {
        size: a.size,
        dsize: a.dsize,
        record_align: a.record_align,
    };
    let mut lines = read_header(ir, &pair.symbol, "zeroext i1", true, false, &record)?;
    load(ir, &mut lines, &a, 2)?;
    load(ir, &mut lines, &b, 5)?;
    let truth = logic(lines)?;
    let llvm_table: [bool; 4] = std::array::from_fn(|idx| (truth & (1 << idx)) != 0);
    let raw = read_regular_bytes(object)?;
    let obj = parse_elf64_object_bytes(&raw, &object.to_string_lossy())?;
    let code = &obj.get_function(&pair.symbol)?.raw_bytes;
    let machine_table = machine(code, &a, &b)?;
    if llvm_table != pair.table || machine_table != pair.table {
        return Err(bad());
    }
    let body = Body::leaf(&pair.symbol, code);
    body.check_object(&obj)?;
    let data = read_regular_bytes(image)?;
    let linked = check_executable(&data, &sha256_bytes(&data), std::slice::from_ref(&body))?;
    Ok(
        json!({"projection":pair,"access":[a,b],"body":body,"linked_image":linked,
        "llvm_table":llvm_table,"machine_table":machine_table,
        "layout_sha256":sha256_bytes(layout.as_bytes()), "llvm_sha256":sha256_bytes(ir.as_bytes()),
        "object_sha256":sha256_bytes(&raw)}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(offset: i32) -> Access {
        Access {
            size: 16,
            dsize: 10,
            record_align: 8,
            offset,
            bits: 8,
        }
    }

    #[test]
    fn exact_rdi_reads_and_canonical_al_on_every_path() {
        let a = field(8);
        let b = field(9);
        let code = [
            0x0f, 0xb6, 0x47, 8, 0xf6, 0xd0, 0x0a, 0x47, 9, 0x24, 1, 0xc3,
        ];
        assert_eq!(machine(&code, &a, &b).unwrap(), [true, true, false, true]);
        for i in 0..code.len() {
            let mut different = code;
            different[i] ^= 1;
            assert!(machine(&different, &a, &b).is_err());
        }
        // Without normalization NOT produces noncanonical true bytes.
        assert!(machine(&[&code[..9], &[0xc3]].concat(), &a, &b).is_err());
        assert!(machine(&[&code[..], &[0xc3]].concat(), &a, &b).is_err());
        assert!(machine(&code, &b, &a).is_err());
        let mut op = [0x0f, 0xb6, 0x47, 8, 0x22, 0x47, 9, 0xc3];
        for (byte, table) in [
            (0x22, [false, false, false, true]),
            (0x0a, [false, true, true, true]),
            (0x32, [false, true, true, false]),
        ] {
            op[4] = byte;
            assert_eq!(machine(&op, &a, &b).unwrap(), table);
        }
    }

    #[test]
    fn defined_ssa_inputs_only() {
        let ir = "  %8 = xor i1 %4, true
  %9 = select i1 %8, i1 true, i1 %7
  ret i1 %9
}";
        assert_eq!(logic(ir.lines()).unwrap(), 0b1011);
        for (from, to) in [
            ("%4", "%3"),
            ("%7", "%10"),
            ("%7", "undef"),
            ("true", "poison"),
            ("xor", "add"),
            ("ret i1", "call void @extra()\n  ret i1"),
            ("ret i1 %9", "ret i1 %0"),
        ] {
            assert!(logic(ir.replace(from, to).lines()).is_err(), "{to}");
        }
        assert_eq!(
            logic("  %8 = and i1 %4, %7\n  ret i1 %8\n}".lines()).unwrap(),
            8
        );
        assert_eq!(
            logic("  %8 = or i1 %4, %7\n  ret i1 %8\n}".lines()).unwrap(),
            14
        );
    }

    #[test]
    fn second_read_must_have_the_layout_offset_and_canonical_range() {
        let ir = "  %5 = getelementptr inbounds nuw i8, ptr %0, i64 9
  %6 = load i8, ptr %5, align 1, !range !7
  %7 = trunc nuw i8 %6 to i1
!7 = !{i8 0, i8 2}";
        let check = |body: &str| load(body, &mut body.lines(), &field(9), 5);
        check(ir).unwrap();
        for (from, to) in [
            ("i64 9", "i64 10"),
            ("i8 2", "i8 3"),
            ("i8 %6", "i8 %3"),
            ("load i8", "load volatile i8"),
            ("align 1", "align 8"),
            ("!range !7", "!tbaa !7"),
        ] {
            assert!(check(&ir.replace(from, to)).is_err(), "{to}");
        }
    }
}
