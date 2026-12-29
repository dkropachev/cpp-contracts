//! Compare a complete masked unsigned predicate against an independent
//! accepted set. Check every input word, including all neighboring fields.
use super::{invalid, Result};
use serde::Serialize;
use serde_json::{json, Value};

pub struct Decision<'a> {
    pub field: &'a str,
    pub width: u32,
    pub accepted: &'a [u8],
}

#[derive(Clone, Copy, Serialize)]
struct Test {
    mask: u16,
    limit: u16,
    equal: bool,
}
impl Test {
    fn eval(self, word: u16) -> bool {
        let value = word & self.mask;
        if self.equal {
            value == self.limit
        } else {
            value < self.limit
        }
    }
}

fn llvm(module: &str, symbol: &str) -> Result<Test> {
    let header=format!("define hidden zeroext i1 @{symbol}(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {{");
    if !module
        .lines()
        .any(|s| s == "target triple = \"x86_64-unknown-linux-gnu\"")
        || !module
            .lines()
            .any(|s| s.starts_with("target datalayout = \"e-"))
        || module.lines().filter(|s| *s == header).count() != 1
    {
        return Err(invalid());
    }
    let mut lines = module.lines().skip_while(|s| *s != header).skip(1);
    if lines.next() != Some("  %2 = load i16, ptr %0, align 1") {
        return Err(invalid());
    }
    let number = |x: &str| x.parse::<u16>().map_err(|_| invalid());
    let mask = number(
        lines
            .next()
            .and_then(|s| s.strip_prefix("  %3 = and i16 %2, "))
            .ok_or_else(invalid)?,
    )?;
    let (predicate, limit) = lines
        .next()
        .and_then(|s| s.strip_prefix("  %4 = icmp "))
        .and_then(|s| s.split_once(" i16 %3, "))
        .ok_or_else(invalid)?;
    let limit = number(limit)?;
    let equal = match predicate {
        "eq" => true,
        "ult" => false,
        // The samesign promise must hold for every reachable operand pair.
        "samesign ult" if mask < 0x8000 && limit < 0x8000 => false,
        _ => return Err(invalid()),
    };
    if lines.next() != Some("  ret i1 %4") || lines.next() != Some("}") {
        return Err(invalid());
    }
    Ok(Test { mask, limit, equal })
}

fn machine(code: &[u8]) -> Result<Test> {
    // movzwl (%rdi),%eax; and imm8,%eax; cmp imm8,%ax; setb/sete %al; ret
    let [0x0f, 0xb7, 0x07, 0x83, 0xe0, mask, 0x66, 0x83, 0xf8, limit, 0x0f, test, 0xc0, 0xc3] =
        code
    else {
        return Err(invalid());
    };
    let signed = |v: &u8| i16::from(*v as i8) as u16;
    let equal = match test {
        0x92 => false,
        0x94 => true,
        _ => return Err(invalid()),
    };
    Ok(Test {
        mask: signed(mask),
        limit: signed(limit),
        equal,
    })
}

pub(super) fn verify(
    symbol: &str,
    spec: &Decision<'_>,
    bits: (u32, u32),
    module: &str,
    code: &[u8],
) -> Result<Value> {
    if spec.width != bits.1 || !(1..=7).contains(&bits.1) || bits.0 > 16 - bits.1 {
        return Err(invalid());
    }
    let ir = llvm(module, symbol)?;
    let x86 = machine(code)?;
    let mut allowed = vec![false; 1 << bits.1];
    for value in spec.accepted {
        let slot = allowed.get_mut(usize::from(*value)).ok_or_else(invalid)?;
        if *slot {
            return Err(invalid());
        }
        *slot = true;
    }
    for word in 0..=u16::MAX {
        let field = usize::from(word >> bits.0) & (allowed.len() - 1);
        if ir.eval(word) != allowed[field] || x86.eval(word) != allowed[field] {
            return Err(crate::ExecError::Extraction(format!("decision mismatch at record {word:#06x}, field {field}: expected {}, LLVM {}, machine {}",allowed[field],ir.eval(word),x86.eval(word))));
        }
    }
    Ok(json!({"accepted":spec.accepted,"llvm":ir,"machine":x86}))
}

#[cfg(test)]
mod tests {
    use super::*;
    const IR: &str = r#"target datalayout = "e-abc"
target triple = "x86_64-unknown-linux-gnu"
define hidden zeroext i1 @read_value(ptr noundef nonnull readonly align 1 captures(none) dereferenceable(2) %0) local_unnamed_addr #0 {
  %2 = load i16, ptr %0, align 1
  %3 = and i16 %2, 28
  %4 = icmp samesign ult i16 %3, 8
  ret i1 %4
}"#;
    #[test]
    fn rejects_neighbor_bits_poison_and_trailing_code() {
        let spec = Decision {
            field: "kind",
            width: 3,
            accepted: &[0, 1],
        };
        let code = [
            0x0f, 0xb7, 0x07, 0x83, 0xe0, 28, 0x66, 0x83, 0xf8, 8, 0x0f, 0x92, 0xc0, 0xc3,
        ];
        let check = |ir: &str, bytes: &[u8]| verify("read_value", &spec, (2, 3), ir, bytes);
        check(IR, &code).unwrap();
        let mut drift = code;
        drift[5] |= 32;
        assert!(check(IR, &drift)
            .unwrap_err()
            .to_string()
            .contains("record 0x0020"));
        assert!(check(&IR.replace("28", "32796"), &code).is_err());
        assert!(check(IR, &[code.as_slice(), &[0x90]].concat()).is_err());
        assert!(check(&IR.replace("8\n  ret", "12\n  ret"), &code).is_err());
        let mut changed = spec;
        changed.accepted = &[0, 1, 1];
        assert!(verify("read_value", &changed, (2, 3), IR, &code).is_err());
    }
}
