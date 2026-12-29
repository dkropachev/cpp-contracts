//! Pointer selection between two immutable, nul-terminated strings.
//! Check contents in the producing object and the final mapped image.
//! Pointer identities and subsequent uses are outside the claim.
#[cfg(test)]
use super::super::pointer::string_at;
use super::super::pointer::{literal, LiteralMap};
use super::{bad, branch::Instructions, ElfFunctionSymbol, Read, Result, Site};
use crate::{
    rust_m2::linkage::Elf64Envelope,
    target_x86_64::elf_obj::{ElfObjectArtifact, ET_EXEC},
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Strings {
    pub when_true: String,
    pub when_false: String,
    // A member expression can start before the method name in p->get().
    pub expression_column: u64,
}

pub(super) fn llvm(
    ir: &str,
    body: &str,
    load: &str,
    meta: &BTreeMap<&str, &str>,
    read: &Read<'_>,
    site: &Site,
    rule: &Strings,
) -> Result<String> {
    let (trunc, bit, select) = super::condition(body, load, meta, read, site)?;
    let (_, rhs) = select
        .trim()
        .split_once(" = ")
        .ok_or("missing select result")?;
    let (yes, rest) = rhs
        .strip_prefix(&format!("select i1 {bit}, ptr "))
        .and_then(|s| s.split_once(", ptr "))
        .ok_or("expected a direct pointer selection")?;
    let (no, tag) = rest
        .split_once(", !dbg ")
        .ok_or("missing selection location")?;
    let pos = meta
        .get(tag.split(',').next().ok_or_else(bad)?)
        .ok_or("missing selection metadata")?;
    if rule.expression_column == 0
        || !pos.starts_with(&format!(
            "!DILocation(line: {}, column: {},",
            site.line, rule.expression_column
        ))
        || pos.contains("inlinedAt:")
        || yes == no
        || rule.when_true == rule.when_false
    {
        return Err("ambiguous or misplaced string selection".into());
    }
    literal(ir, yes, &rule.when_true)?;
    literal(ir, no, &rule.when_false)?;
    Ok(format!("{trunc}\n{select}"))
}

fn mov(code: &[u8]) -> Option<(u8, u32)> {
    let (high, bytes) = super::rex_b(code);
    let [op @ 0xb8..=0xbf, a, b, c, d] = bytes else {
        return None;
    };
    let reg = high + (op & 7);
    (reg != 4).then_some((reg, u32::from_le_bytes([*a, *b, *c, *d])))
}

fn cmov(code: &[u8]) -> Option<(u8, u8, bool)> {
    let [rex @ (0x48 | 0x49 | 0x4c | 0x4d), 0x0f, op @ (0x44 | 0x45), mode] = code else {
        return None;
    };
    let dst = ((mode >> 3) & 7) | ((rex & 4) << 1);
    let src = (mode & 7) | ((rex & 1) << 3);
    (mode & 0xc0 == 0xc0 && dst != src && dst != 4 && src != 4).then_some((dst, src, *op == 0x44))
}

pub(super) struct Context<'a> {
    pub symbol: &'a ElfFunctionSymbol,
    pub object: &'a ElfObjectArtifact,
    pub raw: &'a [u8],
    pub original: &'a Instructions,
    pub linked: &'a Instructions,
    pub code: &'a [u8],
    pub base: u64,
    pub image: &'a [u8],
    pub envelope: &'a Elf64Envelope,
}

impl Context<'_> {
    fn offset(&self, pc: u64) -> Result<usize> {
        Ok(usize::try_from(pc)?
            .checked_sub(self.symbol.offset_in_section)
            .ok_or_else(bad)?)
    }

    fn bytes(&self, pc: u64) -> Result<(&[u8], &[u8])> {
        let at = self.offset(pc)?;
        let src = self.original.get(&pc).ok_or("missing object instruction")?;
        let dst = self
            .linked
            .get(&(self.base + at as u64))
            .ok_or("missing linked instruction")?;
        if src.len() != dst.len()
            || self.symbol.raw_bytes.get(at..at + src.len()) != Some(src)
            || self.code.get(at..at + dst.len()) != Some(dst)
        {
            return Err("instruction boundary mismatch".into());
        }
        Ok((src, dst))
    }

    fn pointer(&self, pc: u64, reg: u8, text: &str) -> Result<Value> {
        let (src, dst) = self.bytes(pc)?;
        let (out, address) = mov(dst).ok_or("expected absolute literal pointer")?;
        if mov(src) != Some((reg, 0)) || reg != out || self.envelope.file_type != ET_EXEC {
            return Err("unsupported literal pointer move".into());
        }
        let patch = self.offset(pc)? + src.len() - 4;
        let map = LiteralMap {
            symbol: self.symbol,
            object: self.object,
            raw: self.raw,
            image: self.image,
            envelope: self.envelope,
        };
        let mut result = map.check(patch, address, text)?;
        result["register"] = json!(reg);
        result["move_code"] = json!(hex::encode(dst));
        result["move_address"] = json!(self.base + self.offset(pc)? as u64);
        Ok(result)
    }

    pub fn check(&self, pc: u64, receiver: u8, immediate: u8, rule: &Strings) -> Result<Value> {
        let (&first, _) = self
            .original
            .range(..pc)
            .next_back()
            .ok_or("missing first string pointer")?;
        let second = pc + self.bytes(pc)?.0.len() as u64;
        let cm = second + self.bytes(second)?.0.len() as u64;
        let (before, after) = self.bytes(cm)?;
        let (dst, src, eq) = cmov(before).ok_or("expected register CMOVE or CMOVNE")?;
        if first + self.bytes(first)?.0.len() as u64 != pc || src == receiver || before != after {
            return Err("broken string selection or clobbered receiver".into());
        }
        let lo = self.offset(first)?;
        let hi = self.offset(cm)? + before.len();
        let patches: Vec<_> = self
            .symbol
            .relocations
            .iter()
            .filter(|r| r.offset_in_function < hi && r.offset_in_function + r.patch_width > lo)
            .map(|r| r.offset_in_function)
            .collect();
        if patches != [self.offset(pc)? - 4, self.offset(cm)? - 4] {
            return Err("unexpected relocation inside string choice".into());
        }
        // Reconstruct the two alternatives from the actual condition flags.
        let source_on_true = (immediate == 1) == eq;
        let (src_text, dst_text) = if source_on_true {
            (&rule.when_true, &rule.when_false)
        } else {
            (&rule.when_false, &rule.when_true)
        };
        let source = self.pointer(first, src, src_text)?;
        let initial = self.pointer(second, dst, dst_text)?;
        Ok(
            json!({"immediate":immediate,"move_if_equal":eq,"source":source,"initial":initial,
            "cmov_code":hex::encode(before),"cmov_address":self.base+self.offset(cm)? as u64,
            "result_register":dst,"addresses_for_zero_one":if source_on_true{[&initial["address"],&source["address"]]}else{[&source["address"],&initial["address"]]}}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_the_complete_literal_including_nul() {
        let ir = r#"@.str = private unnamed_addr constant [4 x i8] c"yes\00", align 1
@.str.1 = private unnamed_addr constant [1 x i8] zeroinitializer, align 1"#;
        literal(ir, "@.str", "yes").unwrap();
        literal(ir, "@.str.1", "").unwrap();
        assert!(literal(ir, "@.str", "ye").is_err());
        assert!(literal(ir, "@.str", "yes\0").is_err());
        assert!(literal(&ir.replace("constant", "global"), "@.str", "yes").is_err());
        assert!(literal(&format!("{ir}\n{ir}"), "@.str", "yes").is_err());
        assert!(string_at(b"yes\0", 0, "yes"));
        assert!(string_at(b"yes\0", 3, ""));
        assert!(!string_at(b"yes\0", 0, "ye"));
        assert!(!string_at(b"yes", 0, "yes"));
        assert!(!string_at(b"yes\0", 4, ""));
    }

    #[test]
    fn decode_only_register_choices_and_zero_extended_addresses() {
        assert_eq!(mov(&[0x41, 0xbb, 1, 2, 3, 4]), Some((11, 0x04030201)));
        assert_eq!(mov(&[0xb8, 0xff, 0xff, 0xff, 0xff]), Some((0, u32::MAX)));
        assert_eq!(mov(&[0xbc, 0, 0, 0, 0]), None);
        assert_eq!(mov(&[0xb9, 0, 0, 0]), None);
        assert_eq!(cmov(&[0x48, 0x0f, 0x45, 0xc1]), Some((0, 1, false)));
        assert_eq!(cmov(&[0x4d, 0x0f, 0x44, 0xc2]), Some((8, 10, true)));
        for code in [
            [0x48, 15, 0x44, 0xc0],
            [0x48, 15, 0x45, 0x01],
            [0x48, 15, 0x45, 0xe0],
            [0x48, 15, 0x46, 0xc1],
            [0x40, 15, 0x45, 0xc1],
        ] {
            assert_eq!(cmov(&code), None);
        }
    }
}
