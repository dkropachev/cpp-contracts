//! Folded Boolean load, comparison and conditional jump. The fallthrough
//! edge must reach the same direct call as the selected LLVM successor.
use super::{bad, inline_position, register, ElfFunctionSymbol, Read, Result, Site};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub when: bool,
    pub symbol: String,
}

pub(super) type Instructions = BTreeMap<u64, Vec<u8>>;

// CMP r/m8, imm8. Reject SIB, RIP-relative and register-only operands.
pub(super) fn compare(code: &[u8], offset: i32) -> Option<(u8, u8)> {
    let (high, bytes) = super::rex_b(code);
    let [0x80, mode, disp @ .., value] = bytes else {
        return None;
    };
    if mode & 0x38 != 0x38 || *value > 1 {
        return None;
    }
    Some((register(high, *mode, disp, offset)?, *value))
}

fn jump(code: &[u8]) -> Option<(bool, i32)> {
    match code {
        [op @ (0x74 | 0x75), delta] => Some((*op == 0x74, *delta as i8 as i32)),
        [0x0f, op @ (0x84 | 0x85), a, b, c, d] => {
            Some((*op == 0x84, i32::from_le_bytes([*a, *b, *c, *d])))
        }
        _ => None,
    }
}

fn symbol_name(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 1024
        && s.bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'))
}

// The controlled call must be the first operation of the chosen successor.
// Bind the branch to the load by SSA identity, including the truncation,
// and require the branch's debug position to be the getter's parent call.
pub(super) fn llvm(
    body: &str,
    load: &str,
    meta: &BTreeMap<&str, &str>,
    read: &Read<'_>,
    site: &Site,
    rule: &Call,
    base: &str,
) -> Result<(String, u8)> {
    if !symbol_name(&rule.symbol) {
        return Err("invalid direct callee".into());
    }
    let mut next = body.lines().skip_while(|s| *s != load).skip(1);
    let trunc = next.next().ok_or("missing Boolean conversion")?;
    let br = next.next().ok_or("missing conditional branch")?;
    let byte = load
        .trim()
        .split_once(" = ")
        .ok_or("missing byte result")?
        .0;
    let (bit, expr) = trunc
        .trim()
        .split_once(" = ")
        .ok_or("missing Boolean result")?;
    let suffix = expr
        .strip_prefix(&format!("trunc nuw i8 {byte} to i1, "))
        .ok_or("expected canonical Boolean truncation")?;
    inline_position(meta, suffix, read, site).ok_or("wrong Boolean conversion location")?;
    let rest = br
        .trim()
        .strip_prefix(&format!("br i1 {bit}, label %"))
        .ok_or("branch does not use the direct field value")?;
    let (yes, rest) = rest.split_once(", label %").ok_or("missing second edge")?;
    let (no, tag) = rest
        .split_once(", !dbg ")
        .ok_or("missing branch location")?;
    let dbg = meta
        .get(tag.split(',').next().ok_or_else(bad)?)
        .ok_or("missing branch metadata")?;
    if yes == no
        || ![yes, no].iter().all(|s| s.parse::<usize>().is_ok())
        || !dbg.starts_with(&format!(
            "!DILocation(line: {}, column: {},",
            site.line, site.column
        ))
        || dbg.contains("inlinedAt:")
    {
        return Err("ambiguous or misplaced conditional branch".into());
    }
    let label = if rule.when { yes } else { no };
    let prefix = format!("{label}:");
    let first = body
        .lines()
        .skip_while(|l| !l.starts_with(&prefix))
        .nth(1)
        .ok_or("missing direct successor")?;
    let stmt = first
        .trim()
        .split_once(" = ")
        .map_or(first.trim(), |(_, v)| v);
    // In the supported System V forms the receiver is the only pointer
    // argument apart from an optional leading hidden result pointer.
    let call = regex::Regex::new(concat!(
        r"^(?:invoke|tail call|call) (?:void|i1|i8|i16|i32|i64|ptr) @([a-zA-Z0-9_.]+)\(",
        r#"(ptr (?:dead_on_unwind )?nonnull writable sret\(%"[a-zA-Z0-9_.:]+"\) align [0-9]+ %[0-9]+, )?"#,
        r"ptr (?:noundef )?(?:nonnull )?(?:align [0-9]+ )?(?:dereferenceable\([0-9]+\) )?(%[0-9]+)\)(?:, |$)"
    ))?;
    let caps = call
        .captures(stmt)
        .ok_or("unsupported direct successor call")?;
    if caps[1] != rule.symbol || &caps[3] != base {
        return Err("wrong direct callee or receiver pointer".into());
    }
    let reg = if caps.get(2).is_some() { 6 } else { 7 };
    Ok((format!("{trunc}\n{br}\n{label}:\n{first}"), reg))
}

// Only register moves (excluding writes to RSP) and pushes can intervene
// on the fallthrough path. No intervening instruction is allowed between
// the flag-producing compare and Jcc.
fn setup(code: &[u8], regs: &mut [u8; 16]) -> bool {
    match code {
        [0x50..=0x57] | [0x41, 0x50..=0x57] => regs[4] = u8::MAX,
        [rex @ 0x48..=0x4f, 0x89, mode] if mode & 0xc0 == 0xc0 => {
            let dst = (mode & 7) | ((rex & 1) << 3);
            let src = ((mode >> 3) & 7) | ((rex & 4) << 1);
            if dst == 4 {
                return false;
            }
            regs[dst as usize] = regs[src as usize];
        }
        _ => return false,
    }
    true
}

pub(super) struct Edge<'a> {
    pub symbol: &'a ElfFunctionSymbol,
    pub object: &'a Instructions,
    pub image: &'a Instructions,
    pub base: u64,
    pub linked: &'a [u8],
    pub callee: u64,
    pub argument: u8,
    pub receiver: u8,
}

impl Edge<'_> {
    pub fn check(&self, pc: u64, immediate: u8, rule: &Call) -> Result<Value> {
        let obj = self.symbol.offset_in_section as u64;
        let offset =
            |p: u64| -> Result<usize> { Ok(usize::try_from(p.checked_sub(obj).ok_or_else(bad)?)?) };
        let linked_pc = |p: u64| -> Result<u64> {
            Ok(self.base.checked_add(offset(p)? as u64).ok_or_else(bad)?)
        };
        let unchanged = |p: u64| -> Result<&[u8]> {
            let code = self
                .object
                .get(&p)
                .ok_or("expected an instruction boundary")?;
            let start = offset(p)?;
            let span = start..start + code.len();
            if code.is_empty()
                || self.image.get(&linked_pc(p)?) != Some(code)
                || self.symbol.raw_bytes.get(span.clone()) != Some(code)
                || self.linked.get(span) != Some(code)
            {
                return Err("unexpected branch instruction bytes".into());
            }
            Ok(code)
        };
        let jcc = pc + unchanged(pc)?.len() as u64;
        let opcode = unchanged(jcc)?;
        let (on_equal, delta) = jump(opcode).ok_or("compare must feed an immediate JE or JNE")?;
        let fallthrough = jcc + opcode.len() as u64;
        let target = fallthrough
            .checked_add_signed(i64::from(delta))
            .ok_or_else(bad)?;
        // For each canonical byte, compare the machine decision to the
        // LLVM edge that contains the selected call.
        let calls = [0u8, 1].map(|v| (v == immediate) != on_equal);
        if calls != [!rule.when, rule.when] {
            return Err("conditional call has the wrong polarity".into());
        }
        let mut call = fallthrough;
        let mut moves = Vec::new();
        let mut regs = std::array::from_fn(|i| i as u8);
        while let Some(code) = self.object.get(&call).filter(|code| setup(code, &mut regs)) {
            if moves.len() >= 8 {
                return Err("too many argument setup instructions".into());
            }
            moves.push(hex::encode(unchanged(call)?));
            call += code.len() as u64;
        }
        if regs.get(self.argument as usize) != Some(&self.receiver) {
            return Err("setup lost the getter receiver before the call".into());
        }
        let at = offset(call)?;
        let call_pc = linked_pc(call)?;
        let raw = [0xe8, 0, 0, 0, 0];
        if self.object.get(&call).map(Vec::as_slice) != Some(&raw)
            || self.symbol.raw_bytes.get(at..at + 5) != Some(&raw)
            || !super::caller_matches(self.symbol, self.linked, offset(pc)?..at + 1)
            || !self.symbol.relocations.iter().any(|r| {
                r.offset_in_function == at + 1
                    && r.r_type == 4
                    && r.patch_width == 4
                    && r.addend == -4
                    && !r.is_undefined
                    && r.symbol_name == rule.symbol
            })
        {
            return Err("missing direct call relocation".into());
        }
        let linked = self.image.get(&call_pc).ok_or("missing linked call")?;
        let [0xe8, a, b, c, d] = linked.as_slice() else {
            return Err("expected linked CALL rel32".into());
        };
        if self.linked.get(at..at + 5) != Some(linked)
            || (call_pc + 5).checked_add_signed(i64::from(i32::from_le_bytes([*a, *b, *c, *d])))
                != Some(self.callee)
        {
            return Err("linked conditional call went to a different symbol".into());
        }
        if target < call + 5
            || offset(target)? >= self.linked.len()
            || !self.object.contains_key(&target)
            || !self.image.contains_key(&linked_pc(target)?)
        {
            return Err("branch must skip the call to a boundary in the same caller".into());
        }
        Ok(
            json!({"immediate":immediate,"jump_if_equal":on_equal,"jump_code":hex::encode(opcode),
          "jump_address":linked_pc(jcc)?,"fallthrough":linked_pc(fallthrough)?,"skip":linked_pc(target)?,
          "setup":moves,"receiver_argument_register":self.argument,"call_address":call_pc,"call_code":hex::encode(linked),"callee":rule.symbol,
          "callee_address":self.callee,"calls_for_zero_one":calls}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_comparison_and_relative_jump_encoding() {
        assert_eq!(compare(&[0x80, 0x7f, 4, 1], 4), Some((7, 1)));
        assert_eq!(
            compare(&[0x41, 0x80, 0xbe, 0xa0, 0, 0, 0, 0], 160),
            Some((14, 0))
        );
        for code in [
            &[0x80, 0x77, 4, 1][..],
            &[0x80, 0x7f, 4, 2],
            &[0x80, 0x7f, 5, 1],
            &[0x80, 0x7c, 4, 1],
            &[0x80, 0x3d, 4, 0, 0, 0, 1],
            &[0x80, 0xff, 1],
            &[0x80, 0x7f, 4, 1, 0],
            &[0x48, 0x80, 0x7f, 4, 1],
        ] {
            assert_eq!(compare(code, 4), None);
        }
        assert_eq!(jump(&[0x74, 0xfb]), Some((true, -5)));
        assert_eq!(jump(&[0x75, 18]), Some((false, 18)));
        assert_eq!(jump(&[15, 0x84, 12, 1, 0, 0]), Some((true, 268)));
        assert_eq!(jump(&[15, 0x85, 0xff, 0xff, 0xff, 0xff]), Some((false, -1)));
        for code in [
            &[0xeb, 4][..],
            &[0x76, 4],
            &[0x74],
            &[15, 0x84, 1, 0, 0],
            &[0x75, 1, 0],
        ] {
            assert_eq!(jump(code), None);
        }
        let mut regs = std::array::from_fn(|i| i as u8);
        assert!(setup(&[0x4c, 0x89, 0xff], &mut regs));
        assert_eq!(regs[7], 15);
        assert_eq!(regs[6], 6);
        assert!(setup(&[0x48, 0x89, 0xfe], &mut regs));
        assert_eq!(regs[6], 15);
        assert!(setup(&[0x50], &mut regs));
        assert_eq!(regs[4], u8::MAX);
        assert!(!setup(&[0x48, 0x89, 0xc4], &mut regs));
        assert!(!setup(&[0x48, 0x89, 0x0c], &mut regs));
        assert!(!setup(&[0xeb, 0x00], &mut regs));
    }

    #[test]
    fn llvm_branch_must_consume_the_bound_value_and_enter_the_named_call() {
        let read = Read {
            source: std::path::Path::new("view.hh"),
            unit: std::path::Path::new("view.cc"),
            line: 3,
            column: 5,
            method: "enabled",
        };
        let site = Site {
            callers: vec!["choose".into()],
            line: 9,
            column: 8,
            fallthrough_call: None,
        };
        let rule = Call {
            symbol: "act".into(),
            when: true,
        };
        let meta = BTreeMap::from([
            (
                "!1",
                "distinct !DISubprogram(name: \"enabled\", scope: !99)",
            ),
            (
                "!2",
                "!DILocation(line: 3, column: 5, scope: !1, inlinedAt: !3)",
            ),
            ("!3", "!DILocation(line: 9, column: 8, scope: !99)"),
        ]);
        let body = "  %3 = load i8, ptr %2, align 4, !dbg !2
  %4 = trunc nuw i8 %3 to i1, !dbg !2
  br i1 %4, label %5, label %8, !dbg !3

5:
  tail call void @act(ptr %0)
8:
  ret void";
        let check = |s: &str| {
            llvm(
                s,
                s.lines().next().unwrap(),
                &meta,
                &read,
                &site,
                &rule,
                "%0",
            )
        };
        check(body).unwrap();
        for altered in [
            body.replace("i8 %3", "i8 %2"),
            body.replace("@act(ptr %0)", "@act(ptr %2)"),
            body.replace("i1 %4", "i1 %6"),
            body.replace("label %5", "label %8"),
            body.replace("@act(", "@act2("),
            body.replace("!dbg !3", "!dbg !2"),
            body.replace("tail call", "br label %8\n  tail call"),
            body.replace("tail call void @act(ptr %0)", "call void %fn(ptr @act())"),
        ] {
            assert!(check(&altered).is_err(), "{altered}");
        }
    }
}
