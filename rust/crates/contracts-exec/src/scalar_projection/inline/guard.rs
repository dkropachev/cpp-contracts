//! Short-circuit predicate: getter() && (pointer || second_field).
//! The identity of the incoming pointer is a premise. We check the null
//! test and field reads, their control flow and the three exit positions.
use super::{
    bad,
    branch::{compare, jump, Instructions},
    condition, frames, hex, CompilerIdentity, ElfFunctionSymbol, Read, Result, Site,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Guard {
    pub or_field: String,
    pub and_column: u64,
    pub pointer_column: u64,
    pub or_column: u64,
    pub when_true: [u64; 2],
    pub when_false: [u64; 2],
}

type Meta<'a> = BTreeMap<&'a str, &'a str>;

fn position(meta: &Meta<'_>, line: &str) -> Option<[u64; 2]> {
    let mut id = line.split_once("!dbg ")?.1.split(',').next()?;
    for _ in 0..32 {
        let loc = meta
            .get(id)?
            .trim_start_matches("distinct ")
            .strip_prefix("!DILocation(line: ")?;
        if let Some((_, nested)) = loc.split_once("inlinedAt: ") {
            id = nested.split([',', ')']).next()?;
        } else {
            let (n, rest) = loc.split_once(", column: ")?;
            return Some([n.parse().ok()?, rest.split(',').next()?.parse().ok()?]);
        }
    }
    None
}

fn assignment(s: &str) -> Result<(&str, &str)> {
    let (id, expr) = s.trim().split_once(" = ").ok_or("missing SSA assignment")?;
    if !id.starts_with('%') || id[1..].parse::<u64>().is_err() {
        return Err(bad().into());
    }
    Ok((id, expr.split_once(", !").map_or(expr, |(v, _)| v)))
}

fn edges<'a>(
    line: &'a str,
    bit: &str,
    meta: &Meta<'_>,
    pos: [u64; 2],
) -> Result<(&'a str, &'a str)> {
    if position(meta, line) != Some(pos) {
        return Err("wrong condition location".into());
    }
    let (yes, no) = line
        .trim()
        .strip_prefix(&format!("br i1 {bit}, label %"))
        .and_then(|s| s.split_once(", !dbg "))
        .and_then(|(s, _)| s.split_once(", label %"))
        .ok_or("wrong branch condition")?;
    if yes == no || [yes, no].iter().any(|l| l.parse::<usize>().is_err()) {
        return Err(bad().into());
    }
    Ok((yes, no))
}

fn block<'a>(body: &'a str, label: &str) -> impl Iterator<Item = &'a str> {
    let prefix = format!("{label}:");
    body.lines()
        .skip_while(move |s| !s.starts_with(&prefix))
        .skip(1)
        .take_while(|s| s.starts_with("  "))
}

pub(super) struct Predicate<'a> {
    pub rule: &'a Guard,
    pub offset: i32,
}
impl Predicate<'_> {
    pub fn llvm(
        &self,
        body: &str,
        load: &str,
        meta: &Meta<'_>,
        read: &Read<'_>,
        site: &Site,
        base: &str,
    ) -> Result<String> {
        let g = self.rule;
        let (trunc, bit, next) = condition(body, load, meta, read, site)?;
        let mut prefix = vec![trunc, next];
        let mut pointer = None;
        let first = if next.trim().starts_with("br i1 ") {
            next
        } else {
            let (p, expr) = assignment(next)?;
            if !expr.starts_with("load ptr, ptr %") {
                return Err("expected pointer load".into());
            }
            pointer = Some(p);
            let br = body
                .lines()
                .skip_while(|l| *l != next)
                .nth(1)
                .ok_or_else(bad)?;
            prefix.push(br);
            br
        };
        let (rhs, no_left) = edges(first, bit, meta, [site.line, g.and_column])?;
        let lines: Vec<_> = block(body, rhs).collect();
        let [test, gep, byte, conv, sel, br] = lines.as_slice() else {
            return Err("unsupported disjunction block".into());
        };
        let (present, comparison) = assignment(test)?;
        let ptr = comparison
            .strip_prefix("icmp ne ptr ")
            .and_then(|s| s.strip_suffix(", null"))
            .ok_or("expected non-null test")?;
        let (addr, calc) = assignment(gep)?;
        let (value, fetch) = assignment(byte)?;
        let (alt, conversion) = assignment(conv)?;
        let (result, choice) = assignment(sel)?;
        let or_pos = [site.line, g.or_column];
        if !ptr.starts_with('%')
            || ptr == base
            || pointer.is_some_and(|v| v != ptr)
            || position(meta, test) != Some([site.line, g.pointer_column])
            || calc
                != format!(
                    "getelementptr inbounds nuw i8, ptr {base}, i64 {}",
                    self.offset
                )
            || !fetch.starts_with(&format!("load i8, ptr {addr}, align "))
            || conversion != format!("trunc nuw i8 {value} to i1")
            || choice != format!("select i1 {present}, i1 true, i1 {alt}")
            || position(meta, sel) != Some(or_pos)
        {
            return Err("unsupported pointer or field disjunction".into());
        }
        let (yes, no_right) = edges(br, result, meta, or_pos)?;
        for (label, want, other) in [
            (yes, g.when_true, g.when_false),
            (no_left, g.when_false, g.when_true),
            (no_right, g.when_false, g.when_true),
        ] {
            if label == rhs
                || block(body, label)
                    .take(4)
                    .filter_map(|l| position(meta, l))
                    .find(|p| *p == want || *p == other)
                    != Some(want)
            {
                return Err("unbound LLVM guard exit".into());
            }
        }
        prefix.extend(lines);
        Ok(prefix.join("\n"))
    }
}

fn pointer_test(code: &[u8]) -> Option<u8> {
    let [rex @ (0x48 | 0x4d), 0x85, mode] = code else {
        return None;
    };
    (mode & 0xc0 == 0xc0 && ((mode >> 3) & 7) == (mode & 7))
        .then_some((mode & 7) | ((rex & 1) << 3))
}

// One 64-bit LEA with a base register, disp32, no SIB and no write to RSP.
fn address_setup(code: &[u8]) -> bool {
    let [rex @ (0x48 | 0x49 | 0x4c | 0x4d), 0x8d, mode, _, _, _, _] = code else {
        return false;
    };
    mode & 0xc0 == 0x80 && mode & 7 != 4 && ((mode >> 3) & 7 != 4 || rex & 4 != 0)
}

pub(super) struct Machine<'a> {
    pub symbol: &'a ElfFunctionSymbol,
    pub frame_name: &'a str,
    pub original: &'a Instructions,
    pub image: &'a Instructions,
    pub bytes: &'a [u8],
    pub base: u64,
    pub tool: &'a CompilerIdentity,
    pub annotated: &'a Path,
}

impl Machine<'_> {
    pub fn check(
        &self,
        pc: u64,
        receiver: u8,
        read: &Read<'_>,
        site: &Site,
        pred: &Predicate<'_>,
    ) -> Result<Value> {
        let g = pred.rule;
        let start = self.symbol.offset_in_section as u64;
        let offset = |p: u64| -> Result<usize> {
            let off = usize::try_from(p.checked_sub(start).ok_or_else(bad)?)?;
            if off >= self.bytes.len() {
                return Err("guard exit outside caller".into());
            }
            Ok(off)
        };
        let linked = |p: u64| -> Result<u64> {
            Ok(self.base.checked_add(offset(p)? as u64).ok_or_else(bad)?)
        };
        let instruction = |p: u64| -> Result<&[u8]> {
            let ins = self.original.get(&p).ok_or("not an instruction boundary")?;
            let i = offset(p)?;
            if self.image.get(&linked(p)?) != Some(ins)
                || self.bytes.get(i..i + ins.len()) != Some(ins)
                || self.symbol.raw_bytes.get(i..i + ins.len()) != Some(ins)
            {
                return Err("guard differs at link".into());
            }
            Ok(ins)
        };
        let mut pos = pc;
        let mut pcs = Vec::new();
        let mut seq = Vec::new();
        for _ in 0..6 {
            let code = instruction(pos)?;
            pcs.push(pos);
            seq.push(code);
            pos += code.len() as u64;
        }
        if !super::caller_matches(self.symbol, self.bytes, offset(pc)?..offset(pos)?) {
            return Err("relocation overlaps guard".into());
        }
        let ptr = pointer_test(seq[2]).ok_or("expected pointer self-test")?;
        if ptr == receiver || ptr == 4 || compare(seq[4], pred.offset) != Some((receiver, 0)) {
            return Err("wrong second field or pointer".into());
        }
        let target = |i: usize| -> Result<u64> {
            let (eq, delta) = jump(seq[i]).ok_or("expected conditional jump")?;
            if eq {
                return Err("guard has inverted decision".into());
            }
            let to = (pcs[i] + seq[i].len() as u64)
                .checked_add_signed(i64::from(delta))
                .ok_or_else(bad)?;
            if to < pos
                || !self.original.contains_key(&to)
                || !self.image.contains_key(&linked(to)?)
            {
                return Err("guard target is not a forward instruction in the caller".into());
            }
            Ok(to)
        };
        let no = target(1)?;
        let yes = target(3)?;
        if target(5)? != yes || yes == no || yes == pos {
            return Err("inconsistent short-circuit exits".into());
        }
        if !self.image.contains_key(&linked(pos)?) || !self.original.contains_key(&pos) {
            return Err("missing guard fallthrough".into());
        }
        pcs.extend([no, pos, yes]);
        let mut expected = vec![[site.line, g.and_column]; 2];
        expected.push([site.line, g.pointer_column]);
        expected.extend([[site.line, g.or_column]; 3]);
        expected.extend([g.when_false, g.when_false, g.when_true]);
        let positions = |addrs: &[u64]| -> Result<Vec<[u64; 2]>> {
            let mut out = Vec::new();
            for (&p, row) in addrs.iter().zip(frames(self.tool, self.annotated, addrs)?) {
                let caller = row["Symbol"]
                    .as_array()
                    .and_then(|s| s.last())
                    .ok_or("missing guard location")?;
                if hex(&row["Address"]) != Some(p)
                    || row["ModuleName"] != json!(self.annotated)
                    || (caller["FunctionName"] != self.symbol.name
                        && caller["FunctionName"] != self.frame_name)
                    || hex(&caller["StartAddress"]) != Some(start)
                    || caller["FileName"] != json!(read.unit)
                {
                    return Err("wrong guard frame".into());
                }
                out.push([
                    caller["Line"].as_u64().ok_or_else(bad)?,
                    caller["Column"].as_u64().ok_or_else(bad)?,
                ]);
            }
            Ok(out)
        };
        let mut actual = positions(&pcs)?;
        // A compiler can place a single address calculation without a
        // source line before the first instruction of the true successor.
        let mut anchor = yes;
        if actual[8] == [0, 0] {
            let code = instruction(yes)?;
            if !address_setup(code)
                || !super::caller_matches(
                    self.symbol,
                    self.bytes,
                    offset(yes)?..offset(yes)? + code.len(),
                )
            {
                return Err("not a register address calculation at guard exit".into());
            }
            anchor += code.len() as u64;
            if anchor == no
                || !self.image.contains_key(&linked(anchor)?)
                || !self.original.contains_key(&anchor)
            {
                return Err(bad().into());
            }
            actual[8] = positions(&[anchor])?[0];
        }
        if actual != expected {
            return Err(format!("guard locations do not match {actual:?}").into());
        }
        Ok(
            json!({"pointer_register":ptr,"other_offset":pred.offset,"code":hex::encode(seq.concat()),
            "when_true":linked(yes)?,"true_anchor":linked(anchor)?,"when_false_left":linked(no)?,
            "when_false_right":linked(pos)?,"locations":actual}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_requires_full_width_and_the_same_register() {
        assert_eq!(pointer_test(&[0x48, 0x85, 0xf6]), Some(6));
        assert_eq!(pointer_test(&[0x4d, 0x85, 0xc9]), Some(9));
        for code in [
            [0x40, 0x85, 0xc9],
            [0x49, 0x85, 0xc9],
            [0x48, 0x85, 0xd1],
            [0x48, 0x85, 0x09],
            [0x48, 0x39, 0xc9],
        ] {
            assert_eq!(pointer_test(&code), None);
        }
    }

    #[test]
    fn unlocated_setup_cannot_load_memory_branch_or_write_rsp() {
        for (prefix, expected) in [
            ([0x48, 0x8d, 0x88], true),
            ([0x4c, 0x8d, 0xa0], true),
            ([0x48, 0x8d, 0xa0], false),
            ([0x48, 0x8d, 0x84], false),
            ([0x48, 0x8b, 0x88], false),
            ([0x48, 0xff, 0xa0], false),
        ] {
            let mut bytes = [0; 7];
            bytes[..3].copy_from_slice(&prefix);
            assert_eq!(address_setup(&bytes), expected);
            assert!(!address_setup(&bytes[..6]));
        }
    }
}
