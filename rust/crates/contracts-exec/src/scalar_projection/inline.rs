//! Evidence for a direct Boolean getter at a named caller position.
//! Claims cover a load, a conditional call, a pointer selection or a compound condition.
pub mod branch;
pub mod choice;
pub mod guard;
use super::{access, bad, target, Field};
use crate::{
    linked::mapped_function,
    llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity},
    rust_m2::linkage::{inspect_elf64_envelope, parse_linked_with_owners},
    target_x86_64::{elf_obj::ElfFunctionSymbol, parse_elf64_object_bytes},
};
use branch::Instructions;
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Site {
    pub line: u64,
    pub column: u64,
    pub callers: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallthrough_call: Option<branch::Call>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub string_choice: Option<choice::Strings>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub and_pointer_or: Option<guard::Guard>,
}

impl Site {
    fn folded(&self) -> bool {
        self.actions() != 0
    }
    fn actions(&self) -> u8 {
        u8::from(self.fallthrough_call.is_some())
            + u8::from(self.string_choice.is_some())
            + u8::from(self.and_pointer_or.is_some())
    }
    fn column_in_caller(&self) -> u64 {
        if let Some(g) = &self.and_pointer_or {
            return g.and_column;
        }
        self.string_choice
            .as_ref()
            .map_or(self.column, |x| x.expression_column)
    }
}

/// Positions derived from the bound Clang definition, never from the rule.
#[derive(Serialize)]
pub struct Read<'a> {
    pub source: &'a Path,
    pub unit: &'a Path,
    pub method: &'a str,
    pub line: u64,
    pub column: u64,
}

pub struct Artifacts<'a> {
    pub object: &'a Path,
    pub annotated: &'a Path,
    pub image: &'a Path,
    pub ir: &'a str,
    pub layout: &'a str,
}

// One unsigned byte load to EAX. Only register + displacement addressing.
// Reconstruct the ModRM and REX.B forms, including their exact length.
fn decode(code: &[u8], offset: i32) -> Option<u8> {
    let (high, bytes) = rex_b(code);
    let [0x0f, 0xb6, mode, disp @ ..] = bytes else {
        return None;
    };
    if mode & 0x38 != 0 {
        return None;
    }
    register(high, *mode, disp, offset)
}

fn rex_b(code: &[u8]) -> (u8, &[u8]) {
    match code.strip_prefix(&[0x41]) {
        Some(b) => (8, b),
        None => (0, code),
    }
}

fn register(high: u8, mode: u8, disp: &[u8], offset: i32) -> Option<u8> {
    if mode & 7 == 4 {
        return None;
    }
    let displacement = match (mode >> 6, disp) {
        (0, []) if mode & 7 != 5 => 0,
        (1, [v]) => *v as i8 as i32,
        (2, [a, b, c, d]) => i32::from_le_bytes([*a, *b, *c, *d]),
        _ => return None,
    };
    (displacement == offset).then_some(high + (mode & 7))
}

fn tools(name: &str) -> Result<CompilerIdentity> {
    Ok(probe_compiler_identity(&discover_compiler(name)?)?)
}

// Use disassembly only for instruction boundaries. Decode the bytes ourselves
// and compare them to both ELF files, even when the tool prints a mnemonic.
fn instructions(tool: &CompilerIdentity, file: &Path, name: &str) -> Result<Instructions> {
    let out = compiler_command(tool)
        .arg("-d")
        .arg(format!("--disassemble-symbols={name}"))
        .arg(file)
        .output()?;
    if !out.status.success() {
        return Err("cannot disassemble selected caller".into());
    }
    let mut found = BTreeMap::new();
    for line in std::str::from_utf8(&out.stdout)?.lines() {
        let Some((pc, rest)) = line.trim().split_once(':') else {
            continue;
        };
        let Ok(pc) = u64::from_str_radix(pc, 16) else {
            continue;
        };
        let bytes: Vec<_> = rest
            .split_whitespace()
            .map_while(|v| {
                (v.len() == 2)
                    .then(|| u8::from_str_radix(v, 16).ok())
                    .flatten()
            })
            .collect();
        if !bytes.is_empty() && found.insert(pc, bytes).is_some() {
            return Err("repeated instruction address".into());
        }
    }
    Ok(found)
}

fn hex(v: &Value) -> Option<u64> {
    u64::from_str_radix(v.as_str()?.strip_prefix("0x")?, 16).ok()
}

fn frames(tool: &CompilerIdentity, annotated: &Path, pcs: &[u64]) -> Result<Vec<Value>> {
    if pcs.is_empty() || pcs.len() > 256 {
        return Err("expected a bounded nonempty set of instruction addresses".into());
    }
    let output = compiler_command(tool)
        .env_remove("LLVM_SYMBOLIZER_OPTS")
        .env_remove("DEBUGINFOD_URLS")
        .args(["--output-style=JSON", "--inlines", "--no-demangle", "--obj"])
        .arg(annotated)
        .args(pcs.iter().map(|pc| format!("{pc:#x}")))
        .output()?;
    let rows: Vec<Value> = serde_json::from_slice(&output.stdout)?;
    if !output.status.success() || rows.len() != pcs.len() {
        return Err("incomplete inline locations".into());
    }
    Ok(rows)
}

fn select(
    tool: &CompilerIdentity,
    annotated: &Path,
    symbol: &ElfFunctionSymbol,
    frame_name: &str,
    pcs: Vec<u64>,
    read: &Read<'_>,
    site: &Site,
) -> Result<u64> {
    let rows = frames(tool, annotated, &pcs)?;
    let mut matches = vec![];
    for (pc, row) in pcs.into_iter().zip(rows) {
        if hex(&row["Address"]) != Some(pc) || row["ModuleName"] != json!(annotated) {
            return Err("wrong symbolizer input".into());
        }
        let caller = match (
            site.folded(),
            row["Symbol"].as_array().ok_or("missing frames")?.as_slice(),
        ) {
            (true, [caller]) => caller,
            (false, [inside, caller])
                if inside["FunctionName"] == read.method
                    && inside["FileName"] == json!(read.source)
                    && inside["Line"] == read.line
                    && inside["Column"] == read.column =>
            {
                caller
            }
            _ => continue,
        };
        if (caller["FunctionName"] == symbol.name || caller["FunctionName"] == frame_name)
            && caller["FileName"] == json!(read.unit)
            && hex(&caller["StartAddress"]) == Some(symbol.offset_in_section as u64)
            && caller["Line"] == site.line
            && caller["Column"] == site.column_in_caller()
        {
            matches.push(pc);
        }
    }
    let [pc] = matches.as_slice() else {
        return Err(format!(
            "expected exactly one inlined load at the selected call in {}",
            symbol.name
        )
        .into());
    };
    Ok(*pc)
}

fn same_code(a: &ElfFunctionSymbol, b: &ElfFunctionSymbol) -> bool {
    // Adding debug sections can renumber symbols. Compare relocation targets
    // and addends by resolved identity, never by a cross-file table index.
    a.offset_in_section == b.offset_in_section
        && a.section_name == ".text"
        && b.section_name == ".text"
        && a.binding == b.binding
        && a.raw_bytes == b.raw_bytes
        && a.relocations.len() == b.relocations.len()
        && a.relocations.iter().zip(&b.relocations).all(|(a, b)| {
            let mut other = b.clone();
            other.symbol_index = a.symbol_index;
            *a == other
        })
}

// Initial-exec TLS may relax a 64-bit RIP-relative GOT load to MOV imm32.
// Preserve the exact destination, including the extension bit (REX.R -> B).
fn tls_relaxed(src: &[u8], dst: &[u8]) -> bool {
    let [rex, 0x8b, modrm] = src else {
        return false;
    };
    matches!(rex, 0x48 | 0x4c)
        && modrm & 0xc7 == 5
        && dst == [0x48 | ((rex >> 2) & 1), 0xc7, 0xc0 | ((modrm >> 3) & 7)]
}

// Compare the *entire* containing symbol outside relocation operands.
// The caller's branch targets and TLS values remain outside the proof.
// An operand may never cover any byte of the selected instruction.
fn caller_matches(symbol: &ElfFunctionSymbol, linked: &[u8], load: std::ops::Range<usize>) -> bool {
    let orig = &symbol.raw_bytes;
    if orig.len() != linked.len() {
        return false;
    }
    let mut cursor = 0;
    for r in &symbol.relocations {
        let pos = r.offset_in_function;
        let end = pos + r.patch_width;
        if pos < cursor
            || !matches!(r.r_type, 2 | 4 | 10 | 11 | 22 | 23)
            || r.patch_width != 4
            || end > linked.len()
            || (pos < load.end && end > load.start)
        {
            return false;
        }
        if orig[cursor..pos] != linked[cursor..pos]
            && (r.r_type != 22
                || pos - cursor < 3
                || (pos - 3 < load.end && pos > load.start)
                || orig[cursor..pos - 3] != linked[cursor..pos - 3]
                || !tls_relaxed(&orig[pos - 3..pos], &linked[pos - 3..pos]))
        {
            return false;
        }
        cursor = end;
    }
    orig[cursor..] == linked[cursor..]
}

fn inline_position(
    meta: &BTreeMap<&str, &str>,
    tail: &str,
    read: &Read<'_>,
    site: &Site,
) -> Option<()> {
    let id = tail.split_once("!dbg ")?.1.split(',').next()?;
    let start = format!(
        "!DILocation(line: {}, column: {}, scope: ",
        read.line, read.column
    );
    let (scope, call) = meta
        .get(id)?
        .strip_prefix(&start)?
        .split_once(", inlinedAt: ")?;
    let call = call.split([',', ')']).next()?;
    meta.get(scope)?.strip_prefix(&format!(
        "distinct !DISubprogram(name: \"{}\",",
        read.method
    ))?;
    meta.get(call)?
        .trim_start_matches("distinct ")
        .strip_prefix(&format!(
            "!DILocation(line: {}, column: {},",
            site.line, site.column
        ))?;
    Some(())
}

fn condition<'a>(
    body: &'a str,
    load: &str,
    meta: &BTreeMap<&str, &str>,
    read: &Read<'_>,
    site: &Site,
) -> Result<(&'a str, &'a str, &'a str)> {
    let mut next = body.lines().skip_while(|s| *s != load).skip(1);
    let trunc = next.next().ok_or("missing Boolean conversion")?;
    let consumer = next.next().ok_or("missing Boolean consumer")?;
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
    Ok((trunc, bit, consumer))
}

// Line-tables-only DWARF can carry the source spelling of a C++ caller.
// Only use the spelling attached to this exact LLVM definition. The object
// and linked symbol, code bytes, frame start and call location are still
// checked independently. Coroutine clones can have distinct linkage names.
fn caller_frame_name<'a>(
    header: &str,
    name: &'a str,
    meta: &BTreeMap<&str, &'a str>,
) -> Option<&'a str> {
    let id = header
        .split_once("!dbg ")?
        .1
        .split_ascii_whitespace()
        .next()?;
    let (source, rest) = meta
        .get(id)?
        .strip_prefix("distinct !DISubprogram(name: \"")?
        .split_once("\", ")?;
    if let Some(linkage) = rest.strip_prefix("linkageName: \"") {
        return (linkage.split_once("\", ")?.0 == name).then_some(name);
    }
    (!source.is_empty() && rest.starts_with("scope: ") && !rest.contains("linkageName:"))
        .then_some(source)
}

// Match the optimized SSA read at the same nested source position. The
// pointer operand must be the result of the matching byte displacement.
fn llvm(
    ir: &str,
    name: &str,
    read: &Read<'_>,
    site: &Site,
    offset: i32,
    predicate: Option<&guard::Predicate<'_>>,
) -> Result<(String, Option<u8>, String)> {
    let meta: BTreeMap<_, _> = ir
        .lines()
        .filter(|l| l.starts_with('!'))
        .filter_map(|l| l.split_once(" = "))
        .collect();
    let marker = format!("@{name}(");
    let mut bodies = ir
        .lines()
        .filter(|s| s.starts_with("define ") && s.contains(&marker));
    let header = bodies.next().ok_or("missing LLVM caller")?;
    if bodies.next().is_some() {
        return Err("duplicate LLVM caller".into());
    }
    let frame_name = caller_frame_name(header, name, &meta)
        .ok_or("missing or inconsistent LLVM caller debug identity")?;
    let body = ir
        .split_once(header)
        .and_then(|(_, s)| s.split_once("\n}"))
        .ok_or("missing LLVM body")?
        .0;
    let mut reads = vec![];
    for (previous, line) in body.lines().zip(body.lines().skip(1)) {
        let Some((_, load)) = line.split_once(" = load i8, ptr ") else {
            continue;
        };
        let (ptr, tail) = load.split_once(',').ok_or("incomplete byte load")?;
        if inline_position(&meta, tail, read, site).is_none() {
            continue;
        }
        let prefix = format!("{} = getelementptr inbounds ", ptr.trim());
        let gep = previous
            .trim()
            .strip_prefix(&prefix)
            .ok_or("missing inline address calculation")?;
        let tail = gep.strip_prefix("nuw ").unwrap_or(gep);
        // Clang can omit !dbg on the address calculation of a folded
        // comparison. Its load, conversion and branch still need locations.
        let address = match tail.split_once(", !dbg !") {
            Some((v, _)) => v,
            None if site.folded() => tail,
            None => return Err("missing inline address location".into()),
        };
        let base = address
            .strip_prefix("i8, ptr ")
            .and_then(|s| s.strip_suffix(&format!(", i64 {offset}")))
            .filter(|s| s.starts_with('%'))
            .ok_or("wrong inline field displacement")?;
        let mut code = format!("{previous}\n{line}");
        let mut argument = None;
        if let Some(call) = &site.fallthrough_call {
            let (successor, reg) = branch::llvm(body, line, &meta, read, site, call, base)?;
            code.push('\n');
            code.push_str(&successor);
            argument = Some(reg);
        } else if let Some(rule) = &site.string_choice {
            code.push('\n');
            code.push_str(&choice::llvm(ir, body, line, &meta, read, site, rule)?);
        } else if let Some(pred) = predicate {
            code.push('\n');
            code.push_str(&pred.llvm(body, line, &meta, read, site, base)?);
        }
        reads.push((code, argument));
    }
    if reads.len() != 1 {
        return Err(format!("expected one LLVM byte read at the inline site in {name}").into());
    }
    let (code, argument) = reads.remove(0);
    Ok((code, argument, frame_name.to_owned()))
}

pub fn check(f: &Field, read: &Read<'_>, site: &Site, files: Artifacts<'_>) -> Result<Value> {
    use crate::target_x86_64::elf_obj::{ET_DYN, ET_EXEC};
    target(files.ir)?;
    let predicate = if let Some(rule) = &site.and_pointer_or {
        let other = Field {
            name: rule.or_field.clone(),
            spelling: "bool".into(),
            ..f.clone()
        };
        let offset = access(files.layout, &other)?.offset;
        if offset <= 0
            || rule.or_field == f.name
            || rule.when_false == rule.when_true
            || rule.when_true.contains(&0)
            || rule.when_false.contains(&0)
            || !(site.column < rule.and_column
                && rule.and_column < rule.pointer_column
                && rule.pointer_column < rule.or_column)
        {
            return Err("invalid guard fields or locations".into());
        }
        Some(guard::Predicate { rule, offset })
    } else {
        None
    };
    let access = access(files.layout, f)?;
    if !f.inline
        || f.write
        || !f.boolean
        || f.local_file.is_some()
        || access.offset <= 0
        || site.actions() > 1
        || predicate
            .as_ref()
            .is_some_and(|p| p.offset == access.offset)
        || site.line == 0
        || site.column == 0
        || site.callers.is_empty()
        || site.callers.len() > 32
        || site
            .callers
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            != site.callers.len()
        || site.callers.iter().any(|s| {
            s.is_empty()
                || s.len() > 1024
                || !s
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
        })
    {
        return Err("unsupported inline getter or caller set".into());
    }
    let raw = read_regular_bytes(files.object)?;
    let object = parse_elf64_object_bytes(&raw, "build object")?;
    let annotated =
        parse_elf64_object_bytes(&read_regular_bytes(files.annotated)?, "line-table object")?;
    let file = read
        .unit
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("missing file name")?;
    let mut owners = BTreeMap::new();
    for name in &site.callers {
        let symbol = object.get_function(name)?;
        if !same_code(symbol, annotated.get_function(name)?) {
            return Err(format!("line tables changed the caller {name}").into());
        }
        if symbol.binding == "LOCAL" {
            owners.insert(name.as_str(), file);
        }
    }
    let image = files.image.canonicalize()?;
    let data = read_regular_bytes(&image)?;
    let envelope = inspect_elf64_envelope(&data)?;
    if !matches!(envelope.file_type, ET_DYN | ET_EXEC) {
        return Err(bad().into());
    }
    let tables = parse_linked_with_owners(&data, &owners)?;
    let dump = tools("llvm-objdump")?;
    let lines = tools("llvm-symbolizer")?;
    let mut locations = vec![];
    for name in &site.callers {
        let symbol = object.get_function(name)?;
        let (ir, argument, frame_name) = llvm(
            files.ir,
            name,
            read,
            site,
            access.offset,
            predicate.as_ref(),
        )?;
        let (start, segment, bytes) = mapped_function(&data, &envelope, &tables, name)?;
        let base = tables.text_symbols[name].0;
        if bytes.len() != symbol.size {
            return Err("caller changed size at link".into());
        }
        let original = instructions(&dump, files.object, name)?;
        let linked = instructions(&dump, &image, name)?;
        let candidates = original
            .iter()
            .filter_map(|(&pc, bytes)| {
                if site.folded() {
                    branch::compare(bytes, access.offset).map(|_| pc)
                } else {
                    decode(bytes, access.offset).map(|_| pc)
                }
            })
            .collect();
        let pc = select(
            &lines,
            files.annotated,
            symbol,
            &frame_name,
            candidates,
            read,
            site,
        )?;
        let code = &original[&pc];
        let off = usize::try_from(pc)?
            .checked_sub(symbol.offset_in_section)
            .ok_or_else(bad)?;
        let end = off.checked_add(code.len()).ok_or_else(bad)?;
        let address = base.checked_add(off as u64).ok_or_else(bad)?;
        if symbol.raw_bytes.get(off..end) != Some(code)
            || bytes.get(off..end) != Some(code)
            || !caller_matches(symbol, bytes, off..end)
            || linked.get(&address) != Some(code)
        {
            return Err("inline instruction changed in linked caller".into());
        }
        let (reg, decision) = if let Some(call) = &site.fallthrough_call {
            let (reg, imm) = branch::compare(code, access.offset).ok_or_else(bad)?;
            select(
                &lines,
                files.annotated,
                symbol,
                &frame_name,
                vec![pc + code.len() as u64],
                read,
                site,
            )?;
            let target = object.get_function(&call.symbol)?;
            let (_, _, body) = mapped_function(&data, &envelope, &tables, &call.symbol)?;
            if target.binding != "GLOBAL" || target.size != body.len() || call.symbol == *name {
                return Err("expected distinct direct callee in this object".into());
            }
            let edge = branch::Edge {
                symbol,
                object: &original,
                image: &linked,
                base,
                linked: bytes,
                callee: tables.text_symbols[&call.symbol].0,
                argument: argument.ok_or_else(bad)?,
                receiver: reg,
            };
            (reg, Some(("branch", edge.check(pc, imm, call)?)))
        } else if let Some(rule) = &site.string_choice {
            let (reg, imm) = branch::compare(code, access.offset).ok_or_else(bad)?;
            let context = choice::Context {
                symbol,
                object: &object,
                raw: &raw,
                original: &original,
                linked: &linked,
                code: bytes,
                base,
                image: &data,
                envelope: &envelope,
            };
            let result = context.check(pc, reg, imm, rule)?;
            for addr in [
                &result["source"]["move_address"],
                &result["initial"]["move_address"],
                &result["cmov_address"],
            ] {
                let rel = addr
                    .as_u64()
                    .and_then(|a| a.checked_sub(base))
                    .ok_or_else(bad)?;
                select(
                    &lines,
                    files.annotated,
                    symbol,
                    &frame_name,
                    vec![symbol.offset_in_section as u64 + rel],
                    read,
                    site,
                )?;
            }
            (reg, Some(("choice", result)))
        } else if let Some(pred) = &predicate {
            let (reg, imm) = branch::compare(code, access.offset).ok_or_else(bad)?;
            if imm != 1 {
                return Err("expected first comparison against one".into());
            }
            let machine = guard::Machine {
                symbol,
                frame_name: &frame_name,
                original: &original,
                image: &linked,
                bytes,
                base,
                tool: &lines,
                annotated: files.annotated,
            };
            (
                reg,
                Some(("guard", machine.check(pc, reg, read, site, pred)?)),
            )
        } else {
            (decode(code, access.offset).ok_or_else(bad)?, None)
        };
        let mut location = json!({"symbol":name,"address":address,"segment":segment,"file_offset":start+off,
            "caller_offset":off,"caller_size":bytes.len(),"object_address":pc,"code":hex::encode(code),
            "receiver_register":reg,"llvm_read":ir,
            "linked_caller_sha256":sha256_bytes(bytes),"object_caller_sha256":symbol.bytes_sha256});
        if let Some((kind, result)) = decision {
            location[kind] = result;
        } else {
            location["destination"] = json!("eax");
        }
        locations.push(location);
    }
    if dump != tools("llvm-objdump")?
        || lines != tools("llvm-symbolizer")?
        || read_regular_bytes(&image)? != data
    {
        return Err("changed inline evidence inputs".into());
    }
    Ok(
        json!({"projection":f,"read":read,"access":access,"object_sha256":object.object_sha256,
        "annotated_sha256":annotated.object_sha256, "layout_sha256":sha256_bytes(files.layout.as_bytes()),
        "llvm_sha256":sha256_bytes(files.ir.as_bytes()),"tools":[dump,lines],
        "linked_image":{"sha256":envelope.sha256,"locations":locations}}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn frame_spelling_must_belong_to_the_selected_definition() {
        let meta = BTreeMap::from([
            (
                "!1",
                r#"distinct !DISubprogram(name: "run", scope: !6, file: !7)"#,
            ),
            (
                "!2",
                r#"distinct !DISubprogram(name: "run", linkageName: "_Z3runv.resume", scope: !6)"#,
            ),
        ]);
        assert_eq!(
            caller_frame_name("!dbg !1 {", "_Z3runv", &meta),
            Some("run")
        );
        assert_eq!(
            caller_frame_name("!dbg !2 {", "_Z3runv.resume", &meta),
            Some("_Z3runv.resume")
        );
        assert_eq!(caller_frame_name("!dbg !2 {", "_Z3runv", &meta), None);
        assert_eq!(caller_frame_name("!dbg !3 {", "_Z3runv", &meta), None);
    }

    #[test]
    fn tls_rewrite_preserves_the_register() {
        assert!(tls_relaxed(&[0x4c, 0x8b, 0x35], &[0x49, 0xc7, 0xc6]));
        for dst in [[0x48, 0xc7, 0xc6], [0x49, 0xc7, 0xc5], [0x49, 0xc6, 0xc6]] {
            assert!(!tls_relaxed(&[0x4c, 0x8b, 0x35], &dst));
        }
    }

    #[test]
    fn only_exact_unsigned_load_to_eax() {
        assert_eq!(decode(&[0x0f, 0xb6, 0x47, 8], 8), Some(7));
        assert_eq!(
            decode(&[0x41, 0x0f, 0xb6, 0x86, 0x80, 0, 0, 0], 128),
            Some(14)
        );
        for code in [
            &[0x0f, 0xbe, 0x47, 8][..],
            &[0x0f, 0xb6, 0x4f, 8],
            &[0x0f, 0xb6, 0x47, 9],
            &[0x0f, 0xb6, 0x44, 8],
            &[0x0f, 0xb6, 0x05, 8, 0, 0, 0],
            &[0x0f, 0xb6, 0x47, 8, 0],
            &[0x0f, 0xb6, 0xc0],
            &[0x0f, 0xb6, 0x47],
            &[0x0f, 0xb6, 0x47, 0xf8],
        ] {
            assert_eq!(decode(code, 8), None);
        }
    }
}
