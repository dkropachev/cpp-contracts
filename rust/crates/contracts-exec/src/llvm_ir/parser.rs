//! Strict textual LLVM 22 IR (`.ll`) parser and canonicalizer (#201).
//!
//! Parses real textual LLVM IR emitted by Clang 22 (`clang++ -S -emit-llvm`)
//! and rustc (`rustc --emit=llvm-ir`) across `-O0`, `-O2`, and `-O3`.
//! Unrecognized instructions are retained verbatim with `opcode = "unknown"` so
//! downstream verification fails closed rather than silently dropping semantics.

use contracts_schema::{canonical_json_sha256, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

use crate::error::ExecError;
use crate::llvm_ir::datalayout::{parse_llvm_type, split_top_level, DataLayout, LlvmType};

/// Parameter or return attribute attached to an LLVM function signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttrValue {
    pub name: String,
    pub value: Option<String>,
}

/// Parsed LLVM function parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmParam {
    pub name: String,
    pub ty: LlvmType,
    pub attrs: Vec<AttrValue>,
}

impl LlvmParam {
    pub fn has_attr(&self, name: &str) -> bool {
        self.attrs.iter().any(|a| a.name == name)
    }

    pub fn attr_usize(&self, name: &str) -> Option<usize> {
        self.attrs
            .iter()
            .find(|a| a.name == name)
            .and_then(|a| a.value.as_deref())
            .and_then(|v| v.parse::<usize>().ok())
    }
}

/// Structured GEP index pair `(type, value)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GepIndex {
    pub ty: String,
    pub value: String,
}

/// Structured PHI incoming edge `(value, block)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PhiIncoming {
    pub value: String,
    pub block: String,
}

/// Structured switch case `(ty, value, target)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SwitchCase {
    pub ty: String,
    pub value: String,
    pub target: String,
}

/// Structured operand payload for parsed LLVM IR instructions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum InstOperands {
    BinOp {
        ty: String,
        lhs: String,
        rhs: String,
    },
    ICmp {
        predicate: String,
        ty: String,
        lhs: String,
        rhs: String,
    },
    Cast {
        src_type: String,
        value: String,
        dst_type: String,
    },
    Alloca {
        ty: String,
        count: Option<String>,
        align: Option<usize>,
    },
    Load {
        ty: String,
        ptr_type: String,
        ptr: String,
        align: Option<usize>,
        ordering: Option<String>,
        syncscope: Option<String>,
    },
    Store {
        value_type: String,
        value: String,
        ptr_type: String,
        ptr: String,
        align: Option<usize>,
        ordering: Option<String>,
        syncscope: Option<String>,
    },
    AtomicRmw {
        binop: String,
        ptr_type: String,
        ptr: String,
        val_type: String,
        value: String,
        align: Option<usize>,
        ordering: String,
        syncscope: Option<String>,
    },
    CmpXchg {
        ptr_type: String,
        ptr: String,
        cmp_type: String,
        cmp_val: String,
        new_type: String,
        new_val: String,
        align: Option<usize>,
        success_ordering: String,
        failure_ordering: String,
        syncscope: Option<String>,
    },
    Fence {
        ordering: String,
        syncscope: Option<String>,
    },
    Gep {
        base_type: String,
        ptr_type: String,
        ptr: String,
        indices: Vec<GepIndex>,
    },
    BrUncond {
        target: String,
    },
    BrCond {
        condition: String,
        true_target: String,
        false_target: String,
    },
    Switch {
        ty: String,
        value: String,
        default_target: String,
        cases: Vec<SwitchCase>,
    },
    Phi {
        ty: String,
        incoming: Vec<PhiIncoming>,
    },
    Select {
        condition: String,
        ty: String,
        true_value: String,
        false_value: String,
    },
    ExtractValue {
        agg_type: String,
        value: String,
        indices: Vec<usize>,
    },
    InsertValue {
        agg_type: String,
        value: String,
        elt_type: String,
        elt: String,
        indices: Vec<usize>,
    },
    Call {
        ret_type: String,
        callee: String,
        is_indirect: bool,
        is_inline_asm: bool,
        args: Vec<String>,
        has_operand_bundle: bool,
    },
    Invoke {
        ret_type: String,
        callee: String,
        is_indirect: bool,
        args: Vec<String>,
        normal_target: String,
        unwind_target: String,
    },
    LandingPad {
        ty: String,
        cleanup: bool,
    },
    Resume {
        ty: String,
        value: String,
    },
    Ret {
        ty: Option<String>,
        value: Option<String>,
    },
    Unreachable,
    Unknown {
        raw: String,
    },
}

/// Parsed LLVM IR instruction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmInstruction {
    pub opcode: String,
    pub dest: Option<String>,
    pub flags: Vec<String>,
    pub operands: InstOperands,
    pub metadata: Vec<(String, String)>,
    pub raw: String,
}

impl LlvmInstruction {
    pub fn has_flag(&self, flag: &str) -> bool {
        self.flags.iter().any(|f| f == flag)
    }

    pub fn metadata_get(&self, kind: &str) -> Option<&str> {
        self.metadata
            .iter()
            .find(|(k, _)| k == kind)
            .map(|(_, v)| v.as_str())
    }
}

/// Parsed LLVM IR basic block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmBasicBlock {
    pub label: String,
    pub instructions: Vec<LlvmInstruction>,
}

/// Parsed LLVM IR function definition or declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmFunction {
    pub name: String,
    pub calling_conv: String,
    pub return_type: LlvmType,
    pub return_attrs: Vec<AttrValue>,
    pub params: Vec<LlvmParam>,
    pub attr_group_refs: Vec<String>,
    pub blocks: Vec<LlvmBasicBlock>,
    pub is_declaration: bool,
    pub is_variadic: bool,
    pub linkage: Option<String>,
    pub personality: Option<String>,
    pub metadata: Vec<(String, String)>,
    pub raw_header: String,
    pub unsupported_types: Vec<String>,
}

impl LlvmFunction {
    pub fn all_instructions(&self) -> impl Iterator<Item = &LlvmInstruction> {
        self.blocks.iter().flat_map(|b| b.instructions.iter())
    }

    pub fn has_return_attr(&self, name: &str) -> bool {
        self.return_attrs.iter().any(|a| a.name == name)
    }

    pub fn canonical_digest(&self) -> Result<String, ExecError> {
        Ok(canonical_json_sha256(self)?)
    }
}

/// Parsed LLVM IR module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmModule {
    pub source_filename: Option<String>,
    pub target_datalayout: Option<String>,
    pub target_triple: Option<String>,
    pub datalayout: Option<DataLayout>,
    pub named_types: BTreeMap<String, LlvmType>,
    pub attribute_groups: BTreeMap<String, Vec<String>>,
    pub functions: BTreeMap<String, LlvmFunction>,
    pub declarations: BTreeMap<String, LlvmFunction>,
    pub metadata_nodes: BTreeMap<String, String>,
    pub globals: BTreeMap<String, String>,
    pub aliases: BTreeMap<String, String>,
    pub module_asm: Vec<String>,
    pub raw_sha256: String,
}

impl LlvmModule {
    pub fn canonical_digest(&self) -> Result<String, ExecError> {
        Ok(canonical_json_sha256(self)?)
    }
}

fn strip_comment(line: &str) -> &str {
    let mut in_quotes = false;
    let mut prev_escape = false;
    for (idx, ch) in line.char_indices() {
        if ch == '"' && !prev_escape {
            in_quotes = !in_quotes;
            prev_escape = false;
            continue;
        }
        prev_escape = in_quotes && ch == '\\' && !prev_escape;
        if ch == ';' && !in_quotes {
            return &line[..idx];
        }
    }
    line
}

fn tokenize_with_parens(text: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let mut depth: i32 = 0;
    let mut in_quotes = false;
    let mut prev_escape = false;
    for ch in text.chars() {
        if ch == '"' && !prev_escape {
            in_quotes = !in_quotes;
            cur.push(ch);
            prev_escape = false;
            continue;
        }
        prev_escape = in_quotes && ch == '\\' && !prev_escape;
        if !in_quotes {
            match ch {
                '(' | '[' | '{' | '<' => {
                    depth += 1;
                    cur.push(ch);
                }
                ')' | ']' | '}' | '>' => {
                    depth -= 1;
                    cur.push(ch);
                }
                c if c.is_whitespace() && depth == 0 => {
                    if !cur.is_empty() {
                        tokens.push(std::mem::take(&mut cur));
                    }
                }
                _ => cur.push(ch),
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    tokens
}

const LINKAGE_WORDS: &[&str] = &[
    "private",
    "internal",
    "available_externally",
    "linkonce",
    "weak",
    "common",
    "appending",
    "extern_weak",
    "linkonce_odr",
    "weak_odr",
    "external",
];

const PREEMPTION_VIS_DLL: &[&str] = &[
    "dso_preemptable",
    "dso_local",
    "default",
    "hidden",
    "protected",
    "dllimport",
    "dllexport",
    "unnamed_addr",
    "local_unnamed_addr",
];

const CCONV_WORDS: &[&str] = &[
    "ccc",
    "fastcc",
    "coldcc",
    "tailcc",
    "swiftcc",
    "swifttailcc",
    "preserve_mostcc",
    "preserve_allcc",
    "x86_64_sysvcc",
    "win64cc",
    "ghccc",
    "anyregcc",
    "webkit_jscc",
    "cxx_fast_tlscc",
    "aarch64_vector_pcs",
];

const SIMPLE_ATTRS: &[&str] = &[
    "noundef",
    "nonnull",
    "noalias",
    "nofree",
    "readonly",
    "writeonly",
    "readnone",
    "nocapture",
    "zeroext",
    "signext",
    "inreg",
    "returned",
    "swiftself",
    "swifterror",
    "immarg",
    "nest",
    "writable",
    "dead_on_unwind",
    "dead_on_return",
    "noext",
    "nopoison",
];

const PAREN_ATTR_PREFIXES: &[&str] = &[
    "dereferenceable(",
    "dereferenceable_or_null(",
    "byval(",
    "sret(",
    "byref(",
    "preallocated(",
    "inalloca(",
    "alignstack(",
    "range(",
    "captures(",
    "initializes(",
    "elementtype(",
    "nofpclass(",
    "dead_on_return(",
];

const BINOP_OPCODES: &[&str] = &[
    "add", "sub", "mul", "udiv", "sdiv", "urem", "srem", "shl", "lshr", "ashr", "and", "or", "xor",
];
const BINOP_FLAGS: &[&str] = &["nuw", "nsw", "exact", "disjoint"];
const CAST_OPCODES: &[&str] = &[
    "zext",
    "sext",
    "trunc",
    "bitcast",
    "ptrtoint",
    "inttoptr",
    "addrspacecast",
];
const CAST_FLAGS: &[&str] = &["nneg", "nuw", "nsw"];

const ATOMIC_ORDERINGS: &[&str] = &[
    "unordered",
    "monotonic",
    "acquire",
    "release",
    "acq_rel",
    "seq_cst",
];

fn consume_attr_tokens(tokens: &[String], mut idx: usize) -> (Vec<AttrValue>, usize) {
    let mut attrs = Vec::new();
    while idx < tokens.len() {
        let tok = tokens[idx].as_str();
        if SIMPLE_ATTRS.contains(&tok) {
            attrs.push(AttrValue {
                name: tok.to_string(),
                value: None,
            });
            idx += 1;
        } else if tok == "align"
            && idx + 1 < tokens.len()
            && tokens[idx + 1].bytes().all(|b| b.is_ascii_digit())
        {
            attrs.push(AttrValue {
                name: "align".to_string(),
                value: Some(tokens[idx + 1].clone()),
            });
            idx += 2;
        } else if let Some(inner) = tok.strip_prefix("align(").and_then(|s| s.strip_suffix(')')) {
            attrs.push(AttrValue {
                name: "align".to_string(),
                value: Some(inner.trim().to_string()),
            });
            idx += 1;
        } else if PAREN_ATTR_PREFIXES.iter().any(|p| tok.starts_with(p)) && tok.ends_with(')') {
            if let Some(open) = tok.find('(') {
                attrs.push(AttrValue {
                    name: tok[..open].to_string(),
                    value: Some(tok[open + 1..tok.len() - 1].trim().to_string()),
                });
                idx += 1;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    (attrs, idx)
}

fn safe_parse_type(text: &str, unsupported_out: &mut Vec<String>) -> LlvmType {
    match parse_llvm_type(text) {
        Ok(ty) => ty,
        Err(_) => {
            unsupported_out.push(text.trim().to_string());
            LlvmType::Opaque(text.trim().to_string())
        }
    }
}

fn parse_type_from_tokens(
    tokens: &[String],
    idx: usize,
    unsupported_out: &mut Vec<String>,
) -> Result<(LlvmType, usize), ExecError> {
    if idx >= tokens.len() {
        return Err(ExecError::LlvmParse("expected LLVM type".to_string()));
    }
    let tok = tokens[idx].as_str();
    if tok == "ptr" && idx + 1 < tokens.len() && tokens[idx + 1].starts_with("addrspace(") {
        let combined = format!("{tok} {}", tokens[idx + 1]);
        return Ok((safe_parse_type(&combined, unsupported_out), idx + 2));
    }
    Ok((safe_parse_type(tok, unsupported_out), idx + 1))
}

fn parse_param(
    param_text: &str,
    unnamed_index: &mut usize,
    unsupported_out: &mut Vec<String>,
) -> Result<LlvmParam, ExecError> {
    let tokens = tokenize_with_parens(param_text.trim());
    if tokens.is_empty() {
        return Err(ExecError::LlvmParse(
            "empty parameter in LLVM function signature".to_string(),
        ));
    }
    let (ty, idx) = parse_type_from_tokens(&tokens, 0, unsupported_out)?;
    let (mut attrs, idx) = consume_attr_tokens(&tokens, idx);
    if idx < tokens.len() && tokens[idx].starts_with('%') {
        let name = tokens[idx].clone();
        let (extra, _) = consume_attr_tokens(&tokens, idx + 1);
        attrs.extend(extra);
        Ok(LlvmParam { name, ty, attrs })
    } else {
        let name = format!("%{}", *unnamed_index);
        *unnamed_index += 1;
        Ok(LlvmParam { name, ty, attrs })
    }
}

fn extract_metadata(text: &str) -> (String, Vec<(String, String)>) {
    let parts = split_top_level(text, ',');
    let mut kept = Vec::new();
    let mut meta = Vec::new();
    for part in parts {
        let trimmed = part.trim();
        if let Some((k, v)) = trimmed.split_once(char::is_whitespace) {
            let v = v.trim();
            if k.starts_with('!') && v.starts_with('!') {
                meta.push((k.to_string(), v.to_string()));
                continue;
            }
        }
        kept.push(part);
    }
    (kept.join(", "), meta)
}

fn extract_symbol_name(sym: &str) -> String {
    let s = sym.trim().strip_prefix('@').unwrap_or(sym.trim());
    if let Some(inner) = s.strip_prefix('"').and_then(|x| x.strip_suffix('"')) {
        inner.to_string()
    } else {
        s.to_string()
    }
}

fn split_type_and_value(text: &str) -> Result<(String, String), ExecError> {
    let tokens = tokenize_with_parens(text.trim());
    if tokens.len() < 2 {
        return Err(ExecError::LlvmParse(format!(
            "expected `<type> <value>`, got `{text}`"
        )));
    }
    if tokens[0] == "ptr" && tokens[1].starts_with("addrspace(") && tokens.len() >= 3 {
        let ty = format!("{} {}", tokens[0], tokens[1]);
        let (_, val_idx) = consume_attr_tokens(&tokens, 2);
        let val = tokens[val_idx..].join(" ");
        return Ok((ty, val));
    }
    let (_, val_idx) = consume_attr_tokens(&tokens, 1);
    let val = if val_idx < tokens.len() {
        tokens[val_idx..].join(" ")
    } else {
        tokens[1..].join(" ")
    };
    Ok((tokens[0].clone(), val))
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut in_quotes = false;
    let mut prev_escape = false;
    for (idx, ch) in s[open_idx..].char_indices() {
        if ch == '"' && !prev_escape {
            in_quotes = !in_quotes;
            prev_escape = false;
            continue;
        }
        prev_escape = in_quotes && ch == '\\' && !prev_escape;
        if !in_quotes {
            if ch == '(' {
                depth += 1;
            } else if ch == ')' {
                depth -= 1;
                if depth == 0 {
                    return Some(open_idx + idx);
                }
            }
        }
    }
    None
}

fn parse_function_header(header_line: &str, is_declaration: bool) -> Result<LlvmFunction, ExecError> {
    let raw = header_line.trim();
    let work = raw.strip_suffix('{').unwrap_or(raw).trim();
    let prefix = if is_declaration { "declare" } else { "define" };
    let rest = work
        .strip_prefix(prefix)
        .ok_or_else(|| ExecError::LlvmParse(format!("expected `{prefix}` in `{raw}`")))?
        .trim();

    // Locate `@name(` outside quotes.
    let mut at_pos = None;
    let mut in_quotes = false;
    for (idx, ch) in rest.char_indices() {
        if ch == '"' {
            in_quotes = !in_quotes;
        } else if ch == '@' && !in_quotes {
            at_pos = Some(idx);
            break;
        }
    }
    let at_pos = at_pos.ok_or_else(|| {
        ExecError::LlvmParse(format!("missing `@` symbol in function header `{raw}`"))
    })?;

    let before_at = rest[..at_pos].trim();
    let after_at = &rest[at_pos..];

    let paren_start = after_at.find('(').ok_or_else(|| {
        ExecError::LlvmParse(format!("missing `(` in function header `{raw}`"))
    })?;
    let fn_name = extract_symbol_name(&after_at[..paren_start]);
    let paren_end = find_matching_paren(after_at, paren_start).ok_or_else(|| {
        ExecError::LlvmParse(format!("unmatched `(` in function header `{raw}`"))
    })?;

    let params_str = after_at[paren_start + 1..paren_end].trim();
    let tail_str = after_at[paren_end + 1..].trim();

    let tokens = tokenize_with_parens(before_at);
    let mut idx = 0usize;
    let mut linkage = None;
    let mut calling_conv = "ccc".to_string();
    while idx < tokens.len() {
        let tok = tokens[idx].as_str();
        if LINKAGE_WORDS.contains(&tok) {
            linkage = Some(tok.to_string());
            idx += 1;
        } else if PREEMPTION_VIS_DLL.contains(&tok) {
            idx += 1;
        } else if CCONV_WORDS.contains(&tok) {
            calling_conv = tok.to_string();
            idx += 1;
        } else if tok == "cc" && idx + 1 < tokens.len() {
            calling_conv = format!("cc {}", tokens[idx + 1]);
            idx += 2;
        } else {
            break;
        }
    }

    let mut unsupported_types = Vec::new();
    let (mut ret_attrs, idx) = consume_attr_tokens(&tokens, idx);
    let (ret_ty, idx) = parse_type_from_tokens(&tokens, idx, &mut unsupported_types)?;
    let (more_ret_attrs, _) = consume_attr_tokens(&tokens, idx);
    ret_attrs.extend(more_ret_attrs);

    let mut params = Vec::new();
    let mut unnamed_counter = 0usize;
    let mut is_variadic = false;
    if !params_str.is_empty() {
        for ptxt in split_top_level(params_str, ',') {
            if ptxt == "..." {
                is_variadic = true;
                continue;
            }
            params.push(parse_param(&ptxt, &mut unnamed_counter, &mut unsupported_types)?);
        }
    }

    let tail_tokens = tokenize_with_parens(tail_str);
    let mut attr_refs = Vec::new();
    let mut personality = None;
    let mut fn_meta = Vec::new();
    let mut t_idx = 0usize;
    while t_idx < tail_tokens.len() {
        let tok = tail_tokens[t_idx].as_str();
        if tok.starts_with('#') {
            attr_refs.push(tok.to_string());
            t_idx += 1;
        } else if tok == "personality" && t_idx + 2 < tail_tokens.len() {
            personality = Some(tail_tokens[t_idx + 2].clone());
            t_idx += 3;
        } else if tok.starts_with('!') && t_idx + 1 < tail_tokens.len() {
            fn_meta.push((tok.to_string(), tail_tokens[t_idx + 1].clone()));
            t_idx += 2;
        } else {
            t_idx += 1;
        }
    }

    Ok(LlvmFunction {
        name: fn_name,
        calling_conv,
        return_type: ret_ty,
        return_attrs: ret_attrs,
        params,
        attr_group_refs: attr_refs,
        blocks: Vec::new(),
        is_declaration,
        is_variadic,
        linkage,
        personality,
        metadata: fn_meta,
        raw_header: raw.to_string(),
        unsupported_types,
    })
}

fn extract_syncscope_and_ordering(part: &str) -> (String, Option<String>, Option<String>) {
    let tokens = tokenize_with_parens(part);
    let mut kept = Vec::new();
    let mut syncscope = None;
    let mut ordering = None;
    for tok in tokens {
        if let Some(inner) = tok
            .strip_prefix("syncscope(\"")
            .and_then(|s| s.strip_suffix("\")"))
        {
            syncscope = Some(inner.to_string());
        } else if ATOMIC_ORDERINGS.contains(&tok.as_str()) {
            ordering = Some(tok);
        } else {
            kept.push(tok);
        }
    }
    (kept.join(" "), syncscope, ordering)
}

fn parse_instruction(raw_inst: &str) -> LlvmInstruction {
    let line = raw_inst.trim();
    let mut dest: Option<String> = None;
    let mut body = line;

    // Detect `%dest = ...`
    if body.starts_with('%') {
        if let Some(eq_pos) = body.find('=') {
            let lhs = body[..eq_pos].trim();
            if !lhs.contains(char::is_whitespace) {
                dest = Some(lhs.to_string());
                body = body[eq_pos + 1..].trim();
            }
        }
    }

    let (body_no_meta, metadata) = extract_metadata(body);
    let tokens = tokenize_with_parens(&body_no_meta);
    if tokens.is_empty() {
        return LlvmInstruction {
            opcode: "unknown".to_string(),
            dest,
            flags: Vec::new(),
            operands: InstOperands::Unknown {
                raw: line.to_string(),
            },
            metadata,
            raw: line.to_string(),
        };
    }

    let mut idx = 0usize;
    let mut prefix_flags = Vec::new();
    if matches!(tokens[0].as_str(), "tail" | "musttail" | "notail")
        && tokens.len() > 1
        && tokens[1] == "call"
    {
        prefix_flags.push(tokens[0].clone());
        idx = 1;
    }
    let opcode = tokens[idx].as_str();

    // 1. Binary arithmetic / bitwise / shifts
    if BINOP_OPCODES.contains(&opcode) {
        let mut i = idx + 1;
        let mut flags = prefix_flags.clone();
        while i < tokens.len() && BINOP_FLAGS.contains(&tokens[i].as_str()) {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        let parts = split_top_level(&rest, ',');
        if parts.len() == 2 {
            if let Ok((ty, lhs)) = split_type_and_value(&parts[0]) {
                return LlvmInstruction {
                    opcode: opcode.to_string(),
                    dest,
                    flags,
                    operands: InstOperands::BinOp {
                        ty,
                        lhs,
                        rhs: parts[1].trim().to_string(),
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 2. icmp
    if opcode == "icmp" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        if i < tokens.len() && tokens[i] == "samesign" {
            flags.push("samesign".to_string());
            i += 1;
        }
        if i < tokens.len() {
            let pred = tokens[i].clone();
            let rest = tokens[i + 1..].join(" ");
            let parts = split_top_level(&rest, ',');
            if parts.len() == 2 {
                if let Ok((ty, lhs)) = split_type_and_value(&parts[0]) {
                    return LlvmInstruction {
                        opcode: "icmp".to_string(),
                        dest,
                        flags,
                        operands: InstOperands::ICmp {
                            predicate: pred,
                            ty,
                            lhs,
                            rhs: parts[1].trim().to_string(),
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 3. Casts
    if CAST_OPCODES.contains(&opcode) {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        while i < tokens.len() && CAST_FLAGS.contains(&tokens[i].as_str()) {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        if let Some((lhs_part, dst_ty)) = rest.rsplit_once(" to ") {
            if let Ok((src_type, value)) = split_type_and_value(lhs_part) {
                return LlvmInstruction {
                    opcode: opcode.to_string(),
                    dest,
                    flags,
                    operands: InstOperands::Cast {
                        src_type,
                        value,
                        dst_type: dst_ty.trim().to_string(),
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 4. alloca
    if opcode == "alloca" {
        let rest = body_no_meta
            .strip_prefix("alloca")
            .unwrap_or("")
            .trim();
        let parts = split_top_level(rest, ',');
        if !parts.is_empty() {
            let alloc_ty = parts[0].trim().to_string();
            let mut align = None;
            let mut count = None;
            for p in &parts[1..] {
                let p = p.trim();
                if let Some(a) = p.strip_prefix("align ") {
                    align = a.trim().parse::<usize>().ok();
                } else if p.starts_with("addrspace(") {
                    continue;
                } else {
                    count = Some(p.to_string());
                }
            }
            return LlvmInstruction {
                opcode: "alloca".to_string(),
                dest,
                flags: Vec::new(),
                operands: InstOperands::Alloca {
                    ty: alloc_ty,
                    count,
                    align,
                },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 5. load (plain, volatile, atomic)
    if opcode == "load" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        while i < tokens.len() && matches!(tokens[i].as_str(), "atomic" | "volatile") {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        let parts = split_top_level(&rest, ',');
        if parts.len() >= 2 {
            let load_ty = parts[0].trim().to_string();
            let (ptr_clean, syncscope, ordering) = extract_syncscope_and_ordering(&parts[1]);
            if let Ok((ptr_type, ptr)) = split_type_and_value(&ptr_clean) {
                let mut align = None;
                for p in &parts[2..] {
                    if let Some(a) = p.trim().strip_prefix("align ") {
                        align = a.trim().parse::<usize>().ok();
                    }
                }
                return LlvmInstruction {
                    opcode: "load".to_string(),
                    dest,
                    flags,
                    operands: InstOperands::Load {
                        ty: load_ty,
                        ptr_type,
                        ptr,
                        align,
                        ordering,
                        syncscope,
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 6. store (plain, volatile, atomic)
    if opcode == "store" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        while i < tokens.len() && matches!(tokens[i].as_str(), "atomic" | "volatile") {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        let parts = split_top_level(&rest, ',');
        if parts.len() >= 2 {
            let (ptr_clean, syncscope, ordering) = extract_syncscope_and_ordering(&parts[1]);
            if let (Ok((value_type, value)), Ok((ptr_type, ptr))) = (
                split_type_and_value(&parts[0]),
                split_type_and_value(&ptr_clean),
            ) {
                let mut align = None;
                for p in &parts[2..] {
                    if let Some(a) = p.trim().strip_prefix("align ") {
                        align = a.trim().parse::<usize>().ok();
                    }
                }
                return LlvmInstruction {
                    opcode: "store".to_string(),
                    dest,
                    flags,
                    operands: InstOperands::Store {
                        value_type,
                        value,
                        ptr_type,
                        ptr,
                        align,
                        ordering,
                        syncscope,
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 7. atomicrmw
    if opcode == "atomicrmw" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        if i < tokens.len() && tokens[i] == "volatile" {
            flags.push("volatile".to_string());
            i += 1;
        }
        if i < tokens.len() {
            let binop = tokens[i].clone();
            let rest = tokens[i + 1..].join(" ");
            let parts = split_top_level(&rest, ',');
            if parts.len() >= 2 {
                let mut align = None;
                for p in &parts[2..] {
                    if let Some(rest_a) = p.trim().strip_prefix("align ") {
                        if let Ok(a) = rest_a.trim().parse::<usize>() {
                            align = Some(a);
                        }
                    }
                }
                let (val_clean, syncscope, ordering) = extract_syncscope_and_ordering(&parts[1]);
                if let (Ok((ptr_type, ptr)), Ok((val_type, value)), Some(ord)) = (
                    split_type_and_value(&parts[0]),
                    split_type_and_value(&val_clean),
                    ordering,
                ) {
                    return LlvmInstruction {
                        opcode: "atomicrmw".to_string(),
                        dest,
                        flags,
                        operands: InstOperands::AtomicRmw {
                            binop,
                            ptr_type,
                            ptr,
                            val_type,
                            value,
                            align,
                            ordering: ord,
                            syncscope,
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 8. cmpxchg
    if opcode == "cmpxchg" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        while i < tokens.len() && matches!(tokens[i].as_str(), "weak" | "volatile") {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        let parts = split_top_level(&rest, ',');
        if parts.len() >= 3 {
            let mut align = None;
            for p in &parts[3..] {
                if let Some(rest_a) = p.trim().strip_prefix("align ") {
                    if let Ok(a) = rest_a.trim().parse::<usize>() {
                        align = Some(a);
                    }
                }
            }
            let new_tokens = tokenize_with_parens(&parts[2]);
            let mut syncscope = None;
            let mut orderings = Vec::new();
            let mut kept_new = Vec::new();
            for tok in new_tokens {
                if let Some(inner) = tok
                    .strip_prefix("syncscope(\"")
                    .and_then(|s| s.strip_suffix("\")"))
                {
                    syncscope = Some(inner.to_string());
                } else if ATOMIC_ORDERINGS.contains(&tok.as_str()) {
                    orderings.push(tok);
                } else {
                    kept_new.push(tok);
                }
            }
            if orderings.len() == 2 {
                if let (
                    Ok((ptr_type, ptr)),
                    Ok((cmp_type, cmp_val)),
                    Ok((new_type, new_val)),
                ) = (
                    split_type_and_value(&parts[0]),
                    split_type_and_value(&parts[1]),
                    split_type_and_value(&kept_new.join(" ")),
                ) {
                    return LlvmInstruction {
                        opcode: "cmpxchg".to_string(),
                        dest,
                        flags,
                        operands: InstOperands::CmpXchg {
                            ptr_type,
                            ptr,
                            cmp_type,
                            cmp_val,
                            new_type,
                            new_val,
                            align,
                            success_ordering: orderings[0].clone(),
                            failure_ordering: orderings[1].clone(),
                            syncscope,
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 9. fence
    if opcode == "fence" {
        let rest = tokens[idx + 1..].join(" ");
        let (_, syncscope, ordering) = extract_syncscope_and_ordering(&rest);
        if let Some(ord) = ordering {
            return LlvmInstruction {
                opcode: "fence".to_string(),
                dest: None,
                flags: Vec::new(),
                operands: InstOperands::Fence {
                    ordering: ord,
                    syncscope,
                },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 10. getelementptr
    if opcode == "getelementptr" {
        let mut i = idx + 1;
        let mut flags = Vec::new();
        while i < tokens.len() && matches!(tokens[i].as_str(), "inbounds" | "nusw" | "nuw") {
            flags.push(tokens[i].clone());
            i += 1;
        }
        let rest = tokens[i..].join(" ");
        let parts = split_top_level(&rest, ',');
        if parts.len() >= 3 {
            let base_type = parts[0].trim().to_string();
            if let Ok((ptr_type, ptr)) = split_type_and_value(&parts[1]) {
                let mut indices = Vec::new();
                let mut ok = true;
                for p in &parts[2..] {
                    if let Ok((ty, value)) = split_type_and_value(p) {
                        indices.push(GepIndex { ty, value });
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return LlvmInstruction {
                        opcode: "getelementptr".to_string(),
                        dest,
                        flags,
                        operands: InstOperands::Gep {
                            base_type,
                            ptr_type,
                            ptr,
                            indices,
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 11. br
    if opcode == "br" {
        let rest = body_no_meta.strip_prefix("br").unwrap_or("").trim();
        let parts = split_top_level(rest, ',');
        if parts.len() == 1 {
            let target = parts[0]
                .strip_prefix("label")
                .unwrap_or(&parts[0])
                .trim()
                .trim_start_matches('%')
                .to_string();
            return LlvmInstruction {
                opcode: "br".to_string(),
                dest: None,
                flags: Vec::new(),
                operands: InstOperands::BrUncond { target },
                metadata,
                raw: line.to_string(),
            };
        } else if parts.len() == 3 {
            if let Ok((_, cond)) = split_type_and_value(&parts[0]) {
                let true_target = parts[1]
                    .strip_prefix("label")
                    .unwrap_or(&parts[1])
                    .trim()
                    .trim_start_matches('%')
                    .to_string();
                let false_target = parts[2]
                    .strip_prefix("label")
                    .unwrap_or(&parts[2])
                    .trim()
                    .trim_start_matches('%')
                    .to_string();
                return LlvmInstruction {
                    opcode: "br".to_string(),
                    dest: None,
                    flags: Vec::new(),
                    operands: InstOperands::BrCond {
                        condition: cond,
                        true_target,
                        false_target,
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 12. switch
    if opcode == "switch" {
        if let Some(br_open) = body_no_meta.find('[') {
            if let Some(br_close) = body_no_meta.rfind(']') {
                let header = body_no_meta["switch".len()..br_open].trim();
                let body_cases = body_no_meta[br_open + 1..br_close].trim();
                let hparts = split_top_level(header, ',');
                if hparts.len() == 2 {
                    if let Ok((ty, value)) = split_type_and_value(&hparts[0]) {
                        let default_target = hparts[1]
                            .strip_prefix("label")
                            .unwrap_or(&hparts[1])
                            .trim()
                            .trim_start_matches('%')
                            .to_string();
                        let mut cases = Vec::new();
                        let ctoks = tokenize_with_parens(body_cases);
                        let mut ci = 0usize;
                        while ci + 3 < ctoks.len() {
                            let cty = ctoks[ci].clone();
                            let cval = ctoks[ci + 1].trim_end_matches(',').to_string();
                            if ctoks[ci + 2] == "label" {
                                let tgt = ctoks[ci + 3].trim_start_matches('%').to_string();
                                cases.push(SwitchCase {
                                    ty: cty,
                                    value: cval,
                                    target: tgt,
                                });
                                ci += 4;
                            } else {
                                break;
                            }
                        }
                        return LlvmInstruction {
                            opcode: "switch".to_string(),
                            dest: None,
                            flags: Vec::new(),
                            operands: InstOperands::Switch {
                                ty,
                                value,
                                default_target,
                                cases,
                            },
                            metadata,
                            raw: line.to_string(),
                        };
                    }
                }
            }
        }
    }

    // 13. phi
    if opcode == "phi" {
        let rest = body_no_meta.strip_prefix("phi").unwrap_or("").trim();
        if let Some(first_bracket) = rest.find('[') {
            let ty = rest[..first_bracket].trim().to_string();
            let inc_str = &rest[first_bracket..];
            let mut incoming = Vec::new();
            for pair in split_top_level(inc_str, ',') {
                let p = pair.trim();
                if let Some(inner) = p.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                    let sub = split_top_level(inner, ',');
                    if sub.len() == 2 {
                        incoming.push(PhiIncoming {
                            value: sub[0].trim().to_string(),
                            block: sub[1].trim().trim_start_matches('%').to_string(),
                        });
                    }
                }
            }
            return LlvmInstruction {
                opcode: "phi".to_string(),
                dest,
                flags: Vec::new(),
                operands: InstOperands::Phi { ty, incoming },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 14. select
    if opcode == "select" {
        let rest = body_no_meta.strip_prefix("select").unwrap_or("").trim();
        let parts = split_top_level(rest, ',');
        if parts.len() == 3 {
            if let (Ok((_, cond)), Ok((ty, tval)), Ok((_, fval))) = (
                split_type_and_value(&parts[0]),
                split_type_and_value(&parts[1]),
                split_type_and_value(&parts[2]),
            ) {
                return LlvmInstruction {
                    opcode: "select".to_string(),
                    dest,
                    flags: Vec::new(),
                    operands: InstOperands::Select {
                        condition: cond,
                        ty,
                        true_value: tval,
                        false_value: fval,
                    },
                    metadata,
                    raw: line.to_string(),
                };
            }
        }
    }

    // 15. extractvalue
    if opcode == "extractvalue" {
        let rest = body_no_meta
            .strip_prefix("extractvalue")
            .unwrap_or("")
            .trim();
        let parts = split_top_level(rest, ',');
        if parts.len() >= 2 {
            if let Ok((agg_type, value)) = split_type_and_value(&parts[0]) {
                let indices: Result<Vec<usize>, _> =
                    parts[1..].iter().map(|s| s.trim().parse::<usize>()).collect();
                if let Ok(indices) = indices {
                    return LlvmInstruction {
                        opcode: "extractvalue".to_string(),
                        dest,
                        flags: Vec::new(),
                        operands: InstOperands::ExtractValue {
                            agg_type,
                            value,
                            indices,
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 16. insertvalue
    if opcode == "insertvalue" {
        let rest = body_no_meta
            .strip_prefix("insertvalue")
            .unwrap_or("")
            .trim();
        let parts = split_top_level(rest, ',');
        if parts.len() >= 3 {
            if let (Ok((agg_type, value)), Ok((elt_type, elt))) = (
                split_type_and_value(&parts[0]),
                split_type_and_value(&parts[1]),
            ) {
                let indices: Result<Vec<usize>, _> =
                    parts[2..].iter().map(|s| s.trim().parse::<usize>()).collect();
                if let Ok(indices) = indices {
                    return LlvmInstruction {
                        opcode: "insertvalue".to_string(),
                        dest,
                        flags: Vec::new(),
                        operands: InstOperands::InsertValue {
                            agg_type,
                            value,
                            elt_type,
                            elt,
                            indices,
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 17. call
    if opcode == "call" {
        let is_inline_asm = body_no_meta.contains(" asm ") || body_no_meta.contains("asm sideeffect");
        let call_rest = tokens[idx + 1..].join(" ");
        let has_operand_bundle = call_rest.contains("](") || call_rest.contains(" [ \"");
        // Find callee `@...(` or `%...(`
        if let Some((ret_ty, callee, is_indirect, args)) = parse_call_like(&call_rest) {
            return LlvmInstruction {
                opcode: "call".to_string(),
                dest,
                flags: prefix_flags,
                operands: InstOperands::Call {
                    ret_type: ret_ty,
                    callee,
                    is_indirect,
                    is_inline_asm,
                    args,
                    has_operand_bundle,
                },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 18. invoke
    if opcode == "invoke" {
        let inv_rest = tokens[idx + 1..].join(" ");
        if let Some((call_part, targets_part)) = inv_rest.rsplit_once(" to label ") {
            if let Some((norm, unw)) = targets_part.split_once(" unwind label ") {
                if let Some((ret_ty, callee, is_indirect, args)) = parse_call_like(call_part) {
                    return LlvmInstruction {
                        opcode: "invoke".to_string(),
                        dest,
                        flags: Vec::new(),
                        operands: InstOperands::Invoke {
                            ret_type: ret_ty,
                            callee,
                            is_indirect,
                            args,
                            normal_target: norm.trim().trim_start_matches('%').to_string(),
                            unwind_target: unw.trim().trim_start_matches('%').to_string(),
                        },
                        metadata,
                        raw: line.to_string(),
                    };
                }
            }
        }
    }

    // 19. landingpad
    if opcode == "landingpad" {
        let rest = body_no_meta.strip_prefix("landingpad").unwrap_or("").trim();
        let cleanup = rest.contains("cleanup");
        let ty = tokenize_with_parens(rest)
            .into_iter()
            .next()
            .unwrap_or_else(|| "opaque".to_string());
        return LlvmInstruction {
            opcode: "landingpad".to_string(),
            dest,
            flags: Vec::new(),
            operands: InstOperands::LandingPad { ty, cleanup },
            metadata,
            raw: line.to_string(),
        };
    }

    // 19b. resume (C++ exception unwind rethrow terminator)
    if opcode == "resume" {
        let rest = body_no_meta.strip_prefix("resume").unwrap_or("").trim();
        if let Ok((ty, value)) = split_type_and_value(rest) {
            return LlvmInstruction {
                opcode: "resume".to_string(),
                dest: None,
                flags: Vec::new(),
                operands: InstOperands::Resume { ty, value },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 20. ret
    if opcode == "ret" {
        let rest = body_no_meta.strip_prefix("ret").unwrap_or("").trim();
        if rest == "void" {
            return LlvmInstruction {
                opcode: "ret".to_string(),
                dest: None,
                flags: Vec::new(),
                operands: InstOperands::Ret {
                    ty: Some("void".to_string()),
                    value: None,
                },
                metadata,
                raw: line.to_string(),
            };
        }
        if let Ok((ty, val)) = split_type_and_value(rest) {
            return LlvmInstruction {
                opcode: "ret".to_string(),
                dest: None,
                flags: Vec::new(),
                operands: InstOperands::Ret {
                    ty: Some(ty),
                    value: Some(val),
                },
                metadata,
                raw: line.to_string(),
            };
        }
    }

    // 21. unreachable
    if opcode == "unreachable" {
        return LlvmInstruction {
            opcode: "unreachable".to_string(),
            dest: None,
            flags: Vec::new(),
            operands: InstOperands::Unreachable,
            metadata,
            raw: line.to_string(),
        };
    }

    LlvmInstruction {
        opcode: "unknown".to_string(),
        dest,
        flags: Vec::new(),
        operands: InstOperands::Unknown {
            raw: line.to_string(),
        },
        metadata,
        raw: line.to_string(),
    }
}

fn parse_call_like(text: &str) -> Option<(String, String, bool, Vec<String>)> {
    let tokens = tokenize_with_parens(text);
    let mut i = 0usize;
    // Skip optional fast-math/cconv/return attrs
    while i < tokens.len() {
        let t = tokens[i].as_str();
        if CCONV_WORDS.contains(&t)
            || SIMPLE_ATTRS.contains(&t)
            || PAREN_ATTR_PREFIXES.iter().any(|p| t.starts_with(p))
            || matches!(t, "fast" | "nnan" | "ninf" | "nsz" | "arcp" | "contract" | "afn" | "reassoc")
        {
            i += 1;
        } else if (t == "cc" || t == "align") && i + 1 < tokens.len() {
            i += 2;
        } else {
            break;
        }
    }
    if i >= tokens.len() {
        return None;
    }
    let ret_ty = tokens[i].clone();
    i += 1;
    // Skip optional function-type signature `(i32, ...)` before callee
    if i < tokens.len() && tokens[i].starts_with('(') {
        i += 1;
    }
    // Locate callee token starting with `@` or `%` or `asm`
    while i < tokens.len() {
        let tok = &tokens[i];
        if tok == "asm" {
            return Some((ret_ty, "asm".to_string(), true, Vec::new()));
        }
        if tok.starts_with('@') || tok.starts_with('%') {
            let is_indirect = tok.starts_with('%');
            if let Some(paren_open) = tok.find('(') {
                let callee = extract_symbol_name(&tok[..paren_open]);
                let paren_end = find_matching_paren(tok, paren_open)?;
                let inner = tok[paren_open + 1..paren_end].trim();
                let args = if inner.is_empty() {
                    Vec::new()
                } else {
                    split_top_level(inner, ',')
                };
                return Some((ret_ty, callee, is_indirect, args));
            } else {
                let callee = extract_symbol_name(tok);
                let args = if i + 1 < tokens.len()
                    && tokens[i + 1].len() >= 2
                    && tokens[i + 1].starts_with('(')
                    && tokens[i + 1].ends_with(')')
                {
                    let arg_tok = &tokens[i + 1];
                    let inner = arg_tok[1..arg_tok.len() - 1].trim();
                    if inner.is_empty() {
                        Vec::new()
                    } else {
                        split_top_level(inner, ',')
                    }
                } else if i + 1 < tokens.len() && tokens[i + 1].starts_with('(') {
                    return None;
                } else {
                    Vec::new()
                };
                return Some((ret_ty, callee, is_indirect, args));
            }
        }
        i += 1;
    }
    None
}

fn parse_quoted_rhs(line: &str) -> Option<String> {
    let (_, rhs) = line.split_once('=')?;
    let rhs = rhs.trim();
    rhs.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .map(ToString::to_string)
}

fn is_block_label_line(line: &str) -> Option<String> {
    if line.ends_with(':') && !line.contains('=') && !line.contains(' ') {
        let lbl = line.trim_end_matches(':').trim_matches('"');
        if !lbl.is_empty() {
            return Some(lbl.to_string());
        }
    }
    None
}

/// Parse a complete textual LLVM 22 IR module into `LlvmModule`.
pub fn parse_llvm_ir(text: &str) -> Result<LlvmModule, ExecError> {
    let raw_sha256 = sha256_bytes(text.as_bytes());
    let mut source_filename = None;
    let mut target_datalayout = None;
    let mut target_triple = None;
    let mut datalayout = None;
    let mut named_types = BTreeMap::new();
    let mut attribute_groups = BTreeMap::new();
    let mut functions = BTreeMap::new();
    let mut declarations = BTreeMap::new();
    let mut metadata_nodes = BTreeMap::new();
    let mut globals = BTreeMap::new();
    let mut aliases = BTreeMap::new();
    let mut module_asm = Vec::new();

    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let raw_line = lines[i];
        let cleaned = strip_comment(raw_line).trim();
        i += 1;
        if cleaned.is_empty() {
            continue;
        }

        if cleaned.starts_with("source_filename") {
            source_filename = parse_quoted_rhs(cleaned);
        } else if cleaned.starts_with("target datalayout") {
            if let Some(spec) = parse_quoted_rhs(cleaned) {
                let parsed = DataLayout::parse(&spec)?;
                target_datalayout = Some(spec);
                datalayout = Some(parsed);
            } else {
                return Err(ExecError::LlvmParse(format!(
                    "malformed target datalayout line: `{cleaned}`"
                )));
            }
        } else if cleaned.starts_with("target triple") {
            target_triple = parse_quoted_rhs(cleaned);
        } else if cleaned.starts_with("module asm") {
            module_asm.push(cleaned.to_string());
        } else if cleaned.starts_with('%') && cleaned.contains(" = type ") {
            if let Some((lhs, rhs)) = cleaned.split_once(" = type ") {
                let ty = parse_llvm_type(rhs.trim())
                    .unwrap_or_else(|_| LlvmType::Opaque(rhs.trim().to_string()));
                named_types.insert(lhs.trim().to_string(), ty);
            }
        } else if cleaned.starts_with("attributes #") {
            if let Some((lhs, rhs)) = cleaned.split_once('=') {
                let group_id = lhs.trim_start_matches("attributes").trim().to_string();
                let inner = rhs.trim().trim_start_matches('{').trim_end_matches('}');
                attribute_groups.insert(group_id, tokenize_with_parens(inner));
            }
        } else if cleaned.starts_with('!') && cleaned.contains('=') {
            if let Some((lhs, rhs)) = cleaned.split_once('=') {
                metadata_nodes.insert(lhs.trim().to_string(), rhs.trim().to_string());
            }
        } else if cleaned.starts_with('@') && cleaned.contains('=') {
            if let Some((lhs, rhs)) = cleaned.split_once('=') {
                let sym = extract_symbol_name(lhs);
                if rhs.contains(" alias ") {
                    aliases.insert(sym, rhs.trim().to_string());
                } else {
                    globals.insert(sym, rhs.trim().to_string());
                }
            }
        } else if cleaned.starts_with("declare ") {
            let func = parse_function_header(cleaned, true)?;
            declarations.insert(func.name.clone(), func);
        } else if cleaned.starts_with("define ") {
            let mut header = cleaned.to_string();
            while !header.ends_with('{') && i < lines.len() {
                let nxt = strip_comment(lines[i]).trim();
                i += 1;
                if !nxt.is_empty() {
                    header.push(' ');
                    header.push_str(nxt);
                }
            }
            if !header.ends_with('{') {
                return Err(ExecError::LlvmParse(format!(
                    "unterminated function header `{header}`"
                )));
            }
            let mut func = parse_function_header(&header, false)?;
            let unnamed_params = func
                .params
                .iter()
                .filter(|p| {
                    p.name
                        .strip_prefix('%')
                        .is_some_and(|s| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit()))
                })
                .count();
            let mut current_label = unnamed_params.to_string();
            let mut current_insts: Vec<LlvmInstruction> = Vec::new();
            let mut blocks: Vec<LlvmBasicBlock> = Vec::new();
            let mut closed = false;

            while i < lines.len() {
                let inner_raw = lines[i];
                let inner = strip_comment(inner_raw).trim();
                i += 1;
                if inner.is_empty() {
                    continue;
                }
                if inner == "}" {
                    if !current_insts.is_empty() {
                        blocks.push(LlvmBasicBlock {
                            label: current_label.clone(),
                            instructions: std::mem::take(&mut current_insts),
                        });
                    }
                    closed = true;
                    break;
                }
                if let Some(lbl) = is_block_label_line(inner) {
                    if !current_insts.is_empty() {
                        blocks.push(LlvmBasicBlock {
                            label: current_label.clone(),
                            instructions: std::mem::take(&mut current_insts),
                        });
                    }
                    current_label = lbl;
                    continue;
                }
                // Handle multi-line `switch ... [ ... ]` or `invoke ...`
                let mut stmt = inner.to_string();
                if stmt.starts_with("switch ") && stmt.contains('[') && !stmt.contains(']') {
                    while i < lines.len() {
                        let cont = strip_comment(lines[i]).trim();
                        i += 1;
                        stmt.push(' ');
                        stmt.push_str(cont);
                        if cont.contains(']') {
                            break;
                        }
                    }
                } else if stmt.contains("invoke ") && !stmt.contains(" unwind label ") {
                    while i < lines.len() {
                        let cont = strip_comment(lines[i]).trim();
                        i += 1;
                        stmt.push(' ');
                        stmt.push_str(cont);
                        if cont.contains("unwind label") {
                            break;
                        }
                    }
                } else if stmt.contains("landingpad ") {
                    while i < lines.len() {
                        let peek = strip_comment(lines[i]).trim();
                        if peek == "cleanup"
                            || peek.starts_with("catch ")
                            || peek.starts_with("filter ")
                        {
                            i += 1;
                            stmt.push(' ');
                            stmt.push_str(peek);
                        } else {
                            break;
                        }
                    }
                }
                current_insts.push(parse_instruction(&stmt));
            }
            if !closed {
                return Err(ExecError::LlvmParse(format!(
                    "unterminated function body for `@{}`",
                    func.name
                )));
            }
            func.blocks = blocks;
            functions.insert(func.name.clone(), func);
        }
    }

    Ok(LlvmModule {
        source_filename,
        target_datalayout,
        target_triple,
        datalayout,
        named_types,
        attribute_groups,
        functions,
        declarations,
        metadata_nodes,
        globals,
        aliases,
        module_asm,
        raw_sha256,
    })
}
