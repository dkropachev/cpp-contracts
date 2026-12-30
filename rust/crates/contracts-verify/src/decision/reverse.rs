//! Byte permutations of integer object representations. A lane carries
//! an arbitrary byte from the input, or zero. We only compose disjoint
//! masks and byte-aligned shifts, so no bit can spill into another lane.
use super::bad;
use crate::VerifyError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_schema::AnnotationStatus;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Rule {
    pub target_id: String,
    pub(crate) byte_reverse: u8,
}

fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}
fn children(n: &Value) -> &[Value] {
    n["inner"].as_array().map_or(&[], Vec::as_slice)
}
fn child(n: &Value) -> Option<&Value> {
    let [v] = children(n) else {
        return None;
    };
    Some(v)
}
fn unparen(mut v: &Value) -> Option<&Value> {
    while v["kind"] == "ParenExpr" {
        v = child(v)?;
    }
    Some(v)
}
fn read(n: &Value, param: &Value) -> Option<()> {
    let r = unparen(child(n)?)?;
    (n["kind"] == "ImplicitCastExpr"
        && n["castKind"] == "LValueToRValue"
        && ty(n)? == ty(param)?
        && r["kind"] == "DeclRefExpr"
        && ty(r)? == ty(param)?
        && r["referencedDecl"]["kind"] == "ParmVarDecl"
        && param["id"].is_string()
        && r["referencedDecl"]["id"] == param["id"])
        .then_some(())
}

type Lanes = Vec<Option<usize>>;

fn lower(n: &Value, param: &Value) -> Option<Lanes> {
    let n = unparen(n)?;
    let kind = ty(n)?;
    let bytes = match kind {
        "unsigned short" => 2,
        "int" | "unsigned int" => 4,
        _ => return None,
    };
    let result = match n["kind"].as_str()? {
        "ImplicitCastExpr" if n["castKind"] == "LValueToRValue" => {
            read(n, param)?;
            if kind == "int" {
                return None;
            }
            (0..bytes).map(Some).collect()
        }
        "CStyleCastExpr" if n["castKind"] == "NoOp" && ty(child(n)?)? == kind => {
            lower(child(n)?, param)?
        }
        "ImplicitCastExpr" if n["castKind"] == "IntegralCast" => {
            let src = child(n)?;
            if !matches!(
                (ty(src)?, kind),
                ("unsigned short", "int") | ("int", "unsigned short")
            ) {
                return None;
            }
            let mut v = lower(src, param)?;
            v.resize(bytes, None);
            v
        }
        "BinaryOperator" => {
            let [a, b] = children(n) else {
                return None;
            };
            if ty(a)? != kind {
                return None;
            }
            let mut v = lower(a, param)?;
            let constant = || -> Option<u32> {
                (b["kind"] == "IntegerLiteral").then_some(())?;
                b["value"].as_str()?.parse().ok()
            };
            match n["opcode"].as_str()? {
                "|" if ty(b)? == kind => {
                    for (left, right) in v.iter_mut().zip(lower(b, param)?) {
                        if left.is_some() && right.is_some() {
                            return None;
                        }
                        *left = left.or(right);
                    }
                }
                "&" if ty(b)? == kind => {
                    for (slot, mask) in v.iter_mut().zip(constant()?.to_le_bytes()) {
                        match mask {
                            0 => *slot = None,
                            255 => (),
                            _ => return None,
                        }
                    }
                }
                op @ ("<<" | ">>") if ty(b)? == "int" => {
                    let bits = constant()? as usize;
                    if bits >= bytes * 8 || !bits.is_multiple_of(8) {
                        return None;
                    }
                    let k = bits / 8;
                    if op == "<<" {
                        if kind == "int" && v[bytes - k..].iter().any(Option::is_some) {
                            return None;
                        }
                        v.rotate_right(k);
                        v[..k].fill(None);
                    } else {
                        v.rotate_left(k);
                        v[bytes - k..].fill(None);
                    }
                }
                _ => return None,
            }
            v
        }
        _ => return None,
    };
    // Signed promotions are safe only when the high byte stays zero.
    (kind != "int" || result[bytes - 1].is_none()).then_some(result)
}

struct Function<'a> {
    node: &'a Value,
    name: String,
    in_header: bool,
    global_c: bool,
}

fn collect<'a>(
    n: &'a Value,
    scope: &str,
    file: &str,
    header: &str,
    c: bool,
    out: &mut BTreeMap<&'a str, Function<'a>>,
) -> Option<()> {
    for item in children(n) {
        let file = item["loc"]["file"].as_str().unwrap_or(file);
        match item["kind"].as_str()? {
            "NamespaceDecl" => {
                if let Some(name) = item["name"].as_str() {
                    collect(item, &format!("{scope}{name}::"), file, header, false, out)?;
                }
            }
            "LinkageSpecDecl" => collect(item, scope, file, header, item["language"] == "C", out)?,
            "FunctionDecl" => {
                let Some(name) = item["name"].as_str() else {
                    continue;
                };
                let entry = Function {
                    node: item,
                    name: format!("{scope}{name}"),
                    in_header: file == header,
                    global_c: scope.is_empty() && c,
                };
                if out.insert(item["id"].as_str()?, entry).is_some() {
                    return None;
                }
            }
            _ => (),
        }
    }
    Some(())
}

fn signature(f: &Value) -> Option<(&Value, &Value)> {
    let [param, body] = children(f) else {
        return None;
    };
    let ret = child(body)?;
    let alias = param["type"]["qualType"].as_str()?;
    if param["kind"] != "ParmVarDecl"
        || !children(param).is_empty()
        || f["inline"] != true
        || ty(f)? != format!("{alias} ({alias})")
        || body["kind"] != "CompoundStmt"
        || ret["kind"] != "ReturnStmt"
        || ty(child(ret)?)? != ty(param)?
    {
        return None;
    }
    Some((param, child(ret)?))
}

fn unsigned(bits: u8) -> Option<&'static str> {
    match bits {
        16 => Some("unsigned short"),
        32 => Some("unsigned int"),
        64 => Some("unsigned long"),
        _ => None,
    }
}

fn permutation(
    f: &Function<'_>,
    functions: &BTreeMap<&str, Function<'_>>,
    bits: u8,
    path: &mut Vec<String>,
) -> Option<Lanes> {
    if path.len() >= 8 {
        return None;
    }
    let node = f.node;
    let (param, mut call) = signature(node)?;
    let word = unsigned(bits)?;
    path.push(node["mangledName"].as_str()?.into());
    if node["storageClass"] == "static" {
        if ty(param)? != word {
            return None;
        }
        return lower(call, param);
    }
    if !f.in_header || node.get("storageClass").is_some() {
        return None;
    }
    let signed = ty(param)? == word.strip_prefix("unsigned ")?;
    if signed {
        if call["kind"] != "ImplicitCastExpr" || call["castKind"] != "IntegralCast" {
            return None;
        }
        call = child(call)?;
    } else if ty(param)? != word {
        return None;
    }
    let [callee, arg] = children(call) else {
        return None;
    };
    if call["kind"] != "CallExpr"
        || ty(call)? != word
        || ty(arg)? != word
        || callee["kind"] != "ImplicitCastExpr"
    {
        return None;
    }
    let arg = if signed {
        if arg["kind"] != "ImplicitCastExpr" || arg["castKind"] != "IntegralCast" {
            return None;
        }
        child(arg)?
    } else {
        arg
    };
    read(arg, param)?;
    let r = child(callee)?;
    let decl = &r["referencedDecl"];
    let target = functions.get(decl["id"].as_str()?)?;
    let def = target.node;
    if r["kind"] != "DeclRefExpr"
        || decl["kind"] != "FunctionDecl"
        || decl["name"] != def["name"]
        || ty(decl)? != ty(def)?
    {
        return None;
    }
    let builtin = callee["castKind"] == "BuiltinFnToFnPtr";
    if builtin {
        if def["isImplicit"] != true
            || def["name"] != format!("__builtin_bswap{bits}")
            || !children(def)
                .iter()
                .any(|item| item["kind"] == "BuiltinAttr")
        {
            return None;
        }
    } else {
        if callee["castKind"] != "FunctionToPointerDecay" {
            return None;
        }
        if def["inline"] == true {
            return permutation(target, functions, bits, path);
        }
        // Only the actual C declaration is a platform premise. A C++
        // overload with the same spelling or a local body does not qualify.
        if !target.global_c
            || def["mangledName"] != target.name
            || !matches!(
                (bits, target.name.as_str()),
                (16, "htons" | "ntohs") | (32, "htonl" | "ntohl")
            )
            || ty(def)? != format!("uint{bits}_t (uint{bits}_t) noexcept(true)")
            || !matches!(children(def),[p,a] if p["kind"]=="ParmVarDecl" && ty(p)?==word && a["kind"]=="ConstAttr")
        {
            return None;
        }
    }
    path.push(def["mangledName"].as_str()?.into());
    Some((0..usize::from(bits / 8)).rev().map(Some).collect())
}

pub(super) struct Definitions<'a>(BTreeMap<&'a str, Function<'a>>);

impl<'a> Definitions<'a> {
    pub(super) fn parse(header: &Path, unit: &'a Value) -> Result<Self, VerifyError> {
        if unit["kind"] != "TranslationUnitDecl" {
            return Err(bad("missing translation unit"));
        }
        let mut functions = BTreeMap::new();
        let path = header.to_str().ok_or_else(|| bad("invalid header path"))?;
        collect(unit, "", "", path, false, &mut functions)
            .ok_or_else(|| bad("invalid function declarations"))?;
        Ok(Self(functions))
    }
}

pub(crate) const PLATFORM: &str = "The bound x86-64 Linux LP64 target uses eight-bit bytes and two's complement. Same-width signed and unsigned conversions preserve all representation bits.";
pub(crate) const NETWORK: &str = "The resolved C network conversion runs with its standard little-endian platform semantics without interposition, other effects or exceptions.";

impl Rule {
    pub(crate) fn check_target(&self, t: &TargetBlock, n: &Value) -> Option<()> {
        let bits = self.byte_reverse;
        let word = unsigned(bits)?;
        let [param] = t.stub.params.as_slice() else {
            return None;
        };
        let [decl] = t.antt_decls.as_slice() else {
            return None;
        };
        let relation = format!("endian_swap_{bits}_bijection");
        let expected = format!("{relation}({}, result)", param.name);
        let q = &t.bind.qualifiers;
        if t.bind.id != self.target_id
            || t.status != AnnotationStatus::Ready
            || !t.is_pure
            || t.bind.ownership.as_deref() != Some("definition")
            || !t.bind.template_context.is_empty()
            || !t.bind.template_parameters.is_empty()
            || q.is_static
            || q.is_const
            || q.exception_specification != 0
            || q.ref_qualifier != "none"
            || t.stub.is_noexcept
            || t.stub.is_const_member
            || param.is_ref
            || param.is_const
            || param.raw_type != t.stub.return_type
            || param.name == "result"
            || decl.name != relation
            || decl.params != [param.name.as_str(), "result"]
            || decl.return_type != "bool"
            || t.clauses.len() != 4
            || !matches!(t.requires().as_slice(),[c] if c.text=="true")
            || !matches!(t.ensures().as_slice(),[c] if c.text==expected)
            || !matches!(t.throws().as_slice(),[c] if c.text=="false")
            || !matches!(t.modifies().as_slice(),[c] if c.text=="nothing")
        {
            return None;
        }
        let owner = &t.bind.owner;
        let (arg, _) = signature(n)?;
        let spelling = arg["type"]["qualType"].as_str()?;
        let ty = ty(arg)?;
        if n["kind"] != "FunctionDecl"
            || n["loc"]["offset"] != owner.offset?
            || n["loc"]["line"] != owner.line
            || n["loc"]["col"] != owner.column?
            || arg["name"] != param.name
            || !(ty == word || ty == word.strip_prefix("unsigned ")?)
            || t.selector != format!("{}({ty})", t.qualified_name)
            || !(param.raw_type == ty
                || param.raw_type == spelling
                || param.raw_type == contracts_sidecar::type_alias_name(spelling))
            || t.bind.canonical_signature != format!("{ty} ({ty})")
        {
            return None;
        }
        Some(())
    }

    fn resolve(
        &self,
        t: &TargetBlock,
        defs: &Definitions<'_>,
    ) -> Option<(Vec<usize>, Vec<String>)> {
        let bits = self.byte_reverse;
        let functions = &defs.0;
        let owner = &t.bind.owner;
        let offset = owner.offset?;
        let mut defs = functions.values().filter(|f| {
            f.name == t.qualified_name && f.in_header && f.node["loc"]["offset"] == offset
        });
        let f = defs.next()?;
        if defs.next().is_some() {
            return None;
        }
        self.check_target(t, f.node)?;
        let mut path = vec![];
        let lanes = permutation(f, functions, bits, &mut path)?
            .into_iter()
            .collect::<Option<Vec<_>>>()?;
        (lanes.iter().copied().eq((0..usize::from(bits / 8)).rev())).then_some((lanes, path))
    }

    pub(super) fn prove(
        &self,
        t: &TargetBlock,
        defs: &Definitions<'_>,
        mut binding: Value,
    ) -> Result<Value, VerifyError> {
        let (lanes, path) = self.resolve(t, defs).ok_or_else(|| {
            bad(&format!(
                "unsupported byte reversal {} {}",
                t.qualified_name, t.bind.id
            ))
        })?;
        let mut premises = vec![PLATFORM];
        let boundary = path.last().ok_or_else(|| bad("missing conversion"))?;
        if boundary.starts_with("__builtin_bswap") {
            premises.push("The resolved Clang byte-swap intrinsic reverses the bytes of its unsigned argument without other effects.");
        } else if matches!(boundary.as_str(), "htons" | "ntohs" | "htonl" | "ntohl") {
            premises.push(NETWORK);
        }
        binding["premises"] = json!(premises);
        let check =
            json!({"rule":self,"symbol":path[0],"path":path,"lanes":lanes,"counterexamples":[]});
        let project = project(&json!({"binding":binding,"check":check}), &lanes)?;
        let receipt = AnTTRunner::discover()?.verify_project(&project)?;
        receipt.verify_integrity()?;
        if receipt.verdict != DualKernelVerdict::Passed
            || receipt.allow_axioms_used
            || receipt.allow_holes_used
            || receipt.dual_kernel.shown_theorems != project.shown_theorems
            || receipt.dual_kernel.axioms_none_count != 2 * lanes.len()
        {
            return Err(bad("byte permutation proof failed"));
        }
        Ok(
            json!({"binding":binding,"check":check,"antt_receipt":receipt,"status":"conditional","executable_outcome":"unproved"}),
        )
    }
}

pub(crate) fn project(input: &Value, lanes: &[usize]) -> Result<AnTTProjectInput, VerifyError> {
    let mut project = AnTTProjectInput::new("byte_reverse");
    let mut mapping = "octets".to_owned();
    for (i, j) in lanes.iter().enumerate() {
        mapping = format!("put ({mapping}) {i} (octets {j})");
    }
    let mut code = format!(
        "
abbrev pub reverse_bytes : (ℕ → ℕ) → (ℕ → ℕ)
reverse_bytes octets = {mapping}
"
    );
    for i in 0..lanes.len() {
        let j = lanes.len() - 1 - i;
        code.push_str(&format!(
            "
pub lane_{i} : (word : ℕ → ℕ) → reverse_bytes word {i} ≡ word {j}
lane_{i} word = refl
pub restore_{i} : (word : ℕ → ℕ) → reverse_bytes (reverse_bytes word) {i} ≡ word {i}
restore_{i} word = refl
"
        ));
        project.show_theorem(format!("byte_reverse.lane_{i}"));
        project.show_theorem(format!("byte_reverse.restore_{i}"));
    }
    project.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(project)
}

/// In a filtered production AST the C declaration itself is outside
/// the dump. Require a direct reference and verify the C symbol, type,
/// undefined relocation and the dynamic import on the compiled side.
pub(crate) fn direct_call(node: &Value, bits: u8) -> Option<&str> {
    let (arg, call) = signature(node)?;
    let word = unsigned(bits)?;
    if ty(arg)? != word
        || node.get("storageClass").is_some()
        || call["kind"] != "CallExpr"
        || ty(call)? != word
    {
        return None;
    }
    let [callee, param] = children(call) else {
        return None;
    };
    read(param, arg)?;
    let r = child(callee)?;
    let decl = &r["referencedDecl"];
    let name = decl["name"].as_str()?;
    if callee["kind"] != "ImplicitCastExpr"
        || callee["castKind"] != "FunctionToPointerDecay"
        || r["kind"] != "DeclRefExpr"
        || decl["kind"] != "FunctionDecl"
        || !decl["id"].is_string()
        || ty(decl)? != format!("uint{bits}_t (uint{bits}_t) noexcept(true)")
        || !matches!(
            (bits, name),
            (16, "htons" | "ntohs") | (32, "htonl" | "ntohl")
        )
    {
        return None;
    }
    Some(name)
}
