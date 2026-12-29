//! Connect a whole-argument preservation clause to the selected ABI parameters.
use super::Result;
use contracts_antt::AnTTProjectInput;
use contracts_exec::scalar_projection::arguments::spill::{frame, Frame};
use contracts_exec::scalar_projection::arguments::{Function, Parameter};
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Spec {
    pub target_id: String,
    pub preserves_arguments: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_unit: Option<String>,
}

pub(super) fn ident(name: &str) -> bool {
    !name.is_empty()
        && !name.as_bytes()[0].is_ascii_digit()
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

// Restricted Itanium nested names. A filtered AST can contain declarations
// from other scopes. Check the complete name, including parameter types and
// substitutions, rather than relying on a source spelling such as "item".
fn substitution(index: usize) -> Option<String> {
    if index == 0 {
        return Some("S_".into());
    }
    let id = char::from_digit((index - 1).try_into().ok()?, 36)?.to_ascii_uppercase();
    Some(format!("S{id}_"))
}

fn encode_type(ty: &str, table: &mut Vec<String>) -> Option<String> {
    if let Some(i) = table.iter().position(|v| v == ty) {
        return substitution(i);
    }
    for (suffix, code) in [(" *", "P"), (" &", "R")] {
        if let Some(inner) = ty.strip_suffix(suffix) {
            let result = format!("{code}{}", encode_type(inner, table)?);
            table.push(ty.into());
            return Some(result);
        }
    }
    if let Some(inner) = ty.strip_prefix("const ") {
        let result = format!("K{}", encode_type(inner, table)?);
        table.push(ty.into());
        return Some(result);
    }
    let mut prefix = String::new();
    let mut text = String::new();
    for part in ty.split("::") {
        if !ident(part) || part == "std" {
            return None;
        }
        if !prefix.is_empty() {
            prefix.push_str("::");
        }
        prefix.push_str(part);
        if let Some(i) = table.iter().position(|v| v == &prefix) {
            text = substitution(i)?;
        } else {
            text.push_str(&format!("{}{part}", part.len()));
            table.push(prefix.clone());
        }
    }
    Some(if ty.contains("::") {
        format!("N{text}E")
    } else {
        text
    })
}

pub(super) fn symbol(name: &str, parameters: &[Parameter]) -> Option<String> {
    if !(1..=6).contains(&parameters.len()) {
        return None;
    }
    let (scope, _) = name.rsplit_once("::")?;
    let mut result = String::from("_ZN");
    for part in name.split("::") {
        if !ident(part) || part == "std" {
            return None;
        }
        result.push_str(&format!("{}{part}", part.len()));
    }
    result.push('E');
    let mut table = vec![];
    encode_type(scope, &mut table)?;
    for param in parameters {
        let inner = param
            .ty
            .strip_suffix(" *")
            .or_else(|| param.ty.strip_suffix(" &"))?;
        let record = inner.strip_prefix("const ").unwrap_or(inner);
        if !record.split("::").all(ident) {
            return None;
        }
        result.push_str(&encode_type(&param.ty, &mut table)?);
    }
    Some(result)
}

pub(super) const STACK: &str = "The System V return slot is valid. The 24 bytes below entry RSP are writable private stack space, disjoint from caller-visible storage and stable through return.";

pub(super) fn validate(b: &Value) -> Result<Option<Frame>> {
    let spec: Spec = serde_json::from_value(b["specification"].clone())?;
    let f: Function = serde_json::from_value(b["backend"]["projection"].clone())?;
    let name = b["name"].as_str().ok_or("missing function name")?;
    let args: Vec<_> = f.parameters.iter().map(|p| p.name.as_str()).collect();
    if args != spec.preserves_arguments
        || args.iter().any(|arg| !ident(arg))
        || args.iter().collect::<std::collections::BTreeSet<_>>().len() != args.len()
        || symbol(name, &f.parameters).as_deref() != Some(f.symbol.as_str())
    {
        return Err("inconsistent argument preservation".into());
    }
    let args: Vec<String> = serde_json::from_value(b["arguments"].clone())?;
    let spill = b["backend"].get("spill_frame");
    if args.iter().any(|a| a.starts_with("-fsanitize=")) {
        let [_, options @ .., _, _, _, _] = args.as_slice() else {
            return Err("incomplete stack compilation".into());
        };
        let dialect = options
            .iter()
            .find_map(|a| a.strip_prefix("-std=gnu++"))
            .ok_or("missing dialect")?;
        super::flags(options, &format!("c++{dialect}"), "debug")?;
        let checked = frame(&f)?;
        if spill != Some(&serde_json::to_value(&checked)?)
            || b["premises"]
                .as_array()
                .and_then(|p| p.last())
                .and_then(Value::as_str)
                != Some(STACK)
        {
            return Err("unbound stack writes".into());
        }
        return Ok(Some(checked));
    }
    if spill.is_some() {
        return Err("unexpected stack writes".into());
    }
    Ok(None)
}

// Stack slots count downwards in aligned words from the incoming return
// address. The decoder admits only push rbp, frame setup, one or two
// stores, pop rbp and ret. The two loads must recover these exact words.
pub(super) fn prove_stack(
    project: &mut AnTTProjectInput,
    text: &mut String,
    offsets: &[i32],
    module: &str,
) {
    let stores: Vec<_> = offsets
        .iter()
        .enumerate()
        .map(|(i, offset)| ((-offset / 8) as usize, i))
        .collect();
    stack_stores(project, text, &stores, module);
}

pub(super) fn stack_stores(
    project: &mut AnTTProjectInput,
    text: &mut String,
    stores: &[(usize, usize)],
    module: &str,
) {
    let mut stack = "put memory 1 base".to_owned();
    for (slot, i) in stores {
        stack = format!("put ({stack}) {slot} (args {i})");
    }
    for (name, slot, value) in [
        ("restore_base", 1, "base"),
        ("return_address", 0, "memory 0"),
    ] {
        text.push_str(&format!(
            "
pub {name} : (memory args : ℕ → ℕ) (base : ℕ) →
    ({stack}) {slot} ≡ {value}
{name} memory args base = refl
"
        ));
        project.show_theorem(format!("{module}.{name}"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_qualified_names_and_type_substitutions() {
        let encode = |types: &[&str]| {
            let params = types
                .iter()
                .map(|ty| Parameter {
                    name: "arg".into(),
                    ty: (*ty).into(),
                })
                .collect::<Vec<_>>();
            symbol("demo::inner::box::move", &params)
        };
        assert_eq!(
            encode(&["demo::inner::box *", "demo::inner::box *"]).as_deref(),
            Some("_ZN4demo5inner3box4moveEPS1_S2_")
        );
        assert_eq!(
            encode(&["const demo::item &"]).as_deref(),
            Some("_ZN4demo5inner3box4moveERKNS_4itemE")
        );
        assert_ne!(
            encode(&["const demo::item &"]),
            encode(&["const other::item &"])
        );
        for t in [
            "demo::box",
            "demo::box &&",
            "T<int> *",
            "volatile demo::box *",
            "demo::box **",
        ] {
            assert!(encode(&[t]).is_none());
        }
    }
}
