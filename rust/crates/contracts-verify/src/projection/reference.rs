//! Slot 4 contains the identity of the direct subobject, not its contents.
//! The ABI bridge instantiates it with the normalized receiver plus offset.
use super::{AnTTProjectInput, Result};
use contracts_exec::scalar_projection::reference::{Address, Reference};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Spec {
    pub target_id: String,
    pub reference: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub union_address: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub function_local: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guard: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parameter: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_unit: Option<String>,
}

pub(super) fn offset(binding: &Value) -> Result<u32> {
    let spec: Spec = serde_json::from_value(binding["specification"].clone())?;
    let backend = &binding["backend"];
    let f: Reference = serde_json::from_value(backend["projection"].clone())?;
    let a: Address = serde_json::from_value(backend["address"].clone())?;
    let locations = backend["linked_image"]["locations"]
        .as_array()
        .ok_or("missing symbol")?;
    let record = &backend["record"];
    let span = record["dsize"].as_u64().ok_or("missing receiver size")?;
    let align = record["record_align"]
        .as_u64()
        .ok_or("missing receiver alignment")?;
    let guarded = super::receiver::guarded(binding)?;
    if guarded && !spec.union_address {
        return Err("unsupported guarded reference".into());
    }
    let body = &backend["body"];
    let name = binding["name"].as_str().ok_or("missing function name")?;
    let owner_matches = match (&spec.parameter, &f.parameter) {
        (None, None) if spec.function_local => {
            f.inline
                && super::source::local_method(name, true)
                    .is_some_and(|(record, symbol)| record == f.receiver && symbol == f.symbol)
                && binding["source"] == binding["translation_unit"]
                && f.local_file.as_deref().is_some_and(|file| {
                    binding["source"]
                        .as_str()
                        .and_then(|s| std::path::Path::new(s).file_name())
                        .is_some_and(|base| base == file)
                        && locations
                            .first()
                            .is_some_and(|loc| loc["local_file"] == file)
                })
        }
        _ if spec.function_local || f.local_file.is_some() => false,
        (None, None) => name.rsplit_once("::").map(|(r, _)| r) == Some(f.receiver.as_str()),
        (Some(parameter), Some(arg)) => {
            spec.guard.is_none()
                && !f.inline
                && parameter == &arg.name
                && super::arguments::ident(parameter)
                && arg.ty.strip_prefix("const ").unwrap_or(&arg.ty) == format!("{} &", f.receiver)
                && super::arguments::symbol(name, std::slice::from_ref(arg)).as_deref()
                    == Some(f.symbol.as_str())
        }
        _ => false,
    };
    if spec.union_address != f.anonymous_union.is_some()
        || f.anonymous_union.as_ref().is_some_and(|name| {
            f.inline
                || f.parameter.is_some()
                || f.local_file.is_some()
                || !name.starts_with(&format!("{}::(anonymous at ", f.receiver))
                || !name.ends_with(')')
        })
        || f.name != spec.reference
        || f.referent.is_empty()
        || !owner_matches
        || !align.is_power_of_two()
        || !a.align.is_power_of_two()
        || a.align as u64 > align
        || !(a.offset as usize).is_multiple_of(a.align)
        || a.size == 0
        || u64::from(a.offset)
            .checked_add(a.size as u64)
            .is_none_or(|end| end > span)
        || span > record["size"].as_u64().ok_or("missing receiver extent")?
        || (!guarded && *body != json!(a.body(&f.symbol)?))
        || locations.len() != 1
        || locations[0]["symbol"] != f.symbol
        || locations[0]["size"] != body["code"].as_str().ok_or("missing instructions")?.len() / 2
    {
        return Err("mismatched direct reference binding".into());
    }
    Ok(a.offset)
}

pub(super) fn project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let displacement = offset(if bridge { &input["binding"] } else { input })?;
    let (module, name, mut code) = if bridge {
        (
            "reference_bridge",
            "address",
            format!(
                "
pub address : (args frame : ℕ → ℕ) →
    let m = put (put frame 4 ((args 0 + {displacement}) % 18446744073709551616)) 0 0 in
    run (finish 1 (cell (literal 4)) (literal 0)) args m ≡
    run (finish 1 (add 18446744073709551616 (input 0) (literal {displacement})) (literal 0)) args m
address args frame = refl
"
            ),
        )
    } else {
        (
            "reference_source",
            "field",
            "
pub field : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 (cell (literal 4)) (literal 0)) args m ≡
    put (put (put m 0 1) 1 (m 4)) 3 0
field args frame = refl
"
            .to_owned(),
        )
    };
    let mut p = AnTTProjectInput::new(module);
    p.show_theorem(format!("{module}.{name}"));
    if bridge {
        super::receiver::bridge(&input["binding"], &mut p, &mut code, module);
    }
    p.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(p)
}
