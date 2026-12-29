//! The source observation is nullness. The bridge checks both the
//! zero-extended address and its conversion to the source observation.
use super::{AnTTProjectInput, Result};
use contracts_exec::scalar_projection::pointer::{Method, Returned};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Spec {
    pub target_id: String,
    pub pointer_return: Returned,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_unit: Option<String>,
}

pub(super) fn address(b: &Value) -> Result<u32> {
    let spec: Spec = serde_json::from_value(b["specification"].clone())?;
    let backend = &b["backend"];
    let method: Method = serde_json::from_value(backend["projection"].clone())?;
    let address: u32 = serde_json::from_value(backend["returned_address"].clone())?;
    let body = method.body(address)?;
    let locs = backend["linked_image"]["locations"]
        .as_array()
        .ok_or("missing pointer symbol")?;
    let data = &backend["literal"];
    let valid = match &spec.pointer_return {
        Returned::Null => data.is_null(),
        Returned::Literal(text) => {
            data["text"] == *text
                && data["address"] == address
                && data["file_offset"].is_u64()
                && data["segment"].is_u64()
                && data["section"].is_string()
                && data["addend"].is_u64()
                && text.len() <= 4096
                && !text.contains('\0')
        }
    };
    let guarded = super::receiver::guarded(b)?;
    if !valid
        || spec.pointer_return != method.value
        || b["name"]
            .as_str()
            .and_then(|s| s.rsplit_once("::"))
            .map(|x| x.0)
            != Some(method.receiver.as_str())
        || (!guarded
            && (backend["body"] != json!(body)
                || locs.len() != 1
                || locs[0]["symbol"] != method.symbol
                || locs[0]["size"] != body.code.len() / 2
                || locs[0]["calls"] != json!({})))
    {
        return Err("inconsistent pointer return".into());
    }
    Ok(address)
}

pub(super) fn project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let b = if bridge { &input["binding"] } else { input };
    let addr = address(b)?;
    let present = u8::from(b["specification"]["pointer_return"] != "null");
    // Optimized returns and Debug null returns clear the upper half
    // through EAX. The Debug MOVABS rule checks all 64 bits and
    // requires the immediate to fit the same 32-bit address model.
    let word = format!("convert 4294967296 (literal {addr})");
    let (module, expr) = if bridge {
        ("pointer_bridge", format!("nonzero ({word})"))
    } else {
        ("pointer_source", format!("literal {present}"))
    };
    let mut project = AnTTProjectInput::new(module);
    let mut code = format!(
        "
pub present : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 ({expr}) (literal 0)) args m ≡
    put (put (put m 0 1) 1 {present}) 3 0
present args frame = refl
"
    );
    project.show_theorem(format!("{module}.present"));
    if bridge {
        code.push_str(&format!(
            "
pub address : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 ({word}) (literal 0)) args m ≡
    put (put (put m 0 1) 1 {addr}) 3 0
address args frame = refl
"
        ));
        project.show_theorem("pointer_bridge.address".to_owned());
        super::receiver::bridge(b, &mut project, &mut code, module);
    }
    project.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(project)
}
