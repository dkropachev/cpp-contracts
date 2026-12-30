use super::{receiver, AnTTProjectInput, Result};
use crate::decision::reverse;
use contracts_exec::scalar_projection::network::{validate, Conversion};
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

pub(super) const ASSUMPTIONS: [&str; 3] = [
    "The immutable System V x86-64 executable enters this wrapper with the unsigned argument in EDI. Only the declared width is observed.",
    "At the call, the loader has resolved the checked jump slot to the named C function. The call follows the System V ABI, preserves the caller frame and returns normally. Its return bytes appear in reverse order in the low part of EAX.",
    "The return address is valid. Private stack space covers the 32 bytes below entry RSP and all further stack needed by the callee. Rattle checks the reflected byte index for each in-range position.",
];

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Spec {
    pub target_id: String,
    pub translation_unit: String,
    byte_reverse: u8,
    callee: String,
}

pub(super) fn premises() -> Value {
    json!([
        reverse::PLATFORM,
        reverse::NETWORK,
        ASSUMPTIONS[0],
        ASSUMPTIONS[1],
        ASSUMPTIONS[2]
    ])
}

impl Spec {
    fn symbol(&self, name: &str) -> Option<String> {
        let suffix = match self.byte_reverse {
            16 => "Et",
            32 => "Ej",
            _ => return None,
        };
        let mut symbol = String::from("_ZN");
        for part in name.split("::") {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return None;
            }
            symbol.push_str(&format!("{}{part}", part.len()));
        }
        Some(symbol + suffix)
    }
    pub(super) fn definition(
        &self,
        t: &TargetBlock,
        path: &Path,
        roots: &[Value],
    ) -> Option<Conversion> {
        let symbol = self.symbol(&t.qualified_name)?;
        let mut defs = roots
            .iter()
            .filter(|n| n["kind"] == "FunctionDecl" && n["mangledName"] == symbol);
        let f = defs.next()?;
        if defs.next().is_some()
            || f["loc"]["file"] != path.to_str()?
            || f["name"] != t.qualified_name.rsplit("::").next()?
        {
            return None;
        }
        let rule = reverse::Rule {
            target_id: self.target_id.clone(),
            byte_reverse: self.byte_reverse,
        };
        rule.check_target(t, f)?;
        let callee = reverse::direct_call(f, self.byte_reverse)?;
        if self.callee != callee {
            return None;
        }
        Some(Conversion {
            symbol,
            bits: self.byte_reverse,
            parameter: t.stub.params.first()?.name.clone(),
            callee: callee.into(),
        })
    }
}

pub(super) fn top(b: &Value) -> Result<u8> {
    match b["specification"]["byte_reverse"].as_u64() {
        Some(16) => Ok(1),
        Some(32) => Ok(3),
        _ => Err("unsupported network word width".into()),
    }
}

pub(super) fn project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let b = if bridge { &input["binding"] } else { input };
    let spec: Spec = serde_json::from_value(b["specification"].clone())?;
    let f: Conversion = serde_json::from_value(b["backend"]["projection"].clone())?;
    validate(&b["backend"])?;
    if spec
        .symbol(b["name"].as_str().ok_or("missing network wrapper")?)
        .as_ref()
        != Some(&f.symbol)
        || f.bits != spec.byte_reverse
        || f.callee != spec.callee
        || b["translation_unit"] != spec.translation_unit
        || b["premises"] != premises()
        || !receiver::sanitized(b)?
    {
        return Err("inconsistent network wrapper binding".into());
    }
    let last = usize::from(top(b)?);
    let lanes: Vec<usize> = (0..=last).rev().collect();
    if !bridge {
        return Ok(reverse::project(input, &lanes)?);
    }
    let mut project = AnTTProjectInput::new("network_bridge");
    // Slots 0 and 1 are the return PC and saved RBP. Slot 2 is the
    // 16- or 32-bit spill. Slot 3 is the nested call's return PC.
    let mut code = String::from(
        "
abbrev pub saved : (ℕ → ℕ) → ℕ → ℕ → ℕ → (ℕ → ℕ)
saved frame base arg next = put (put (put frame 1 base) 2 arg) 3 next
",
    );
    for (name, slot, want) in [
        ("argument", 2, "arg"),
        ("continuation", 3, "next"),
        ("restore_base", 1, "base"),
        ("return_address", 0, "frame 0"),
    ] {
        code.push_str(&format!(
            "
pub {name} : (frame : ℕ → ℕ) (base arg next : ℕ) → saved frame base arg next {slot} ≡ {want}
{name} frame base arg next = refl
"
        ));
        project.show_theorem(format!("network_bridge.{name}"));
    }
    for (i, j) in lanes.iter().enumerate() {
        code.push_str(&format!(
            "
pub index_{i} : (octets : ℕ → ℕ) → octets ({last} - {i}) ≡ octets {j}
index_{i} octets = refl
"
        ));
        project.show_theorem(format!("network_bridge.index_{i}"));
    }
    project.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(project)
}
