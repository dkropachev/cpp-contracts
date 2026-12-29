//! Match the full sanitized receiver guard independently of the
//! return operation. A Debug compilation can never use the leaf rule.
use super::{arguments, AnTTProjectInput, Result};
use contracts_exec::scalar_projection::receiver;
use serde_json::Value;

pub(super) fn sanitized(binding: &Value) -> Result<bool> {
    let args: Vec<String> = serde_json::from_value(binding["arguments"].clone())?;
    Ok(args.iter().any(|s| s.starts_with("-fsanitize=")))
}

pub(super) fn guarded(binding: &Value) -> Result<bool> {
    let b = &binding["backend"];
    let debug = sanitized(binding)?;
    if debug != b.get("receiver_guard").is_some() {
        return Err("missing or unexpected receiver guard".into());
    }
    if debug {
        let premise = if binding["specification"]["union_address"] == true {
            receiver::STORAGE_PREMISE
        } else {
            receiver::PREMISE
        };
        if !binding["premises"]
            .as_array()
            .is_some_and(|p| p.iter().any(|s| s == premise))
        {
            return Err("missing receiver premise".into());
        }
        receiver::validate(b)?;
    }
    Ok(debug)
}

pub(super) fn bridge(b: &Value, project: &mut AnTTProjectInput, text: &mut String, module: &str) {
    if b["backend"]["receiver_guard"].is_null() {
        return;
    }
    // SETNE and SETE normalize the non-null and alignment conditions to
    // bits. AND followed by TEST 1 reaches the continuation exactly when
    // both bits are set. No property of the handler is needed on this path.
    text.push_str(
        "
abbrev pub passes : Bool → Bool → Bool
passes nz aligned = truth (bit (nz && aligned))

pub branch_bits : (nz aligned : Bool) → passes nz aligned ≡ (nz && aligned)
branch_bits true true = refl
branch_bits true false = refl
branch_bits false true = refl
branch_bits false false = refl

pub receiver_guard : (address low : ℕ) →
    passes (truth address) (eqb low 0) ≡ (truth address && eqb low 0)
receiver_guard address low = branch_bits (truth address) (eqb low 0)
",
    );
    project.show_theorem(format!("{module}.receiver_guard"));
    // In addition to the incoming arguments, Clang spills one copy
    // of the receiver. Each slot is below the saved base pointer.
    let indices: &[usize] = if b["backend"]["projection"]["parameter"].is_object() {
        &[0, 1, 0]
    } else {
        &[0, 0]
    };
    let stores: Vec<_> = indices
        .iter()
        .enumerate()
        .map(|(i, &arg)| (i + 2, arg))
        .collect();
    arguments::stack_stores(project, text, &stores, module);
}
