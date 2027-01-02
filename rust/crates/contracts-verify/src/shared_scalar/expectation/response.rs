//! A synchronous transition consumes two Boolean arguments. The returned
//! state feeds the next call. Fairness is a reviewed external premise.
use super::*;
use contracts_schema::expectations::RustResponse;

pub(super) fn validate(
    unit: &SharedVerificationUnit,
    e: &Expectation,
    response: &RustResponse,
    termination: Option<&str>,
) -> Result<(), String> {
    if unit.parameters.len() != 2
        || response.state == response.recurring
        || !unit.parameters.iter().all(|p| {
            matches!(p.ty, SharedType::Bool { .. })
                && (p.name == response.state || p.name == response.recurring)
        })
        || !matches!(unit.return_type, SharedType::Bool { .. })
        || e.trigger != "true"
        || !e.assumptions.is_empty()
        || !e.exclusions.is_empty()
        || !unit.contract.requires.is_empty()
        || !termination.is_some_and(contracts_schema::is_valid_sha256_hex)
    {
        return Err(format!(
            "{} needs a total Boolean transition, exact state and service inputs and separate MIR termination evidence",
            unit.id
        ));
    }
    Ok(())
}

pub(super) fn prove(
    project: &mut AnTTProjectInput,
    unit: &SharedVerificationUnit,
    response: &RustResponse,
    key: &str,
    termination: Option<&str>,
) -> Result<Value, String> {
    let args = |state: &str, service: &str| {
        if unit.parameters[0].name == response.state {
            format!("{state} {service}")
        } else {
            format!("{service} {state}")
        }
    };
    let goal = u8::from(response.goal);
    let pending = 1 - goal;
    let requested = args(&pending.to_string(), "1");
    let omitted = args(&pending.to_string(), "0");
    let call = args("state", "signal");
    let step = args("(states t)", "(signals t)");
    let file = project
        .files
        .get_mut("src/Lib.antt")
        .ok_or("missing scalar program")?;
    let insert = file.find('\n').ok_or("missing module declaration")? + 1;
    file.insert_str(
        insert,
        "from Prim.Native.Nat use suc\nfrom std.Path use ◌∙◌\n",
    );
    file.push_str(&format!(
        "
pub delivered_{key} : (state signal : ℕ) → state < 2 → signal < 2 →
    signal ≡ 1 → source {call} ≡ {goal}
delivered_{key} state signal hs hi served = grind

pub response_{key} : (states signals : ℕ → ℕ) →
    ((t : ℕ) → states t < 2) → ((t : ℕ) → signals t < 2) →
    ((t : ℕ) → states (suc t) ≡ source {step}) →
    ((t : ℕ) → (d : ℕ) × (signals (t + d) ≡ 1)) →
    (t : ℕ) → (d : ℕ) × (states (suc (t + d)) ≡ {goal})
response_{key} states signals hs hi step fair t =
    let service = fair t in
    let u = t + service.0 in
    (service.0, step u ∙ delivered_{key} (states u) (signals u) (hs u) (hi u) service.1)

pub omitted_{key} : source {omitted} ≡ {pending}
omitted_{key} = refl

pub missed_{key} : (source {requested} ≡ {goal}) × (required {requested} {pending} ≡ false)
missed_{key} = (refl, refl)
"
    ));
    for role in ["delivered", "response", "omitted", "missed"] {
        project.show_theorem(format!("obligations.{role}_{key}"));
    }
    let receipt = check(project)?;
    Ok(json!({
        "state":response.state,"goal":response.goal,"recurring":response.recurring,
        "termination_receipt_sha256":termination, "receipt":receipt,
        "without_service":{"state":pending,"signal":0,"next":pending},
        "missing_transition":{"state":pending,"signal":1,"next":pending,"detected":true}
    }))
}
