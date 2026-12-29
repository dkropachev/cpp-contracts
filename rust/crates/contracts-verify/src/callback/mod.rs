//! Conditional safety of intrusive one-shot callbacks and a caller's loop
//! iteration. No liveness claim is inferred from invocation or detachment.
mod clang;
use crate::{decision::probe::Probe, VerifyError};
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_schema::{read_regular_bytes, sha256_bytes, strict_contained_path, AnnotationStatus};
use contracts_sidecar::{SidecarFile, TargetBlock};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::process::Command;

type Result<T> = std::result::Result<T, VerifyError>;
fn invalid(reason: &str) -> VerifyError {
    VerifyError::IntegrityViolation(reason.into())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    callee: String,
    caller: String,
    detach: String,
    guard: String,
    callback: String,
}

// Cells 4, 5 and 6 are linked, delivered and the dispatch event. Set the
// event before transferring control. There is no receiver read afterwards.
fn project(binding: &Value) -> Result<AnTTProjectInput> {
    let mut p = AnTTProjectInput::new("callback");
    let mut text = String::from(
        r#"
abbrev pub notify : Code
notify = sequence (write (literal 4) (literal 0))
  (branch (cell (literal 5))
    (write (literal 5) (literal 1))
    (sequence (write (literal 5) (literal 1))
              (write (literal 6) (literal 1))))
"#,
    );
    for previous in [0, 1] {
        let expected = if previous == 0 {
            "put (put (put m 4 0) 5 1) 6 1"
        } else {
            "put (put m 4 0) 5 1"
        };
        text.push_str(&format!(
            r#"
pub step_{previous} : (args frame : ℕ → ℕ) →
    let m = put (put (put frame 0 0) 5 {previous}) 6 0 in
    run notify args m ≡ {expected}
step_{previous} args frame = refl

pub iteration_{previous} : (args frame : ℕ → ℕ) →
    let m = put (put (put (put frame 0 0) 4 1) 5 {previous}) 6 0 in
    let next = run (invoke notify 7) args m in
    next ≡ put ({expected}) 7 0
iteration_{previous} args frame = refl
"#
        ));
        p.show_theorem(format!("callback.step_{previous}"));
        p.show_theorem(format!("callback.iteration_{previous}"));
    }
    text.push_str(
        r#"
pub reenter : (args frame : ℕ → ℕ) →
    let m = put (put (put frame 0 0) 5 0) 6 0 in
    let first = run notify args m in
    run notify args (put first 6 0) ≡ put (put (put first 6 0) 4 0) 5 1
reenter args frame = refl
"#,
    );
    p.show_theorem("callback.reenter".to_string());
    p.add_file("src/Lib.antt", crate::members::source_text(binding, &text)?);
    Ok(p)
}

pub fn verify(
    probe: &Probe<'_>,
    sidecars: &[SidecarFile],
    command: impl Fn() -> Command,
) -> Result<Value> {
    let path = strict_contained_path(probe.root, "contracts/callbacks.json")?;
    let bytes = read_regular_bytes(&path)?;
    let rule: Rule = serde_json::from_slice(&bytes)?;
    let find = |id: &str| -> Result<(&SidecarFile, &TargetBlock)> {
        let mut it = sidecars
            .iter()
            .flat_map(|s| s.target_blocks.iter().map(move |t| (s, t)))
            .filter(|(_, t)| {
                t.status == AnnotationStatus::Ready
                    && t.bind.id == id
                    && t.effective_profiles.iter().any(|p| p == probe.profile)
            });
        let pair = it
            .next()
            .ok_or_else(|| invalid("missing active callback target"))?;
        if it.next().is_some() {
            return Err(invalid("ambiguous callback target"));
        }
        Ok(pair)
    };
    let (sc, target) = find(&rule.callee)?;
    let (other, caller) = find(&rule.caller)?;
    if sc.relpath != other.relpath
        || caller.bind.owner.file != sc.source_relpath
        || rule.callee == rule.caller
    {
        return Err(invalid("expected distinct methods of the same header"));
    }
    let scope = caller
        .qualified_name
        .rsplit_once("::")
        .ok_or_else(|| invalid("missing containing type"))?
        .0;
    let result=probe.inspect(command,sc,target,scope,|header,ast,mut b|{
        clang::extract(header,ast,&rule,target,caller).ok_or_else(||invalid("unsupported callback body or drain iteration"))?;
        b["rules_sha256"]=json!(sha256_bytes(&bytes));
        b["rule"]=json!(rule);
        b["caller"]=json!({"target_id":caller.bind.id,"name":caller.qualified_name,"owner":caller.bind.owner,"block_sha256":caller.block_sha256});
        b["premises"]=json!([
            "A live registration on one executor retains its identity and initialized guard until destruction. No concurrent mutation, replacement or relinking.",
            "The named detach operation unlinks the receiver without dispatch. The standard boolean exchange stores true and returns the previous value.",
            "A nonempty list has a live front element. Its direct invocation uses the same event argument. This claim begins at the loop guard.",
            "The callable accepts that argument, permits reentry and may destroy the registration. No assumption that the callback returns."
        ]);
        let program=project(&b)?;
        let receipt=AnTTRunner::discover()?.verify_project(&program)?;
        receipt.verify_integrity()?;
        if receipt.verdict!=DualKernelVerdict::Passed || receipt.allow_axioms_used || receipt.allow_holes_used
            || receipt.dual_kernel.shown_theorems!=program.shown_theorems || receipt.dual_kernel.axioms_none_count!=program.shown_theorems.len(){
            return Err(invalid(&format!("callback proof rejected: {:?}",receipt.elaboration)));
        }
        Ok(json!({"binding":b,"antt_receipt":receipt,"status":"conditional","executable_outcome":"unproved",
            "scope":"dispatch-and-loop-iteration","progress_proved":false,"whole_project_complete":false}))
    })?;
    if bytes != read_regular_bytes(&path)? {
        return Err(invalid("callback rule changed"));
    }
    Ok(result)
}
