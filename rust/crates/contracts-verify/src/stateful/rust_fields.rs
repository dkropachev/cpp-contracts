//! Check just the post-state equalities observed by the MIR extractor.
//! Whole returned values and projections have separate symbolic locations.
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Transfer {
    lhs: String,
    rhs: String,
    destination: Vec<usize>,
    origin: Vec<usize>,
}

pub(super) fn verify<E: AnTTExecutor>(
    facts: &[Value],
    clauses: &[(String, String)],
    engine: &VerificationEngine<E>,
) -> Result<OpaqueFieldFrameResult, VerifyError> {
    let rejected = |why: String| OpaqueFieldFrameResult {
        proof_status: ProofStatus::Violated,
        theorem_name: None,
        antt_receipt: None,
        diagnostic: why,
    };
    let mut slots = BTreeMap::new();
    let mut locations = BTreeMap::new();
    let mut outputs = BTreeSet::new();
    let mut writes = "old".to_string();
    for fact in facts {
        let t = Transfer::deserialize(fact).map_err(|e| VerifyError::RustMir(e.to_string()))?;
        if t.destination.first() != Some(&0)
            || !t.origin.first().is_some_and(|&n| n > 0)
            || t.lhs.split('.').next() != Some("result")
            || !outputs.insert(t.destination.clone())
        {
            return Err(VerifyError::RustMir("invalid return transfer".into()));
        }
        for (name, key) in [(&t.lhs, &t.destination), (&t.rhs, &t.origin)] {
            if name.split('.').count() != key.len() || name.split('.').any(str::is_empty) {
                return Err(VerifyError::RustMir("bad projection path".into()));
            }
            let next = slots.len();
            let index = *slots.entry(key.clone()).or_insert(next);
            if locations
                .insert(name.clone(), index)
                .is_some_and(|i| i != index)
            {
                return Err(VerifyError::RustMir("ambiguous projection".into()));
            }
        }
        let input = locations[&t.rhs];
        let output = locations[&t.lhs];
        writes = format!("(store {writes} {output} (old {input}))");
    }
    if slots.len() != locations.len() {
        return Err(VerifyError::RustMir("aliased projection names".into()));
    }
    let mut project = AnTTProjectInput::new("obligations");
    project.add_packaged_library_as("verification/Loans", "src/Loans.antt")?;
    let mut program = format!(
        "pub mod Loans\nfrom Prim.Native.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\nfrom obligations.Loans use store\n\n-- MIR locations {slots:?}\nabbrev pub outputs : (ℕ → ℕ) → ℕ → ℕ\noutputs old = {writes}\n"
    );
    let mut names = Vec::new();
    for (index, (a, b)) in clauses.iter().enumerate() {
        let (lhs, rhs) = if a.split('.').next() == Some("result") {
            (a, b)
        } else {
            (b, a)
        };
        let (Some(&out), Some(&input)) = (locations.get(lhs), locations.get(rhs)) else {
            return Ok(rejected(format!("no MIR transfer for {a} == {b}")));
        };
        if lhs.split('.').next() != Some("result") || rhs.split('.').next() == Some("result") {
            return Ok(rejected(
                "expected an output and a parameter projection".into(),
            ));
        }
        let name = format!("mir_field_transfer_{index}");
        program.push_str(&format!(
            "\npub {name} : (old : ℕ → ℕ) → outputs old {out} ≡ old {input}\n{name} old = refl\n"
        ));
        names.push(format!("obligations.{name}"));
    }
    project.add_file("src/Lib.antt", program);
    for name in &names {
        project.show_theorem(name.clone());
    }
    match engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            if receipt.dual_kernel.shown_theorems != names {
                return Err(VerifyError::IntegrityViolation(
                    "incomplete MIR field proof".into(),
                ));
            }
            Ok(OpaqueFieldFrameResult {
                proof_status: ProofStatus::Proved,
                theorem_name: None,
                antt_receipt: Some(receipt),
                diagnostic: format!(
                    "verified {} return equalities against {} compiler transfers",
                    names.len(),
                    facts.len()
                ),
            })
        }
        Ok(_) | Err(AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. }) => {
            Ok(rejected("return equality refuted by MIR transfers".into()))
        }
        Err(e) => Err(e.into()),
    }
}
