//! Compose checked, closed-state transitions with a constructive response
//! theorem. A service is an environmental assumption, never source evidence.
use super::*;
use crate::protocol::{check_model_controls, Protocol, Provider};
use contracts_antt::{AnTTProjectInput, DualKernelVerdict};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Response {
    finite_copies: String,
    matching_release: String,
    eventual: String,
    protocol: String,
    claim: String,
}

impl Response {
    pub(super) fn validate(
        &self,
        root: &Path,
        inputs: &mut CompilationInputs,
        model: &Model,
        e: &Expectation,
        i: &Implementation,
    ) -> Result<(), ScalarError> {
        let Binding::Transition {
            variables,
            fairness,
            ..
        } = &e.binding
        else {
            return Err("missing temporal transition".to_string().into());
        };
        let env = contracts_sidecar::expectations::transition_env(e)?;
        for name in fairness.iter().chain([&e.property]) {
            let expr = parse_contract_expr(name, ClausePhase::Ensures, &env)
                .map_err(|err| err.to_string())?;
            if lower_transition(&expr)? != variable(name) {
                return Err(ScalarError::Unsupported(
                    "response names must be Boolean variables".into(),
                ));
            }
        }
        let services = BTreeSet::from([self.finite_copies.clone(), self.matching_release.clone()]);
        let mut expected = BTreeMap::from([
            ("count".to_owned(), Sort::Integer),
            ("closed".into(), Sort::Bool),
            (self.eventual.clone(), Sort::Bool),
        ]);
        expected.extend(services.iter().map(|s| (s.clone(), Sort::Bool)));
        if expected.len() != 5
            || &expected != variables
            || services != fairness.iter().cloned().collect()
            || e.trigger != "closed"
            || e.property != self.eventual
            || !e.assumptions.iter().all(|p| p == "count >= 0")
            || !e.evidence.contains(&self.protocol)
            || !self.protocol.ends_with(".json")
            || !i.methods.keys().eq(model.operations.keys())
            || !model
                .operations
                .values()
                .any(|op| op.role == Role::Seal && op.method == model.seal)
            || !model.operations.values().any(|op| op.role == Role::Retain)
            || !model
                .operations
                .values()
                .any(|op| matches!(op.role, Role::Release | Role::Decrement))
        {
            return Err(ScalarError::Unsupported(
                "incomplete response scope, observation or fairness".into(),
            ));
        }
        let path = strict_contained_path(root, &self.protocol).map_err(|err| err.to_string())?;
        let data = read_regular_to_string(&path).map_err(|err| err.to_string())?;
        inputs.record(&path, &contracts_schema::sha256_bytes(data.as_bytes()))?;
        let protocol: Protocol = serde_json::from_str(&data).map_err(|err| err.to_string())?;
        let controls = check_model_controls(&protocol).map_err(|err| err.to_string())?;
        let challenged = |name: &String| {
            let mut retained = services.clone();
            retained.remove(name);
            protocol.services.iter().any(|s| {
                s.name == *name
                    && matches!(&s.provider, Provider::Environment { assumption } if !assumption.trim().is_empty())
            }) && controls.omissions.iter().any(|o| {
                o.response == self.claim && o.omitted_service == *name
                    && o.outcome == "model-counterexample" && o.retained_services == retained
            })
        };
        if !controls.challenges_fairness(fairness)
            || controls
                .baseline
                .claims
                .get(&self.claim)
                .is_none_or(|c| c.assumptions != services)
            || !services.iter().all(challenged)
        {
            return Err(ScalarError::Unsupported(
                "response needs separate counterexamples for both services".into(),
            ));
        }
        Ok(())
    }

    // The theorem starts just after sealing. The seal step establishes its
    // base. Every later operation preserves closure and zero-count readiness.
    // Only copies may increase the rank. Every matching release decreases it.
    pub(super) fn step(e: &Expectation, role: Role) -> Expectation {
        let mut step = e.clone();
        let Binding::Transition {
            variables,
            fairness,
            ..
        } = &mut step.binding
        else {
            unreachable!()
        };
        fairness.clear();
        *variables = BTreeMap::from([
            ("count".into(), Sort::Integer),
            ("next_count".into(), Sort::Integer),
            ("closed".into(), Sort::Bool),
            ("next_closed".into(), Sort::Bool),
            ("ready".into(), Sort::Bool),
            ("matching".into(), Sort::Bool),
            ("closing".into(), Sort::Bool),
        ]);
        step.trigger = "closing || closed".into();
        step.property = "next_closed && (next_count != 0 || ready)".into();
        if role != Role::Retain {
            step.property.push_str(" && next_count <= count");
        }
        if matches!(role, Role::Release | Role::Decrement) {
            step.property
                .push_str(" && (!matching || next_count < count)");
        }
        step
    }

    pub(super) fn prove(
        &self,
        digest: &str,
        kernel: &Value,
        steps: &BTreeMap<String, Expectation>,
    ) -> Result<Value, ScalarError> {
        let binding =
            canonical_json_sha256(&(self, digest, kernel, steps)).map_err(|err| err.to_string())?;
        let receipt = Self::check_kernel(&binding, &["segment", "bound", "response"])?;
        Ok(json!({"binding":binding,"services":self,"steps":steps,"kernel":receipt}))
    }

    pub(super) fn refute(
        &self,
        digest: &str,
        conditions: &[VcResult],
    ) -> Result<Value, ScalarError> {
        let binding =
            canonical_json_sha256(&(self, digest, conditions)).map_err(|err| err.to_string())?;
        let receipt = Self::check_kernel(&binding, &["stalled"])?;
        Ok(json!({"binding":binding,"services":self,"cycle":"idle","kernel":receipt}))
    }

    fn check_kernel(binding: &str, theorems: &[&str]) -> Result<Value, ScalarError> {
        let mut project = AnTTProjectInput::new("progress");
        let source = format!(
            "-- Checked transition binding SHA-256: {binding}\n{}",
            include_str!("Progress.antt")
        );
        let digest = contracts_schema::sha256_bytes(source.as_bytes());
        project.add_file("src/Lib.antt", source);
        for theorem in theorems {
            project.show_theorem(format!("progress.{theorem}"));
        }
        let receipt = AnTTRunner::discover()
            .map_err(|err| err.to_string())?
            .verify_project(&project)
            .map_err(|err| err.to_string())?;
        receipt.verify_integrity().map_err(|err| err.to_string())?;
        if receipt.verdict != DualKernelVerdict::Passed
            || receipt.dual_kernel.shown_theorems != project.shown_theorems
            || receipt.input_digests.get("src/Lib.antt") != Some(&digest)
        {
            return Err("response theorem mismatch".to_string().into());
        }
        Ok(json!(receipt))
    }
}
