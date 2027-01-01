//! Only a checked baseline authorizes a fresh source mutation proof.
use super::*;
use machine::resource::{Campaign, Model};
use mutations::{Edit, Outcome, OPERATOR_VERSION};
use sources::Record;

pub struct ReceiverAssessment {
    pub receipt: Value,
    pub passed: bool,
    pub required: usize,
    pub detected: usize,
    pub skipped: bool,
}

impl Record {
    /// An explicit mutation run also compiles unsupported candidates for
    /// diagnostics. A release scan needs only their locations and gaps.
    pub fn assess_receiver(
        &mut self,
        inputs: &mut CompilationInputs,
        root: &Path,
        e: &Expectation,
        profile: &str,
        flags: &[String],
        campaign: Option<ReceiverCampaign>,
    ) -> Result<ReceiverAssessment, ScalarError> {
        let Binding::Transition {
            implementation: Some(binding),
            ..
        } = &e.binding
        else {
            return Err(ScalarError::Invalid("missing receiver binding".into()));
        };
        self.check_baseline(profile, flags)?;
        let mut receipt = self.evidence(binding).map_err(ScalarError::Unsupported)?;
        let model = Model::load(root, inputs, e, binding)?;
        let mut pool = Campaign::default();
        let baseline = match &model {
            Some(m) => m
                .verify(self, e, None, &mut pool)
                .map(|(_, receipt)| receipt),
            None => self.receiver_proof(e),
        };
        let mut safety = match baseline {
            Ok(receipt) => receipt,
            Err(ScalarError::Invalid(reason)) => return Err(ScalarError::Invalid(reason)),
            Err(err) => json!({"passed":false,"gaps":[err.to_string()]}),
        };
        let passed = safety["passed"] == true;
        if let Some(progress) = safety
            .as_object_mut()
            .and_then(|obj| obj.remove("progress"))
        {
            receipt["progress"] = progress;
        }
        receipt["safety"] = safety;
        let mut assessment = ReceiverAssessment {
            receipt,
            passed,
            required: 0,
            detected: 0,
            skipped: false,
        };
        let Some(campaign) = campaign else {
            return Ok(assessment);
        };
        let compile = passed || campaign == ReceiverCampaign::Diagnostics;
        if compile {
            self.compile_sites(inputs, root, binding, profile, flags)?;
        }
        let mut skipped = BTreeSet::new();
        let mut observations = vec![];
        for (op, method) in &binding.methods {
            let sites = self.sites(method)?;
            if sites.edits.is_empty() {
                skipped.insert(format!("{op} has no supported sites"));
            }
            skipped.extend(sites.skipped.into_iter().map(|s| format!("{op} {s}")));
            for edit in sites.edits {
                let id = contracts_schema::canonical_json_sha256(&(
                    OPERATOR_VERSION,
                    e,
                    profile,
                    &self.inputs,
                    &self.source_sha256,
                    op,
                    &edit,
                ))
                .map_err(|err| err.to_string())?;
                let mut observation = json!(edit);
                observation["id"] = json!(id);
                observation["operation"] = json!(op);
                let (outcome, reason) = self.evaluate_edit(
                    e,
                    method,
                    &edit,
                    model.as_ref().map(|m| (m, &mut pool)),
                    &mut observation,
                    (compile, passed),
                )?;
                observation["outcome"] = json!(outcome);
                observation["reason"] = json!(reason);
                assessment.required += usize::from(outcome != Outcome::Equivalent);
                assessment.detected += usize::from(outcome == Outcome::Detected);
                observations.push(observation);
            }
        }
        assessment.skipped = observations.is_empty() || !skipped.is_empty();
        assessment.receipt["operator_version"] = json!(OPERATOR_VERSION);
        if let Some(receipt) = pool.finish(&observations)? {
            assessment.receipt["mutation_proof"] = receipt;
        }
        assessment.receipt["mutations"] = Value::Array(observations);
        assessment.receipt["skipped"] = json!(skipped);
        Ok(assessment)
    }

    fn evaluate_edit(
        &self,
        e: &Expectation,
        method: &Method,
        edit: &Edit,
        model: Option<(&Model, &mut Campaign)>,
        observation: &mut Value,
        (compile, passed): (bool, bool),
    ) -> Result<(Outcome, String), ScalarError> {
        if compile {
            let compiled = self
                .compiled
                .get(&(method.symbol.clone(), edit.clone()))
                .ok_or_else(|| ScalarError::Invalid("missing compiled mutation".into()))?;
            observation["evidence"] = compiled.clone();
            if compiled["compiled"] != true {
                let outcome = if compiled["compiled"] == false {
                    Outcome::Invalid
                } else {
                    Outcome::Inconclusive
                };
                return Ok((
                    outcome,
                    compiled["reason"]
                        .as_str()
                        .ok_or_else(|| ScalarError::Invalid("missing compiler diagnostic".into()))?
                        .into(),
                ));
            }
        }
        if !passed {
            return Ok((
                Outcome::Unsupported,
                "transition baseline lacks a checked implementation proof".into(),
            ));
        }
        let result = match model {
            Some((m, pool)) => {
                m.verify(self, e, Some((method, edit)), pool)
                    .and_then(|(outcome, evidence)| {
                        outcome
                            .map(|o| (o, evidence))
                            .ok_or_else(|| ScalarError::Invalid("missing resource outcome".into()))
                    })
            }
            None => self.receiver_mutant(e, method, edit),
        };
        match result {
            Ok((outcome, evidence)) => {
                observation["evidence"]["result"] = evidence;
                let reason = match outcome {
                    Outcome::Detected => "checked reachable transition violation",
                    Outcome::Equivalent => {
                        "checked equal returns and state across reachable operations"
                    }
                    _ => "property satisfied despite a changed reachable observation",
                };
                Ok((outcome, reason.into()))
            }
            Err(ScalarError::Unsupported(reason)) => Ok((Outcome::Unsupported, reason)),
            Err(ScalarError::Failed(reason)) => Ok((Outcome::Inconclusive, reason)),
            Err(err) => Err(err),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReceiverCampaign {
    Diagnostics,
    Release,
}
