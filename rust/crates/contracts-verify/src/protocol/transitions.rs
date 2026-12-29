//! Exact finite transition correspondence for language adapters.
use super::{require, Finding, Protocol, Result};
use std::collections::BTreeMap;

/// Reuse the same transition index across build profiles. Input codes are
/// dense, and several codes can produce the same observable event. This lets
/// an adapter expose hidden choices without changing the observer's alphabet.
pub struct TransitionDomain<'a> {
    spec: &'a Protocol,
    inputs: Vec<usize>,
    expected: BTreeMap<(usize, usize, usize), usize>,
}

impl<'a> TransitionDomain<'a> {
    /// Call check_protocol separately to validate the model and its claims.
    pub fn new(spec: &'a Protocol, events: &[String]) -> Result<Self> {
        require(
            !events.is_empty() && !spec.states.is_empty(),
            "empty transition domain",
        )?;
        require(
            spec.states.len().saturating_mul(events.len()) <= 100_000,
            "transition domain exceeds 100000 state/input pairs",
        )?;
        let mut ids = BTreeMap::new();
        let mut inputs = Vec::with_capacity(events.len());
        for event in events {
            require(
                !event.trim().is_empty() && event != "__terminal__",
                "invalid input event",
            )?;
            let id = ids.len();
            inputs.push(*ids.entry(event.as_str()).or_insert(id));
        }
        let mut expected = BTreeMap::new();
        for (i, step) in spec.transitions.iter().enumerate() {
            let id = ids.get(step.event.as_str()).ok_or_else(|| {
                crate::VerifyError::Temporal(format!("input codes omit event {}", step.event))
            })?;
            require(
                expected.insert((step.from.0, *id, step.to.0), i).is_none(),
                "duplicate transition",
            )?;
        }
        Ok(Self {
            spec,
            inputs,
            expected,
        })
    }

    /// None denotes a disabled input. Include all states, even terminals
    /// and unreachable states. Never infer correspondence from a sample.
    pub fn compare(
        &self,
        initial: u32,
        mut step: impl FnMut(u32, u32) -> std::result::Result<Option<u32>, String>,
    ) -> Finding {
        if self.spec.initial.0 != initial as usize {
            return Finding::violation(format!(
                "initial state {initial}, expected {}",
                self.spec.initial.0
            ));
        }
        let mut observed = vec![false; self.spec.transitions.len()];
        for state in 0..self.spec.states.len() {
            for (code, &event) in self.inputs.iter().enumerate() {
                match step(state as u32, code as u32) {
                    Ok(None) => (),
                    Ok(Some(to)) => {
                        let Some(&index) = self.expected.get(&(state, event, to as usize)) else {
                            return Finding::violation(format!(
                                "unexpected transition from {state} on input {code} to {to}"
                            ));
                        };
                        observed[index] = true;
                    }
                    Err(why) => {
                        return Finding::unsupported(format!("state {state}, input {code}: {why}"))
                    }
                }
            }
        }
        if let Some((i, step)) = self
            .spec
            .transitions
            .iter()
            .enumerate()
            .find(|(i, _)| !observed[*i])
        {
            return Finding::violation(format!(
                "missing transition {i} from {} on {} to {}",
                step.from.0, step.event, step.to.0
            ));
        }
        Finding::checked()
    }
}
