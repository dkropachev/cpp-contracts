//! Independent evidence for safety and response properties of a finite model.
//! The reachable set is an inductive invariant. Fairness is checked separately.
use super::*;

#[derive(Debug, Serialize)]
pub struct ModelControls {
    pub baseline: Report,
    pub initial: StateId,
    pub reachable: BTreeSet<StateId>,
    pub edges: Vec<Transition>,
    pub omissions: Vec<Omission>,
}

#[derive(Debug, Serialize)]
pub struct Omission {
    pub response: String,
    pub omitted_service: String,
    pub retained_services: BTreeSet<String>,
    pub outcome: &'static str,
    pub finding: Finding,
}

/// Reuse the same verified graph for every intervention. Remove one service
/// from one response at a time, retaining the other claims and their premises.
pub fn check_model_controls(spec: &Protocol) -> Result<ModelControls> {
    let baseline = check_protocol(spec)?;
    let sys = System::new(spec)?;
    let initial = sys.model.initial;
    let reachable: BTreeSet<_> = sys.graph.keys().copied().collect();
    require(reachable.contains(&initial), "initial state is absent")?;
    let edges: Vec<_> = sys.graph.values().flatten().cloned().collect();
    require(
        edges
            .iter()
            .all(|edge| reachable.contains(&edge.from) && reachable.contains(&edge.to)),
        "transition leaves the reachable set",
    )?;
    let mut omissions = vec![];
    if baseline.passed {
        for claim in &spec.claims {
            let Claim::Response {
                name,
                trigger,
                target,
                services,
                rank,
                deadline,
                forbidden,
            } = claim
            else {
                continue;
            };
            for omitted in services {
                let mut retained = services.clone();
                retained.remove(omitted);
                let finding = compose(&baseline.services, &retained, || {
                    sys.response(
                        trigger,
                        target,
                        &retained,
                        rank.as_deref(),
                        *deadline,
                        forbidden,
                    )
                })?;
                let outcome = if finding.outcome == ProofStatus::Violated
                    && finding.traces.iter().any(|trace| !trace.is_empty())
                {
                    "model-counterexample"
                } else if finding.passed() {
                    "survived"
                } else {
                    "inconclusive"
                };
                omissions.push(Omission {
                    response: name.clone(),
                    omitted_service: omitted.clone(),
                    retained_services: retained,
                    outcome,
                    finding,
                });
            }
        }
    }
    Ok(ModelControls {
        baseline,
        initial,
        reachable,
        edges,
        omissions,
    })
}
