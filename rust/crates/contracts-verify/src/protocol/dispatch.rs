//! Check a caller's contract against every modeled dispatch choice.
//! Provider names refer to responses checked on this same transition system.
use super::*;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dispatch {
    pub name: String,
    pub at: States,
    pub implementations: BTreeMap<String, String>,
    pub exits: States,
    #[serde(default)]
    pub forbidden: States,
    pub deadline: Option<u64>,
}

pub(super) struct Response<'a> {
    pub trigger: &'a States,
    pub target: &'a States,
    pub forbidden: &'a States,
}

impl System {
    pub(super) fn dispatch(
        &self,
        site: &Dispatch,
        responses: &BTreeMap<&str, Response>,
        checked: &BTreeMap<String, Finding>,
    ) -> Result<Finding> {
        require(
            !site.at.is_empty() && !site.exits.is_empty() && !site.implementations.is_empty(),
            "dispatch needs sites, implementations and exits",
        )?;
        self.check_states(&site.at)?;
        self.check_states(&site.exits)?;
        self.check_forbidden(&site.forbidden)?;
        require(
            site.exits.is_disjoint(&site.forbidden)
                && site.at.is_disjoint(&site.forbidden)
                && site.at.is_disjoint(&self.model.terminal_states),
            "invalid dispatch states",
        )?;
        let mut seen = Names::new();
        let mut result = Finding::checked();
        let mut maximum = 0;
        for state in &site.at {
            for edge in &self.graph[state] {
                let Some(name) = site.implementations.get(&edge.event) else {
                    return Ok(Finding::unsupported(format!(
                        "unresolved callback {}",
                        edge.event
                    )));
                };
                seen.insert(edge.event.clone());
                let Some(response) = responses.get(name.as_str()) else {
                    return Err(VerifyError::Temporal(format!(
                        "unknown callback response {name}"
                    )));
                };
                let check = &checked[name];
                if !check.passed()
                    || !response.trigger.contains(&edge.to)
                    || !response.target.is_subset(&site.exits)
                    || !site.forbidden.is_subset(response.forbidden)
                {
                    return Ok(Finding::unsupported(format!(
                        "callback {name} does not establish required entry, exits or effects"
                    )));
                }
                result.assumptions.extend(check.assumptions.iter().cloned());
                if let Some(limit) = site.deadline {
                    let (Some(cost), Some(bound)) = (
                        self.costs.get(&(edge.from, edge.event.clone(), edge.to)),
                        check.maximum_cost,
                    ) else {
                        return Ok(Finding::unsupported(format!(
                            "callback {name} lacks dispatch or execution bound"
                        )));
                    };
                    let Some(total) = cost.checked_add(bound) else {
                        return Ok(Finding::violation("dispatch cost overflows deadline"));
                    };
                    maximum = maximum.max(total);
                    if maximum > limit {
                        return Ok(Finding::unsupported(format!(
                            "callback {name} bound including dispatch exceeds {limit}"
                        )));
                    }
                }
            }
        }
        require(
            seen.len() == site.implementations.len(),
            "unreachable callback choice",
        )?;
        result.maximum_cost = site.deadline.map(|_| maximum);
        Ok(result)
    }
}
