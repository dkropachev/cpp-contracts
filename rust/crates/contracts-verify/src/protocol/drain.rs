//! Termination of a closed multiset of work. A job runs the referenced
//! response and is replaced by a finite multiset at its first target.
//! Descending generation ranks imply a strict lexicographic decrease in
//! counts by generation, regardless of the initial finite multiplicities.
use super::*;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Job {
    pub name: String,
    pub response: String,
    pub outcomes: Vec<Replacement>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Replacement {
    pub state: StateId,
    pub children: BTreeMap<String, u64>,
}

pub(super) fn check(
    jobs: &[Job],
    responses: &BTreeMap<&str, &States>,
    claims: &BTreeMap<String, Finding>,
) -> Result<Finding> {
    require(!jobs.is_empty(), "empty worklist protocol")?;
    let mut pending = BTreeMap::new();
    let mut parents = BTreeMap::<_, Vec<_>>::new();
    let mut ready = Vec::new();
    let mut result = Finding::checked();
    for job in jobs {
        let targets = responses.get(job.response.as_str()).ok_or_else(|| {
            VerifyError::Temporal(format!("unknown job response {}", job.response))
        })?;
        let completion = &claims[&job.response];
        if !completion.passed() {
            return Ok(Finding::unsupported(format!(
                "unverified job response {}",
                job.response
            )));
        }
        result
            .assumptions
            .extend(completion.assumptions.iter().cloned());
        let mut seen = States::new();
        let mut dependencies = BTreeSet::new();
        for outcome in &job.outcomes {
            require(seen.insert(outcome.state), "duplicate work outcome")?;
            for (child, &count) in &outcome.children {
                require(count > 0, "zero child count")?;
                dependencies.insert(child);
            }
        }
        require(
            &seen == *targets,
            "work outcomes must cover exactly the response targets",
        )?;
        require(
            !job.name.trim().is_empty() && pending.insert(&job.name, dependencies.len()).is_none(),
            "invalid or duplicate job name",
        )?;
        if dependencies.is_empty() {
            ready.push(&job.name);
        }
        for child in dependencies {
            parents.entry(child).or_default().push(&job.name);
        }
    }
    require(
        parents.keys().all(|name| pending.contains_key(name)),
        "unknown child job",
    )?;
    // Each distinct dependency is visited once. A billion identical
    // children are represented by the same single edge as one child.
    while let Some(job) = ready.pop() {
        let rank = *result.generations.entry(job.clone()).or_default();
        for &parent in parents.get(job).into_iter().flatten() {
            let height = result.generations.entry(parent.clone()).or_default();
            *height = (*height).max(rank + 1);
            let count = pending.get_mut(parent).unwrap();
            *count -= 1;
            if *count == 0 {
                ready.push(parent);
            }
        }
    }
    if let Some((job, _)) = pending.iter().find(|(_, n)| **n > 0) {
        return Ok(Finding::unsupported(format!(
            "job {job} depends on a reproduction cycle"
        )));
    }
    result.diagnostic = Some("Requires eventual dispatch from a nonempty queue, no outside admissions and complete replacement rules.".into());
    Ok(result)
}
