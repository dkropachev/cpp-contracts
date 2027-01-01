//! Absolute limits are independent of changes relative to a baseline.
use super::*;
use contracts_gate::scorecard::rust::{Counts, Dimensions, RustProfile};
use serde::Deserialize;
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
enum Dimension {
    Safety,
    Functional,
    Progress,
    SpecificationAdequacy,
    ExecutablePreservation,
}

impl Dimension {
    fn counts(self, d: &Dimensions<Counts>) -> &Counts {
        match self {
            Self::Safety => &d.safety,
            Self::Functional => &d.functional,
            Self::Progress => &d.progress,
            Self::SpecificationAdequacy => &d.specification_adequacy,
            Self::ExecutablePreservation => &d.executable_preservation,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Limit {
    dimension: Dimension,
    min_coverage_percent: Option<u8>,
    max_outstanding: Option<usize>,
    max_conditional: Option<usize>,
}

pub(super) fn load(path: &Path) -> Result<Vec<Limit>, String> {
    let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
    parse(&raw)
}

fn parse(raw: &str) -> Result<Vec<Limit>, String> {
    let limits: Vec<Limit> = serde_json::from_str(raw).map_err(|e| e.to_string())?;
    let mut seen = BTreeSet::new();
    if limits.is_empty()
        || limits.iter().any(|l| {
            !seen.insert(l.dimension)
                || l.min_coverage_percent.is_some_and(|p| p > 100)
                || (l.min_coverage_percent.is_none()
                    && l.max_outstanding.is_none()
                    && l.max_conditional.is_none())
        })
    {
        return Err(
            "expected distinct dimensions with at least one limit each and percentages in 0..=100"
                .into(),
        );
    }
    Ok(limits)
}

impl Limit {
    fn failure(&self, counts: &Counts, total: usize) -> Option<String> {
        let checked = counts.proved + counts.conditional;
        if total == 0 || checked + counts.outstanding != total {
            return Some("missing or inconsistent denominator".into());
        }
        let mut failures = Vec::new();
        if let Some(min) = self.min_coverage_percent {
            if (checked as u128) * 100 < (total as u128) * u128::from(min) {
                failures.push(format!("{checked}/{total} below required {min}%"));
            }
        }
        if let Some(max) = self.max_outstanding {
            if counts.outstanding > max {
                failures.push(format!("{} outstanding exceeds {max}", counts.outstanding));
            }
        }
        if let Some(max) = self.max_conditional {
            if counts.conditional > max {
                failures.push(format!("{} conditional exceeds {max}", counts.conditional));
            }
        }
        (!failures.is_empty()).then(|| failures.join(", "))
    }
}

pub(super) fn failures(profiles: &BTreeMap<String, RustProfile>, limits: &[Limit]) -> Vec<String> {
    if profiles.is_empty() {
        return vec!["no Rust profile evidence".into()];
    }
    let mut failures = Vec::new();
    for (name, profile) in profiles {
        for limit in limits {
            let counts = limit.dimension.counts(&profile.counts);
            if let Some(reason) = limit.failure(counts, profile.targets.len()) {
                failures.push(format!("{name} {:?} {reason}", limit.dimension));
            }
        }
    }
    failures
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_ambiguous_and_empty_limits() {
        for input in [
            "[]",
            r#"[{"dimension":"progress"}]"#,
            r#"[{"dimension":"progress","min_coverage_percent":101}]"#,
            r#"[{"dimension":"safety","max_conditional":0,"typo":1}]"#,
            r#"[{"dimension":"functional","max_outstanding":1},{"dimension":"functional","max_outstanding":0}]"#,
        ] {
            assert!(parse(input).is_err(), "{input}");
        }
    }

    #[test]
    fn exact_ratios_and_independent_maxima() {
        let limits = parse(
            r#"[{"dimension":"progress","min_coverage_percent":100,
            "max_conditional":1,"max_outstanding":0}]"#,
        )
        .unwrap();
        let limit = &limits[0];
        let mut counts = Counts {
            proved: 4269,
            conditional: 1,
            outstanding: 0,
        };
        assert_eq!(limit.failure(&counts, 4270), None);
        counts.proved -= 1;
        counts.outstanding = 1;
        let failure = limit.failure(&counts, 4270).unwrap();
        assert!(failure.contains("4269/4270") && failure.contains("1 outstanding"));
        counts.outstanding = 0;
        counts.conditional = 2;
        assert!(limit
            .failure(&counts, 4270)
            .unwrap()
            .contains("2 conditional"));
        assert!(limit.failure(&Counts::default(), 0).is_some());
        assert!(limit.failure(&counts, 4269).is_some());
        assert!(!failures(&BTreeMap::new(), &limits).is_empty());
    }
}
