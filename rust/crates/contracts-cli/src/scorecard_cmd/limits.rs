//! Absolute limits are independent of changes relative to a baseline.
use super::*;
use contracts_gate::scorecard::rust::{
    Counts, DependencyCounts, Dimensions, Obligation, RustProfile,
};
use contracts_schema::ProofStatus;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
enum Dimension {
    Safety,
    Functional,
    Progress,
    SpecificationAdequacy,
    ExecutablePreservation,
}

impl Dimension {
    fn select<T>(self, d: &Dimensions<T>) -> &T {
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
pub(crate) struct Limit {
    dimension: Dimension,
    #[serde(default)]
    per_build: bool,
    min_coverage_percent: Option<u8>,
    min_unconditional_percent: Option<u8>,
    max_outstanding: Option<usize>,
    max_conditional: Option<usize>,
    max_assumptions: Option<usize>,
    max_errors: Option<usize>,
}

pub(crate) fn load(path: &Path) -> Result<Vec<Limit>, String> {
    let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
    parse(&raw)
}

fn parse(raw: &str) -> Result<Vec<Limit>, String> {
    let limits: Vec<Limit> = serde_json::from_str(raw).map_err(|e| e.to_string())?;
    let mut seen = BTreeSet::new();
    if limits.is_empty()
        || limits.iter().any(|l| {
            !seen.insert((l.dimension, l.per_build))
                || l.min_coverage_percent.is_some_and(|p| p > 100)
                || l.min_unconditional_percent.is_some_and(|p| p > 100)
                || (l.min_coverage_percent.is_none()
                    && l.min_unconditional_percent.is_none()
                    && l.max_outstanding.is_none()
                    && l.max_conditional.is_none()
                    && l.max_assumptions.is_none()
                    && l.max_errors.is_none())
        })
    {
        return Err(
            "expected distinct dimensions per scope with at least one limit each and percentages in 0..=100"
                .into(),
        );
    }
    Ok(limits)
}

#[derive(Debug, Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
enum Metric {
    MinCoveragePercent,
    MinUnconditionalPercent,
    MaxOutstanding,
    MaxConditional,
    MaxAssumptions,
    MaxErrors,
}

impl Metric {
    fn affected(self, row: &Obligation) -> bool {
        match self {
            Self::MinCoveragePercent | Self::MaxOutstanding => !row.status.is_discharged(),
            Self::MinUnconditionalPercent => row.status != ProofStatus::Proved,
            Self::MaxConditional => row.status == ProofStatus::Conditional,
            Self::MaxAssumptions => !row.assumptions.is_empty(),
            Self::MaxErrors => row.is_error(),
        }
    }
}

/// The exact numerator and denominator are the observation for a percentage.
/// Keep policy outside the sealed scorecard so its fingerprint is unchanged
/// when running the same evidence against different thresholds.
#[derive(Debug, Serialize)]
pub(crate) struct Check {
    scope: String,
    dimension: Dimension,
    metric: Metric,
    actual: Option<usize>,
    denominator: usize,
    required: usize,
    passed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    example_target: Option<String>,
}

impl Check {
    pub(crate) fn description(&self) -> String {
        let required = self.required;
        let detail = match (self.actual, self.metric) {
            (None, metric) => {
                format!("{metric:?} missing or inconsistent denominator, required {required}")
            }
            (Some(n), metric @ (Metric::MinCoveragePercent | Metric::MinUnconditionalPercent)) => {
                let label = if matches!(metric, Metric::MinUnconditionalPercent) {
                    " unconditional"
                } else {
                    ""
                };
                let comparison = if self.passed { "meets" } else { "below" };
                format!(
                    "{n}/{}{label} {comparison} required {required}%",
                    self.denominator
                )
            }
            (Some(n), metric) => {
                let label = match metric {
                    Metric::MaxOutstanding => "outstanding",
                    Metric::MaxConditional => "conditional",
                    Metric::MaxAssumptions => {
                        if n == 1 {
                            "assumption"
                        } else {
                            "assumptions"
                        }
                    }
                    Metric::MaxErrors => {
                        if n == 1 {
                            "error"
                        } else {
                            "errors"
                        }
                    }
                    _ => unreachable!(),
                };
                let comparison = if self.passed { "within" } else { "exceeds" };
                format!("{n} {label} {comparison} {required}")
            }
        };
        let mut text = format!("{} {:?} {detail}", self.scope, self.dimension);
        if let Some(id) = &self.example_target {
            text.push_str(&format!(" (e.g. {id})"));
        }
        text
    }

    pub(crate) fn failure(&self) -> Option<String> {
        (!self.passed).then(|| self.description())
    }
}

pub(crate) fn scope_checks(
    scope: &str,
    counts: &Dimensions<Counts>,
    total: usize,
    per_build: bool,
    limits: &[Limit],
) -> Vec<Check> {
    use Metric::*;
    let mut checks = Vec::new();
    for limit in limits.iter().filter(|l| l.per_build == per_build) {
        let dimension = limit.dimension;
        let c = dimension.select(counts);
        let checked = c.discharged(total);
        let valid = checked.is_some();
        let mut record = |metric, value, required: Option<usize>| {
            let Some(required) = required else { return };
            let passed = valid
                && match metric {
                    MinCoveragePercent | MinUnconditionalPercent => {
                        (value as u128) * 100 >= (total as u128) * (required as u128)
                    }
                    _ => value <= required,
                };
            checks.push(Check {
                scope: scope.to_owned(),
                dimension,
                metric,
                actual: valid.then_some(value),
                denominator: total,
                required,
                passed,
                example_target: None,
            });
        };
        record(
            MinCoveragePercent,
            checked.unwrap_or_default(),
            limit.min_coverage_percent.map(usize::from),
        );
        record(
            MinUnconditionalPercent,
            c.proved,
            limit.min_unconditional_percent.map(usize::from),
        );
        record(MaxOutstanding, c.outstanding, limit.max_outstanding);
        record(MaxConditional, c.conditional, limit.max_conditional);
        record(MaxAssumptions, c.assumptions, limit.max_assumptions);
        record(MaxErrors, c.errors, limit.max_errors);
    }
    checks
}

pub(super) fn evaluate(profiles: &BTreeMap<String, RustProfile>, limits: &[Limit]) -> Vec<Check> {
    let mut results = Vec::new();
    for (name, profile) in profiles {
        let mut evaluate = |scope: &str, counts, total, digest: Option<&str>| {
            let mut checks = scope_checks(scope, counts, total, digest.is_some(), limits);
            for check in checks.iter_mut().filter(|check| !check.passed) {
                check.example_target = profile.targets.iter().find_map(|(id, target)| {
                    (digest.is_none_or(|d| target.compiler_sha256 == d)
                        && check
                            .metric
                            .affected(check.dimension.select(&target.dimensions)))
                    .then(|| id.clone())
                });
            }
            results.extend(checks);
        };
        evaluate(name, &profile.counts, profile.targets.len(), None);
        for (digest, build) in &profile.builds {
            let scope = format!("{name} build {digest}");
            evaluate(&scope, &build.counts, build.target_count, Some(digest));
        }
    }
    results
}

pub(crate) fn completion_failures(
    scope: &str,
    counts: &Dimensions<Counts>,
    total: usize,
    specs: &SpecRichnessSummary,
    dependencies: &DependencyCounts,
) -> Vec<String> {
    let mut failures = Vec::new();
    for dimension in [
        Dimension::Safety,
        Dimension::Functional,
        Dimension::Progress,
        Dimension::SpecificationAdequacy,
        Dimension::ExecutablePreservation,
    ] {
        let c = dimension.select(counts);
        if c.discharged(total) != Some(total) {
            failures.push(format!(
                "{scope} {dimension:?} has {} proved, {} conditional and {} outstanding for {total} targets",
                c.proved, c.conditional, c.outstanding
            ));
        }
    }
    if specs.total_targets != total || specs.concrete_functional != total {
        failures.push(format!(
            "{scope} has {} concrete postconditions for {total} targets",
            specs.concrete_functional
        ));
    }
    for (obligation, count) in [
        (
            "workspace calls and drops",
            dependencies.workspace_outstanding,
        ),
        ("provider mismatches", dependencies.provider_mismatch),
        ("open dispatch targets", dependencies.open_dispatch_targets),
        (
            "unresolved drop targets",
            dependencies.unresolved_drop_targets,
        ),
        ("unclassified dependencies", dependencies.unclassified),
    ] {
        if count > 0 {
            failures.push(format!("{scope} has {count} unresolved {obligation}"));
        }
    }
    failures
}

pub(super) fn release_failures(card: &VerificationScorecard) -> Vec<String> {
    let mut failures = Vec::new();
    for (scope, profile) in &card.rust_profiles {
        for build in profile.builds.values() {
            if build.memory.as_ref().is_none_or(|s| s.obligations == 0 || s.unresolved > 0) {
                failures.push(format!(
                    "{scope} {} {:?} has incomplete memory evidence",
                    build.package, build.target
                ));
            }
            if build.specializations.as_ref().is_none_or(|s| s.obligations == 0 || s.unresolved > 0) {
                failures.push(format!(
                    "{scope} {} {:?} has incomplete specialization evidence",
                    build.package, build.target
                ));
            }
        }
        failures.extend(completion_failures(
            scope,
            &profile.counts,
            profile.targets.len(),
            &profile.specifications,
            &profile.dependencies,
        ));
    }
    let trust = &card.trust;
    if card.rust_profiles.is_empty() || !trust.whole_project_complete {
        failures.push("Rust whole-project coverage is incomplete".into());
    }
    if trust.allow_axioms_used
        || trust.allow_holes_used
        || trust.boundary_violation_count != 0
        || trust.unverified_tcb_boundaries != 0
        || !trust.residual_dependency_boundaries.is_empty()
    {
        failures.push("Rust trust or dependency boundaries remain unresolved".into());
    }
    if card
        .depth
        .l4_matrix_extra_checks
        .get("rust_m2_unproved_341")
        != Some(&0)
    {
        failures.push("missing Rust executable correspondence proofs".into());
    }
    if card.integrity.replay_equivalent != Some(true)
        || card.integrity.all_timing_and_memory_budgets_passed != Some(true)
    {
        failures.push("missing or failed Rust clean and warm replay checks".into());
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
            r#"[{"dimension":"progress","min_unconditional_percent":101}]"#,
            r#"[{"dimension":"progress","per_build":true}]"#,
            r#"[{"dimension":"safety","max_conditional":0,"typo":1}]"#,
            r#"[{"dimension":"functional","max_outstanding":1},{"dimension":"functional","max_outstanding":0}]"#,
        ] {
            assert!(parse(input).is_err(), "{input}");
        }
    }

    #[test]
    fn exact_ratios_independent_maxima_and_missing_denominators() {
        let limits = parse(
            r#"[{"dimension":"progress","min_coverage_percent":100,
            "min_unconditional_percent":75,"max_conditional":1,"max_outstanding":0,
            "max_assumptions":2,"max_errors":0},
            {"dimension":"progress","per_build":true,"min_unconditional_percent":100}]"#,
        )
        .unwrap();
        let mut counts = Dimensions {
            progress: Counts {
                proved: 3,
                conditional: 1,
                assumptions: 2,
                ..Default::default()
            },
            ..Default::default()
        };
        let apply = |c: &Dimensions<Counts>, total| scope_checks("dev", c, total, false, &limits);
        let checks = apply(&counts, 4);
        assert_eq!(checks.len(), 6);
        assert!(checks.iter().all(|r| r.passed));
        let builds = scope_checks("dev build", &counts, 4, true, &limits);
        assert_eq!(builds.len(), 1);
        assert!(!builds[0].passed);
        counts.progress.proved = 4269;
        assert!(apply(&counts, 4270).iter().all(|r| r.passed));
        counts.progress.proved -= 1;
        counts.progress.outstanding = 1;
        counts.progress.errors = 1;
        counts.progress.assumptions = 3;
        let failures = apply(&counts, 4270)
            .iter()
            .filter_map(Check::failure)
            .collect::<Vec<_>>();
        assert_eq!(failures.len(), 4);
        assert!(failures[0].contains("4269/4270"));
        assert!(failures[1].contains("1 outstanding"));
        assert!(failures[2].contains("3 assumptions"));
        assert!(failures[3].contains("1 error"));
        counts.progress.proved -= 1;
        counts.progress.conditional = 2;
        assert!(apply(&counts, 4270)
            .iter()
            .filter_map(Check::failure)
            .any(|text| text.contains("2 conditional")));
        for checks in [apply(&Dimensions::default(), 0), apply(&counts, 4269)] {
            assert_eq!(checks.len(), 6);
            assert!(checks.iter().all(|r| !r.passed && r.actual.is_none()));
        }
    }
}
