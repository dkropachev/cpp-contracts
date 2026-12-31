//! Verification report grading against cataloged trust/impossibility boundaries.

use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use crate::error::{BoundaryError, PolicyViolation};
use crate::matcher::BoundaryMatcher;
use crate::model::{BoundaryEntry, BoundaryRegistry, ALL_VERDICTS, ANNOTATION_READINESS_STATUSES};
use crate::validate::validate_registry_with_regexes;

const WEAKENING_BOOL_FLAGS: &[&str] = &[
    "weakened",
    "waived",
    "optional",
    "discharged",
    "assumed_discharged",
    "ignored",
];

const REQUIRED_TRUE_BOOL_FLAGS: &[&str] = &["required", "enforced", "active"];

const DISALLOWED_STRENGTHS: &[&str] = &[
    "weakened",
    "optional",
    "advisory",
    "best-effort",
    "waived",
    "informational",
];

const WEAKENED_SCOPES: &[&str] = &["none", "advisory", "informational", "ignored"];

/// Structured result of grading a verification report against a boundary registry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvaluationReport {
    pub status: String,
    pub registry_sha256: String,
    pub registry_entry_count: usize,
    pub unverified_tcb_count: usize,
    pub specification_premise_count: usize,
    pub checked_target_count: usize,
    pub violation_count: usize,
    pub violations: Vec<PolicyViolation>,
}

impl EvaluationReport {
    pub fn passed(&self) -> bool {
        self.status == "passed" && self.violations.is_empty()
    }

    pub fn unverified_tcb_count(&self) -> usize {
        self.unverified_tcb_count
    }

    pub fn specification_premise_count(&self) -> usize {
        self.specification_premise_count
    }
}

fn is_nonempty_str(v: Option<&Value>) -> Option<&str> {
    v.and_then(Value::as_str).filter(|s| !s.trim().is_empty())
}

fn validate_progress_block(
    progress: &Value,
    boundary_id: Option<&str>,
    target: Option<&str>,
    requires_separate_premises: bool,
    context_label: &str,
    violations: &mut Vec<PolicyViolation>,
) {
    let push = |violations: &mut Vec<PolicyViolation>, code: &str, msg: String| {
        let mut v = PolicyViolation::new(code, msg);
        if let Some(b) = boundary_id {
            v = v.with_boundary(b);
        }
        if let Some(t) = target {
            v = v.with_target(t);
        }
        violations.push(v);
    };

    let Some(obj) = progress.as_object() else {
        push(
            violations,
            "invalid_progress_record",
            format!("{context_label} progress must be an object"),
        );
        return;
    };

    if obj.get("discharged_by_safety") != Some(&Value::Bool(false)) {
        push(
            violations,
            "progress_discharged_by_safety",
            format!("{context_label} must set progress.discharged_by_safety to exact false"),
        );
    }

    if let Some(outcome_val) = obj.get("outcome") {
        if !outcome_val.is_null() {
            match outcome_val.as_str() {
                Some(s) if ANNOTATION_READINESS_STATUSES.contains(&s) => {
                    push(
                        violations,
                        "annotation_status_conflated_with_verdict",
                        format!("{context_label} progress.outcome cannot be annotation status {s:?}"),
                    );
                }
                Some(s) if !ALL_VERDICTS.contains(&s) => {
                    push(
                        violations,
                        "invalid_progress_outcome",
                        format!("{context_label} has unknown progress.outcome: {s:?}"),
                    );
                }
                Some("proved") if requires_separate_premises || boundary_id.is_some() => {
                    push(
                        violations,
                        "unconditional_progress_proved",
                        format!("{context_label} cannot claim unconditional progress.outcome='proved'"),
                    );
                }
                Some("conditional") => {
                    let valid_premises = obj
                        .get("premises")
                        .and_then(Value::as_array)
                        .is_some_and(|arr| {
                            !arr.is_empty()
                                && arr
                                    .iter()
                                    .all(|p| p.as_str().is_some_and(|s| !s.trim().is_empty()))
                        });
                    if !valid_premises {
                        push(
                            violations,
                            "missing_progress_premises",
                            format!("{context_label} conditional progress requires non-empty progress.premises"),
                        );
                    }
                }
                Some(_) => {}
                None => {
                    push(
                        violations,
                        "invalid_progress_outcome",
                        format!("{context_label} has non-string progress.outcome"),
                    );
                }
            }
        }
    }
}

type AssumptionIndex<'a> = HashMap<&'a str, &'a Map<String, Value>>;

fn validate_assumptions<'a>(
    entry: &BoundaryEntry,
    reported_assumptions: Option<&'a Value>,
    index: &mut Option<AssumptionIndex<'a>>,
    target: Option<&str>,
    violations: &mut Vec<PolicyViolation>,
) {
    let bid = entry.id.as_str();
    let push = |violations: &mut Vec<PolicyViolation>, code: &str, msg: String| {
        let mut v = PolicyViolation::new(code, msg).with_boundary(bid);
        if let Some(t) = target {
            v = v.with_target(t);
        }
        violations.push(v);
    };

    let Some(arr) = reported_assumptions.and_then(Value::as_array) else {
        push(
            violations,
            "missing_required_assumption",
            "conditional verdict requires explicit non-empty assumptions list".to_string(),
        );
        return;
    };
    if arr.is_empty() {
        push(
            violations,
            "missing_required_assumption",
            "conditional verdict requires explicit non-empty assumptions list".to_string(),
        );
        return;
    }

    let before_scan = violations.len();
    let by_id = index.get_or_insert_with(|| {
        let mut by_id = HashMap::new();
        for (idx, item) in arr.iter().enumerate() {
            let Some(obj) = item.as_object() else {
                push(
                    violations,
                    "invalid_assumption_entry",
                    format!(
                        "assumptions[{idx}] must be a structured object with id, category, and description"
                    ),
                );
                continue;
            };
            let Some(aid) = is_nonempty_str(obj.get("id")) else {
                push(
                    violations,
                    "invalid_assumption_entry",
                    format!("assumptions[{idx}].id must be a non-empty string"),
                );
                continue;
            };
            if by_id.insert(aid, obj).is_some() {
                push(
                    violations,
                    "duplicate_reported_assumption",
                    format!("duplicate reported assumption id: {aid}"),
                );
            }
        }
        by_id
    });
    let malformed = violations.len() != before_scan;

    for req in &entry.required_assumptions {
        let Some(reported) = by_id.get(req.id.as_str()) else {
            push(
                violations,
                "missing_required_assumption",
                format!("missing required assumption {:?} for boundary {:?}", req.id, bid),
            );
            continue;
        };

        if reported.get("category").and_then(Value::as_str) != Some(req.category.as_str()) {
            push(
                violations,
                "weakened_assumption",
                format!(
                    "assumption {:?} category {:?} does not match required category {:?}",
                    req.id,
                    reported.get("category"),
                    req.category
                ),
            );
        }
        if is_nonempty_str(reported.get("description")).is_none() {
            push(
                violations,
                "weakened_assumption",
                format!("assumption {:?} must carry a non-empty description", req.id),
            );
        }

        for flag in WEAKENING_BOOL_FLAGS {
            if let Some(val) = reported.get(*flag) {
                if val != &Value::Bool(false) {
                    push(
                        violations,
                        "weakened_assumption",
                        format!(
                            "assumption {:?} cannot set weakening/waiver flag {}={}",
                            req.id, flag, val
                        ),
                    );
                }
            }
        }
        for flag in REQUIRED_TRUE_BOOL_FLAGS {
            if let Some(val) = reported.get(*flag) {
                if val != &Value::Bool(true) {
                    push(
                        violations,
                        "weakened_assumption",
                        format!(
                            "assumption {:?} cannot weaken required flag {}={} (must be exact true if present)",
                            req.id, flag, val
                        ),
                    );
                }
            }
        }

        if let Some(strength_val) = reported.get("strength") {
            if !strength_val.is_null() {
                let ok = strength_val.as_str().is_some_and(|s| {
                    !DISALLOWED_STRENGTHS.contains(&s.trim().to_ascii_lowercase().as_str())
                        && s == "required"
                });
                if !ok {
                    push(
                        violations,
                        "weakened_assumption",
                        format!(
                            "assumption {:?} has weakened strength={} (must be 'required' or omitted)",
                            req.id, strength_val
                        ),
                    );
                }
            }
        }

        if let Some(scope_val) = reported.get("scope") {
            if !scope_val.is_null() {
                let ok = scope_val.as_str().is_some_and(|s| {
                    !s.trim().is_empty()
                        && !WEAKENED_SCOPES.contains(&s.trim().to_ascii_lowercase().as_str())
                });
                if !ok {
                    push(
                        violations,
                        "weakened_assumption",
                        format!("assumption {:?} has weakened scope={}", req.id, scope_val),
                    );
                }
            }
        }
    }

    // A malformed list must emit its structural errors for each boundary.
    // Requirement failures above are specific to this entry and do not affect reuse.
    if malformed {
        *index = None;
    }
}

fn check_verdict_against_entry<'a>(
    entry: &BoundaryEntry,
    record: &'a Map<String, Value>,
    assumption_index: &mut Option<AssumptionIndex<'a>>,
    target_name: Option<&str>,
    violations: &mut Vec<PolicyViolation>,
) {
    let bid = entry.id.as_str();
    let label = match target_name {
        Some(t) => format!("target {t:?} (boundary {bid:?})"),
        None => format!("boundary {bid:?}"),
    };
    let push = |violations: &mut Vec<PolicyViolation>, code: &str, msg: String| {
        let mut v = PolicyViolation::new(code, msg).with_boundary(bid);
        if let Some(t) = target_name {
            v = v.with_target(t);
        }
        violations.push(v);
    };

    let verdict = record.get("verdict").and_then(Value::as_str);
    match verdict {
        Some(v) if ANNOTATION_READINESS_STATUSES.contains(&v) => {
            push(
                violations,
                "annotation_status_conflated_with_verdict",
                format!("{label} uses annotation readiness status {v:?} as a proof verdict"),
            );
        }
        Some(v) if !ALL_VERDICTS.contains(&v) => {
            push(
                violations,
                "invalid_verdict",
                format!("{label} has invalid verdict: {v:?}"),
            );
        }
        None => {
            push(
                violations,
                "invalid_verdict",
                format!("{label} is missing string verdict"),
            );
        }
        Some(v) => {
            if v == "proved" || entry.forbidden_verdicts.iter().any(|f| f == v) {
                push(
                    violations,
                    "forbidden_verdict",
                    format!(
                        "{label} claims forbidden verdict {v:?} (allowed={:?})",
                        entry.allowed_verdicts
                    ),
                );
                return;
            }
            let explicitly_allowed = entry.allowed_verdicts.iter().any(|a| a == v);
            let declaration_allowed_for_target = target_name.is_some()
                && matches!(v, "non-callable" | "interface-contract" | "assumed-boundary")
                && entry.allowed_verdicts.iter().any(|a| a == "conditional");
            if !explicitly_allowed && !declaration_allowed_for_target {
                push(
                    violations,
                    "disallowed_verdict",
                    format!(
                        "{label} has verdict {v:?} outside allowed_verdicts {:?}",
                        entry.allowed_verdicts
                    ),
                );
                return;
            }

            if matches!(v, "conditional" | "assumed-boundary") {
                validate_assumptions(
                    entry,
                    record.get("assumptions"),
                    assumption_index,
                    target_name,
                    violations,
                );
            }

            let requires_progress = entry.progress_policy.requires_separate_progress_premises;
            if let Some(progress) = record.get("progress") {
                validate_progress_block(
                    progress,
                    Some(bid),
                    target_name,
                    requires_progress,
                    &label,
                    violations,
                );
            } else if matches!(v, "conditional" | "assumed-boundary") && requires_progress {
                push(
                    violations,
                    "missing_progress_separation",
                    format!(
                        "{label} requires an explicit progress record with discharged_by_safety=false when verdict is '{v}'"
                    ),
                );
            }
        }
    }
}

/// Evaluate a verification report JSON object against a boundary registry.
pub fn evaluate_report(
    registry: &BoundaryRegistry,
    report: &Value,
    repo_root: &Path,
    validate_registry_paths: bool,
) -> Result<EvaluationReport, BoundaryError> {
    evaluate_report_inner(registry, None, report, repo_root, validate_registry_paths)
}

impl BoundaryMatcher<'_> {
    /// Evaluate against this matcher's registry. Revalidate the registry and
    /// any requested filesystem paths on every call.
    pub fn evaluate_report(
        &self,
        report: &Value,
        repo_root: &Path,
        validate_registry_paths: bool,
    ) -> Result<EvaluationReport, BoundaryError> {
        evaluate_report_inner(
            self.registry(),
            Some(self),
            report,
            repo_root,
            validate_registry_paths,
        )
    }
}

fn evaluate_report_inner<'a>(
    registry: &'a BoundaryRegistry,
    prepared: Option<&BoundaryMatcher<'a>>,
    report: &Value,
    repo_root: &Path,
    validate_registry_paths: bool,
) -> Result<EvaluationReport, BoundaryError> {
    let (reg_summary, compiled_regexes) = validate_registry_with_regexes(
        registry,
        repo_root,
        validate_registry_paths,
        prepared.map(BoundaryMatcher::compiled_regexes),
    )?;
    let reg_sha = reg_summary.registry_sha256;
    let unverified_tcb_count = reg_summary.unverified_tcb_count;
    let specification_premise_count = reg_summary.specification_premise_count;

    let mut violations: Vec<PolicyViolation> = Vec::new();
    let Some(report_obj) = report.as_object() else {
        violations.push(PolicyViolation::new(
            "invalid_report_type",
            "verification report must be a JSON object",
        ));
        return Ok(finalize_evaluation(
            reg_sha,
            registry.entries.len(),
            unverified_tcb_count,
            specification_premise_count,
            0,
            violations,
        ));
    };

    let has_conditional_or_assumed_target = report_obj
        .get("targets")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|t| {
                matches!(
                    t.get("verdict").and_then(Value::as_str),
                    Some("assumed-boundary" | "conditional")
                ) || t
                    .get("assumptions")
                    .and_then(Value::as_array)
                    .is_some_and(|a| !a.is_empty())
            })
        });

    // 1. Top-level overall_verdict check
    if let Some(overall_val) = report_obj.get("overall_verdict") {
        match overall_val.as_str() {
            Some(s) if ANNOTATION_READINESS_STATUSES.contains(&s) => {
                violations.push(PolicyViolation::new(
                    "annotation_status_conflated_with_verdict",
                    format!("overall_verdict cannot be annotation readiness status {s:?}"),
                ));
            }
            Some(s) if !ALL_VERDICTS.contains(&s) => {
                violations.push(PolicyViolation::new(
                    "invalid_overall_verdict",
                    format!("overall_verdict has invalid value: {s:?}"),
                ));
            }
            Some("proved") if unverified_tcb_count > 0 || has_conditional_or_assumed_target => {
                violations.push(PolicyViolation::new(
                    "unconditional_overall_proved",
                    "whole-library overall_verdict cannot be unconditional 'proved' while active unverified-tcb boundaries, conditional targets, external assumptions, or assumed-boundary targets exist",
                ));
            }
            Some(_) => {}
            None => {
                violations.push(PolicyViolation::new(
                    "invalid_overall_verdict",
                    "overall_verdict must be a string",
                ));
            }
        }
    }

    // 1b. Top-level unconditional_proved check: MUST be false whenever any unverified-tcb
    //     boundary, external assumption, conditional target, or assumed-boundary target exists.
    if report_obj
        .get("unconditional_proved")
        .and_then(Value::as_bool)
        == Some(true)
        && (unverified_tcb_count > 0 || has_conditional_or_assumed_target)
    {
        violations.push(PolicyViolation::new(
            "unconditional_proved_forbidden",
            "report cannot claim unconditional_proved=true while active unverified-tcb boundaries, conditional targets, external assumptions, or assumed-boundary targets exist",
        ));
    }

    // 2. Top-level progress separation check
    if let Some(progress) = report_obj.get("progress") {
        validate_progress_block(progress, None, None, true, "report", &mut violations);
    } else if report_obj.get("overall_verdict").and_then(Value::as_str) == Some("conditional") {
        violations.push(PolicyViolation::new(
            "missing_progress_separation",
            "report claiming overall_verdict='conditional' must include an explicit progress record with discharged_by_safety=false",
        ));
    }

    // 3. Validate report["boundaries"] coverage and compliance
    let entries_by_id: BTreeMap<&str, &BoundaryEntry> = registry
        .entries
        .iter()
        .map(|e| (e.id.as_str(), e))
        .collect();
    let mut reported_by_id: HashMap<&str, &Map<String, Value>> = HashMap::new();

    match report_obj.get("boundaries").and_then(Value::as_array) {
        None => {
            violations.push(PolicyViolation::new(
                "missing_boundaries_section",
                "verification report must contain a 'boundaries' list accounting for all cataloged boundaries",
            ));
        }
        Some(raw_boundaries) => {
            for (idx, item) in raw_boundaries.iter().enumerate() {
                let Some(obj) = item.as_object() else {
                    violations.push(PolicyViolation::new(
                        "invalid_boundary_record",
                        format!("report.boundaries[{idx}] must be an object"),
                    ));
                    continue;
                };
                let Some(bid) = is_nonempty_str(obj.get("id")) else {
                    violations.push(PolicyViolation::new(
                        "invalid_boundary_record",
                        format!("report.boundaries[{idx}].id must be a non-empty string"),
                    ));
                    continue;
                };
                if !entries_by_id.contains_key(bid) {
                    violations.push(
                        PolicyViolation::new(
                            "unknown_boundary_entry",
                            format!(
                                "report references unknown boundary id not present in registry: {bid:?}"
                            ),
                        )
                        .with_boundary(bid),
                    );
                    continue;
                }
                if reported_by_id.insert(bid, obj).is_some() {
                    violations.push(
                        PolicyViolation::new(
                            "duplicate_boundary_entry",
                            format!("report contains duplicate boundary entry: {bid:?}"),
                        )
                        .with_boundary(bid),
                    );
                }
            }

            for (expected_id, reg_entry) in &entries_by_id {
                match reported_by_id.get(*expected_id) {
                    None => {
                        violations.push(
                            PolicyViolation::new(
                                "dropped_boundary",
                                format!(
                                    "cataloged boundary {expected_id:?} was silently omitted from report.boundaries"
                                ),
                            )
                            .with_boundary(*expected_id),
                        );
                    }
                    Some(record) => {
                        if let Some(bc_val) = record.get("boundary_class") {
                            if !bc_val.is_null() {
                                let expected = reg_entry.effective_boundary_class().as_str();
                                match bc_val.as_str() {
                                    Some(actual) if actual == expected => {}
                                    Some(actual) => {
                                        violations.push(
                                            PolicyViolation::new(
                                                "mismatched_boundary_class",
                                                format!(
                                                    "boundary {expected_id:?} reported boundary_class {actual:?}, expected {expected:?}"
                                                ),
                                            )
                                            .with_boundary(*expected_id),
                                        );
                                    }
                                    None => {
                                        violations.push(
                                            PolicyViolation::new(
                                                "invalid_boundary_class",
                                                format!(
                                                    "boundary {expected_id:?} boundary_class must be a string"
                                                ),
                                            )
                                            .with_boundary(*expected_id),
                                        );
                                    }
                                }
                            }
                        }
                        check_verdict_against_entry(
                            reg_entry,
                            record,
                            &mut None,
                            None,
                            &mut violations,
                        );
                    }
                }
            }
        }
    }

    // 4. Validate optional report["targets"] against cataloged boundaries
    let mut checked_targets = 0usize;
    if let Some(raw_targets_val) = report_obj.get("targets") {
        match raw_targets_val.as_array() {
            None => {
                violations.push(PolicyViolation::new(
                    "invalid_targets_section",
                    "report.targets must be a list when present",
                ));
            }
            Some(raw_targets) if raw_targets.is_empty() => {}
            Some(raw_targets) => {
                let local;
                let matcher = match prepared {
                    Some(matcher) => matcher,
                    None => {
                        local = BoundaryMatcher::with_compiled_regexes(registry, &compiled_regexes);
                        &local
                    }
                };
                for (idx, target_val) in raw_targets.iter().enumerate() {
                    let Some(target_rec) = target_val.as_object() else {
                        violations.push(PolicyViolation::new(
                            "invalid_target_record",
                            format!("report.targets[{idx}] must be an object"),
                        ));
                        continue;
                    };
                    checked_targets += 1;

                    let mut target_aliases: HashMap<&str, String> = HashMap::new();
                    for key in ["target", "name"] {
                        if let Some(val) = target_rec.get(key) {
                            if !val.is_null() {
                                match val.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                                    Some(s) => {
                                        target_aliases.insert(key, s.to_string());
                                    }
                                    None => {
                                        violations.push(
                                            PolicyViolation::new(
                                                "invalid_target_record",
                                                format!(
                                                    "report.targets[{idx}].{key} must be a non-empty string"
                                                ),
                                            )
                                            .with_target(format!("targets[{idx}]")),
                                        );
                                    }
                                }
                            }
                        }
                    }

                    let mut raw_names: Vec<String> = Vec::new();
                    for key in ["target", "name"] {
                        if let Some(s) = target_aliases.get(key) {
                            if !raw_names.contains(s) {
                                raw_names.push(s.clone());
                            }
                        }
                    }
                    let display_name = raw_names
                        .first()
                        .cloned()
                        .unwrap_or_else(|| format!("targets[{idx}]"));

                    if let (Some(t), Some(n)) =
                        (target_aliases.get("target"), target_aliases.get("name"))
                    {
                        if t != n {
                            violations.push(
                                PolicyViolation::new(
                                    "conflicting_target_aliases",
                                    format!(
                                        "report.targets[{idx}] supplies conflicting target={t:?} and name={n:?}"
                                    ),
                                )
                                .with_target(&display_name),
                            );
                        }
                    }

                    let mut file_aliases: HashMap<&str, String> = HashMap::new();
                    for key in ["file", "source_file"] {
                        if let Some(val) = target_rec.get(key) {
                            if !val.is_null() {
                                match val.as_str() {
                                    Some(raw_path) => {
                                        match matcher.normalize_source_path(raw_path, repo_root) {
                                            Ok(canonical) => {
                                                file_aliases.insert(key, canonical);
                                            }
                                            Err(err) => {
                                                violations.push(
                                                    PolicyViolation::new(
                                                        "invalid_target_source_path",
                                                        format!("report.targets[{idx}].{key}: {err}"),
                                                    )
                                                    .with_target(&display_name),
                                                );
                                            }
                                        }
                                    }
                                    None => {
                                        violations.push(
                                            PolicyViolation::new(
                                                "invalid_target_source_path",
                                                format!(
                                                    "report.targets[{idx}].{key} must be a non-empty string"
                                                ),
                                            )
                                            .with_target(&display_name),
                                        );
                                    }
                                }
                            }
                        }
                    }

                    if let (Some(f), Some(sf)) =
                        (file_aliases.get("file"), file_aliases.get("source_file"))
                    {
                        if f != sf {
                            violations.push(
                                PolicyViolation::new(
                                    "conflicting_source_file_aliases",
                                    format!(
                                        "report.targets[{idx}] supplies conflicting file={f:?} and source_file={sf:?}"
                                    ),
                                )
                                .with_target(&display_name),
                            );
                        }
                    }

                    let mut normalized_files: Vec<String> = Vec::new();
                    for key in ["file", "source_file"] {
                        if let Some(p) = file_aliases.get(key) {
                            if !normalized_files.contains(p) {
                                normalized_files.push(p.clone());
                            }
                        }
                    }

                    let explicit_bid = match target_rec.get("boundary_id") {
                        None | Some(Value::Null) => None,
                        Some(val) => match val.as_str().filter(|s| !s.trim().is_empty()) {
                            Some(bid) if entries_by_id.contains_key(bid) => Some(bid),
                            other => {
                                violations.push(
                                    PolicyViolation::new(
                                        "unknown_boundary_entry",
                                        format!(
                                            "target {display_name:?} references unknown boundary_id {other:?}"
                                        ),
                                    )
                                    .with_boundary(val.to_string())
                                    .with_target(&display_name),
                                );
                                continue;
                            }
                        },
                    };

                    let matched = matcher.match_target(
                        &raw_names,
                        &normalized_files,
                        explicit_bid,
                        repo_root,
                    );

                    if !matched.is_empty() {
                        let mut assumption_index = None;
                        for reg_entry in matched {
                            check_verdict_against_entry(
                                reg_entry,
                                target_rec,
                                &mut assumption_index,
                                Some(&display_name),
                                &mut violations,
                            );
                        }
                    } else {
                        match target_rec.get("verdict").and_then(Value::as_str) {
                            Some(v) if ANNOTATION_READINESS_STATUSES.contains(&v) => {
                                violations.push(
                                    PolicyViolation::new(
                                        "annotation_status_conflated_with_verdict",
                                        format!(
                                            "target {display_name:?} uses annotation readiness status {v:?} as a verdict"
                                        ),
                                    )
                                    .with_target(&display_name),
                                );
                            }
                            Some("assumed-boundary") => {
                                violations.push(
                                    PolicyViolation::new(
                                        "unregistered_assumed_boundary",
                                        format!(
                                            "target {display_name:?} claims 'assumed-boundary' without matching any #219 boundary entry"
                                        ),
                                    )
                                    .with_target(&display_name),
                                );
                            }
                            Some("proved")
                                if target_rec
                                    .get("assumptions")
                                    .and_then(Value::as_array)
                                    .is_some_and(|a| !a.is_empty()) =>
                            {
                                violations.push(
                                    PolicyViolation::new(
                                        "forbidden_verdict",
                                        format!(
                                            "target {display_name:?} cannot claim unconditional 'proved' while carrying external assumptions"
                                        ),
                                    )
                                    .with_target(&display_name),
                                );
                            }
                            Some(v) if ALL_VERDICTS.contains(&v) => {}
                            other => {
                                violations.push(
                                    PolicyViolation::new(
                                        "invalid_verdict",
                                        format!(
                                            "target {display_name:?} has invalid verdict: {other:?}"
                                        ),
                                    )
                                    .with_target(&display_name),
                                );
                            }
                        }
                        if let Some(progress) = target_rec.get("progress") {
                            validate_progress_block(
                                progress,
                                None,
                                Some(&display_name),
                                false,
                                &format!("target {display_name:?}"),
                                &mut violations,
                            );
                        }
                    }
                }
            }
        }
    }

    Ok(finalize_evaluation(
        reg_sha,
        entries_by_id.len(),
        unverified_tcb_count,
        specification_premise_count,
        checked_targets,
        violations,
    ))
}

fn finalize_evaluation(
    registry_sha256: String,
    registry_entry_count: usize,
    unverified_tcb_count: usize,
    specification_premise_count: usize,
    checked_target_count: usize,
    violations: Vec<PolicyViolation>,
) -> EvaluationReport {
    let status = if violations.is_empty() {
        "passed"
    } else {
        "failed"
    };
    EvaluationReport {
        status: status.to_string(),
        registry_sha256,
        registry_entry_count,
        unverified_tcb_count,
        specification_premise_count,
        checked_target_count,
        violation_count: violations.len(),
        violations,
    }
}

/// Build a minimal policy-compliant verification report skeleton for a registry.
pub fn build_compliant_template(
    registry: &BoundaryRegistry,
    prefer_conditional: bool,
) -> Value {
    let mut boundaries = Vec::with_capacity(registry.entries.len());
    for entry in &registry.entries {
        let boundary_class = entry.effective_boundary_class().as_str();
        if prefer_conditional && entry.allowed_verdicts.iter().any(|v| v == "conditional") {
            let assumptions: Vec<Value> = entry
                .required_assumptions
                .iter()
                .map(|a| {
                    json!({
                        "id": a.id,
                        "category": a.category,
                        "description": a.description,
                        "strength": "required",
                    })
                })
                .collect();
            boundaries.push(json!({
                "id": entry.id,
                "boundary_class": boundary_class,
                "verdict": "conditional",
                "assumptions": assumptions,
                "progress": {
                    "outcome": "unproved",
                    "discharged_by_safety": false,
                    "premises": [entry.progress_policy.note],
                },
            }));
        } else {
            let verdict = if entry.allowed_verdicts.iter().any(|v| v == "unexamined") {
                "unexamined"
            } else {
                "unsupported"
            };
            boundaries.push(json!({
                "id": entry.id,
                "boundary_class": boundary_class,
                "verdict": verdict,
                "progress": {
                    "outcome": verdict,
                    "discharged_by_safety": false,
                },
            }));
        }
    }

    json!({
        "schema_version": 1,
        "kind": "verification-report",
        "overall_verdict": if prefer_conditional { "conditional" } else { "unproved" },
        "progress": {
            "outcome": "unproved",
            "discharged_by_safety": false,
            "premises": [
                "safety proofs never discharge termination, scheduler fairness, or external wakeup progress"
            ],
        },
        "boundaries": boundaries,
        "targets": [],
    })
}
