//! Reconcile the displayed denominators with the individual gate receipts.
use super::*;
use contracts_schema::expectations::Adequacy;

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpectationCoverage {
    pub profile_pairs: usize,
    pub missing_campaigns: usize,
    pub skipped: usize,
    pub outcomes: BTreeMap<String, usize>,
    pub gaps: Vec<String>,
}

fn invalid() -> GateError {
    GateError::Integrity(
        "inconsistent expectation inventory, profile receipts or mutation totals".into(),
    )
}

pub(super) fn reconcile(gate: &Value) -> Result<(Adequacy, ExpectationCoverage), GateError> {
    let Some(value) = gate.get("expectations") else {
        return Ok(Default::default());
    };
    let a: crate::expectations::Assessment = serde_json::from_value(value.clone())?;
    let m = a.adequacy;
    let mut coverage = ExpectationCoverage {
        gaps: a.gaps,
        ..Default::default()
    };
    let mut ids = BTreeSet::new();
    let mut sites = BTreeSet::new();
    let mut approvals = 0;
    for row in &a.results {
        let e = &row["expectation"];
        let id = e["id"]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(invalid)?;
        if !ids.insert(id) {
            return Err(invalid());
        }
        approvals += usize::from(row["approved"].as_bool().ok_or_else(invalid)?);
        let profiles = e["profiles"]
            .as_array()
            .filter(|v| !v.is_empty())
            .ok_or_else(invalid)?;
        let mut distinct = BTreeSet::new();
        for profile in profiles {
            let p = profile
                .as_str()
                .filter(|s| !s.is_empty())
                .ok_or_else(invalid)?;
            if !distinct.insert(p) {
                return Err(invalid());
            }
            coverage.profile_pairs += 1;
            let evidence = &row["profiles"][p];
            let pool = &evidence["mutation_proof"];
            let Some(edits) = evidence["mutations"].as_array() else {
                if !pool.is_null() {
                    return Err(invalid());
                }
                coverage.missing_campaigns += 1;
                continue;
            };
            let resource = e
                .pointer("/binding/implementation/resource_model")
                .is_some_and(Value::is_string);
            if resource {
                contracts_verify::expectations::validate_resource_campaign(edits, pool)
                    .map_err(|err| GateError::Integrity(format!("{id} {p}: {err}")))?;
            } else if !pool.is_null() {
                return Err(invalid());
            }
            coverage.missing_campaigns += usize::from(edits.is_empty());
            coverage.skipped += evidence["skipped"].as_array().ok_or_else(invalid)?.len();
            for edit in edits {
                let site = edit["id"]
                    .as_str()
                    .filter(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
                    .ok_or_else(invalid)?;
                if !sites.insert(site) {
                    return Err(invalid());
                }
                let outcome = edit["outcome"].as_str().ok_or_else(invalid)?;
                match outcome {
                    "detected"
                        if resource
                            || edit
                                .pointer("/evidence/result/conditions")
                                .and_then(Value::as_array)
                                .is_some_and(|c| !c.is_empty()) => {}
                    "survived" | "unsupported" | "inconclusive" | "invalid" => (),
                    "equivalent"
                        if edit
                            .pointer("/evidence/result/cfg")
                            .is_some_and(Value::is_string) => {}
                    _ => return Err(invalid()),
                }
                *coverage.outcomes.entry(outcome.to_owned()).or_default() += 1;
            }
        }
    }
    if m.candidates != ids.len()
        || m.approvals != approvals
        || m.approvals.checked_add(m.stale_approvals) != Some(m.accepted)
        || m.independent_evidence != approvals
        || [
            m.source_proved,
            m.executable_proved,
            m.non_vacuous,
            m.satisfiable,
            m.implication_proved,
            m.unsupported,
        ]
        .into_iter()
        .any(|n| n > m.candidates)
        || m.required_mutations != sites.len() - coverage.count("equivalent")
        || m.detected_mutations != coverage.count("detected")
        || (coverage.gaps.is_empty()
            && (m.candidates == 0
                || coverage.missing_campaigns > 0
                || coverage.skipped > 0
                || m.detected_mutations != m.required_mutations))
    {
        return Err(invalid());
    }
    Ok((m, coverage))
}

impl ExpectationCoverage {
    fn count(&self, key: &str) -> usize {
        self.outcomes.get(key).copied().unwrap_or_default()
    }

    pub(super) fn summary(&self, m: &Adequacy) -> String {
        let ratio = |n, d| {
            if d == 0 {
                "unmeasured".to_owned()
            } else {
                format!("{n}/{d}")
            }
        };
        format!("Approved {} · source proved {} · mutations detected {} · {} profile pairs · {} missing campaigns · {} skipped · {} gaps",
            ratio(m.approvals,m.candidates),ratio(m.source_proved,m.candidates),ratio(m.detected_mutations,m.required_mutations),
            self.profile_pairs,self.missing_campaigns,self.skipped,self.gaps.len())
    }
    pub(super) fn regressed(&self, prior: &Self) -> bool {
        self.profile_pairs < prior.profile_pairs
            || self.missing_campaigns > prior.missing_campaigns
            || self.skipped > prior.skipped
            || self.gaps.len() > prior.gaps.len()
            || ["survived", "invalid", "unsupported", "inconclusive"]
                .into_iter()
                .any(|key| self.count(key) > prior.count(key))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn resource_detection_cannot_substitute_inline_conditions_for_the_shared_proof() {
        let mut a = crate::expectations::Assessment::default();
        a.adequacy.candidates = 1;
        a.adequacy.required_mutations = 1;
        a.adequacy.detected_mutations = 1;
        a.results.push(json!({
            "expectation":{"id":"one","profiles":["dev"],"binding":{"implementation":{"resource_model":"object.json"}}},
            "approved":false, "profiles":{"dev":{"skipped":[],"mutations":[{
                "id":"1".repeat(64),"outcome":"detected","evidence":{"result":{"conditions":[{}]}}
            }]}}
        }));
        assert!(reconcile(&json!({"expectations":a})).is_err());
    }

    #[test]
    fn rejects_deleted_results_and_zeroed_denominators() {
        let mut assessment = crate::expectations::Assessment::default();
        assessment.adequacy.candidates = 1;
        assessment.adequacy.required_mutations = 1;
        assessment.gaps.push("outstanding control".to_owned());
        assessment.results.push(json!({"expectation":{"id":"one","profiles":["dev"]},"approved":false,
            "profiles":{"dev":{"skipped":[],"mutations":[{"id":"1".repeat(64),"outcome":"survived"}]}}}));
        let gate = json!({"expectations":assessment});
        let (m, c) = reconcile(&gate).unwrap();
        assert_eq!(c.count("survived"), 1);
        assert!(c.summary(&m).contains("detected 0/1"));
        assert!(ExpectationCoverage::default()
            .summary(&Adequacy::default())
            .contains("unmeasured"));
        for path in [
            "/expectations/adequacy/required_mutations",
            "/expectations/adequacy/candidates",
        ] {
            let mut bad = gate.clone();
            *bad.pointer_mut(path).unwrap() = json!(0);
            assert!(reconcile(&bad).is_err());
        }
        let mut bad = gate;
        bad["expectations"]["results"][0]["profiles"]["dev"]["mutations"] = json!([]);
        assert!(reconcile(&bad).is_err());
    }
}
