//! Target-owned behavioral requirements and integration-owned review evidence.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const MANIFEST: &str = "contracts/expectations.json";

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Inventory {
    pub repository: String,
    pub expectations: Vec<Expectation>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Expectation {
    pub id: String,
    pub behavior: String,
    pub profiles: Vec<String>,
    pub evidence: Vec<String>,
    pub assumptions: Vec<String>,
    pub exclusions: Vec<String>,
    pub trigger: String,
    pub property: String,
    pub binding: Binding,
    pub required_mutations: Vec<String>,
    pub require_executable: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Binding {
    Function {
        source: String,
        sidecar: String,
        target_id: String,
    },
    Transition {
        variables: BTreeMap<String, Sort>,
        operations: Vec<String>,
        fairness: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        implementation: Option<Box<Implementation>>,
    },
}

/// A reviewed map from semantic operations to definitions in one C++ record.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Implementation {
    pub source: String,
    pub sidecar: String,
    pub record: String,
    pub methods: BTreeMap<String, Method>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Method {
    pub target_id: String,
    pub symbol: String,
    pub signature: String,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Sort {
    Bool,
    Integer,
}

/// Supplied by trusted integration, never by the candidate checkout.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Integration {
    pub repository: String,
    pub authorized_reviewers: BTreeSet<String>,
    pub accepted: BTreeMap<String, Approval>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Approval {
    pub pull_request: u64,
    pub review_id: u64,
    pub digest: String,
    pub reviewed_commit: String,
    pub merge_commit: String,
    pub author: String,
    pub reviewer: String,
    pub reviewer_type: String,
    pub state: String,
}

impl Integration {
    pub fn approves(&self, repo: &str, id: &str, digest: &str) -> bool {
        let Some(a) = self.accepted.get(id) else {
            return false;
        };
        let sha = |s: &str| {
            s.len() == 40
                && s.bytes().all(|c| c.is_ascii_hexdigit())
                && !s.bytes().all(|c| c == b'0')
        };
        self.repository == repo
            && !repo.is_empty()
            && !a.author.trim().is_empty()
            && !a.reviewer.trim().is_empty()
            && !a.author.eq_ignore_ascii_case(&a.reviewer)
            && a.reviewer_type == "User"
            && !a.reviewer.ends_with("[bot]")
            && self.authorized_reviewers.contains(&a.reviewer)
            && a.pull_request > 0
            && a.review_id > 0
            && a.state == "APPROVED"
            && sha(&a.reviewed_commit)
            && sha(&a.merge_commit)
            && a.digest == digest
    }
}

#[derive(Default, Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Adequacy {
    pub candidates: usize,
    pub accepted: usize,
    pub approvals: usize,
    pub stale_approvals: usize,
    pub independent_evidence: usize,
    pub satisfiable: usize,
    pub non_vacuous: usize,
    pub implication_proved: usize,
    pub required_mutations: usize,
    pub detected_mutations: usize,
    pub source_proved: usize,
    pub executable_proved: usize,
    pub conflicts: usize,
    pub unsupported: usize,
}
