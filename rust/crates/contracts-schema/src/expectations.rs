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
    pub require_executable: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Binding {
    RustBoolean {
        source: String,
        qualified_name: String,
        parameters: Vec<String>,
        #[serde(deserialize_with = "unique_bindings")]
        targets: BTreeMap<String, String>,
    },
    RustRollback {
        source: String,
        qualified_name: String,
        parameters: Vec<String>,
        #[serde(deserialize_with = "unique_bindings")]
        targets: BTreeMap<String, String>,
    },
    RustScalar {
        source: String,
        qualified_name: String,
        parameters: Vec<String>,
        #[serde(deserialize_with = "unique_bindings")]
        targets: BTreeMap<String, String>,
        /// A reviewed, concrete trigger witness. Domain and implication
        /// obligations still quantify over every machine input.
        #[serde(deserialize_with = "unique_bindings")]
        activation: BTreeMap<String, u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        response: Option<RustResponse>,
    },
    Function {
        source: String,
        sidecar: String,
        target_id: String,
    },
    Transition {
        #[serde(deserialize_with = "unique_bindings")]
        variables: BTreeMap<String, Sort>,
        operations: Vec<String>,
        fairness: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        implementation: Option<Box<Implementation>>,
    },
}

/// In a sequence of synchronous calls, each return becomes the next
/// value of `state`. Assume `recurring` is asserted infinitely often.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RustResponse {
    pub state: String,
    pub recurring: String,
    pub goal: bool,
}

/// The default map deserializer silently keeps the last occurrence. Reject
/// duplicates before hashing the parsed property or resolving any operation.
fn unique_bindings<'de, D, T>(deserializer: D) -> Result<BTreeMap<String, T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    use serde::de::{Error, MapAccess, Visitor};

    struct Bindings<T>(std::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> Visitor<'de> for Bindings<T> {
        type Value = BTreeMap<String, T>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a map of unique, nonempty identifiers")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut bindings = BTreeMap::new();
            while let Some(key) = map.next_key::<String>()? {
                if key.trim().is_empty() || bindings.contains_key(&key) {
                    return Err(A::Error::custom(format!(
                        "empty or duplicate binding {key:?}"
                    )));
                }
                bindings.insert(key, map.next_value()?);
            }
            Ok(bindings)
        }
    }
    deserializer.deserialize_map(Bindings(std::marker::PhantomData))
}

/// A reviewed map from semantic operations to definitions in one C++ record.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Implementation {
    pub source: String,
    pub sidecar: String,
    pub record: String,
    /// Reviewed object projection. Its content is part of the evidence graph.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_model: Option<String>,
    #[serde(deserialize_with = "unique_bindings")]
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

#[cfg(test)]
mod binding_tests {
    use super::*;

    #[test]
    fn transition_identifiers_are_unique_before_canonicalization() {
        let valid =
            r#"{"kind":"transition","variables":{"x":"bool"},"operations":["op"],"fairness":[]}"#;
        let parsed: Binding = serde_json::from_str(valid).unwrap();
        let bytes = serde_json::to_vec(&parsed).unwrap();
        let roundtrip: Binding = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(parsed, roundtrip);
        for bad in [r#""x":"integer","x""#, r#""x":"bool","\u0078""#, r#"" ""#] {
            let input = valid.replace(r#""x""#, bad);
            let err = serde_json::from_str::<Binding>(&input).unwrap_err();
            assert!(err.to_string().contains("duplicate binding"), "{err}");
        }
    }

    #[test]
    fn repeated_method_cannot_replace_an_operation() {
        let input = r#"{"source":"a","sidecar":"b","record":"R","methods":{
            "op":{"target_id":"1","symbol":"s","signature":"sig"},
            "op":{"target_id":"2","symbol":"t","signature":"sig"}
        }}"#;
        let err = serde_json::from_str::<Implementation>(input).unwrap_err();
        assert!(err.to_string().contains("duplicate binding"), "{err}");
    }
}
