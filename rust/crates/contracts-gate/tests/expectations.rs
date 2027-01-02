use contracts_gate::expectations::{assess, Stage};
use contracts_schema::expectations::*;
use contracts_sidecar::expectations::{digest, inventory};
use serde_json::json;
use std::fs;

fn candidate() -> (tempfile::TempDir, Inventory) {
    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir(tmp.path().join("contracts")).unwrap();
    fs::write(tmp.path().join("intent.md"), "keep the flag set").unwrap();
    let inv: Inventory = serde_json::from_value(json!({
        "repository":"org/project","expectations":[{
            "id":"retain","behavior":"keep flag set","profiles":["debug"],
            "evidence":["intent.md"],"assumptions":[],"exclusions":[],
            "trigger":"flag","property":"after",
            "binding":{"kind":"transition","operations":["step"],"fairness":[],
                       "variables":{"flag":"bool","after":"bool"}},
            "require_executable":false
        }]
    }))
    .unwrap();
    fs::write(tmp.path().join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    (tmp, inv)
}

fn integration(digest: &str) -> Integration {
    serde_json::from_value(json!({
        "repository":"org/project","authorized_reviewers":["reviewer","AUTHOR","test[bot]"],
        "accepted":{"retain":{"pull_request":1,"review_id":2,"digest":digest,
           "reviewed_commit":"1".repeat(40),"merge_commit":"2".repeat(40),
           "author":"author","reviewer":"reviewer","reviewer_type":"User","state":"APPROVED"}}
    }))
    .unwrap()
}

#[test]
fn inventory_cannot_select_or_suppress_mutations() {
    let (repo, inv) = candidate();
    let mut value = json!(inv);
    for edits in [json!([]), json!(["edit.json"])] {
        value["expectations"][0]["required_mutations"] = edits;
        fs::write(repo.path().join(MANIFEST), value.to_string()).unwrap();
        assert!(inventory(repo.path()).unwrap_err().contains("unknown field"));
    }
}

#[test]
fn review_binds_semantics_scope_and_evidence() {
    let (tmp, inv) = candidate();
    let e = &inv.expectations[0];
    let hash = |e: &Expectation| digest(tmp.path(), &inv.repository, e).unwrap();
    let original = hash(e);
    let p = integration(&original);
    let current =
        |p: &Integration, e: &Expectation| p.approves(&inv.repository, "retain", &hash(e));
    assert!(current(&p, e));
    for name in ["AUTHOR", "test[bot]", "outsider"] {
        let mut invalid = p.clone();
        invalid.accepted.get_mut("retain").unwrap().reviewer = name.to_owned();
        assert!(!current(&invalid, e));
    }
    let mut changed = e.clone();
    changed.assumptions.push("flag".into());
    assert!(!current(&p, &changed));
    changed = e.clone();
    changed.profiles.clear();
    assert!(!current(&p, &changed));
    fs::write(tmp.path().join("intent.md"), "clear the flag").unwrap();
    assert!(!current(&p, e));
}

#[test]
fn release_requires_coverage_of_every_project_profile_and_the_trusted_scope() {
    let (repo, _) = candidate();
    let profiles = serde_json::from_value(json!({"debug":{},"release":{}})).unwrap();
    let policy = tempfile::NamedTempFile::new().unwrap();
    let mut integration = integration(&"a".repeat(64));
    integration.accepted.clear();
    let run = |stage| assess(repo.path(), &profiles, Some(policy.path()), stage);
    fs::write(policy.path(),serde_json::to_vec(&integration).unwrap()).unwrap();
    for stage in [Stage::Verify, Stage::Approvals] {
        let result = run(stage).unwrap();
        assert!(result.gaps.iter().any(|g|g=="no expectations cover profile release"));
        assert!(result.gaps.iter().any(|g|g.contains("no accepted expectations")));
        assert_eq!(result.results[0]["lifecycle"]["approval"],"unapproved");
    }
    integration = self::integration(&"b".repeat(64));
    fs::write(policy.path(),serde_json::to_vec(&integration).unwrap()).unwrap();
    let stale = run(Stage::Approvals).unwrap();
    assert_eq!(stale.results[0]["lifecycle"]["approval"],"stale");
    assert_eq!(stale.adequacy.stale_approvals, 1);
    integration.repository="other/project".into();
    fs::write(policy.path(),serde_json::to_vec(&integration).unwrap()).unwrap();
    assert!(run(Stage::Verify).unwrap_err().contains("different repository"));
}

#[test]
fn baseline_cannot_be_supplied_by_target_or_deleted_with_inventory() {
    let (tmp, mut inv) = candidate();
    let root = tmp.path();
    let run =
        |path: Option<&std::path::Path>| assess(root, &Default::default(), path, Stage::Verify);
    assert!(run(None)
        .unwrap()
        .gaps
        .iter()
        .any(|s| s.contains("missing trusted")));
    assert!(run(Some(&root.join(MANIFEST)))
        .unwrap_err()
        .contains("outside"));
    let policy = tempfile::NamedTempFile::new().unwrap();
    fs::write(
        policy.path(),
        serde_json::to_vec(&integration(&"a".repeat(64))).unwrap(),
    )
    .unwrap();
    inv.expectations[0].id = "renamed".into();
    fs::write(root.join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    let changed = run(Some(policy.path())).unwrap();
    assert!(changed
        .gaps
        .iter()
        .any(|s| s.contains("unreviewed removal")));
    assert_eq!(changed.adequacy.stale_approvals, 1);
    inv.expectations[0].profiles.push("debug".into());
    fs::write(root.join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    assert!(inventory(root).is_err());
    fs::remove_file(root.join(MANIFEST)).unwrap();
    let deleted = run(Some(policy.path())).unwrap();
    assert_eq!(deleted.adequacy.stale_approvals, 1);
    assert!(deleted
        .gaps
        .iter()
        .any(|s| s.contains("missing expectation inventory")));
}

#[test]
fn model_witnesses_are_distinct_from_source_proofs() {
    let (tmp, mut inv) = candidate();
    let mut profiles = std::collections::BTreeMap::new();
    profiles.insert(
        "debug".into(),
        serde_json::from_value(json!({"mode":"debug"})).unwrap(),
    );
    let verify = |stage| assess(tmp.path(), &profiles, None, stage).unwrap();
    let checked = verify(Stage::Validate);
    assert!(checked.gaps.is_empty());
    assert_eq!(checked.adequacy.non_vacuous, 1);
    let status = &checked.results[0]["lifecycle"];
    assert_eq!(status["state"], "validated");
    assert_eq!(status["approval"], "not-checked");
    assert_eq!(status["proof"], "not-checked");
    let requested = verify(Stage::Verify);
    let status = &requested.results[0]["lifecycle"];
    assert_eq!(status["state"], "validated");
    assert_eq!(status["approval"], "missing-baseline");
    assert_eq!(status["proof"], "incomplete");
    assert_eq!(status["verification"], "blocked");
    assert_eq!(checked.adequacy.source_proved, 0);
    assert_eq!(verify(Stage::Prove).adequacy.unsupported, 1);
    inv.expectations[0].assumptions.push("!flag".into());
    fs::write(tmp.path().join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    let unreachable = verify(Stage::Validate);
    assert!(unreachable.gaps.iter().any(|g|g.contains("unreachable trigger")));
    assert_eq!(unreachable.results[0]["lifecycle"]["validation"], "incomplete");
    let spec = &unreachable.results[0]["profiles"]["specification"];
    assert!(spec["premises"].is_object() && spec["trigger"].is_null());
    inv.expectations[0].assumptions.push("flag".into());
    fs::write(tmp.path().join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    assert!(verify(Stage::Validate).gaps.iter().any(|g|g.contains("inconsistent transition premises")));
    let Binding::Transition { variables, .. } = &mut inv.expectations[0].binding else {unreachable!()};
    variables.insert("count".into(),Sort::Integer);
    inv.expectations[0].assumptions = vec!["count > 1000".into()];
    fs::write(tmp.path().join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    assert!(verify(Stage::Validate).gaps.iter().any(|g|g.contains("inconclusive")));
}

#[test]
fn opposing_observations_block_validation() {
    let (tmp, mut inv) = candidate();
    let entry = &mut inv.expectations[0];
    entry.assumptions = vec!["flag".into(), "true".into()];
    let Binding::Transition { operations, .. } = &mut entry.binding else { unreachable!() };
    operations.push("other".into());
    let mut negative = entry.clone();
    negative.assumptions.reverse();
    let Binding::Transition { operations, .. } = &mut negative.binding else { unreachable!() };
    operations.reverse();
    negative.id = "flip".into();
    negative.property = "!after".into();
    inv.expectations.push(negative);
    fs::write(tmp.path().join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    let profiles = [(
        "debug".into(),
        serde_json::from_value(json!({"mode":"debug"})).unwrap(),
    )]
    .into();
    let result = assess(tmp.path(), &profiles, None, Stage::Validate).unwrap();
    assert_eq!(result.adequacy.conflicts, 1);
    for (row, other) in result.results.iter().zip(["flip","retain"]) {
        assert_eq!(row["lifecycle"]["conflicts"], json!([other]));
        assert_eq!(row["lifecycle"]["validation"], "incomplete");
        assert_eq!(row["lifecycle"]["state"], "formalized");
    }
    assert!(result
        .gaps
        .iter()
        .any(|g| g.contains("conflicting observations")));
}

#[test]
fn protocol_omissions_never_count_as_detected_source_mutations() {
    let (repo, mut inv) = candidate();
    let root = repo.path();
    inv.expectations[0].evidence.push("response.json".into());
    fs::write(root.join(MANIFEST), serde_json::to_vec(&inv).unwrap()).unwrap();
    fs::write(root.join("response.json"), include_str!("../../../../examples/protocol/drain.json")).unwrap();
    let profiles = [("debug".to_owned(), serde_json::from_value(json!({})).unwrap())].into();
    let checked = assess(root, &profiles, None, Stage::Mutate).unwrap();
    let control = &checked.results[0]["profiles"]["protocols"]["response.json"];
    assert_eq!(control["baseline"]["scope"], "model-only");
    assert_eq!(control["omissions"][0]["outcome"], "model-counterexample");
    assert_eq!(checked.adequacy.detected_mutations, 0);
    assert_eq!(checked.adequacy.source_proved, 0);
    assert!(!checked.gaps.is_empty());
}

#[test]
fn response_omissions_must_match_the_declared_fairness() {
    let (repo, mut inventory) = candidate();
    let root = repo.path();
    let e = &mut inventory.expectations[0];
    e.evidence.push("response.json".into());
    let Binding::Transition {
        variables,
        fairness,
        ..
    } = &mut e.binding
    else {
        unreachable!()
    };
    variables.insert("executor".into(), Sort::Bool);
    variables.insert("unrelated".into(), Sort::Bool);
    fairness.push("executor".into());
    let mut model: serde_json::Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/drain.json")).unwrap();
    model["claims"][0]["services"] = json!(["executor"]);
    fs::write(root.join("response.json"), model.to_string()).unwrap();
    let profiles = [(
        "debug".to_owned(),
        serde_json::from_value(json!({})).unwrap(),
    )]
    .into();
    let gap = |inv: &Inventory| {
        fs::write(root.join(MANIFEST), serde_json::to_vec(inv).unwrap()).unwrap();
        assess(root, &profiles, None, Stage::Prove)
            .unwrap()
            .gaps
            .iter()
            .any(|reason| reason.contains("lacks a checked response model"))
    };
    assert!(!gap(&inventory));
    let Binding::Transition { fairness, .. } = &mut inventory.expectations[0].binding else {
        unreachable!()
    };
    fairness[0] = "unrelated".into();
    assert!(gap(&inventory));
}
