use contracts_schema::expectations::{Binding, Expectation};
use contracts_verify::expectations::check;
use std::fs;

fn example() -> (tempfile::TempDir, Expectation) {
    let repo = tempfile::tempdir().unwrap();
    fs::write(
        repo.path().join("limit.cc"),
        "int limit(int x) { return x; }\n",
    )
    .unwrap();
    fs::write(repo.path().join("limit.cc.contracts.hpp"), r#"
//@ target limit(int)
//@ bind {"canonical_signature":"int (int)","id":"clang:limit","owner":{"column":5,"file":"limit.cc","line":1,"offset":4},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires x >= 0
//@ ensures result == x
//@ throws false
int c_limit(int x);
"#).unwrap();
    (
        repo,
        Expectation {
            id: "positive".into(),
            behavior: "preserve positive input".into(),
            profiles: vec!["dev".into()],
            assumptions: vec![],
            exclusions: vec![],
            evidence: vec!["spec.md".into()],
            trigger: "x > 0".into(),
            property: "result > 0".into(),
            binding: Binding::Function {
                source: "limit.cc".into(),
                sidecar: "limit.cc.contracts.hpp".into(),
                target_id: "clang:limit".into(),
            },
            require_executable: false,
            required_mutations: vec![],
        },
    )
}

#[test]
fn independent_implication_and_domain_controls() {
    let (repo, mut e) = example();
    let verify = |e: &Expectation, prove| check(repo.path(), e, "dev", &[], prove);
    verify(&e, false).unwrap();
    if contracts_antt::AnTTRunner::discover().is_ok() {
        let receipt = verify(&e, true).unwrap();
        assert_eq!(
            receipt["expectation"]["dual_kernel"]["axioms_none_count"],
            2
        );
        assert_eq!(
            receipt["implementation"]["dual_kernel"]["axioms_none_count"],
            1
        );
    }
    e.trigger = "x < 0 && x > 0".into();
    assert!(verify(&e, false).unwrap_err().contains("reachable"));
    e.trigger = "x > 0".into();
    e.property = "x > 0".into();
    assert!(verify(&e, false).unwrap_err().contains("non-vacuous"));
    e.trigger = "x >= -1".into();
    e.property = "result == x".into();
    assert!(verify(&e, true).unwrap_err().contains("domain refuted"));
    e.trigger = "x > 0".into();
    let p = repo.path().join("limit.cc.contracts.hpp");
    fs::write(
        &p,
        fs::read_to_string(&p)
            .unwrap()
            .replace("result == x", "result >= 0"),
    )
    .unwrap();
    assert!(verify(&e, true)
        .unwrap_err()
        .contains("implication refuted"));
}

#[test]
fn mutation_requires_checked_behavioral_refutation() {
    let (repo, e) = example();
    let run = |after: &str| {
        let edit = serde_json::json!({"before":"return x;","after":after});
        fs::write(repo.path().join("edit.json"), edit.to_string()).unwrap();
        contracts_verify::expectations::mutate(repo.path(), &e, "dev", &[], "edit.json")
    };
    let detected = run("return 0;").unwrap();
    assert!(detected["counterexample"].is_object());
    assert!(run("return (x);").unwrap_err().contains("survived"));
    assert!(run("return x;").unwrap_err().contains("stale"));
    assert!(run("return ;").unwrap_err().contains("compilation failed"));
    assert_eq!(
        fs::read_to_string(repo.path().join("limit.cc")).unwrap(),
        "int limit(int x) { return x; }\n"
    );
}
