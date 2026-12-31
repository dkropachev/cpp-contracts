use contracts_schema::expectations::{Binding, Expectation};
use contracts_verify::expectations::{check, CompilationInputs, ScalarError};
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
    assert!(verify(&e, false).unwrap().gaps.is_empty());
    if contracts_antt::AnTTRunner::discover().is_ok() {
        let result = verify(&e, true).unwrap();
        assert!(result.gaps.is_empty());
        assert!(result.implication_proved && result.source_proved);
        let receipt = result.evidence;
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
    assert!(verify(&e, false)
        .unwrap()
        .gaps
        .iter()
        .any(|gap| gap.contains("reachable")));
    e.trigger = "x > 0".into();
    e.property = "x > 0".into();
    assert!(verify(&e, false)
        .unwrap()
        .gaps
        .iter()
        .any(|gap| gap.contains("non-vacuous")));
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(matches!(verify(&e, true), Err(ScalarError::Invalid(_))));
        return;
    }
    e.trigger = "x >= -1".into();
    e.property = "result == x".into();
    let domain = verify(&e, true).unwrap();
    assert!(domain.gaps.iter().any(|gap| gap.contains("domain refuted")));
    let replay = |receipt: &serde_json::Value, role: &str| {
        use contracts_verify::vc::{verify_counterexample_against_vc, VcOutcome, VcResult};
        let result: VcResult =
            serde_json::from_value(receipt["obligations"][role].clone()).unwrap();
        let VcOutcome::Refuted(example) = result.outcome else {
            panic!("missing checked counterexample")
        };
        assert!(verify_counterexample_against_vc(&result.vc, &example));
    };
    replay(&domain.evidence, "domain");
    e.trigger = "x > 0".into();
    let p = repo.path().join("limit.cc.contracts.hpp");
    fs::write(
        &p,
        fs::read_to_string(&p)
            .unwrap()
            .replace("result == x", "result >= 0"),
    )
    .unwrap();
    let result = verify(&e, true).unwrap();
    assert!(result
        .gaps
        .iter()
        .any(|gap| gap.contains("implication refuted")));
    replay(&result.evidence, "implication");
    assert!(result.satisfiable && result.non_vacuous);
    assert!(result.source_proved && !result.implication_proved && !result.unsupported);
    fs::write(
        &p,
        fs::read_to_string(&p)
            .unwrap()
            .replace("result >= 0", "result == x"),
    )
    .unwrap();
    fs::write(
        repo.path().join("limit.cc"),
        "int limit(int x) { return 0; }",
    )
    .unwrap();
    let result = verify(&e, true).unwrap();
    assert!(result.implication_proved && !result.source_proved && !result.unsupported);
    assert!(result.evidence["implementation_conditions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["outcome"]["status"] == "refuted"));
}

#[test]
fn mutation_requires_checked_behavioral_refutation() {
    let (repo, e) = example();
    fs::write(repo.path().join("edit.json"), "{").unwrap();
    assert!(matches!(
        CompilationInputs::default().mutate(repo.path(), &e, "dev", &[], "edit.json"),
        Err(ScalarError::Invalid(_))
    ));
    let run = |after: &str| {
        let edit = serde_json::json!({"before":"return x;","after":after});
        fs::write(repo.path().join("edit.json"), edit.to_string()).unwrap();
        CompilationInputs::default().mutate(repo.path(), &e, "dev", &[], "edit.json")
    };
    let detected = run("return 0;").unwrap();
    assert!(detected["counterexample"].is_object());
    assert!(
        matches!(run("return (x);"), Err(ScalarError::Failed(reason)) if reason.contains("survived"))
    );
    assert!(
        matches!(run("return x;"), Err(ScalarError::Invalid(reason)) if reason.contains("stale"))
    );
    assert!(
        matches!(run("return ;"), Err(ScalarError::Failed(reason)) if reason.contains("compilation failed"))
    );
    assert_eq!(
        fs::read_to_string(repo.path().join("limit.cc")).unwrap(),
        "int limit(int x) { return x; }\n"
    );
}

#[test]
fn streamed_functions_do_not_invent_global_values_or_callee_effects() {
    let (repo, e) = example();
    for implementation in [
        "extern const int outside; return outside;",
        "return sizeof(int);",
        r#"return "fixed"[0];"#,
        "extern int compute(int); return compute(x);",
    ] {
        let source = format!("int limit(int x) {{ {implementation} }}\n");
        fs::write(repo.path().join("limit.cc"), source).unwrap();
        let reason = check(repo.path(), &e, "dev", &[], false).unwrap_err();
        assert!(
            reason
                .to_string()
                .contains("missing translation unit context"),
            "{reason}"
        );
    }
}

#[test]
fn immutable_parameters_and_acyclic_control_flow() {
    let (repo, e) = example();
    let run = |body: &str| {
        fs::write(
            repo.path().join("limit.cc"),
            format!("int limit(int x) {{ {body} }}\n"),
        )
        .unwrap();
        check(repo.path(), &e, "dev", &[], false)
    };
    assert!(
        matches!(run("x = 0; return x;"), Err(ScalarError::Unsupported(reason)) if reason.contains("immutable parameters"))
    );
    assert!(matches!(
        run("while (x) {} return x;"),
        Err(ScalarError::Unsupported(_))
    ));
    for body in [
        "int& r = x; r = 0; return x;",
        "using Ref = int&; Ref r = x; r = 0; return x;",
        "int* p = &x; *p = 0; return x;",
    ] {
        assert!(
            matches!(run(body), Err(ScalarError::Unsupported(_))),
            "{body}"
        );
    }
    let merged = run("int y; if (x) y = x; else y = 0; return y;").unwrap();
    assert!(merged.gaps.is_empty());
}

#[test]
fn matching_location_and_short_name_cannot_replace_scope() {
    let (repo, e) = example();
    let sidecar = repo.path().join("limit.cc.contracts.hpp");
    let source = repo.path().join("limit.cc");
    let original = "namespace a { int limit(int x) { return x; } }\n";
    let offset = original.find("limit").unwrap();
    fs::write(&source, original).unwrap();
    fs::write(
        &sidecar,
        fs::read_to_string(&sidecar)
            .unwrap()
            .replace("target limit(", "target a::limit(")
            .replace("\"column\":5", &format!("\"column\":{}", offset + 1))
            .replace("\"offset\":4", &format!("\"offset\":{offset}")),
    )
    .unwrap();
    let run = || check(repo.path(), &e, "dev", &[], false);
    assert!(run().unwrap().gaps.is_empty());
    fs::write(source, original.replace("namespace a", "namespace b")).unwrap();
    assert!(
        matches!(run(), Err(ScalarError::Unsupported(reason)) if reason.contains("identity differs"))
    );
}

#[test]
fn effective_compilation_database_selects_the_live_definition() {
    let (repo, e) = example();
    let root = repo.path();
    let db = root.join("override.json");
    let source = root.join("limit.cc");
    fs::write(
        &source,
        "int limit(int x) {\n#ifdef OVERRIDE\nx = 0;\n#endif\nreturn x; }",
    )
    .unwrap();
    fs::write(&db, serde_json::json!([{"directory":root,"file":source,"arguments":["clang++","-DOVERRIDE","-c",source]}]).to_string()).unwrap();
    let config = serde_json::from_value(serde_json::json!({"std":"c++20","mode":"dev"})).unwrap();
    let run = |database| {
        let flags = CompilationInputs::default()
            .profile_flags(root, &e, "dev", &config, database, None)
            .unwrap();
        check(root, &e, "dev", &flags, false)
    };
    assert!(run(None).unwrap().gaps.is_empty());
    assert!(
        matches!(run(Some(&db)), Err(ScalarError::Unsupported(reason)) if reason.contains("immutable parameters"))
    );
}

#[test]
fn transition_search_retains_each_witness_independently() {
    use contracts_schema::expectations::Sort;
    use contracts_verify::expectations::transition_witnesses;
    let (_repo, mut e) = example();
    e.binding = Binding::Transition {
        variables: [("flag".into(), Sort::Bool)].into(),
        operations: vec!["step".into()],
        implementation: None,
        fairness: vec![],
    };
    e.trigger = "flag".into();
    e.property = "flag".into();
    let result = transition_witnesses(&e).unwrap();
    assert!(result.satisfying.is_some() && result.non_vacuity.is_none());
    e.property = "!flag".into();
    let result = transition_witnesses(&e).unwrap();
    assert!(result.satisfying.is_none() && result.non_vacuity.is_some());
}

#[test]
fn function_review_binds_selector_signature_template_and_parameter_identity() {
    use contracts_sidecar::expectations::digest;
    let (repo, e) = example();
    let root = repo.path();
    let path = root.join("limit.cc.contracts.hpp");
    let sidecar = fs::read_to_string(&path).unwrap();
    fs::write(root.join("spec.md"), "preserve positive inputs").unwrap();
    let hash = || digest(root, "org/project", &e).unwrap();
    let original = hash();
    for edited in [
        sidecar.replace("target limit(", "target alternate("),
        sidecar.replace("int (int)", "long (int)"),
        sidecar.replace(
            "\"template_context\":[]",
            "\"template_context\":[\"Other\"]",
        ),
        sidecar.replace("c_limit(int x)", "c_limit(int y)"),
    ] {
        fs::write(&path, edited).unwrap();
        assert_ne!(hash(), original);
    }
    fs::write(&path, sidecar.replace("\"line\":1", "\"line\":2")).unwrap();
    assert_eq!(hash(), original);
}

#[test]
fn source_parameter_names_must_match_reviewed_positions() {
    let (repo, e) = example();
    let root = repo.path();
    fs::write(root.join("limit.cc"), "int limit(int y) { return y; }").unwrap();
    assert!(
        matches!(check(root,&e,"dev",&[],false),Err(ScalarError::Unsupported(reason)) if reason.contains("parameter identity"))
    );
}

#[test]
fn grouped_extraction_keeps_distinct_goals() {
    let (repo, e) = example();
    let root = repo.path();
    let mut tautology = e.clone();
    tautology.id = "tautological".into();
    tautology.property = "x > 0".into();
    let results =
        CompilationInputs::default().check_group(root, &[&e, &tautology], "dev", &[], false);
    let first = results[&e.id].as_ref().unwrap();
    let second = results[&tautology.id].as_ref().unwrap();
    assert!(first.gaps.is_empty());
    assert!(first.non_vacuous && !second.non_vacuous);
    assert_ne!(first.evidence["cfg"], second.evidence["cfg"]);
}

#[test]
fn assessment_rechecks_original_and_mutated_translation_unit_inputs() {
    let (repo, e) = example();
    let root = repo.path();
    let source = root.join("limit.cc");
    let db = root.join("compile_commands.json");
    let header = root.join("limit.h");
    let mutant_header = root.join("mutant.h");
    let edit = root.join("edit.json");
    fs::write(
        &source,
        "int limit(int x) { return x; }\n#include \"limit.h\"\n",
    )
    .unwrap();
    fs::write(&header, "#define OFFSET 3\n").unwrap();
    fs::write(&mutant_header, "#define REPLACEMENT 0\n").unwrap();
    fs::write(
        &db,
        serde_json::json!([{"directory":root,"file":source,"arguments":["clang++","-c",source]}])
            .to_string(),
    )
    .unwrap();
    fs::write(&edit,serde_json::json!({"before":"return x;", "after":"\n#include \"mutant.h\"\nreturn REPLACEMENT;"}).to_string()).unwrap();
    let config = serde_json::from_value(serde_json::json!({"std":"c++20","mode":"dev"})).unwrap();
    let mut inputs = CompilationInputs::default();
    let flags = inputs
        .profile_flags(root, &e, "dev", &config, Some(&db), None)
        .unwrap();
    let group = inputs.check_group(root, &[&e], "dev", &flags, false);
    assert!(group[&e.id].as_ref().unwrap().gaps.is_empty());
    inputs.mutate(root, &e, "dev", &flags, "edit.json").unwrap();
    inputs.verify_live().unwrap();
    for path in [&source, &header, &db, &mutant_header, &edit] {
        let saved = fs::read(path).unwrap();
        fs::write(path, "changed").unwrap();
        assert!(
            inputs.verify_live().is_err(),
            "missed drift in {}",
            path.display()
        );
        fs::write(path, saved).unwrap();
    }
    inputs.verify_live().unwrap();
}

#[test]
fn profile_dialect_and_mode_match_explicit_flags_with_and_without_database() {
    let (repo, mut e) = example();
    let root = repo.path();
    let source = root.join("limit.cc");
    let db = root.join("compile_commands.json");
    let sidecar = root.join("limit.cc.contracts.hpp");
    e.profiles = vec!["c++23-dev".into()];
    fs::write(
        &sidecar,
        fs::read_to_string(&sidecar)
            .unwrap()
            .replace("\"dev\"", "\"c++23-dev\""),
    )
    .unwrap();
    fs::write(&source, "int limit(int x) {\n#if __cplusplus < 202100L || !defined(__OPTIMIZE__)\nx=0;\n#endif\nreturn x; }").unwrap();
    fs::write(&db, serde_json::json!([{"directory":root,"file":source,"arguments":["clang++","-std=c++17","-c",source]}]).to_string()).unwrap();
    let implicit = serde_json::from_value(serde_json::json!({})).unwrap();
    let explicit = serde_json::from_value(serde_json::json!({"std":"c++23","mode":"dev"})).unwrap();
    let mut inputs = CompilationInputs::default();
    for database in [None, Some(db.as_path())] {
        let flags = inputs
            .profile_flags(root, &e, "c++23-dev", &implicit, database, None)
            .unwrap();
        let named = inputs
            .profile_flags(root, &e, "custom", &explicit, database, None)
            .unwrap();
        let shorthand = inputs
            .profile_flags(root, &e, "cpp23-dev", &implicit, database, None)
            .unwrap();
        assert_eq!(flags, shorthand);
        assert_eq!(flags, named);
        assert!(flags.iter().any(|flag| flag == "-std=c++23"));
        assert!(!flags.iter().any(|flag| flag == "-std=c++17"));
        let result = check(root, &e, "c++23-dev", &flags, false).unwrap();
        assert!(result.gaps.is_empty());
    }
    let bare = inputs
        .profile_flags(root, &e, "dev", &implicit, None, None)
        .unwrap();
    assert!(!bare.iter().any(|flag| flag.starts_with("-std=")));
    let from_db = inputs
        .profile_flags(root, &e, "dev", &implicit, Some(&db), None)
        .unwrap();
    assert!(from_db.iter().any(|flag| flag == "-std=c++17"));
    let c = inputs
        .profile_flags(root, &e, "c-gnu11-release", &implicit, Some(&db), None)
        .unwrap();
    assert!(c.iter().any(|flag| flag == "-std=gnu11"));
    assert!(c.iter().any(|flag| flag == "-DNDEBUG"));
}

#[test]
fn automatic_campaign_reextracts_the_selected_definition() {
    use contracts_verify::expectations::mutations::Outcome;
    if contracts_antt::AnTTRunner::discover().is_err() {
        return;
    }
    let (repo, e) = example();
    let source = repo.path().join("limit.cc");
    let text = "int limit(int x) { return x; }\nint other(int x) { return x; }\n";
    fs::write(&source, text).unwrap();
    let run = || CompilationInputs::default().automatic_mutations(repo.path(), &e, "dev", &[]);
    let campaign = run().unwrap();
    let [site] = campaign.observations.as_slice() else {
        panic!("{campaign:?}")
    };
    assert_eq!(site.outcome, Outcome::Detected);
    assert!(site.evidence["result"]["conditions"].is_array());
    assert_eq!(
        site.edit.apply(text).unwrap(),
        "int limit(int x) { return 0; }\nint other(int x) { return x; }\n"
    );
    assert!(site
        .edit
        .apply(&text.replace("return x", "return y"))
        .is_err());
    assert_eq!(
        serde_json::to_value(&campaign).unwrap(),
        serde_json::to_value(run().unwrap()).unwrap()
    );
    assert_eq!(fs::read_to_string(&source).unwrap(), text);
    fs::write(&source, text.replace("return x", "return 0")).unwrap();
    assert!(matches!(run(), Err(ScalarError::Failed(_))));
}

#[test]
fn automatic_campaign_distinguishes_surviving_and_detected_edits() {
    use contracts_verify::expectations::mutations::Outcome;
    if contracts_antt::AnTTRunner::discover().is_err() {
        return;
    }
    let (repo, e) = example();
    let text = "int limit(int x) { if (x > 0) return x; return 0; }\n";
    fs::write(repo.path().join("limit.cc"), text).unwrap();
    let campaign = CompilationInputs::default()
        .automatic_mutations(repo.path(), &e, "dev", &[])
        .unwrap();
    assert!(
        campaign
            .observations
            .iter()
            .any(|o| o.outcome == Outcome::Detected && o.edit.operator == "invert-condition"),
        "{campaign:?}"
    );
    assert!(
        campaign
            .observations
            .iter()
            .any(|o| o.outcome == Outcome::Survived && o.edit.before == "0"),
        "{campaign:?}"
    );
}
