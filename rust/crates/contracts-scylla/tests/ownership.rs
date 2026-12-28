use contracts_scylla::canonical_digest;
use contracts_scylla::ownership::{materialize, registration};
use serde_json::{json, Value};

const MARKER: &str = "-- MIR TRANSACTIONS";

fn sample() -> Value {
    // Retained dev MIR for the four methods. Source spans and unrelated
    // definition fields have been removed to keep the test input small.
    serde_json::from_str(include_str!("fixtures/ownership/dev.json")).unwrap()
}

fn method<'a>(profile: &'a mut Value, name: &str) -> &'a mut Value {
    profile["definitions"]
        .as_object_mut()
        .unwrap()
        .values_mut()
        .find(|row| row["name"].as_str().unwrap().ends_with(name))
        .unwrap()
}

#[test]
fn projects_completed_prefix_before_each_failing_call() {
    let profile = sample();
    let record = registration(&profile).unwrap();
    assert_eq!(
        record["path"],
        json!({"joined":4,"wrap":5,"access":6,"borrow":7,"insert":8})
    );
    assert_eq!(record["handoff"], 9);
    assert_eq!(
        record["cleanup"],
        json!({"access":[13,14],"borrow":[13,14],"insert":[13,14]})
    );
    assert!(
        profile["definitions"][record["id"].as_str().unwrap()]["name"]
            .as_str()
            .unwrap()
            .ends_with("::spawn")
    );
    for (id, row) in profile["definitions"].as_object().unwrap() {
        assert_eq!(record["compiler"][id], canonical_digest(row).unwrap());
    }
    let rendered = materialize(&record, MARKER).unwrap();
    assert_eq!(
        rendered,
        "abbrev accessFailure : ℕ → Trace
accessFailure task = unlock (destroy (wrap (joined task)))

abbrev borrowFailure : ℕ → Trace
borrowFailure task = unlock (destroy (access (wrap (joined task))))

abbrev insertFailure : ℕ → Trace
insertFailure task = unlock (destroy (borrow (access (wrap (joined task)))))

abbrev success : ℕ → Trace
success task = unlock (transfer (insert (borrow (access (wrap (joined task))))))"
    );
}

#[test]
fn agreeing_graphs_cannot_skip_the_guard() {
    for pc in [6, 7, 8] {
        let mut profile = sample();
        let spawn = method(&mut profile, "::spawn");
        let edge = &mut spawn["boundaries"]["exit_flow"][0][pc];
        edge["successors"][1] = json!(14);
        edge["unwind"] = json!(14);
        spawn["cleanup_effects"]["blocks"][pc]["successors"][1] = json!(14);
        assert!(registration(&profile)
            .unwrap_err()
            .contains("wrong registration drop"));
    }
}

#[test]
fn rejects_temporary_moves_across_fallible_calls() {
    for (pc, local) in [(6, 11), (7, 3), (8, 11)] {
        let mut profile = sample();
        let blocks = &mut method(&mut profile, "::spawn")["cleanup_effects"]["blocks"];
        blocks[pc]["statements"]
            .as_array_mut()
            .unwrap()
            .push(json!({"dest":[90],"value":{"move":[local]}}));
        blocks[pc + 1]["statements"]
            .as_array_mut()
            .unwrap()
            .insert(0, json!({"dest":[local],"value":{"move":[90]}}));
        assert!(registration(&profile)
            .unwrap_err()
            .contains("cleanup local"));
    }
}

#[test]
fn unlock_cannot_loop_back_to_guard_drop() {
    let mut profile = sample();
    let spawn = method(&mut profile, "::spawn");
    for path in ["/cleanup_effects/blocks/14", "/boundaries/exit_flow/0/14"] {
        let lock = spawn.pointer_mut(path).unwrap();
        lock["successors"] = json!([13]);
        lock["normal"] = json!(13);
    }
    assert!(registration(&profile)
        .unwrap_err()
        .contains("nonterminating registration cleanup"));
}

#[test]
fn second_cleanup_unlock_is_rejected_even_without_a_cycle() {
    let mut profile = sample();
    let spawn = method(&mut profile, "::spawn");
    for path in ["/cleanup_effects/blocks", "/boundaries/exit_flow/0"] {
        let blocks = spawn.pointer_mut(path).unwrap().as_array_mut().unwrap();
        let mut second = blocks[14].clone();
        if second.get("block").is_some() {
            second["block"] = json!(blocks.len());
        }
        blocks[14]["successors"] = json!([blocks.len()]);
        blocks[14]["normal"] = json!(blocks.len());
        blocks.push(second);
    }
    assert!(registration(&profile)
        .unwrap_err()
        .contains("unexpected registration unlock"));
}

#[test]
fn cannot_transfer_after_unlock() {
    let mut profile = sample();
    let blocks = &mut method(&mut profile, "::spawn")["cleanup_effects"]["blocks"];
    let assignments = blocks[9]["statements"].take();
    blocks[9]["statements"] = json!([]);
    blocks[10]["statements"] = assignments;
    assert!(registration(&profile)
        .unwrap_err()
        .contains("before unlock"));
}

#[test]
fn rejects_lost_moves_wrong_borrows_and_cleanup_mutations() {
    for (path, value) in [
        ("/5/args/0", json!({"copy":[12]})),
        ("/6/statements/5/value/mut/0", json!(1)),
        ("/7/statements/4/value/ref/0", json!(3)),
        ("/8/args/1", json!({"move":[17]})),
        ("/9/statements/6/value", json!({"copy":[11]})),
        ("/9/statements/9/value/fields/0", json!({"copy":[21]})),
        ("/9/statements/7/value/variant", json!("None")),
        ("/13/local", json!(12)),
        ("/14/local", json!(2)),
        ("/13/successors/0", json!(15)),
        ("/3/statements/2/value/variant", json!("Some")),
    ] {
        let mut profile = sample();
        let blocks = &mut method(&mut profile, "::spawn")["cleanup_effects"]["blocks"];
        *blocks.pointer_mut(path).unwrap() = value;
        assert!(
            registration(&profile).is_err(),
            "accepted mutation at {path}"
        );
    }
}

#[test]
fn checks_poison_recovery_compaction_and_shutdown() {
    for (name, path, value) in [
        (
            "::lock_registry",
            "/blocks/2/args/1/function",
            json!("panic"),
        ),
        (
            "::push",
            "/closures/0/effects/blocks/1/statements/1/value/operation",
            json!("Identity"),
        ),
        (
            "::push",
            "/blocks/2/statements/1/value/operation",
            json!("Ne"),
        ),
        ("::push", "/blocks/8/args/1", json!({"copy":[18]})),
        (
            "::stop_all_no_wait",
            "/blocks/2/statements/1/value",
            json!(false),
        ),
        (
            "::stop_all_no_wait",
            "/blocks/10/statements/4/value/ref/0",
            json!(14),
        ),
        (
            "::stop_all_no_wait",
            "/blocks/13/statements/0/clear",
            json!(14),
        ),
    ] {
        let mut profile = sample();
        let graph = &mut method(&mut profile, name)["cleanup_effects"];
        *graph.pointer_mut(path).unwrap() = value;
        assert!(
            registration(&profile).is_err(),
            "accepted mutation in {name} at {path}"
        );
    }
}

#[test]
fn requires_unique_definitions_and_bound_targets() {
    let mut profile = sample();
    profile["definitions"]["duplicate"] = method(&mut profile, "::push").clone();
    assert!(registration(&profile).is_err());
    let mut profile = sample();
    let spawn = method(&mut profile, "::spawn");
    spawn["cleanup_effects"]["blocks"][8]["def_hash"] = json!("different");
    spawn["boundaries"]["calls"][6]["target"] = json!("different");
    assert!(registration(&profile)
        .unwrap_err()
        .contains("different registry target"));
}

#[test]
fn rejects_bad_template_or_incomplete_record() {
    let mut record = registration(&sample()).unwrap();
    assert!(materialize(&record, "").is_err());
    assert!(materialize(&record, &MARKER.repeat(2)).is_err());
    record["cleanup"]["insert"] = json!([14, 13]);
    assert!(materialize(&record, MARKER).is_err());
    record["cleanup"].as_object_mut().unwrap().remove("access");
    assert!(materialize(&record, MARKER).is_err());
}
