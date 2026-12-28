use contracts_scylla::runtime::{runtime_selection, validate_runtime};
use serde_json::json;
use std::fs;
use tempfile::{tempdir, TempDir};

const RACE: &str =
    "network::connection::stream_slots::tests::stream_slots_fail_all_concurrent_with_allocate";
const QUERY: &str = "client::session::Session::query_unpaged";
const PUBLIC: &str = "scylla::integration session::public_contracts::public_query_observations";

fn logs() -> TempDir {
    let dir = tempdir().unwrap();
    let write = |suite, log| fs::write(dir.path().join(format!("{suite}.log")), log).unwrap();
    for (suite, name) in [
        ("stable", format!("scylla {RACE}")),
        ("integration", PUBLIC.into()),
    ] {
        write(suite, format!(
            "  PASS [  0.02s] (  1/1) {name}\n  Summary [  0.1s] 1 test run: 1 passed (1 slow), 2 skipped\n"
        ));
    }
    write("miri", format!(
        "test {RACE} ... ok\n\
         test slots::stale_responses::one ... ok\n\
         test slots::stale_responses::two ... ok\n\
         test slots::stale_responses::three ... ok\n\
         test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 409 filtered out; finished in 1s\n"
    ));
    write("doctests", format!(
        "test scylla/src/client/session.rs - {QUERY} (line 100) ... ok\n\
         test result: ok. 1 passed; 0 failed; 2 ignored; 0 measured; 3 filtered out; finished in 1s\n\
         test other/src/lib.rs - other (line 4) ... ok\n\
         test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 7 filtered out; finished in 1s\n"
    ));
    dir
}

#[test]
fn nextest_miri_and_each_doctest_crate_contribute_to_the_receipt() {
    let logs = logs();
    let selection = runtime_selection(logs.path()).unwrap();
    validate_runtime(&selection).unwrap();
    assert_eq!(
        selection,
        json!({
            "ccm": "unexamined",
            "tests": {
                "stable": {"sentinel": format!("scylla {RACE}"), "passed": 1, "skipped": 2, "filtered": 0},
                "integration": {"sentinel": PUBLIC, "passed": 1, "skipped": 2, "filtered": 0},
                "miri": {"sentinel": RACE, "passed": 4, "skipped": 0, "filtered": 409},
                "doctests": {"sentinel": QUERY, "passed": 2, "skipped": 3, "filtered": 10},
            }
        })
    );
}

#[test]
fn every_suite_needs_the_named_pass_and_matching_totals() {
    let logs = logs();
    let selection = runtime_selection(logs.path()).unwrap();
    for (suite, row) in selection["tests"].as_object().unwrap() {
        let path = logs.path().join(format!("{suite}.log"));
        let original = fs::read_to_string(&path).unwrap();
        let empty = if matches!(suite.as_str(), "stable" | "integration") {
            "  Summary [  0.1s] 0 tests run: 0 passed, 2 skipped\n"
        } else {
            "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0s\n"
        };
        for invalid in [
            empty.to_string(),
            original.replace(row["sentinel"].as_str().unwrap(), "other_test"),
            original.replace(
                if suite == "miri" {
                    "4 passed"
                } else {
                    "1 passed"
                },
                "999 passed",
            ),
        ] {
            fs::write(&path, invalid).unwrap();
            assert!(runtime_selection(logs.path()).unwrap_err().contains(suite));
        }
        fs::write(&path, original).unwrap();
        for (key, value) in [
            ("passed", json!(0)),
            ("skipped", json!(-1)),
            ("filtered", json!(false)),
            ("sentinel", json!("changed")),
        ] {
            let mut edited = selection.clone();
            edited["tests"][suite][key] = value;
            assert!(validate_runtime(&edited).unwrap_err().contains(suite));
        }
    }
}

#[test]
fn repeated_or_failed_runs_and_missing_stale_responses_are_rejected() {
    let logs = logs();
    for (suite, old, new) in [
        ("miri", "::three", "::two"),
        ("miri", "0 ignored", "1 ignored"),
        ("miri", "stale_responses::three", "other"),
        ("stable", "1 test run", "2 tests run"),
        (
            "integration",
            "2 skipped",
            "2 skipped\n  Summary [ 0.1s] 1 test run: 1 passed",
        ),
        ("doctests", "0 failed", "1 failed"),
        ("doctests", "3 filtered", "18446744073709551615 filtered"),
    ] {
        let path = logs.path().join(format!("{suite}.log"));
        let original = fs::read_to_string(&path).unwrap();
        fs::write(&path, original.replace(old, new)).unwrap();
        assert!(runtime_selection(logs.path()).unwrap_err().contains(suite));
        fs::write(&path, original).unwrap();
    }
}

#[test]
fn receipt_validation_preserves_suite_scope_and_miri_counts() {
    let logs = logs();
    let selection = runtime_selection(logs.path()).unwrap();
    for (path, value) in [
        ("/ccm", json!("passed")),
        ("/tests/miri/passed", json!(3)),
        ("/tests/miri/skipped", json!(1)),
    ] {
        let mut edited = selection.clone();
        *edited.pointer_mut(path).unwrap() = value;
        assert!(validate_runtime(&edited).is_err());
    }
    let mut changed = selection;
    changed["tests"]
        .as_object_mut()
        .unwrap()
        .remove("integration");
    assert!(validate_runtime(&changed).is_err());
    changed["tests"]["other"] = json!({});
    assert!(validate_runtime(&changed).is_err());
}
