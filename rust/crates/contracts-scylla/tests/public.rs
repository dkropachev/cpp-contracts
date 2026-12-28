//! Exercise public declarations independently of the compiler and the proof adapter.
use contracts_scylla::public::declarations;
use serde_json::{json, Value};
use std::{collections::BTreeSet, fs, path::PathBuf};

fn bind(text: &str) -> contracts_scylla::Result<Value> {
    let dir = tempfile::tempdir().unwrap();
    let contracts = dir.path().join("contracts");
    fs::create_dir(&contracts).unwrap();
    fs::write(contracts.join("public_selectors.tsv"), text).unwrap();
    declarations(dir.path())
}

#[test]
fn names_and_error_types_remain_distinct() {
    let api = bind(concat!(
        "Session\tclient::Session\tquery_unpaged!ExecutionError\tResult\n",
        "AddressMap\tMap\ttranslate_address!\tResult\n",
        "constructor\tclient::Reply\tSuccess Failure\t-\n",
        "constant\tscylla_cql::frame::flag\tCOMPRESSION\t-\n",
        "constant\tscylla_cql::frame::request::options\tCOMPRESSION DEFAULT_CQL_PROTOCOL_VERSION\t-\n",
        "client::session::Session\tclient::Session\tdrop\t()\n"
    )).unwrap();
    let selectors = &api["selectors"];
    assert_eq!(
        selectors["client::Session::query_unpaged"][2],
        "ExecutionError"
    );
    assert_eq!(selectors["Map::translate_address"][2], "");
    assert_eq!(selectors["client::Reply::Success"][2], Value::Null);
    assert_eq!(selectors["client::Reply::Failure"][1]["result"],
        "Construct client::Reply::Failure with exactly the supplied fields in declaration order. Projecting them recovers the moved arguments.");
    assert_eq!(
        selectors["scylla_cql::frame::flag::COMPRESSION"][1]["result"],
        "Compile-time value equals 1."
    );
    assert_eq!(
        selectors["scylla_cql::frame::request::options::COMPRESSION"][1]["result"],
        "Compile-time value equals 'COMPRESSION'."
    );
    assert_eq!(
        selectors["scylla_cql::frame::request::options::DEFAULT_CQL_PROTOCOL_VERSION"][1]["result"],
        "Compile-time value equals '4.0.0'."
    );
    assert_eq!(
        selectors["client::Session::drop"][1]["writes"],
        "admission workers"
    );
}

#[test]
fn cancellation_and_progress_follow_the_mode_and_effects() {
    let api = bind(concat!(
        "Session\tClient\tshutdown shutdown_forced shutdown_timeout\tFuture\n",
        "CachingSession\tCache\texecute_iter\tFuture\n",
        "frame\tframe\tread_response_frame\tFuture\n",
        "Stream\tPager\tpoll_next\tPoll\n"
    ))
    .unwrap();
    let life = &api["lifecycle"];
    let shutdown = &life["Client::shutdown"];
    assert_eq!(
        shutdown["future"]["progress_if"],
        json!(["callbacks", "drain", "local", "scheduling", "workers"])
    );
    assert_eq!(
        shutdown["synchronous"]["progress_if"],
        json!(["callbacks", "drain", "local", "workers"])
    );
    assert_eq!(
        life["Client::shutdown_timeout"]["future"]["progress_if"],
        json!(["callbacks", "clock", "local", "scheduling", "workers"])
    );
    assert!(life["Client::shutdown_forced"]["future"]["cancellation"]
        .as_str()
        .unwrap()
        .contains("admission stays closed"));
    let pager = &life["Cache::execute_iter"]["future"];
    assert!(pager["cleanup"]
        .as_str()
        .unwrap()
        .contains("aborts that worker without joining"));
    assert!(pager["cleanup"]
        .as_str()
        .unwrap()
        .contains("Release cache guards"));
    assert!(pager["cancellation"]
        .as_str()
        .unwrap()
        .contains("before handoff"));
    assert_eq!(pager["transitions"]["keyspace"], api["state"]["keyspace"]);
    assert_eq!(pager["transitions"]["timer"], api["state"]["timer"]);
    assert_eq!(
        pager["progress_if"],
        json!([
            "attempts",
            "cache",
            "callbacks",
            "clock",
            "local",
            "pager",
            "rng",
            "scheduling",
            "timeout",
            "transport",
            "workers"
        ])
    );
    let frame = &life["frame::read_response_frame"]["future"];
    assert!(frame["cancellation"]
        .as_str()
        .unwrap()
        .contains("partial read"));
    assert_eq!(frame["transitions"]["callbacks"], api["state"]["callbacks"]);
    assert!(life["Pager::poll_next"]["stream"]["cancellation"]
        .as_str()
        .unwrap()
        .starts_with("Drop between polls"));
}

#[test]
fn rejects_overlapping_missing_or_malformed_rules() {
    for (text, reason) in [
        (
            "Session\tS\tshutdown shutdown\t()",
            "overlapping API selector",
        ),
        ("Session\tS\tunknown\t()", "missing API law"),
        (
            "constant\tscylla_cql::frame::flag\tUNKNOWN\t-",
            "unknown frame flag",
        ),
        (
            "Session\tS\tshutdown\t-",
            "missing or unexpected return type",
        ),
        (
            "constructor\tS\tnew\tS",
            "missing or unexpected return type",
        ),
        ("constructor\tS\tnew", "malformed public selector"),
    ] {
        assert!(bind(text).unwrap_err().contains(reason), "{text}");
    }
}

#[test]
#[ignore = "requires SCYLLA_PUBLIC_DRIVER containing contracts/ and retained build/check/public*/specification.json"]
fn retained() {
    let driver = PathBuf::from(std::env::var_os("SCYLLA_PUBLIC_DRIVER").unwrap());
    let api = declarations(&driver).unwrap();
    let mut covered = BTreeSet::new();
    let mut cases = 0;
    let root = driver.join("build/check");
    let full = root.join("public-all/specification.json").is_file();
    for dir in if full {
        &["public", "public-all"][..]
    } else {
        &["public"][..]
    } {
        let report: Value =
            serde_json::from_slice(&fs::read(root.join(dir).join("specification.json")).unwrap())
                .unwrap();
        assert_eq!(api["progress"], report["progress_premises"]);
        for profile in report["profiles"].as_array().unwrap() {
            for row in profile["roots"]
                .as_object()
                .unwrap()
                .values()
                .filter(|r| r.get("law").is_some())
            {
                let key = row["name"].as_str().unwrap();
                let mode = row["mode"].as_str().unwrap();
                let selector = &api["selectors"][key];
                let law = &selector[1];
                assert_eq!(selector[0], row["law"], "{key}");
                assert_eq!(selector[3], row["return_shape"], "{key}");
                assert_eq!(law["result"], row["success"], "{key}");
                if law["requires"] != "" {
                    assert_eq!(law["requires"], row["requires"], "{key}");
                }
                if !row["errors"].is_null() && law["failure"] != "" {
                    assert_eq!(law["failure"], row["failure"], "{key}");
                }
                if selector[2].is_string() && selector[2] != "" {
                    assert_eq!(selector[2], row["errors"]["name"], "{key}");
                }
                for field in [
                    "effects",
                    "progress_if",
                    "transitions",
                    "cancellation",
                    "cleanup",
                ] {
                    assert_eq!(
                        api["lifecycle"][key][mode][field], row[field],
                        "{key} {mode} {field}"
                    );
                }
                covered.insert(key.to_owned());
                cases += 1;
            }
        }
    }
    if full {
        assert_eq!(covered.len(), api["selectors"].as_object().unwrap().len());
    }
    assert!(!covered.is_empty());
    eprintln!(
        "Compared {cases} operations across {} qualified selectors",
        covered.len()
    );
}
