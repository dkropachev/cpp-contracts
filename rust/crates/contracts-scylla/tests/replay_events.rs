//! SCYLLA_EVENT_BUILD points to a retained source or full job's build directory.

use contracts_scylla::{io, replay::event_report};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn retained() -> (PathBuf, Value) {
    let build = PathBuf::from(std::env::var_os("SCYLLA_EVENT_BUILD").unwrap());
    let receipt = ["source", "full"]
        .map(|job| build.join(format!("receipts/{job}.json")))
        .into_iter()
        .find(|path| path.is_file())
        .unwrap();
    (build.join("check"), io::read(&receipt).unwrap())
}

const PROJECTS: [&str; 3] = [
    "stream-machine",
    "stream-machine/progress",
    "linkage/static",
];

#[test]
#[ignore = "requires a retained driver source or full build"]
fn events_and_session_match_the_recorded_certificates() {
    let (root, receipt) = retained();
    let revision = receipt["identity"]["driver"].as_str().unwrap();
    let actual = event_report(&root, revision).unwrap();
    if receipt["passed"] == true {
        for key in ["stream", "linkage"] {
            assert_eq!(actual[key], receipt["selection"][key]);
        }
    }
    assert_eq!(actual["stream"]["symbols"], 23);
    assert_eq!(
        actual["stream"]["certificates"],
        actual["linkage"]["upstream"]
    );
    assert_eq!(actual["linkage"]["session"], "unproved");
    assert_eq!(
        event_report(&root, "stale").unwrap_err(),
        "missing or stale stream inputs"
    );
}

fn copy_inputs(source: &Path, dest: &Path) {
    for project in PROJECTS {
        let from = source.join(project);
        let to = dest.join(project);
        fs::create_dir_all(to.join("src")).unwrap();
        for name in [
            "report.json",
            "spec.json",
            "antt-project.json",
            "antt.log",
            "new.log",
            "proved.log",
        ] {
            fs::copy(from.join(name), to.join(name)).unwrap();
        }
        for file in fs::read_dir(from.join("src")).unwrap() {
            let file = file.unwrap();
            fs::copy(file.path(), to.join("src").join(file.file_name())).unwrap();
        }
    }
    fs::copy(
        source.join("linkage/session.json"),
        dest.join("linkage/session.json"),
    )
    .unwrap();
}

#[test]
#[ignore = "requires a retained driver source or full build"]
fn rejects_substituted_kernel_output_and_changed_session() {
    let (source, receipt) = retained();
    let revision = receipt["identity"]["driver"].as_str().unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    copy_inputs(&source, root);
    let actual = || event_report(root, revision);
    actual().unwrap();
    for project in PROJECTS {
        let folder = root.join(project);
        let path = folder.join("report.json");
        let log = folder.join("proved.log");
        let mut report = io::read(&path).unwrap();
        // A valid transcript for the other kernel cannot be accepted even
        // after refreshing the recorded log hash.
        fs::copy(folder.join("new.log"), &log).unwrap();
        report["kernels"]["proved"]["log_sha256"] = Value::String(io::sha256(&log).unwrap());
        io::save(&path, &report).unwrap();
        assert_eq!(
            actual().unwrap_err(),
            "missing or substituted proved receipt"
        );
        fs::copy(source.join(project).join("report.json"), &path).unwrap();
        fs::copy(source.join(project).join("proved.log"), &log).unwrap();

        let generated = folder.join("src/Lib.antt");
        fs::write(&generated, "changed").unwrap();
        assert_eq!(actual().unwrap_err(), "incomplete certificate");
        fs::copy(source.join(project).join("src/Lib.antt"), &generated).unwrap();
    }
    let path = root.join("linkage/session.json");
    let original = io::read(&path).unwrap();
    for key in ["upstream", "placements", "executable"] {
        let mut changed = original.clone();
        changed[key] = json!("changed");
        io::save(&path, &changed).unwrap();
        assert_eq!(actual().unwrap_err(), "stale Session linkage inventory");
    }
}
