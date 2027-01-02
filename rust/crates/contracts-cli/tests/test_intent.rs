use contracts_cli::run_with_io;
use contracts_frontend_cpp::LibClang;
use contracts_schema::ExitCode::{self, Pass, ToolOrIntegrityError};
use serde_json::{json, Value};
use std::{fs, path::Path};

const FILE: &str = "tests/check.cpp";

fn invoke(root: &Path, extra: &[&str], expected: ExitCode) -> String {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let db = root.join("compile_commands.json");
    let code = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "expectations",
            "discover",
            "--test-source",
            FILE,
            "--compilation-database",
            db.to_str().unwrap(),
        ]
        .into_iter()
        .chain(extra.iter().copied()),
        &mut out,
        &mut err,
    );
    let out = String::from_utf8(out).unwrap();
    assert_eq!(code, expected, "{out} {}", String::from_utf8_lossy(&err));
    out
}

#[test]
fn independent_assertions_keep_conflicts_and_replay_the_test_build() {
    if LibClang::find_library_path(None).is_none() {
        eprintln!("requires libclang");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("tests")).unwrap();
    let src = r#"#include <assert.h>
#include "observation.h"
// assert(false);
void first() { assert(result()); }
void second() { assert(!result()); }
#if 0
void disabled() { assert(false); }
#endif
#undef assert
#define assert(expr) ((void)(expr))
void local() { assert(result()); }
"#;
    fs::write(root.join(FILE), src).unwrap();
    let header = root.join("tests/observation.h");
    fs::write(&header, "bool result();\n").unwrap();
    let db = root.join("compile_commands.json");
    let command =
        json!({"directory":root,"file":FILE,"arguments":["clang++","-std=c++20","-c",FILE]});
    fs::write(&db, json!([command]).to_string()).unwrap();
    let initial = invoke(root, &[], Pass);
    let report: Value = serde_json::from_str(&initial).unwrap();
    assert_eq!(report["review_only"], true);
    assert!(report.get("assessment").is_none());
    let leads = report["test"]["assertions"].as_array().unwrap();
    assert_eq!(leads.len(), 2, "{initial}");
    assert_eq!(leads[0]["invocation"], "assert(result())");
    assert_eq!(leads[1]["invocation"], "assert(!result())");
    assert_ne!(leads[0]["revision"], leads[1]["revision"]);
    let receipt = root.join("receipt");
    fs::write(&receipt, &initial).unwrap();
    let replay = ["--replay", receipt.to_str().unwrap()];
    assert_eq!(invoke(root, &replay, Pass), initial);
    fs::write(&header, "bool result() noexcept;\n").unwrap();
    invoke(root, &replay, ToolOrIntegrityError);
    fs::write(&header, "bool result();\n").unwrap();
    fs::write(root.join(FILE), src.replace("!result()", "result()")).unwrap();
    invoke(root, &replay, ToolOrIntegrityError);
    fs::write(root.join(FILE), src).unwrap();
    let mut disabled = command.clone();
    disabled["arguments"]
        .as_array_mut()
        .unwrap()
        .push(json!("-DNDEBUG"));
    fs::write(&db, json!([disabled]).to_string()).unwrap();
    invoke(root, &replay, ToolOrIntegrityError);
    let report: Value = serde_json::from_str(&invoke(root, &[], Pass)).unwrap();
    assert_eq!(report["test"]["assertions"], json!([]));
    fs::write(&db, json!([command, disabled]).to_string()).unwrap();
    invoke(root, &[], ToolOrIntegrityError);
    fs::write(&db, json!([command]).to_string()).unwrap();
    fs::write(root.join(FILE), "#error invalid test").unwrap();
    invoke(root, &[], ToolOrIntegrityError);
    invoke(root, &["--all-profiles"], ToolOrIntegrityError);
}
