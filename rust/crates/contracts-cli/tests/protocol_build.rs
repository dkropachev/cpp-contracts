use contracts_cli::run_with_io;
use contracts_schema::ExitCode;
use serde_json::{json, Value};
use std::fs;
use tempfile::TempDir;

const FILE: &str = "examples/protocol/drain-build.json";
const CPP: &str = include_str!("../../../../examples/protocol/drain.cpp");
const RUST: &str = include_str!("../../../../examples/protocol/drain.rs");

fn invoke(dir: &TempDir, args: &[&str], expected: ExitCode) -> String {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        ["contracts", "--root", dir.path().to_str().unwrap()]
            .into_iter()
            .chain(args.iter().copied()),
        &mut out,
        &mut err,
    );
    let out = String::from_utf8(out).unwrap();
    assert_eq!(code, expected, "{out} {}", String::from_utf8_lossy(&err));
    out
}

fn setup() -> (TempDir, Value) {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("include")).unwrap();
    let folder = dir.path().join("examples/protocol");
    fs::create_dir_all(&folder).unwrap();
    fs::write(
        folder.join("drain.json"),
        include_str!("../../../../examples/protocol/drain.json"),
    )
    .unwrap();
    fs::write(folder.join("drain.cpp"), CPP).unwrap();
    fs::write(folder.join("drain.rs"), RUST).unwrap();
    let manifest = serde_json::from_str(include_str!(
        "../../../../examples/protocol/drain-build.json"
    ))
    .unwrap();
    (dir, manifest)
}

#[test]
fn protocol_bindings_are_explicit_and_contained() {
    let (dir, manifest) = setup();
    let path = dir.path().join(FILE);
    let write = |m: &Value| fs::write(&path, m.to_string()).unwrap();
    write(&manifest);
    invoke(&dir, &["protocol", FILE], ExitCode::ToolOrIntegrityError);
    for field in ["initial", "source", "language", "name"] {
        let mut m = manifest.clone();
        m["implementations"][0][field] = match field {
            "source" => json!("../outside.cpp"),
            "language" => json!("rust"),
            "name" => json!("rust"),
            _ => Value::Null,
        };
        write(&m);
        invoke(
            &dir,
            &["protocol", FILE, "--build"],
            ExitCode::ToolOrIntegrityError,
        );
    }
    invoke(
        &dir,
        &[
            "check",
            "--protocol",
            "examples/protocol/drain.json",
            "--protocol-build",
            "examples/protocol/drain.json",
        ],
        ExitCode::ToolOrIntegrityError,
    );
}

#[test]
fn compare_real_builds_and_detect_mutations_without_granting_source_credit() {
    let (dir, mut manifest) = setup();
    let clang = contracts_exec::llvm_ir::discover_compiler("clang++").is_ok();
    let builds = manifest["implementations"].as_array_mut().unwrap();
    builds.retain(|b| clang || b["language"] == "rust");
    for mut b in builds.clone() {
        b["profile"] = json!("dev");
        b["name"] = json!(format!("{}-dev", b["language"].as_str().unwrap()));
        builds.push(b);
    }
    fs::write(dir.path().join(FILE), manifest.to_string()).unwrap();
    let run = |code| {
        serde_json::from_str::<Value>(&invoke(&dir, &["protocol", FILE, "--build"], code)).unwrap()
    };
    let report = run(ExitCode::Pass);
    assert_eq!(report["scope"], "model-and-llvm-transitions");
    assert_eq!(
        report["builds"].as_object().unwrap().len(),
        if clang { 4 } else { 2 }
    );
    let check = |code| {
        serde_json::from_str::<Value>(&invoke(
            &dir,
            &["check", "--protocol-build", FILE, "--format", "json"],
            code,
        ))
        .unwrap()
    };
    assert_eq!(check(ExitCode::Pass)["proof_status"], "unproved");
    let rust = dir.path().join("examples/protocol/drain.rs");
    fs::write(&rust, RUST.replace("(1, 1) => 2", "(1, 1) => 1")).unwrap();
    if clang {
        fs::write(
            dir.path().join("examples/protocol/drain.cpp"),
            CPP.replace("return 0;", "return 1;"),
        )
        .unwrap();
    }
    let failed = check(ExitCode::GateFailed);
    let updated = &failed["protocols"][FILE];
    assert_eq!(updated["passed"], false);
    assert_ne!(
        updated["llvm_inputs"]["rust"]["source_sha256"],
        report["llvm_inputs"]["rust"]["source_sha256"]
    );
    assert_eq!(updated["builds"]["rust"]["outcome"], "violated");
    assert!(updated["builds"]["rust-dev"]["diagnostic"]
        .as_str()
        .unwrap()
        .contains("unexpected transition"));
    if clang {
        assert!(updated["builds"]["cpp"]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("initial state"));
    }
    manifest["implementations"][0]["step"] = json!("missing");
    fs::write(dir.path().join(FILE), manifest.to_string()).unwrap();
    let unsupported = run(ExitCode::GateFailed);
    let name = manifest["implementations"][0]["name"].as_str().unwrap();
    assert_eq!(unsupported["builds"][name]["outcome"], "unsupported");
}
