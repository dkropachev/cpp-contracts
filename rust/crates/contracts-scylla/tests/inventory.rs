use base64::{engine::general_purpose::STANDARD, Engine};
use contracts_scylla::{
    canonical_digest,
    inventory::{backlog, collect, ledger},
    io::sha256,
};
use serde_json::{json, Value};
use std::{fs, path::PathBuf, process::Command};

#[test]
#[ignore = "requires SCYLLA_CHECK_ROOT pointing to retained production receipts"]
fn retained() {
    let root = PathBuf::from(std::env::var_os("SCYLLA_CHECK_ROOT").unwrap());
    let summary: Value =
        serde_json::from_slice(&fs::read(root.join("summary.json")).unwrap()).unwrap();
    let actual = backlog(&root.join("inventory")).unwrap();
    assert_eq!(summary["coverage"], actual);
    let full = summary["scope"] == "full";
    let checked = ledger(&root, summary["source_revision"].as_str().unwrap(), full).unwrap();
    assert_eq!(
        checked["builds"].as_array().unwrap().len(),
        if full { 4 } else { 2 }
    );
    assert_eq!(checked["whole_driver"], "unproved");
}

const PACKAGES: [&str; 3] = ["scylla-cql-core", "scylla-cql", "scylla"];

#[test]
#[ignore = "requires SCYLLA_RUSTC_DRIVER pointing to the compiled rustc driver and the pinned nightly"]
fn collect_with_native_wrapper() {
    let wrapper = PathBuf::from(std::env::var_os("SCYLLA_RUSTC_DRIVER").unwrap());
    let fixture = tempfile::tempdir_in(env!("CARGO_MANIFEST_DIR")).unwrap();
    let root = fixture.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers=[\"scylla\",\"scylla-cql\",\"scylla-cql-core\"]\nresolver=\"2\"\n",
    )
    .unwrap();
    let metadata = STANDARD.encode(
        json!({"schema_version":1,"macro_version":"0.1.0","requires":[],"ensures":["result == n"]})
            .to_string(),
    );
    for package in PACKAGES {
        let source = root.join(package).join("src");
        fs::create_dir_all(&source).unwrap();
        fs::write(
            root.join(package).join("Cargo.toml"),
            format!("[package]\nname=\"{package}\"\nversion=\"0.1.0\"\nedition=\"2021\"\n"),
        )
        .unwrap();
        fs::write(
            source.join("lib.rs"),
            format!(concat!(
                "#[doc=\"cpp-contracts:v1:{}\"] pub fn identity(n:u8)->u8 {{n}}\n",
                "pub async fn wait(value:String) {{ std::future::pending::<()>().await;drop(value); }}\n"
            ),metadata),
        )
        .unwrap();
    }
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let out = root.join("build");
    let result = collect(root, &out, &wrapper).unwrap();
    let repeat = root.join("replay");
    assert_eq!(collect(root, &repeat, &wrapper).unwrap(), result);
    assert_eq!(result, backlog(&out).unwrap());
    assert_eq!(result["gaps"].as_array().unwrap().len(), 31);
    for package in PACKAGES {
        assert_eq!(
            result["packages"][package]["macro_versions"],
            json!(["0.1.0"])
        );
        assert_eq!(result["packages"][package]["counts"]["ready"], 1);
        assert_eq!(result["packages"][package]["counts"]["unexamined"], 1);
        let dir = out.join(package);
        let data: Value =
            serde_json::from_slice(&fs::read(dir.join("inventory.json")).unwrap()).unwrap();
        let repeated: Value =
            serde_json::from_slice(&fs::read(repeat.join(package).join("inventory.json")).unwrap())
                .unwrap();
        // The compiler nonce varies. Fingerprints of the selected units must not.
        assert_ne!(
            data["invocation"]["receipt_sha256"],
            repeated["invocation"]["receipt_sha256"]
        );
        assert_eq!(data["profiles"], repeated["profiles"]);
        let invocation = &data["invocation"];
        assert_eq!(
            invocation["receipt_sha256"],
            sha256(&dir.join("extraction.json")).unwrap()
        );
        assert_eq!(invocation["scalar_translations"], "unexamined");
        let profile = &data["profiles"][0];
        let toolchain = &data["toolchain"];
        assert_eq!(
            profile["input_fingerprint"],
            canonical_digest(&json!({
                "config":profile["configuration"], "sources":toolchain["source_digests"],
                "dependencies":toolchain["dependency_digests"],
            }))
            .unwrap()
        );
        let file = format!("{package}/src/lib.rs");
        assert_eq!(
            toolchain["source_digests"][&file],
            sha256(&root.join(&file)).unwrap()
        );
        let units = profile["definitions"].as_array().unwrap();
        assert_eq!(invocation["definition_count"], units.len());
        let unit = units
            .iter()
            .find(|u| u["source_receipt"]["def_path"] == "wait")
            .unwrap();
        let receipt = &unit["source_receipt"];
        assert_eq!(unit["receipt_sha256"], canonical_digest(receipt).unwrap());
        assert_eq!(
            unit["freshness"]["profile_input_fingerprint"],
            profile["input_fingerprint"]
        );
        assert_eq!(
            unit["freshness"]["frontend_fingerprint"],
            data["frontend"]["implementation_fingerprint"]
        );
        assert_eq!(
            receipt["rustc_args_sha256"],
            profile["configuration"]["rustc_args_sha256"]
        );
        let dispatch = &receipt["coroutines"][0]["dispatch"];
        assert_eq!(dispatch["status"], "linked", "{dispatch}");
        assert_eq!(dispatch["states"][0]["variant"], 3);
    }
}

fn prepared() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    for package in PACKAGES {
        fs::create_dir(root.path().join(package)).unwrap();
        let (name, path) = match package {
            "scylla" => (
                "scylla::<policies::retry::default::DefaultRetrySession as Retry>::reset",
                "scylla/src/policies/retry/default.rs",
            ),
            "scylla-cql-core" => (
                "scylla_cql_core::frame::types::read_value",
                "scylla-cql-core/src/frame/types.rs",
            ),
            _ => (
                "scylla_cql::frame::types::read_value",
                "scylla-cql/src/frame/types.rs",
            ),
        };
        let versions = if package == "scylla-cql" {
            vec![]
        } else {
            vec!["0.1.0"]
        };
        let report = json!({
            "kind":"rust-function-inventory", "source_revision":"driver", "source_dirty":false,
            "frontend":{"compiler_identity":{"macro_versions":versions,"rustc":"nightly"}},
            "profiles":[
                {"id":"rust-dev","status":"extracted","configuration":{"package":package},
                 "input_fingerprint":"dev","counts":{"definitions":1,"pending":1,"ready":0,"supported":0,"unsupported":1},
                 "definitions":[{"target_id":package,"qualified_name":name,"source":{"begin":{"file":path}},
                   "body_support":"unsupported","reason":"generic","annotation":"pending"}]},
                {"id":"rust-release","status":"unexamined","configuration":{},"input_fingerprint":null,
                 "definitions":[],"counts":null}
            ]
        });
        fs::write(
            root.path().join(package).join("inventory.json"),
            report.to_string(),
        )
        .unwrap();
    }
    root
}

#[test]
fn targets_bind_the_file_and_trait_owner_and_count_ambiguous_matches() {
    let root = prepared();
    let summary = backlog(root.path()).unwrap();
    assert_eq!(summary["targets"].as_array().unwrap().len(), 2);
    assert_eq!(summary["targets"][0]["target_id"], "scylla-cql-core");
    assert_eq!(summary["targets"][1]["target_id"], "scylla");
    assert_eq!(summary["gaps"].as_array().unwrap().len(), 29);
    assert!(summary["frontend"]["compiler_identity"]
        .get("macro_versions")
        .is_none());
    let path = root.path().join("scylla/inventory.json");
    let mut report: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let profile = &mut report["profiles"][0];
    let mut duplicate = profile["definitions"][0].clone();
    duplicate["target_id"] = json!("other");
    profile["definitions"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    profile["counts"] =
        json!({"definitions":2,"pending":2,"ready":0,"supported":0,"unsupported":2});
    fs::write(&path, report.to_string()).unwrap();
    let summary = backlog(root.path()).unwrap();
    assert!(summary["gaps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|g| g["name"] == "reset" && g["matches"] == 2));
    report["profiles"][0]["definitions"][1]["qualified_name"] = json!("scylla::Other::reset");
    fs::write(&path, report.to_string()).unwrap();
    assert_eq!(
        backlog(root.path()).unwrap()["targets"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn inconsistent_cargo_selection_or_identity_fails() {
    let root = prepared();
    let path = root.path().join("scylla/inventory.json");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for (field, value) in [
        ("/source_revision", json!("another")),
        ("/source_dirty", json!(true)),
        ("/profiles/0/counts/ready", json!(1)),
        ("/profiles/0/configuration/package", json!("scylla-cql")),
        ("/profiles/1/status", json!("extracted")),
        (
            "/frontend/compiler_identity/macro_versions",
            json!(["0.2.0"]),
        ),
        ("/frontend/compiler_identity/rustc", json!("different")),
    ] {
        let mut edited = original.clone();
        *edited.pointer_mut(field).unwrap() = value;
        fs::write(&path, edited.to_string()).unwrap();
        assert!(backlog(root.path()).is_err(), "accepted {field}");
    }
}
