//! Compile every spelling and repeat certification from the live workspace.
//! A replay may not inherit coverage from an old or incomplete certificate.
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command};

const CERTIFY: [&str; 8] = [
    "--container",
    "never",
    "--format",
    "json",
    "features",
    "certify",
    "--profile",
    "checked",
];

fn retain(name: &str, evidence: impl FnOnce() -> Value) {
    if let Some(dir) = std::env::var_os("CONTRACTS_RUST_INVENTORY_EVIDENCE") {
        fs::write(
            Path::new(&dir).join(name),
            serde_json::to_vec_pretty(&evidence()).unwrap(),
        )
        .unwrap();
    }
}

fn invoke(root: &Path, extra: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args(CERTIFY)
        .args(extra)
        .output()
        .unwrap()
}

fn run(root: &Path, extra: &[&str], expected: i32) -> Value {
    let result = invoke(root, extra);
    let error = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(expected), "{error}");
    if expected == 2 && result.stdout.is_empty() {
        assert!(
            error.contains("feature request") && error.contains("class witness"),
            "{error}"
        );
        eprintln!("{error}");
        return Value::String(error.into_owned());
    }
    serde_json::from_slice(&result.stdout).unwrap()
}

const SELECTED: &str = r#"
use cpp_contracts_macros::contract;
#[cfg(unix)]
#[contract(ensures(result == (a && b)))]
pub fn result_of(a:bool,b:bool)->bool {a && b}
"#;

const SOURCE: &str = r#"
#[cfg(feature="alternate")]
mod selected;
#[cfg(feature="alternate")]
pub use selected::result_of;
#[cfg(not(feature="alternate"))]
#[cpp_contracts_macros::contract(ensures(result == flag))]
pub fn echo(flag:bool)->bool {flag}
"#;

const BRIDGE: &str = r#"
[package]
name="bridge"
version="0.1.0"
edition="2021"
[features]
forward=["leaf/active"]
[dependencies]
leaf={path="../leaf"}
"#;

fn create_workspace(root: &Path) {
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    for path in ["src", "bridge/src", "leaf/src"] {
        fs::create_dir_all(root.join(path)).unwrap();
    }
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"
[package]
name="selector"
version="0.1.0"
edition="2021"
[features]
alternate=["bridge/forward"]
[dependencies]
cpp-contracts-macros={{path={macros:?}}}
bridge={{path="bridge"}}
[workspace]
exclude=["bridge","leaf"]
"#
        ),
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    fs::write(root.join("src/selected.rs"), SELECTED).unwrap();
    fs::write(root.join("bridge/Cargo.toml"), BRIDGE).unwrap();
    fs::write(root.join("bridge/src/lib.rs"), "pub use leaf::ACTIVE;").unwrap();
    fs::write(
        root.join("leaf/Cargo.toml"),
        r#"
[package]
name="leaf"
version="0.1.0"
edition="2021"
[features]
active=[]
"#,
    )
    .unwrap();
    fs::write(
        root.join("leaf/src/lib.rs"),
        r#"pub const ACTIVE:bool=cfg!(feature="active");"#,
    )
    .unwrap();
    fs::write(
        root.join("boundaries.toml"),
        include_str!("../../contracts-boundaries/tests/fixtures/native-boundaries.toml")
            .replace("src/tls.cc", "src/lib.rs")
            .replace("whole-file", "symbol-scoped"),
    )
    .unwrap();
    fs::write(
        root.join("contracts.toml"),
        r#"
schema_version=1
[project]
name="selector"
language="rust"
source_roots=["src"]
exclude_prefixes=["target"]
[toolchain]
image="example/verification"
lock_file="toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="boundaries.toml"
[profiles.checked]
cargo_profile="dev"
[features]
packages=["selector"]
target_kinds=["lib"]
"#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn compiled_partition_detects_cfg_dependency_and_witness_changes() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let clean = run(root, &[], 0);
    assert_eq!(clean["universe"]["requests"], 4);
    assert_eq!(clean["directly_proved"], 4);
    assert_eq!(clean["uncovered"], 0);
    assert_eq!(clean["classes"].as_object().unwrap().len(), 2);
    let requests = clean["requests"].as_array().unwrap();
    for pair in requests.chunks(2) {
        let key = pair[0]["class"].as_str().unwrap();
        assert_eq!(pair[1]["class"], key);
        let witness = &clean["classes"][key]["witness"];
        assert_eq!(witness["status"], "proved");
        let verdict = &witness["receipt"]["verdicts"][0];
        assert_eq!(verdict["progress"]["outcome"], "proved");
        assert_eq!(verdict["antt_receipt"]["allow_axioms_used"], false);
        assert_eq!(verdict["antt_receipt"]["allow_holes_used"], false);
        let units = witness["compiled"]["graph"]["units"].as_array().unwrap();
        assert!(units.iter().any(|unit| unit["target"]["name"] == "leaf"));
        let compiled = witness["compiled"]["roots"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap();
        eprintln!(
            "requests {} class {key}, compiler {}",
            clean["classes"][key]["members"], compiled["compiler_sha256"]
        );
    }
    assert_ne!(requests[0]["class"], requests[2]["class"]);
    let short = run(root, &["--max-requests", "1"], 1);
    assert_eq!(short["uncovered"], 3);
    assert_eq!(short["configuration_coverage_complete"], false);
    let replay = ["--expected", "first.json"];
    fs::write(root.join("first.json"), serde_json::to_vec(&clean).unwrap()).unwrap();
    let warm = run(root, &replay, 0);
    assert_eq!(warm, clean);

    fs::write(
        root.join("src/selected.rs"),
        SELECTED.replace("{a && b}", "{a || b}"),
    )
    .unwrap();
    let cfg_error = run(root, &replay, 2);
    assert!(cfg_error
        .as_str()
        .unwrap()
        .contains("missing or changed class witness"));
    assert!(cfg_error
        .as_str()
        .unwrap()
        .contains("selector::selected::result_of"));
    fs::write(root.join("src/selected.rs"), SELECTED).unwrap();
    fs::write(
        root.join("bridge/Cargo.toml"),
        BRIDGE.replace("\"leaf/active\"", ""),
    )
    .unwrap();
    let dep_error = run(root, &replay, 2);
    assert!(dep_error
        .as_str()
        .unwrap()
        .contains("missing or changed class witness"));
    assert!(dep_error
        .as_str()
        .unwrap()
        .contains("selector::selected::result_of"));
    fs::write(root.join("bridge/Cargo.toml"), BRIDGE).unwrap();
    let mut missing = clean.clone();
    missing["classes"]
        .as_object_mut()
        .unwrap()
        .remove(requests[0]["class"].as_str().unwrap());
    fs::write(
        root.join("first.json"),
        serde_json::to_vec(&missing).unwrap(),
    )
    .unwrap();
    let missing_error = run(root, &replay, 2);
    assert!(missing_error.as_str().unwrap().contains("selector::echo"));
    retain("partition.json", || {
        json!({
            "command": CERTIFY, "replay": replay, "exit_code": 0,
            "partition": clean,
            "replayed_sha256": contracts_schema::canonical_json_sha256(&warm).unwrap(),
            "mutations": {
                "nested_cfg": {"exit_code": 2, "diagnostic": cfg_error},
                "transitive_dependency": {"exit_code": 2, "diagnostic": dep_error},
                "missing_class": {"exit_code": 2, "diagnostic": missing_error},
            }
        })
    });

    // Rejections are unexplained unless an independent proof excludes them.
    fs::write(
        root.join("src/selected.rs"),
        r#"compile_error!("invalid selection");"#,
    )
    .unwrap();
    let failed = run(root, &[], 2);
    assert_eq!(failed["examined"], 2);
    assert_eq!(failed["unexamined"], 2);
    assert_eq!(failed["uncovered"], 2);
    assert!(failed["failure"]
        .as_str()
        .unwrap()
        .contains("feature request 2"));
    fs::write(root.join("src/selected.rs"), SELECTED).unwrap();

    // Even a complete partition of artifacts cannot replace an obligation.
    fs::write(
        root.join("src/lib.rs"),
        SOURCE.replace("result == flag", "true"),
    )
    .unwrap();
    let weak = run(root, &[], 1);
    assert_eq!(weak["directly_proved"], 2);
    assert_eq!(weak["uncovered"], 2);
    assert_eq!(weak["configuration_coverage_complete"], false);
    fs::write(
        root.join("src/lib.rs"),
        format!("{SOURCE}\npub const EXTRA:bool=true;"),
    )
    .unwrap();
    let extra = run(root, &["--max-requests", "1"], 1);
    assert_eq!(extra["directly_proved"], 0);
    assert_eq!(extra["uncovered"], 4);
    let key = extra["requests"][0]["class"].as_str().unwrap();
    assert!(extra["classes"][key]["witness"]["compiled"]["roots"]
        .as_object()
        .unwrap()
        .values()
        .any(|unit| {
            unit["unsupported_definitions"]
                .as_object()
                .unwrap()
                .values()
                .any(|name| name == "selector::EXTRA")
        }));
}

#[test]
#[ignore = "requires pinned Cargo, compiler driver and both AnTT kernels"]
fn large_domain_and_mixed_harnesses_cannot_shrink_the_denominator() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let manifest = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    let axes = (0..44).map(|i| format!("more{i}=[]\n")).collect::<String>();
    fs::write(
        root.join("Cargo.toml"),
        manifest.replace(
            "[features]",
            &format!("[features]\n{axes}top=[\"alternate\"]"),
        ),
    )
    .unwrap();
    let large = run(root, &[], 1);
    assert_eq!(large["universe"]["requests"], 1u64 << 47);
    assert_eq!(large["uncovered"], 1u64 << 47);
    assert_eq!(large["examined"], 0);
    check_sparse_requests(root);

    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"{manifest}
[[bench]]
name="observe"
required-features=["alternate"]
harness=false
"#
        ),
    )
    .unwrap();
    let cfg = fs::read_to_string(root.join("contracts.toml")).unwrap();
    fs::write(
        root.join("contracts.toml"),
        cfg.replace(r#"["lib"]"#, r#"["lib","bench"]"#),
    )
    .unwrap();
    fs::create_dir(root.join("benches")).unwrap();
    fs::write(root.join("benches/observe.rs"), "fn main() {}").unwrap();
    let mixed = run(root, &[], 1);
    assert_eq!(mixed["uncovered"], 2);
    for (i, request) in mixed["requests"].as_array().unwrap().iter().enumerate() {
        let key = request["class"].as_str().unwrap();
        let compiled = &mixed["classes"][key]["witness"]["compiled"];
        let selected = if i < 2 { 1 } else { 2 };
        assert_eq!(compiled["roots"].as_object().unwrap().len(), selected);
        assert_eq!(
            compiled["graph"]["roots"].as_array().unwrap().len(),
            selected + 1
        );
    }
}

fn check_sparse_requests(root: &Path) {
    let high = 1u64 << 46;
    let total = high * 2;
    for (input, reason) in [
        (
            format!("{high},0,{high}"),
            "duplicate feature request index",
        ),
        (format!("0,{total}"), "out of range"),
    ] {
        let rejected = invoke(root, &["--request-index", &input]);
        let diagnostic = String::from_utf8(rejected.stderr).unwrap();
        assert_eq!(rejected.status.code(), Some(2), "{diagnostic}");
        assert!(diagnostic.contains(reason), "{diagnostic}");
        assert!(rejected.stdout.is_empty());
    }
    let indices = format!("{},0", high + 1);
    let top = high.to_string();
    let args = ["--request-index", &indices, "--request-index", &top];
    let sparse = run(root, &args, 1);
    assert_eq!(sparse["universe"]["requests"], total);
    assert_eq!(sparse["universe"]["axes"][45], "selector/top");
    assert_eq!(sparse["examined"], 3);
    assert_eq!(sparse["directly_proved"], 3);
    assert_eq!(sparse["uncovered"], total - 3);
    assert_eq!(sparse["unexamined"], total - 3);
    assert_eq!(sparse["configuration_coverage_complete"], false);

    let rows = sparse["requests"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0]["index"], 0);
    assert_ne!(rows[0]["class"], rows[1]["class"]);
    let key = rows[1]["class"].as_str().unwrap();
    for (offset, row) in rows[1..].iter().enumerate() {
        assert_eq!(row["index"], high + offset as u64);
        assert_eq!(row["selection"]["features"], json!(["selector/top"]));
        assert_eq!(row["selection"]["defaults"], offset == 1);
        assert_eq!(row["class"], key);
    }
    let class = &sparse["classes"][key];
    assert_eq!(class["representative"], high);
    assert_eq!(class["members"], json!([high, high + 1]));
    assert_eq!(
        class["witness"]["receipt"]["verdicts"][0]["qualified_name"],
        "selector::selected::result_of"
    );
    let file = root.join("sparse.json");
    fs::write(&file, serde_json::to_vec(&sparse).unwrap()).unwrap();
    let ordered = format!("0,{high},{}", high + 1);
    let replay = ["--request-index", &ordered, "--expected", "sparse.json"];
    let warm = run(root, &replay, 1);
    assert_eq!(warm, sparse);

    // A class keyed by the local row number would incorrectly refer to
    // request 1 here. Replay must identify the actual high-bit request.
    let mut changed = sparse.clone();
    changed["classes"][key]["members"][1] = json!(2);
    fs::write(file, serde_json::to_vec(&changed).unwrap()).unwrap();
    let error = run(root, &replay, 2);
    assert!(error
        .as_str()
        .unwrap()
        .contains(&format!("feature request {} ", high + 1)));
    retain("sparse.json", || {
        json!({
            "command": CERTIFY, "selection": args, "replay": replay, "exit_code": 1,
            "partition": sparse,
            "replayed_sha256": contracts_schema::canonical_json_sha256(&warm).unwrap(),
            "renumbered_member": {"exit_code": 2, "diagnostic": error},
        })
    });
}

#[test]
#[ignore = "requires pinned Cargo, compiler driver and both AnTT kernels"]
fn inference_covers_root_and_member_even_with_a_custom_target_path() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let manifest = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        manifest.replace("[workspace]", "[workspace]\nmembers=[\"member\"]"),
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        "pub fn unchecked(x:bool)->bool {x}",
    )
    .unwrap();
    fs::create_dir_all(root.join("member/src")).unwrap();
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    let member = format!(
        r#"
[package]
name="member"
version="0.1.0"
edition="2021"
[dependencies]
cpp-contracts-macros={{path={macros:?}}}
"#
    );
    fs::write(root.join("member/Cargo.toml"), &member).unwrap();
    fs::write(
        root.join("member/src/lib.rs"),
        "#[cpp_contracts_macros::contract(ensures(result == x))]\npub fn echo(x:bool)->bool {x}",
    )
    .unwrap();
    let cfg = fs::read_to_string(root.join("contracts.toml"))
        .unwrap()
        .replace(r#"packages=["selector"]"#, "")
        .replace(
            r#"source_roots=["src"]"#,
            r#"source_roots=["src","member/src"]"#,
        );
    fs::write(root.join("contracts.toml"), &cfg).unwrap();
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let report = run(root, &[], 1);
    assert_eq!(
        report["universe"]["packages"],
        serde_json::json!(["member", "selector"])
    );
    assert_eq!(report["uncovered"], 4);
    assert_eq!(report["directly_proved"], 0);

    let member_only = cfg
        .replace(r#"["src","member/src"]"#, r#"["member/src"]"#)
        .replace("[features]", "[features]\npackages=[\"member\"]");
    fs::write(root.join("contracts.toml"), member_only).unwrap();
    let limited = run(root, &[], 0);
    assert_eq!(
        limited["universe"]["packages"],
        serde_json::json!(["member"])
    );
    assert_eq!(limited["directly_proved"], 2);
    fs::write(root.join("contracts.toml"), &cfg).unwrap();

    fs::rename(root.join("member/src"), root.join("shared")).unwrap();
    fs::write(
        root.join("member/Cargo.toml"),
        format!("{member}\n[lib]\npath=\"../shared/lib.rs\"\n"),
    )
    .unwrap();
    let missing = Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args([
            "--container",
            "never",
            "features",
            "certify",
            "--profile",
            "checked",
        ])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("source root member/src"));
    fs::write(
        root.join("contracts.toml"),
        cfg.replace("member/src", "shared"),
    )
    .unwrap();
    let custom = run(root, &["--max-requests", "1"], 1);
    assert_eq!(
        custom["universe"]["packages"],
        report["universe"]["packages"]
    );
    assert_eq!(custom["uncovered"], 4);
}

#[test]
#[ignore = "requires pinned Cargo, compiler driver and both AnTT kernels"]
fn public_precondition_cannot_certify_an_unconditional_configuration() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    fs::write(
        root.join("src/lib.rs"),
        r#"
#[cpp_contracts_macros::contract(requires(n > 0), ensures(result == n))]
pub fn read(n:u32)->u32 { n }
"#,
    )
    .unwrap();
    let report = run(root, &[], 1);
    assert_eq!(report["conditional"], 4);
    assert_eq!(report["directly_proved"], 0);
    assert_eq!(report["uncovered"], 4);
    assert_eq!(report["configuration_coverage_complete"], false);
}

#[test]
#[ignore = "requires pinned Cargo, compiler driver and both AnTT kernels"]
fn inference_keeps_a_package_with_an_external_library_entry_point() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    for dir in ["crates/a/src", "crates/member/src", "api"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(
        root.join("Cargo.toml"),
        r#"
[workspace]
resolver="2"
members=["crates/a","crates/member"]
"#,
    )
    .unwrap();
    fs::write(
        root.join("crates/a/Cargo.toml"),
        r#"
[package]
name="variant"
version="0.1.0"
edition="2021"
[features]
extra=[]
[lib]
path="../../api/root.rs"
"#,
    )
    .unwrap();
    fs::write(
        root.join("api/root.rs"),
        r#"
#[path="../crates/a/src/root_impl.rs"]
mod root_impl;
pub use root_impl::unverified;
"#,
    )
    .unwrap();
    fs::write(
        root.join("crates/a/src/root_impl.rs"),
        "pub fn unverified(x:bool)->bool {x}",
    )
    .unwrap();
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    fs::write(
        root.join("crates/member/Cargo.toml"),
        format!(
            r#"
[package]
name="member"
version="0.1.0"
edition="2021"
[dependencies]
cpp-contracts-macros={{path={macros:?}}}
"#
        ),
    )
    .unwrap();
    fs::write(
        root.join("crates/member/src/lib.rs"),
        r#"
#[cpp_contracts_macros::contract(ensures(result == x))]
pub fn echo(x:bool)->bool {x}
"#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let cfg = fs::read_to_string(root.join("contracts.toml"))
        .unwrap()
        .replace(r#"packages=["selector"]"#, "");
    let assert_uncovered = |roots: &str| {
        fs::write(
            root.join("contracts.toml"),
            cfg.replace(r#"["src"]"#, roots),
        )
        .unwrap();
        let report = run(root, &[], 1);
        assert_eq!(
            report["universe"]["packages"],
            serde_json::json!(["member", "variant"])
        );
        assert_eq!(
            report["universe"]["axes"],
            serde_json::json!(["variant/extra"])
        );
        assert_eq!(report["examined"], 4);
        assert_eq!(report["uncovered"], 4);
        assert_eq!(report["configuration_coverage_complete"], false);
        for class in report["classes"].as_object().unwrap().values() {
            assert!(class["witness"]["receipt"]["verdicts"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v["qualified_name"] == "variant::root_impl::unverified"));
        }
    };

    // Cargo metadata cannot exclude a path-based module when both the
    // manifest and library entry point are outside the source tree.
    let workspace = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    fs::create_dir_all(root.join("outside/a")).unwrap();
    fs::rename(
        root.join("crates/a/Cargo.toml"),
        root.join("outside/a/Cargo.toml"),
    )
    .unwrap();
    fs::write(
        root.join("Cargo.toml"),
        workspace.replace("crates/a", "outside/a"),
    )
    .unwrap();
    assert_uncovered(r#"["crates"]"#);
    let limited = cfg
        .replace(r#"["src"]"#, r#"["crates/member/src"]"#)
        .replace("[features]", "[features]\npackages=[\"member\"]");
    fs::write(root.join("contracts.toml"), limited).unwrap();
    let explicit = run(root, &[], 0);
    assert_eq!(
        explicit["universe"]["packages"],
        serde_json::json!(["member"])
    );
    assert_eq!(explicit["directly_proved"], 2);
    fs::rename(
        root.join("outside/a/Cargo.toml"),
        root.join("crates/a/Cargo.toml"),
    )
    .unwrap();
    fs::write(root.join("Cargo.toml"), workspace).unwrap();
    assert_uncovered(r#"["crates"]"#);
    assert_uncovered(r#"["crates/a/src","crates/member/src"]"#);
    fs::create_dir(root.join("crates/member/unused")).unwrap();
    fs::write(
        root.join("crates/member/unused/lost.rs"),
        "pub fn lost() {}",
    )
    .unwrap();
    fs::write(
        root.join("contracts.toml"),
        cfg.replace(r#"["src"]"#, r#"["crates/member/unused"]"#),
    )
    .unwrap();
    let missing = Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args([
            "--container",
            "never",
            "features",
            "certify",
            "--profile",
            "checked",
        ])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("compiler never loaded source roots"));
}

#[test]
#[ignore = "requires pinned Cargo, compiler driver and both AnTT kernels"]
fn undeclared_calls_follow_actual_providers_and_keep_virtual_dispatch_open() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    fs::write(
        root.join("leaf/src/lib.rs"),
        r#"
pub trait Probe { fn ready(&self) -> bool; }
pub fn request() -> bool { cfg!(feature = "active") }
"#,
    )
    .unwrap();
    fs::write(
        root.join("bridge/src/lib.rs"),
        r#"
pub use leaf::*;
pub struct Fixed;
impl Probe for Fixed { fn ready(&self) -> bool { true } }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
cpp_contracts_macros::extern_contract! {
    #[boundary(id = "ffi/openssl-tls", safety = "Only the facade is declared")]
    extern crate bridge;
}
#[cpp_contracts_macros::contract(ensures(true))]
pub fn check(probe: &dyn bridge::Probe) -> bool {
    let again = || bridge::request();
    bridge::request() && bridge::Probe::ready(&bridge::Fixed) && probe.ready() && again()
}
"#,
    )
    .unwrap();
    let args = ["--request-index", "2"];
    let report = run(root, &args, 1);
    assert_eq!(report["directly_proved"], 0);
    assert_eq!(report["uncovered"], 4);
    let key = report["requests"][0]["class"].as_str().unwrap();
    let witness = &report["classes"][key]["witness"];
    let verdict = &witness["receipt"]["verdicts"][0];
    assert_eq!(verdict["qualified_name"], "selector::check");
    assert_eq!(verdict["proof_status"], "violated");
    let compiled = &witness["compiled"];
    let (unit, info) = compiled["roots"]
        .as_object()
        .unwrap()
        .iter()
        .next()
        .unwrap();
    let calls = info["undeclared_calls"].as_array().unwrap();
    assert_eq!(calls.len(), 4, "{calls:?}");
    let mut direct = Vec::new();
    let mut virtual_site = None;
    let mut concrete = None;
    for (i, call) in calls.iter().enumerate() {
        assert_eq!(call["target_id"], verdict["target_id"]);
        let site = &call["site"];
        assert!(site["block"].is_u64());
        let declared = &site["declared"];
        assert_eq!(declared["crate"], "leaf");
        let index = declared["artifact"].as_u64().unwrap() as usize;
        let artifact = &compiled["artifacts"][index];
        assert_eq!(artifact["record"]["crate_name"], "leaf");
        assert_eq!(artifact["record"]["features"], json!(["active"]));
        assert!(declared["files"].as_array().unwrap().iter().any(|file| {
            let path = file.as_str().unwrap();
            !Path::new(path).is_absolute()
                && artifact["files"][path]
                    .as_str()
                    .is_some_and(|s| s.len() == 64)
        }));
        match site["dispatch"].as_str().unwrap() {
            "direct" if declared == &site["resolved"] => direct.push(site),
            "direct" => {
                let implementation = &site["resolved"];
                assert_ne!(declared["provider"], implementation["provider"]);
                let index = implementation["artifact"].as_u64().unwrap() as usize;
                assert_eq!(
                    compiled["artifacts"][index]["record"]["crate_name"],
                    "bridge"
                );
                assert!(concrete.replace(site).is_none());
            }
            "virtual" => {
                assert!(site["resolved"].is_null());
                assert!(virtual_site.replace(i).is_none());
            }
            _ => panic!("unexpected dispatch {site}"),
        }
    }
    let index = virtual_site.unwrap();
    let concrete = concrete.unwrap();
    assert_eq!(concrete["declared"], calls[index]["site"]["declared"]);
    assert_eq!(direct.len(), 2);
    assert_eq!(direct[0]["declared"], direct[1]["declared"]);
    assert_ne!(direct[0]["caller"], direct[1]["caller"]);
    assert_ne!(
        direct[0]["declared"]["definition"],
        calls[index]["site"]["declared"]["definition"]
    );

    let file = root.join("sites.json");
    let replay = ["--request-index", "2", "--expected", "sites.json"];
    fs::write(&file, serde_json::to_vec(&report).unwrap()).unwrap();
    let warm = run(root, &replay, 1);
    assert_eq!(warm, report);
    let mut forged = report.clone();
    let site = &mut forged["classes"][key]["witness"]["compiled"]["roots"][unit]
        ["undeclared_calls"][index]["site"];
    site["dispatch"] = json!("direct");
    site["resolved"] = concrete["resolved"].clone();
    fs::write(&file, serde_json::to_vec(&forged).unwrap()).unwrap();
    let error = run(root, &replay, 2);
    assert!(error.as_str().unwrap().contains("feature request 2 "));
    assert!(error.as_str().unwrap().contains("selector::check"));
    retain("extern-sites.json", || {
        json!({
            "command": CERTIFY, "selection": args, "replay": replay, "exit_code": 1,
            "partition": report,
            "replayed_sha256": contracts_schema::canonical_json_sha256(&warm).unwrap(),
            "forged_dispatch": {"exit_code": 2, "diagnostic": error},
        })
    });
}
