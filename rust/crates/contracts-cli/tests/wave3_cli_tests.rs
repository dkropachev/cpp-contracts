use contracts_cli::run_with_io;
use contracts_frontend_cpp::LibClang;
use contracts_schema::{validate_run_seal, ExitCode};
use serde_json::{json, Value};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn run_args(args: &[&str]) -> (ExitCode, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(args, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn git_cmd(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .expect("git must be installed");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write_clean_sidecar(root: &Path, rel_src: &str, id_hex: &str, fn_name: &str, ready: bool) {
    let status = if ready { "ready" } else { "pending" };
    let clauses = if ready {
        "//@ pure\n//@ requires x < 2147483647\n//@ ensures result == x + 1\n//@ throws false\n//@ modifies nothing\n"
    } else {
        ""
    };
    let bind = json!({
        "id": format!("clang:{id_hex}"),
        "canonical_signature": "int (int) noexcept",
        "owner": { "file": rel_src, "line": 1, "column": 1, "offset": 0 },
        "ownership": "definition",
        "qualifiers": { "const": false, "static": false, "ref": "none", "exception_specification": 4 },
        "template_context": [],
        "template_parameters": [],
        "profiles": {}
    });
    let text = format!(
        "// generated\n#pragma once\nnamespace cpp_contract_sidecars {{\n\n//@ target demo::{fn_name}(int) noexcept\n//@ status {status}\n//@ bind {bind}\n{clauses}int {fn_name}(int x) noexcept;\n\n}} // namespace cpp_contract_sidecars\n"
    );
    fs::write(root.join(format!("{rel_src}.contracts.hpp")), text).unwrap();
}

#[test]
fn contracts_check_e2e_changed_since_strict_hygiene_sarif_and_negative_controls() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    // Initialize C++ project via `contracts init`
    let (init_code, _, init_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "init",
        "--lang",
        "cpp",
        "--build",
        "cmake",
        "--name",
        "check_demo",
    ]);
    assert_eq!(init_code, ExitCode::Pass, "err={init_err}");

    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::write(
        root.join("include/demo/base.hh"),
        "#pragma once\nnamespace demo { inline int base_id(int x) noexcept { return x; } }\n",
    )
    .unwrap();
    fs::write(
        root.join("include/demo/good.hh"),
        "#pragma once\n#include \"demo/base.hh\"\nnamespace demo { inline int good_inc(int x) noexcept { return x + 1; } }\n",
    )
    .unwrap();
    fs::write(
        root.join("include/demo/dirty.hh"),
        "#pragma once\nnamespace demo { inline int dirty_inc(int x) noexcept { return x + 1; } }\n",
    )
    .unwrap();

    write_clean_sidecar(
        root,
        "include/demo/good.hh",
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "good_inc",
        true,
    );
    // Pending sidecar on dirty.hh
    write_clean_sidecar(
        root,
        "include/demo/dirty.hh",
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
        "dirty_inc",
        false,
    );

    // Commit initial state in git so `--changed-since HEAD~1` works!
    git_cmd(root, &["init"]);
    git_cmd(root, &["config", "user.email", "test@example.com"]);
    git_cmd(root, &["config", "user.name", "Test"]);
    git_cmd(root, &["add", "."]);
    git_cmd(root, &["commit", "-m", "initial"]);

    // Modify ONLY `include/demo/good.hh` (which has a clean ready contract) and commit.
    fs::write(
        root.join("include/demo/good.hh"),
        "#pragma once\n#include \"demo/base.hh\"\nnamespace demo { inline int good_inc(int x) noexcept { return x + 1; } /* touched */ }\n",
    )
    .unwrap();
    git_cmd(root, &["add", "include/demo/good.hh"]);
    git_cmd(root, &["commit", "-m", "touch good"]);

    // 1. `contracts check --changed-since HEAD~1 --strict-hygiene --fail-on-pending --format json`
    // Checks ONLY good.hh + good.hh.contracts.hpp (ignores untouched dirty.hh) -> PASS!
    let (ok_code, ok_out, ok_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "HEAD~1",
        "--strict-hygiene",
        "--fail-on-pending",
        "--format",
        "json",
    ]);
    assert_eq!(ok_code, ExitCode::Pass, "out={ok_out}\nerr={ok_err}");
    let ok_j: Value = serde_json::from_str(&ok_out).unwrap();
    assert_eq!(ok_j["status"], "pass");
    assert_eq!(ok_j["proof_status"], "unproved");
    assert_eq!(ok_j["checked_sidecars"], 1);
    assert!(ok_j["checked_includes"].as_u64().unwrap() >= 1);
    assert_eq!(ok_j["boundaries_checked"], true);

    // 2. Full repo check with `--fail-on-pending --format sarif` catches dirty.hh pending target -> exit 1!
    let (fail_code, fail_out, fail_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--fail-on-pending",
        "--format",
        "sarif",
    ]);
    assert_eq!(fail_code, ExitCode::GateFailed, "out={fail_out}\nerr={fail_err}");
    let sarif: Value = serde_json::from_str(&fail_out).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"] == "readiness/pending-target"),
        "sarif={fail_out}"
    );

    // 3. Human & Markdown formats also render cleanly on failure
    let (h_code, h_out, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--fail-on-pending",
        "--format",
        "human",
    ]);
    assert_eq!(h_code, ExitCode::GateFailed);
    assert!(h_out.contains("readiness/pending-target"));
    assert!(h_out.contains("proof_status=unproved"));

    let (m_code, m_out, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--fail-on-pending",
        "--format",
        "markdown",
    ]);
    assert_eq!(m_code, ExitCode::GateFailed);
    assert!(m_out.contains("# Contracts Check Report"));

    // 4. Negative controls: invalid git ref & option-injection ref fail closed with exit 2!
    let (bad_ref, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "refs/heads/does-not-exist",
    ]);
    assert_eq!(bad_ref, ExitCode::ToolOrIntegrityError);

    let (inject_ref, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "--output=/tmp/pwn",
    ]);
    assert_eq!(inject_ref, ExitCode::ToolOrIntegrityError);

    // 5. Negative control: symlinked path rejected fail-closed with exit 2!
    #[cfg(unix)]
    {
        let link_p = root.join("include/demo/sym.hh");
        symlink(root.join("include/demo/good.hh"), &link_p).unwrap();
        let (sym_code, _, _) = run_args(&[
            "contracts",
            "--root",
            root_s,
            "check",
            link_p.to_str().unwrap(),
        ]);
        assert_eq!(sym_code, ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn contracts_inventory_rust_crate_seals_run_and_reports_unexamined_profiles() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "inv_rust_demo"
version = "0.1.0"
edition = "2021"

[features]
default = ["std"]
std = []
extra = ["std"]
"#,
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), "pub fn inc(x: u32) -> u32 { x.wrapping_add(1) }\n").unwrap();

    let (init_code, _, init_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "init",
        "--lang",
        "rust",
        "--build",
        "cargo",
        "--name",
        "inv_rust_demo",
    ]);
    assert_eq!(init_code, ExitCode::Pass, "err={init_err}");

    // Add a second profile so single-profile inventory explicitly reports it as `unexamined`.
    let mut cfg_text = fs::read_to_string(root.join("contracts.toml")).unwrap();
    cfg_text.push_str("\n[profiles.rust-release]\nmode = \"release\"\ncargo_profile = \"release\"\nfeatures = []\n");
    fs::write(root.join("contracts.toml"), cfg_text).unwrap();

    let (inv_code, inv_out, inv_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--profile",
        "rust-dev",
        "--format",
        "json",
    ]);
    assert_eq!(inv_code, ExitCode::Pass, "out={inv_out}\nerr={inv_err}");
    let summary: Value = serde_json::from_str(&inv_out).unwrap();
    assert_eq!(summary["language"], "rust");
    assert_eq!(summary["status"], "inventoried");
    assert_eq!(summary["annotation_status"], "pending");
    assert_eq!(summary["proof_status"], "unproved");
    assert_eq!(summary["unexamined_profiles"], json!(["rust-release"]));

    // Sealed run directory validates cryptographically via contracts_schema::validate_run_seal!
    let run_dir = Path::new(summary["run_dir"].as_str().unwrap());
    let validated = validate_run_seal(run_dir).expect("inventory run.json seal must validate");
    assert!(validated.manifest.artifacts.contains_key("inventory.json"));

    // Negative: unknown profile exits 2
    let (bad_prof, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--profile",
        "nonexistent",
    ]);
    assert_eq!(bad_prof, ExitCode::ToolOrIntegrityError);
}

#[test]
fn contracts_inventory_live_cpp_durable_and_check_libclang_when_available() {
    if LibClang::find_library_path(None).is_none() {
        if std::env::var("LIBCLANG_LIBRARY").is_ok() {
            panic!("LIBCLANG_LIBRARY is set but LibClang::find_library_path returned None");
        }
        eprintln!("skipping live C++ CLI inventory test on host without libclang.so");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    let (init_code, _, init_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "init",
        "--lang",
        "cpp",
        "--build",
        "cmake",
        "--name",
        "live_cpp_demo",
    ]);
    assert_eq!(init_code, ExitCode::Pass, "err={init_err}");

    fs::create_dir_all(root.join("include/demo")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("build/dev")).unwrap();
    fs::create_dir_all(root.join("build/release")).unwrap();

    fs::write(
        root.join("include/demo/calc.hh"),
        "#pragma once\nnamespace demo {\ninline int inc(int x) noexcept { return x + 1; }\n}\n",
    )
    .unwrap();
    fs::write(
        root.join("include/demo/missed.hh"),
        "#pragma once\nnamespace demo { int missed(); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/calc.cc"),
        "#include \"demo/calc.hh\"\nnamespace demo { int run() noexcept { return inc(5); } }\n",
    )
    .unwrap();

    let cc_json = serde_json::to_string_pretty(&json!([{
        "directory": root_s,
        "file": "src/calc.cc",
        "arguments": ["/usr/local/bin/clang++", "-Iinclude", "-std=c++23", "-c", "src/calc.cc", "-o", "calc.o"]
    }]))
    .unwrap();
    fs::write(root.join("build/dev/compile_commands.json"), &cc_json).unwrap();
    fs::write(root.join("build/release/compile_commands.json"), &cc_json).unwrap();

    // Configure two C++ profiles so single-profile & --all-profiles are both verified.
    let mut cfg_text = fs::read_to_string(root.join("contracts.toml")).unwrap();
    cfg_text = cfg_text.replace(
        "compile_commands = \"build/compile_commands.json\"",
        "compile_commands = \"build/dev/compile_commands.json\"",
    );
    cfg_text.push_str(
        "\n[profiles.cpp23-release]\nstd = \"c++23\"\nmode = \"release\"\ncompile_commands = \"build/release/compile_commands.json\"\n",
    );
    fs::write(root.join("contracts.toml"), cfg_text).unwrap();

    // 1. Single-profile inventory explicitly reports unselected profile as `unexamined` AND unobserved header!
    let (single_code, single_out, single_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--profile",
        "cpp23-dev",
        "--durable",
        "--jobs",
        "2",
        "--format",
        "json",
    ]);
    assert_eq!(single_code, ExitCode::Pass, "out={single_out}\nerr={single_err}");
    let single_j: Value = serde_json::from_str(&single_out).unwrap();
    assert_eq!(single_j["language"], "cpp");
    assert_eq!(single_j["proof_status"], "unproved");
    assert!(single_j["total_functions"].as_u64().unwrap() >= 2);
    assert_eq!(single_j["unexamined_profiles"], json!(["cpp23-release"]));
    assert_eq!(
        single_j["unobserved_source_files"],
        json!(["include/demo/missed.hh"])
    );
    assert!(single_j["durable_dir"].as_str().is_some());
    let run_dir = Path::new(single_j["run_dir"].as_str().unwrap());
    validate_run_seal(run_dir).expect("live C++ inventory run.json must seal cleanly");

    // 2. All-profiles durable inventory examines both profiles with 0 unexamined profiles!
    let (all_code, all_out, all_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--all-profiles",
        "--durable",
        "--format",
        "json",
    ]);
    assert_eq!(all_code, ExitCode::Pass, "out={all_out}\nerr={all_err}");
    let all_j: Value = serde_json::from_str(&all_out).unwrap();
    assert_eq!(all_j["unexamined_profiles"], json!([]));

    // Durable output retains each profile's translation unit. Plain output
    // must expose the same merged declarations and fingerprints without it.
    let store = contracts_frontend_cpp::CombinedDurableInventory::open(Path::new(
        all_j["durable_dir"].as_str().unwrap(),
    ))
    .unwrap();
    store.verify_integrity().unwrap();
    assert_eq!(store.manifest().profiles.len(), 2);
    for profile in &store.manifest().profiles {
        assert_eq!(profile.tu_chunks.len(), 1);
    }
    let (plain_code, plain_out, plain_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--all-profiles",
        "--format",
        "json",
    ]);
    assert_eq!(plain_code, ExitCode::Pass, "err={plain_err}");
    let plain: Value = serde_json::from_str(&plain_out).unwrap();
    assert!(plain["durable_dir"].is_null());
    assert_eq!(plain["profiles"], all_j["profiles"]);
    let load = |summary: &Value| {
        validate_run_seal(Path::new(summary["run_dir"].as_str().unwrap())).unwrap()
    };
    let durable_run = load(&all_j);
    let plain_run = load(&plain);
    for artifact in ["inventory.json", "initial-backlog.json"] {
        assert_eq!(
            plain_run.artifacts[artifact]["profiles"],
            durable_run.artifacts[artifact]["profiles"]
        );
    }

    // 3. `contracts check` runs live libclang parse check on src/calc.cc!
    let (chk_code, chk_out, chk_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--compilation-database",
        root.join("build/dev/compile_commands.json").to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(chk_code, ExitCode::Pass, "out={chk_out}\nerr={chk_err}");
    let chk_j: Value = serde_json::from_str(&chk_out).unwrap();
    assert_eq!(chk_j["libclang_checked_tus"], 1);
    assert_eq!(chk_j["error_count"], 0);

    // Finding #12c: Selected C++ profile with 0 in-scope parsed TUs fails closed (exit 1, NOT exit 0)!
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::write(root.join("tests/only_test.cc"), "int main() { return 0; }\n").unwrap();
    let empty_cc = root.join("build/empty_cc.json");
    fs::write(
        &empty_cc,
        serde_json::to_string(&json!([{
            "directory": root_s,
            "file": "tests/only_test.cc",
            "arguments": ["/usr/local/bin/clang++", "-std=c++23", "-c", "tests/only_test.cc"]
        }]))
        .unwrap(),
    )
    .unwrap();
    let (zero_tu_code, zero_tu_out, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--profile",
        "cpp23-dev",
        "--compilation-database",
        empty_cc.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        zero_tu_code,
        ExitCode::GateFailed,
        "selected profile with 0 in-scope TUs must fail closed (out={zero_tu_out})"
    );
    let summary: Value = serde_json::from_str(&zero_tu_out).unwrap();
    assert_eq!(
        summary["unexamined_profiles"],
        json!(["cpp23-dev", "cpp23-release"])
    );
}

#[test]
fn review_cycle1_cli_rust_all_profiles_and_check_fail_closed_controls() {
    // Finding #3: Rust `contracts inventory --all-profiles` inventories ALL declared profiles
    // and reports every profile cleanly with `unexamined_profiles: []`!
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"multi_rust\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\ndefault = []\nfast = []\n",
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), "pub fn f(x: u32) -> u32 { x }\n").unwrap();

    let (init_code, _, init_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "init",
        "--lang",
        "rust",
        "--build",
        "cargo",
        "--name",
        "multi_rust",
    ]);
    assert_eq!(init_code, ExitCode::Pass, "err={init_err}");

    let mut cfg_text = fs::read_to_string(root.join("contracts.toml")).unwrap();
    cfg_text.push_str(
        "\n[profiles.rust-release]\nmode = \"release\"\ncargo_profile = \"release\"\nfeatures = [\"fast\"]\n",
    );
    fs::write(root.join("contracts.toml"), cfg_text).unwrap();

    let (all_code, all_out, all_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "inventory",
        "--all-profiles",
        "--format",
        "json",
    ]);
    assert_eq!(all_code, ExitCode::Pass, "out={all_out}\nerr={all_err}");
    let all_j: Value = serde_json::from_str(&all_out).unwrap();
    assert_eq!(all_j["unexamined_profiles"], json!([]));
    let profs = all_j["profiles"].as_array().unwrap();
    assert_eq!(profs.len(), 2);
    assert!(profs.iter().all(|p| p["status"] == "inventoried"));

    // Finding #12c: Symlinked repo_root rejected in `contracts inventory`!
    #[cfg(unix)]
    {
        let sym_root = tmp.path().join("sym_root");
        symlink(root, &sym_root).unwrap();
        let (sym_inv, _, _) = run_args(&[
            "contracts",
            "--root",
            sym_root.to_str().unwrap(),
            "--container",
            "never",
            "inventory",
        ]);
        assert_eq!(sym_inv, ExitCode::ToolOrIntegrityError);
    }

    // Finding #9 & #12b: `contracts check` fails closed (exit 2) on:
    // - non-existent explicit path
    // - unknown --profile
    // - missing explicit --compilation-database
    // - invalid explicit --libclang
    // - symlinked boundary registry
    // - broken symlinked adjacent sidecar under --changed-since
    let tmp_cpp = TempDir::new().unwrap();
    let croot = tmp_cpp.path();
    let croot_s = croot.to_str().unwrap();
    let (ci_code, _, ci_err) = run_args(&[
        "contracts",
        "--root",
        croot_s,
        "init",
        "--lang",
        "cpp",
        "--build",
        "cmake",
        "--name",
        "check_neg",
    ]);
    assert_eq!(ci_code, ExitCode::Pass, "err={ci_err}");

    let (missing_path, _, _) = run_args(&[
        "contracts",
        "--root",
        croot_s,
        "check",
        "include/does_not_exist.hh",
    ]);
    assert_eq!(missing_path, ExitCode::ToolOrIntegrityError);

    let (bad_profile, _, _) = run_args(&[
        "contracts",
        "--root",
        croot_s,
        "check",
        "--profile",
        "no-such-profile",
    ]);
    assert_eq!(bad_profile, ExitCode::ToolOrIntegrityError);

    let (missing_cc, _, _) = run_args(&[
        "contracts",
        "--root",
        croot_s,
        "check",
        "--compilation-database",
        croot.join("missing_cc.json").to_str().unwrap(),
    ]);
    assert_eq!(missing_cc, ExitCode::ToolOrIntegrityError);

    let (bad_libclang, _, _) = run_args(&[
        "contracts",
        "--root",
        croot_s,
        "check",
        "--libclang",
        "/nonexistent/libclang.so",
    ]);
    assert_eq!(bad_libclang, ExitCode::ToolOrIntegrityError);

    #[cfg(unix)]
    {
        // Broken symlinked adjacent sidecar under --changed-since exits 2!
        fs::create_dir_all(croot.join("include/demo")).unwrap();
        fs::write(croot.join("include/demo/x.hh"), "int x();\n").unwrap();
        git_cmd(croot, &["init"]);
        git_cmd(croot, &["config", "user.email", "t@example.com"]);
        git_cmd(croot, &["config", "user.name", "T"]);
        git_cmd(croot, &["add", "."]);
        git_cmd(croot, &["commit", "-m", "init"]);

        fs::write(croot.join("include/demo/x.hh"), "int x(); // changed\n").unwrap();
        symlink(
            croot.join("nonexistent_sidecar_target"),
            croot.join("include/demo/x.hh.contracts.hpp"),
        )
        .unwrap();
        let (broken_sc, _, _) = run_args(&[
            "contracts",
            "--root",
            croot_s,
            "check",
            "--changed-since",
            "HEAD",
        ]);
        assert_eq!(broken_sc, ExitCode::ToolOrIntegrityError);
        fs::remove_file(croot.join("include/demo/x.hh.contracts.hpp")).unwrap();

        // Symlinked boundaries.toml exits 2 (integrity error, NOT exit 1)!
        let orig_b = croot.join("contracts/boundaries.toml");
        let moved_b = croot.join("contracts/real_boundaries.toml");
        fs::rename(&orig_b, &moved_b).unwrap();
        symlink(&moved_b, &orig_b).unwrap();
        let (sym_b, _, _) = run_args(&["contracts", "--root", croot_s, "check"]);
        assert_eq!(sym_b, ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn contracts_check_short_circuits_empty_changed_since_and_checks_parse_diagnostics() {
    if LibClang::find_library_path(None).is_none() {
        if std::env::var("LIBCLANG_LIBRARY").is_ok() {
            panic!("LIBCLANG_LIBRARY is set but LibClang::find_library_path returned None");
        }
        return;
    }

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    let (init_code, _, init_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "init",
        "--lang",
        "cpp",
        "--build",
        "cmake",
        "--name",
        "check_empty_sel",
    ]);
    assert_eq!(init_code, ExitCode::Pass, "err={init_err}");

    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("build/dev")).unwrap();
    // Deliberately include a broken TU in compile_commands.json: if `--changed-since HEAD`
    // (empty selection) fell back to checking all TUs, this would fail instead of checking 0 TUs!
    fs::write(root.join("src/clean.cc"), "int clean_ok() noexcept { return 1; }\n").unwrap();
    fs::write(root.join("src/broken.cc"), "int broken() { return missing_ident; }\n").unwrap();

    let cc_path = root.join("build/dev/compile_commands.json");
    fs::write(
        &cc_path,
        serde_json::to_string_pretty(&json!([
            {
                "directory": root_s,
                "file": "src/clean.cc",
                "arguments": ["/usr/local/bin/clang++", "-std=c++23", "-c", "src/clean.cc"]
            },
            {
                "directory": root_s,
                "file": "src/broken.cc",
                "arguments": ["/usr/local/bin/clang++", "-std=c++23", "-c", "src/broken.cc"]
            }
        ]))
        .unwrap(),
    )
    .unwrap();

    git_cmd(root, &["init"]);
    git_cmd(root, &["config", "user.email", "test@example.com"]);
    git_cmd(root, &["config", "user.name", "Test"]);
    git_cmd(root, &["add", "."]);
    git_cmd(root, &["commit", "-m", "initial"]);

    // 1. Empty `--changed-since HEAD` must NOT fall back to extracting every eligible TU!
    let (empty_code, empty_out, empty_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "HEAD",
        "--format",
        "json",
    ]);
    assert_eq!(empty_code, ExitCode::Pass, "out={empty_out}\nerr={empty_err}");
    let empty_j: Value = serde_json::from_str(&empty_out).unwrap();
    assert_eq!(empty_j["libclang_checked_tus"], 0);
    assert_eq!(empty_j["error_count"], 0);

    // 2. Empty `--changed-since HEAD` with explicit valid `--compilation-database` also checks 0 TUs.
    let (empty_cc_code, empty_cc_out, empty_cc_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "HEAD",
        "--compilation-database",
        cc_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        empty_cc_code,
        ExitCode::Pass,
        "out={empty_cc_out}\nerr={empty_cc_err}"
    );
    let empty_cc_j: Value = serde_json::from_str(&empty_cc_out).unwrap();
    assert_eq!(empty_cc_j["libclang_checked_tus"], 0);

    // 3. Explicit invalid `--compilation-database` still fails closed (exit 2) even on empty selection.
    let bad_cc = root.join("build/bad_cc.json");
    fs::write(&bad_cc, "not json").unwrap();
    let (bad_cc_code, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "--changed-since",
        "HEAD",
        "--compilation-database",
        bad_cc.to_str().unwrap(),
    ]);
    assert_eq!(bad_cc_code, ExitCode::ToolOrIntegrityError);

    // 4. Targeting only `src/clean.cc` passes via lightweight parse check.
    let (clean_code, clean_out, clean_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "src/clean.cc",
        "--format",
        "json",
    ]);
    assert_eq!(clean_code, ExitCode::Pass, "out={clean_out}\nerr={clean_err}");
    let clean_j: Value = serde_json::from_str(&clean_out).unwrap();
    assert_eq!(clean_j["libclang_checked_tus"], 1);
    assert_eq!(clean_j["error_count"], 0);

    // 5. Targeting `src/broken.cc` reports `libclang/parse-diagnostic` and exits 1.
    let (broken_code, broken_out, broken_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "check",
        "src/broken.cc",
        "--format",
        "json",
    ]);
    assert_eq!(
        broken_code,
        ExitCode::GateFailed,
        "out={broken_out}\nerr={broken_err}"
    );
    let broken_j: Value = serde_json::from_str(&broken_out).unwrap();
    assert_eq!(broken_j["libclang_checked_tus"], 1);
    assert!(broken_j["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["rule_id"] == "libclang/parse-diagnostic"));
}
