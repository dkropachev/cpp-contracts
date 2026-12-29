use contracts_schema::ExitCode;
use serde_json::{json, Value};
use std::fs;

// The policy here is odd parity of the low bit for a three-bit field.
// Vary the clause and the implementation independently.
#[test]
fn independent_policy_detects_a_shared_bug_and_an_underconstrained_clause() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
        && std::process::Command::new("clang++")
            .arg("--version")
            .output()
            .is_err()
    {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    configure(root);
    let id = format!("clang:{}", "a".repeat(64));
    let spec = json!([{"authority":"Demo wire format, section 1","target_id":id,"field":"tag","bits":3,"accepted":[1,3,5,7]}]);
    fs::write(root.join("contracts/decisions.json"), spec.to_string()).unwrap();
    let run = |expr: &str, pre: &str, post: &str, expected: ExitCode| {
        let source=format!("namespace demo {{\nstruct packet {{\nunsigned char tag : 3;\nbool valid() const {{ return {expr}; }}\n}};\n}}\n");
        let bind = json!({"id":id,"owner":{"file":"include/packet.hh","line":4,"column":6,"offset":source.find("valid").unwrap()},
            "ownership":"definition","canonical_signature":"bool () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let sidecar=format!("//@ target demo::packet::valid() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires {pre}\n//@ ensures {post}\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(const packet& self);\n");
        fs::write(root.join("include/packet.hh"), source).unwrap();
        fs::write(root.join("include/packet.hh.contracts.hpp"), sidecar).unwrap();
        let (mut out, mut err) = (vec![], vec![]);
        let exit = contracts_cli::run_with_io(
            [
                "contracts",
                "--root",
                root.to_str().unwrap(),
                "--container",
                "never",
                "decisions",
                "--profile",
                "demo",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(exit, expected, "{}", String::from_utf8_lossy(&err));
        if expected == ExitCode::ToolOrIntegrityError {
            return Value::Null;
        }
        let report: Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(report["whole_project_complete"], false);
        report["checks"][&id].clone()
    };
    let code = "(tag & 1) != 0";
    let post = "result == (self.tag == 1 || self.tag == 3 || self.tag == 5 || self.tag == 7)";
    let wrong = "result == (self.tag == 1 || self.tag == 3 || self.tag == 5)";
    let bad_code = "(tag & 1) != 0 && tag < 7";
    for (body, clause) in [(bad_code, wrong), (code, wrong), (bad_code, post)] {
        let report = run(body, "true", clause, ExitCode::GateFailed);
        assert_eq!(
            report["check"]["counterexamples"],
            json!([{"input":7,"expected":true,"implementation":body==code,"precondition":true,"permits_false":clause==wrong,"permits_true":clause==post}])
        );
        assert!(report.get("antt_receipt").is_none());
    }
    assert_eq!(
        run(code, "true", "true", ExitCode::GateFailed)["check"]["counterexamples"]
            .as_array()
            .unwrap()
            .len(),
        8
    );
    assert_eq!(
        run(code, "self.tag < 7", post, ExitCode::GateFailed)["check"]["counterexamples"][0]
            ["precondition"],
        false
    );
    run(
        "tag == 1; return true",
        "true",
        post,
        ExitCode::ToolOrIntegrityError,
    );
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
        let proof = run(code, "true", post, ExitCode::Pass);
        assert_eq!(
            proof["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            32
        );
        assert_eq!(proof["status"], "conditional");
    }
}

fn configure(root: &std::path::Path) {
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    fs::write(root.join("contracts.toml"),r#"schema_version = 1
[project]
name = "decision-test"
language = "cpp"
source_roots = ["include"]
[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false
[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true
[profiles.demo]
std = "c++23"
mode = "dev"
target_triple = "x86_64-unknown-linux-gnu"
compile_commands = "build/compile_commands.json"
"#).unwrap();
}

#[test]
fn independent_three_bit_rule_survives_optimized_lowering() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    configure(root);
    let id = format!("clang:{}", "b".repeat(64));
    let rule = json!([{"authority":"demo record","target_id":id,"field":"tag","bits":3,"accepted":[0,1,2]}]);
    fs::write(root.join("contracts/decisions.json"), rule.to_string()).unwrap();
    let body="namespace demo {\nstruct token {\nunsigned char pad:4; unsigned char tag:3; unsigned char spare:1; unsigned char rest:8;\nbool allowed() const { return tag <= 2; }\n};\n}\n";
    let bind = json!({"id":id,"owner":{"file":"include/token.hh","line":4,"column":6,"offset":body.find("allowed").unwrap()},
        "ownership":"definition","canonical_signature":"bool () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},"profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::token::allowed() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == (self.tag <= 2)\n//@ throws false\n//@ modifies nothing\nbool contract_bbbbbbbbbbbbbbbbbbbb(const token& self);\n");
    fs::write(root.join("include/token.hh"), body).unwrap();
    fs::write(root.join("include/token.hh.contracts.hpp"), sidecar).unwrap();
    let (mut out, mut err) = (vec![], vec![]);
    let code = contracts_cli::run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "--container",
            "never",
            "decisions",
            "--profile",
            "demo",
            "--check-lowering",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "{}", String::from_utf8_lossy(&err));
    let report: Value = serde_json::from_slice(&out).unwrap();
    let check = &report["checks"][&id];
    assert_eq!(check["linked_probe"]["projection"]["inputs"], 65536);
    assert_eq!(
        check["linked_probe"]["projection"]["decision"]["accepted"],
        json!([0, 1, 2])
    );
    assert_eq!(check["executable_outcome"], "unproved");
}

#[test]
fn scoped_uint8_enum_decision_proves_all_256_states_and_catches_mismatch() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
        && std::process::Command::new("clang++")
            .arg("--version")
            .output()
            .is_err()
    {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    configure(root);
    let id = format!("clang:{}", "c".repeat(64));
    let spec = json!([{
        "authority": "Parser connection state enum (valid=0, closed=1, error=2)",
        "target_id": id,
        "field": "_cstate",
        "bits": 8,
        "accepted": [1]
    }]);
    fs::write(root.join("contracts/decisions.json"), spec.to_string()).unwrap();
    let run = |enumerator: &str, post: &str, expected: ExitCode| {
        let source = format!(
            "namespace demo {{\nclass parser {{\nenum class state : unsigned char {{ valid, closed, error }};\nstate _cstate;\npublic:\nbool eof() const {{ return _cstate == state::{enumerator}; }}\n}};\n}}\n"
        );
        let bind = json!({
            "id": id,
            "owner": {"file": "include/parser.hh", "line": 6, "column": 6, "offset": source.find("eof").unwrap()},
            "ownership": "definition",
            "canonical_signature": "bool () const",
            "qualifiers": {"const": true, "static": false, "exception_specification": 0, "ref": "none"},
            "profiles": {"demo": {}},
            "template_parameters": [],
            "template_context": []
        });
        let sidecar = format!(
            "//@ target demo::parser::eof() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures {post}\n//@ throws false\n//@ modifies nothing\nbool contract_cccccccccccccccccccc(const parser& self);\n"
        );
        fs::write(root.join("include/parser.hh"), source).unwrap();
        fs::write(root.join("include/parser.hh.contracts.hpp"), sidecar).unwrap();
        let (mut out, mut err) = (vec![], vec![]);
        let exit = contracts_cli::run_with_io(
            [
                "contracts",
                "--root",
                root.to_str().unwrap(),
                "--container",
                "never",
                "decisions",
                "--profile",
                "demo",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(exit, expected, "{}", String::from_utf8_lossy(&err));
        serde_json::from_slice::<Value>(&out).unwrap()["checks"][&id].clone()
    };

    let bad = run("error", "result == (self._cstate == 1)", ExitCode::GateFailed);
    assert_eq!(bad["check"]["counterexamples"].as_array().unwrap().len(), 2);
    assert!(bad.get("antt_receipt").is_none());

    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
        let proof = run("closed", "result == (self._cstate == 1)", ExitCode::Pass);
        assert_eq!(proof["status"], "conditional");
        assert_eq!(
            proof["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            1024
        );
    }
}
