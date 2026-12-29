use contracts_schema::ExitCode;
use serde_json::{json, Value};
use std::fs;

#[test]
fn exact_callback_and_loop_edge_are_required() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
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

    let callee = format!("clang:{}", "a".repeat(64));
    let caller = format!("clang:{}", "b".repeat(64));
    let spec =
        json!({"callee":callee,"caller":caller,"detach":"remove","guard":"done","callback":"sink"});
    fs::write(root.join("contracts/callbacks.json"), spec.to_string()).unwrap();
    let original = r#"#include <utility>
namespace demo {
struct queue {
struct node {
struct listener { void operator()(const int&) const noexcept; };
listener sink;
bool done = false;
void remove() noexcept;
void other(const int&) noexcept;
void deliver(const int& event) noexcept {
remove();
if (!std::exchange(done, true)) { sink(event); }
}
};
struct list { bool empty() const; node& front(); };
void drain(int event) noexcept {
list pending;
while (!pending.empty()) { node& item=pending.front(); item.deliver(event); }
}
};
}
"#;
    let check = |source: &str, expected| {
        let mut side = String::new();
        for (id, owner, name, sig, ty) in [
            (
                &callee,
                "demo::queue::node",
                "deliver",
                "const int &",
                "node",
            ),
            (&caller, "demo::queue", "drain", "int", "queue"),
        ] {
            let offset = source.find(&format!("void {name}(")).unwrap() + 5;
            let line = source[..offset].matches('\n').count() + 1;
            let bind = json!({"id":id,"owner":{"file":"include/demo.hh","line":line,"column":6,"offset":offset},
              "ownership":"definition","canonical_signature":format!("void ({sig}) noexcept"),
              "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
              "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
            let suffix = &id[6..26];
            side.push_str(&format!("//@ target {owner}::{name}({sig}) noexcept\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies self\nvoid contract_{suffix}({ty}& self, {sig} event) noexcept;\n"));
        }
        fs::write(root.join("include/demo.hh"), source).unwrap();
        fs::write(root.join("include/demo.hh.contracts.hpp"), side).unwrap();
        let (mut out, mut err) = (vec![], vec![]);
        let exit = contracts_cli::run_with_io(
            [
                "contracts",
                "--root",
                root.to_str().unwrap(),
                "--container",
                "never",
                "callbacks",
                "--profile",
                "demo",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(exit, expected, "{}", String::from_utf8_lossy(&err));
        if expected == ExitCode::Pass {
            let report: Value = serde_json::from_slice(&out).unwrap();
            assert_eq!(
                report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
                5
            );
            assert_eq!(report["progress_proved"], false);
            assert_eq!(report["executable_outcome"], "unproved");
        } else {
            assert!(String::from_utf8_lossy(&err).contains("unsupported callback body"));
        }
    };
    check(original, ExitCode::Pass);
    for (from, to) in [
        ("done, true", "done, false"),
        ("remove();", ""),
        ("sink(event);", "sink(event); remove();"),
        ("item.deliver", "item.other"),
        ("pending.empty()", "pending.empty() == false"),
        ("sink(event);", "sink(event); sink(event);"),
    ] {
        check(&original.replace(from, to), ExitCode::ToolOrIntegrityError);
    }
}
