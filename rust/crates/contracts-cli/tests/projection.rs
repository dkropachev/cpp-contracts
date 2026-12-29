use contracts_schema::ExitCode;
use serde_json::{json, Value};
use std::fs;
#[test]
fn nullable_tag_checks_real_build_and_rejects_drift() {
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
    let id = format!("clang:{}", "a".repeat(64));
    let src = root.join("include/view.cc");
    let body = r#"#include <memory>
namespace demo {
enum kind { first=0, missing=255 };
struct payload {
 unsigned char pad:3;
 unsigned char tag:4;
 unsigned char spare:1;
 unsigned char trailing:8;
};
class view {
 unsigned long stamp;
 std::unique_ptr<payload> data;
public:
 kind read() const;
};
kind view::read() const {
 if (data) { return kind(data->tag); }
 else { return kind::missing; }
}
}
int main() { return 0; }
"#;
    fs::write(&src, body).unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":16,"column":12,"offset":body.rfind("read()").unwrap()},
            "ownership":"definition","canonical_signature":"demo::kind () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::view::read() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt tag_or_missing(self, result) -> bool\n//@ requires true\n//@ ensures tag_or_missing(self, result)\n//@ throws false\n//@ modifies nothing\nkind contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    fs::write(root.join("include/view.cc.contracts.hpp"), sidecar).unwrap();
    let spec = root.join("spec.json");
    let mut rule = json!({"target_id":id,"relation":"tag_or_missing","pointer":"data","pointee":"demo::payload","field":"tag","width":4,"absent":255});
    fs::write(&spec, rule.to_string()).unwrap();
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let args = [
        "-O2",
        "-std=gnu++23",
        "-fvisibility=hidden",
        "-o",
        "view.o",
        "-c",
        src.to_str().unwrap(),
    ];
    let db = root.join("compile_commands.json");
    let image = root.join("app");
    let driver = &compiler;
    let mut arguments = vec![driver.to_str().unwrap()];
    arguments.extend(args);
    fs::write(
        &db,
        json!([{"directory":root,"file":src,"arguments":arguments}]).to_string(),
    )
    .unwrap();
    for args in [args.as_slice(), &["view.o", "-o", "app"]] {
        assert!(std::process::Command::new(&compiler)
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    let run = |expected| {
        let (mut out, mut err) = (vec![], vec![]);
        let exit = contracts_cli::run_with_io(
            [
                "contracts",
                "--root",
                root.to_str().unwrap(),
                "--container",
                "never",
                "projection",
                "--profile",
                "demo",
                "--spec",
                spec.to_str().unwrap(),
                "--database",
                db.to_str().unwrap(),
                "--image",
                image.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(exit, expected, "{}", String::from_utf8_lossy(&err));
        if expected == ExitCode::Pass {
            serde_json::from_slice::<Value>(&out).unwrap()
        } else {
            Value::Null
        }
    };
    let report = run(ExitCode::Pass);
    assert_eq!(
        report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
        1
    );
    assert_eq!(report["binding"]["backend"]["access"]["shift"], 3);
    let off = report["binding"]["backend"]["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let mut data = fs::read(&image).unwrap();
    data[off + 8] ^= 1;
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[off + 8] ^= 1;
    fs::write(&image, data).unwrap();
    rule["absent"] = json!(254);
    fs::write(&spec, rule.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

#[test]
fn direct_scalar_field_checks_real_build_and_rejects_drift() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    fs::write(
        root.join("contracts.toml"),
        r#"schema_version = 1
[project]
name = "direct-projection-test"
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
"#,
    )
    .unwrap();
    let id_u32 = format!("clang:{}", "1".repeat(64));
    let id_u64 = format!("clang:{}", "2".repeat(64));
    let id_bool = format!("clang:{}", "3".repeat(64));
    let src = root.join("include/direct.cc");
    let body = r#"#include <cstdint>
namespace demo {
class item {
    uint32_t _tag;
    uint64_t _capacity;
    bool _ready;
public:
    uint32_t tag() const;
    /// Returns the configured capacity.
    uint64_t capacity() const;
    bool ready() const;
};
uint32_t item::tag() const { return _tag; }
uint64_t item::capacity() const { return _capacity; }
bool item::ready() const { return _ready; }
}
int main() { return 0; }
"#;
    fs::write(&src, body).unwrap();
    let bind_u32 = json!({"id":id_u32,"owner":{"file":"include/direct.cc","line":13,"column":16,"offset":body.rfind("tag()").unwrap()},
        "ownership":"definition","canonical_signature":"unsigned int () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let bind_u64 = json!({"id":id_u64,"owner":{"file":"include/direct.cc","line":14,"column":16,"offset":body.rfind("capacity()").unwrap()},
        "ownership":"definition","canonical_signature":"unsigned long () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let bind_bool = json!({"id":id_bool,"owner":{"file":"include/direct.cc","line":15,"column":12,"offset":body.rfind("ready()").unwrap()},
        "ownership":"definition","canonical_signature":"bool () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar = format!(
        "//@ target demo::item::tag() const\n//@ bind {bind_u32}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self._tag\n//@ throws false\n//@ modifies nothing\nuint32_t contract_11111111111111111111(const item& self);\n\
//@ target demo::item::capacity() const\n//@ bind {bind_u64}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self._capacity\n//@ throws false\n//@ modifies nothing\nuint64_t contract_22222222222222222222(const item& self);\n\
//@ target demo::item::ready() const\n//@ bind {bind_bool}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self._ready\n//@ throws false\n//@ modifies nothing\nbool contract_33333333333333333333(const item& self);\n"
    );
    fs::write(root.join("include/direct.cc.contracts.hpp"), sidecar).unwrap();
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let args = [
        "-O2",
        "-std=gnu++23",
        "-fvisibility=hidden",
        "-o",
        "direct.o",
        "-c",
        src.to_str().unwrap(),
    ];
    let db = root.join("compile_commands.json");
    let image = root.join("app");
    let mut arguments = vec![compiler.to_str().unwrap()];
    arguments.extend(args);
    fs::write(
        &db,
        json!([{"directory":root,"file":src,"arguments":arguments}]).to_string(),
    )
    .unwrap();
    for args in [args.as_slice(), &["direct.o", "-o", "app"]] {
        assert!(std::process::Command::new(&compiler)
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    let spec = root.join("spec.json");
    let run = |expected| {
        let (mut out, mut err) = (vec![], vec![]);
        let exit = contracts_cli::run_with_io(
            [
                "contracts",
                "--root",
                root.to_str().unwrap(),
                "--container",
                "never",
                "projection",
                "--profile",
                "demo",
                "--spec",
                spec.to_str().unwrap(),
                "--database",
                db.to_str().unwrap(),
                "--image",
                image.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(exit, expected, "{}", String::from_utf8_lossy(&err));
        if expected == ExitCode::Pass {
            serde_json::from_slice::<Value>(&out).unwrap()
        } else {
            Value::Null
        }
    };

    for (id, field, bits, expected_offset) in [
        (&id_u32, "_tag", 32u32, 0u64),
        (&id_u64, "_capacity", 64u32, 8u64),
        (&id_bool, "_ready", 8u32, 16u64),
    ] {
        let rule = json!({"kind":"direct-field","target_id":id,"field":field,"bits":bits});
        fs::write(&spec, rule.to_string()).unwrap();
        let report = run(ExitCode::Pass);
        assert_eq!(report["kind"], "direct-field-projection");
        assert_eq!(report["symbol_outcome"], "conditional");
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            1
        );
        assert_eq!(
            report["binding"]["backend"]["access"]["offset"],
            expected_offset
        );
        assert_eq!(report["binding"]["backend"]["access"]["bits"], bits);
    }

    // Mutate the linked binary bytes for capacity() and ensure drift is rejected.
    let mut rule = json!({"kind":"direct-field","target_id":id_u64,"field":"_capacity","bits":64});
    fs::write(&spec, rule.to_string()).unwrap();
    let report = run(ExitCode::Pass);
    let off = report["binding"]["backend"]["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let mut data = fs::read(&image).unwrap();
    data[off] ^= 1;
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[off] ^= 1;
    fs::write(&image, data).unwrap();

    // Wrong width must be rejected.
    rule["bits"] = json!(32);
    fs::write(&spec, rule.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);

    // Wrong field name must be rejected.
    rule["bits"] = json!(64);
    rule["field"] = json!("_tag");
    fs::write(&spec, rule.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

/// Opt in with an offline Bazel root in the pinned build environment.
/// Every file mutated below lives in the temporary test project.
#[test]
fn checked_build_rejects_changed_artifacts_and_receipts() {
    let Some(cache) = std::env::var_os("CONTRACTS_TEST_PROJECTION_BAZEL_ROOT") else {
        return;
    };
    let root = std::path::Path::new(&cache).parent().unwrap();
    let work = root.join("example");
    let source = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
    let request: contracts_verify::projection::Request =
        serde_json::from_str(&std::env::var("CONTRACTS_TEST_PROJECTION").unwrap()).unwrap();
    let proof = contracts_verify::projection::Checked::build(
        &source,
        request.clone(),
        &work,
        std::path::Path::new(&cache),
    )
    .unwrap();
    use contracts_verify::projection::snapshot;
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("snapshot.json");
    let context = json!({"policy":"test"});
    let pin = snapshot::save(&file, std::slice::from_ref(&proof), &context).unwrap();
    let restore =
        |digest: &str, request: &contracts_verify::projection::Request, context: &Value| {
            snapshot::restore(
                &source,
                std::slice::from_ref(request),
                context,
                &file,
                digest,
            )
        };
    assert!(restore(&"0".repeat(64), &request, &context).is_err());
    assert!(restore(&pin, &request, &json!({"policy":"other"})).is_err());
    let mut other = request.clone();
    other.profile.push_str("-other");
    assert!(restore(&pin, &other, &context).is_err());
    assert_eq!(
        restore(&pin, &request, &context).unwrap()[0].report(),
        proof.report()
    );
    let mut changed = proof.report().clone();
    changed["source"]["binding"]["specification"]["absent"] = json!(0);
    assert!(contracts_verify::projection::check_record(&changed).is_err());
    let mut changed = proof.report().clone();
    changed["bridge"] = changed["source"]["antt_receipt"].clone();
    assert!(contracts_verify::projection::check_record(&changed).is_err());
    let path = std::path::Path::new(proof.report()["retained_project"].as_str().unwrap());
    assert!(path.starts_with(root));
    let theorem = path.join("checked-artifacts/checked.theorem");
    let original = fs::read(&theorem).unwrap();
    fs::write(&theorem, b"stale").unwrap();
    assert!(proof.recheck().is_err());
    assert!(restore(&pin, &request, &context).is_err());
    fs::write(&theorem, original).unwrap();
    proof.recheck().unwrap();
    fs::write(&file, b"{}").unwrap();
    assert!(restore(&pin, &request, &context).is_err());
}
