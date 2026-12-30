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
    configure(root);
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
    let image = root.join("app");
    let run = build(root);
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

/// Use distinct requests so a reordered snapshot must be rejected.
#[test]
fn parallel_projection_plan_replays_in_request_order() {
    use contracts_verify::projection::{snapshot, Checked, Request};
    let Ok(inputs) = std::env::var("CONTRACTS_TEST_PROJECTION_PLAN") else {
        return;
    };
    let mut requests: Vec<Request> = serde_json::from_str(&inputs).unwrap();
    assert!(requests.len() >= 2);
    let cache =
        std::path::PathBuf::from(std::env::var_os("CONTRACTS_TEST_PROJECTION_BAZEL_ROOT").unwrap());
    let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
    let work = cache.parent().unwrap().join("example");
    let proofs = Checked::build(&root, &requests, &work, &cache, 3).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("snapshot.json");
    let context = json!({"policy":"ordered"});
    let pin = snapshot::save(&path, &proofs, &context, 3).unwrap();
    let restored = snapshot::restore(&root, &requests, &context, &path, &pin, 3).unwrap();
    assert_eq!(restored.len(), proofs.len());
    for (before, after) in proofs.iter().zip(restored) {
        assert_eq!(before.report(), after.report());
    }
    requests.swap(0, 1);
    assert!(snapshot::restore(&root, &requests, &context, &path, &pin, 3).is_err());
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
    let proofs = contracts_verify::projection::Checked::build(
        &source,
        std::slice::from_ref(&request),
        &work,
        std::path::Path::new(&cache),
        1,
    )
    .unwrap();
    let proof = &proofs[0];
    use contracts_verify::projection::snapshot;
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("snapshot.json");
    let context = json!({"policy":"test"});
    let pin = snapshot::save(&file, &proofs, &context, 1).unwrap();
    let restore =
        |digest: &str, request: &contracts_verify::projection::Request, context: &Value| {
            snapshot::restore(
                &source,
                std::slice::from_ref(request),
                context,
                &file,
                digest,
                1,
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
    if proofs.len() > 1 {
        let mut changed = proof.report().clone();
        changed["scalar_index"] = json!(1);
        assert!(contracts_verify::projection::check_record(&changed).is_err());
        let mut changed = proof.report().clone();
        changed["bridge"] = proofs[1].report()["bridge"].clone();
        assert!(contracts_verify::projection::check_record(&changed).is_err());
    }
    let mut changed = proof.report().clone();
    changed["source"]["binding"]["specification"]["absent"] = json!(0);
    assert!(contracts_verify::projection::check_record(&changed).is_err());
    let mut changed = proof.report().clone();
    changed["bridge"] = changed["source"]["antt_receipt"].clone();
    assert!(contracts_verify::projection::check_record(&changed).is_err());
    if proof.report()["source"]["binding"]["specification"]["value_type"].is_string() {
        for (path, value) in [
            ("/source/binding/backend/access/offset", json!(1)),
            (
                "/source/binding/backend/projection/value_type",
                json!("other::word"),
            ),
            (
                "/source/binding/specification/value_type",
                json!("other::word"),
            ),
            ("/source/binding/backend/projection/write", json!(true)),
            ("/source/binding/backend/body/code", json!("c3")),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["binding"]["specification"]["parameter"].is_string() {
        for path in [
            "/source/binding/backend/projection/parameter/name",
            "/source/binding/backend/projection/parameter/ty",
            "/source/binding/specification/parameter",
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = json!("other");
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["binding"]["backend"]["receiver_guard"].is_object() {
        for (path, value) in [
            ("/source/binding/backend/receiver_guard/handler", json!(1)),
            (
                "/source/binding/backend/receiver_guard/continuation",
                json!(0),
            ),
            (
                "/source/binding/backend/receiver_guard/stack_bytes",
                json!(0),
            ),
            ("/source/binding/backend/body/calls", json!({})),
            ("/source/binding/premises", json!([])),
            ("/bridge/dual_kernel/shown_theorems", json!([])),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["binding"]["backend"]["projection"]["nested_record"].is_string() {
        for (path, value) in [
            ("/source/binding/specification/field", json!("wrong.member")),
            (
                "/source/binding/backend/projection/nested_record",
                Value::Null,
            ),
            ("/source/binding/backend/access/offset", json!(17)),
            ("/source/binding/backend/access/bits", json!(64)),
            ("/source/binding/backend/body/code", json!("c3")),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["binding"]["backend"]["shadow_guard"].is_object() {
        for record in &proofs {
            for path in [
                "/source/binding/backend/shadow_guard/receiver_handler",
                "/source/binding/backend/shadow_guard/shadow_handler",
                "/source/binding/backend/shadow_guard/descriptor",
                "/source/binding/backend/access/offset",
                "/source/binding/backend/body/code",
                "/source/binding/premises",
                "/bridge/dual_kernel/shown_theorems",
            ] {
                let mut changed = record.report().clone();
                *changed.pointer_mut(path).unwrap() = Value::Null;
                assert!(
                    contracts_verify::projection::check_record(&changed).is_err(),
                    "{path}"
                );
            }
        }
    }
    if proof.report()["source"]["kind"] == "network-order-projection" {
        for (path, value) in [
            ("/source/binding/backend/import/address", json!(0)),
            ("/source/binding/backend/import/slot", json!(0)),
            ("/source/binding/backend/import/stub", json!("ff2500000000")),
            ("/source/binding/backend/import/symbol_index", json!(0)),
            ("/source/binding/backend/body/code", json!("c3")),
            ("/source/binding/specification/callee", json!("other")),
            ("/source/binding/specification/byte_reverse", json!(8)),
            ("/source/binding/premises", json!([])),
            ("/assumptions", json!([])),
            ("/bridge/dual_kernel/shown_theorems", json!([])),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "zero-count-projection" {
        for (path, value) in [
            ("/source/binding/backend/guards/0/handler", json!(0)),
            ("/source/binding/backend/guards/0/descriptor", json!(0)),
            ("/source/binding/backend/body/code", json!("c3")),
            ("/source/binding/specification/argument", json!("int")),
            ("/source/binding/premises", json!([])),
            ("/assumptions", json!([])),
            ("/bridge/dual_kernel/shown_theorems", json!([])),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "unsigned-constant-projection" {
        for (path, value) in [
            (
                "/source/binding/specification/unsigned_constant",
                json!(255),
            ),
            ("/source/binding/backend/projection/result", json!("int")),
            ("/source/binding/backend/body/code", json!("c3")),
            ("/source/binding/premises", json!([])),
            (
                "/bridge/dual_kernel/shown_theorems",
                if proof.report()["bridge"]["dual_kernel"]["shown_theorems"]
                    == json!(["unsigned_bridge.literal_result"])
                {
                    json!([])
                } else {
                    json!(["unsigned_bridge.literal_result"])
                },
            ),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "reference-projection" {
        for (path, value) in [
            ("/source/binding/backend/address/offset", json!(7)),
            ("/source/binding/backend/body/code", json!("488b4720c3")),
            ("/source/binding/specification/reference", json!("absent")),
            ("/backend/scope", json!("generated-scalar-projection")),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "empty-method-projection"
        && proof.report()["source"]["binding"]["specification"]["entry_conditions"].is_array()
    {
        for (path, value) in [
            ("/source/binding/backend/body/code", json!("90")),
            (
                "/source/binding/backend/projection/entry_conditions",
                json!([]),
            ),
            (
                "/source/binding/specification/entry_conditions/0",
                json!("other(self)"),
            ),
            ("/source/binding/premises", json!([])),
            ("/source/binding/backend/projection/inline", Value::Null),
            (
                "/bridge/dual_kernel/shown_theorems",
                json!(["empty_bridge.slot"]),
            ),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["binding"]["backend"]["spill_frame"].is_object() {
        for (path, value) in [
            (
                "/source/binding/backend/spill_frame/argument_offsets/0",
                json!(-8),
            ),
            (
                "/source/binding/backend/spill_frame/return_address",
                json!(8),
            ),
            ("/source/binding/backend/body/code", json!("c3")),
            ("/source/binding/premises", json!([])),
            (
                "/bridge/dual_kernel/shown_theorems",
                json!(["empty_bridge.slot"]),
            ),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "empty-function-projection" {
        for (path, value) in [
            ("/source/binding/backend/body/code", json!("90")),
            (
                "/source/binding/backend/projection/parameters/0/name",
                json!("ghost"),
            ),
            (
                "/source/binding/backend/projection/parameters/0/ty",
                json!("other::type *"),
            ),
            (
                "/source/binding/specification/preserves_arguments/0",
                json!("ghost"),
            ),
            (
                "/source/binding/backend/linked_image/locations/0/size",
                json!(2),
            ),
            ("/source/binding/backend/linked_image/locations", json!([])),
            ("/source/kind", json!("empty-method-projection")),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "pointer-return-projection" {
        for (path, value) in [
            ("/source/binding/backend/returned_address", json!(1)),
            ("/source/binding/backend/body/code", json!("b801000000c3")),
            (
                "/source/binding/specification/pointer_return",
                json!({"literal":"other"}),
            ),
            ("/backend/scope", json!("generated-constant-projection")),
        ] {
            let mut changed = proof.report().clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{path}"
            );
        }
    }
    if proof.report()["source"]["kind"] == "constant-return-projection" {
        for key in ["constant", "code", "translation_unit", "guards", "premises"] {
            let mut changed = proof.report().clone();
            let binding = &mut changed["source"]["binding"];
            match key {
                "constant" => {
                    binding["specification"]["constant"] =
                        json!(!binding["specification"]["constant"].as_bool().unwrap())
                }
                "guards" => binding["specification"]["guards"] = json!(["invented"]),
                "premises" => {
                    binding["premises"].as_array_mut().unwrap().pop();
                }
                "code" => binding["backend"]["body"]["code"] = json!("c3"),
                _ => binding["translation_unit"] = json!("stub.cc"),
            }
            assert!(
                contracts_verify::projection::check_record(&changed).is_err(),
                "{key}"
            );
        }
    }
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

fn configure(root: &std::path::Path) {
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
fn scalar_methods_require_exact_equations_and_linked_bytes() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = "#include <cstddef>
namespace demo {
struct view {
 unsigned int serial, padding;
 unsigned long count;
 bool flag;
 unsigned char tag;
 short delta;
 unsigned long pad;
 unsigned int number() const {return serial;}
 unsigned char code() const;
 short difference() const noexcept;
 /// Current counter.
 unsigned long size() const;
 bool enabled() const;
 void assign(unsigned long);
 void toggle(bool);
 void reset(unsigned int);
 void adjust(short);
};
unsigned long view::size() const {return count;}
bool view::enabled() const {return flag;}
void view::assign(unsigned long x) {count=x;}
void view::toggle(bool x) {flag=x;}
void view::reset(unsigned int x) {serial=x;}
void view::adjust(short x) {delta=x;}
auto retained = &view::number;
auto retained_size = &view::size;
unsigned char view::code() const {return tag;}
short view::difference() const noexcept {return delta;}
}
int main(){return 0;}
";
    let src = root.join("include/view.cc");
    fs::write(&src, body).unwrap();
    let mut sidecar = String::new();
    let mut methods = vec![];
    for (prefix, name, ty, field) in [
        ("a", "size", "unsigned long", "count"),
        ("b", "enabled", "bool", "flag"),
        ("c", "number", "unsigned int", "serial"),
        ("d", "code", "unsigned char", "tag"),
        ("e", "difference", "short", "delta"),
    ] {
        let (ex, specifier) = if name == "difference" {
            (4, " noexcept")
        } else {
            (0, "")
        };
        let id = format!("clang:{}", prefix.repeat(64));
        let offset = body.rfind(&format!("{name}()")).unwrap();
        let line = body[..offset].lines().count();
        let column = offset - body[..offset].rfind('\n').unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":line,"column":column,"offset":offset},
            "ownership":"definition","canonical_signature":format!("{ty} () const{specifier}"),"qualifiers":{"const":true,"static":false,"exception_specification":ex,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        sidecar.push_str(&format!("//@ target demo::view::{name}() const{specifier}\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.{field}\n//@ throws false\n//@ modifies nothing\n{ty} contract_{}(const view& self);\n\n",prefix.repeat(20)));
        methods.push(json!({"target_id":id,"field":field}));
    }
    for (prefix, name, ty, field) in [
        ("1", "assign", "unsigned long", "count"),
        ("2", "toggle", "bool", "flag"),
        ("3", "reset", "unsigned int", "serial"),
        ("4", "adjust", "short", "delta"),
    ] {
        let id = format!("clang:{}", prefix.repeat(64));
        let offset = body.rfind(&format!("{name}(")).unwrap();
        let line = body[..offset].lines().count();
        let column = offset - body[..offset].rfind('\n').unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":line,"column":column,"offset":offset},
           "ownership":"definition","canonical_signature":format!("void ({ty})"),"qualifiers":{"const":false,"static":false,"exception_specification":0,"ref":"none"},
           "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        sidecar.push_str(&format!("//@ target demo::view::{name}({ty})\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures self.{field} == x\n//@ throws false\n//@ modifies self.{field}\nvoid contract_{}(view& self, {ty} x);\n\n",prefix.repeat(20)));
        methods.push(json!({"target_id":id,"field":field}));
    }
    let sidecar = sidecar.replacen(
        "//@ requires true",
        "//@ antt owned(self) -> bool\n//@ requires owned(self)",
        1,
    );
    methods[0]["guard"] = json!("owned");
    fs::write(root.join("include/view.cc.contracts.hpp"), &sidecar).unwrap();
    let spec = root.join("spec.json");
    let rule = json!({"methods":methods});
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let run = build(root);
    let report = run(ExitCode::Pass);

    let reports = report["projections"].as_array().unwrap();
    assert!(reports[0]["binding"]["premises"]
        .as_array()
        .unwrap()
        .iter()
        .any(|s| s.as_str().unwrap().contains("owned(self)")));
    assert!(!reports[1]["binding"]["premises"]
        .to_string()
        .contains("owned(self)"));
    let mut missing = rule.clone();
    missing["methods"][0]
        .as_object_mut()
        .unwrap()
        .remove("guard");
    fs::write(&spec, missing.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string()).unwrap();
    assert_eq!(reports.len(), 9);
    for (r, (offset, bits)) in reports.iter().zip([
        (8, 64),
        (16, 8),
        (0, 32),
        (17, 8),
        (18, 16),
        (8, 64),
        (16, 8),
        (0, 32),
        (18, 16),
    ]) {
        assert_eq!(r["binding"]["backend"]["access"]["bits"], bits);
        assert_eq!(r["binding"]["backend"]["access"]["offset"], offset);
    }
    assert_eq!(reports[0]["binding"]["backend"]["access"]["offset"], 8);
    assert_eq!(reports[1]["binding"]["backend"]["access"]["offset"], 16);
    for (i, r) in reports.iter().enumerate() {
        assert_eq!(r["binding"]["backend"]["projection"]["write"], i >= 5);
        let theorem = if i >= 5 {
            "scalar.store"
        } else {
            "scalar.read"
        };
        assert_eq!(
            r["antt_receipt"]["dual_kernel"]["shown_theorems"],
            json!([theorem])
        );
    }
    let store = reports[6]["binding"]["backend"]["linked_image"]["locations"][6]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let mut data = fs::read(&image).unwrap();
    data[store + 2] ^= 8; // different source register
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[store + 2] ^= 8;
    fs::write(&image, &data).unwrap();
    let off = reports[1]["binding"]["backend"]["linked_image"]["locations"][1]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let mut data = fs::read(&image).unwrap();
    data[off + 3] ^= 8;
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[off + 3] ^= 8;
    fs::write(&image, &data).unwrap();
    for (before, after) in [
        ("requires owned(self)", "requires false"),
        ("requires owned(self)", "requires true"),
        ("owned(self)", "unrelated(self)"),
        ("owned(self) -> bool", "owned(self) -> integer"),
        ("modifies self.count", "modifies self"),
        ("ensures self.count == x", "ensures self.pad == x"),
        ("ensures self.count == x", "ensures self.count == 0"),
    ] {
        fs::write(
            root.join("include/view.cc.contracts.hpp"),
            sidecar.replace(before, after),
        )
        .unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    // Even a redundant assignment optimized out of the executable must
    // fail the exact source check.
    fs::write(root.join("include/view.cc.contracts.hpp"), &sidecar).unwrap();
    fs::write(&src, body.replace("{count=x;}", "{count=0; count=x;}")).unwrap();
    build(root)(ExitCode::ToolOrIntegrityError);
    fs::write(&src, body).unwrap();
    let run = build(root);
    fs::write(
        root.join("include/view.cc.contracts.hpp"),
        sidecar.replace("self.count", "self.pad"),
    )
    .unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string().replace("count", "pad")).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

fn build(root: &std::path::Path) -> impl Fn(ExitCode) -> Value + '_ {
    build_mode(root, false)
}

fn build_mode(root: &std::path::Path, debug: bool) -> impl Fn(ExitCode) -> Value + '_ {
    build_flags(root,debug,&[])
}

fn build_flags<'a>(root: &'a std::path::Path,debug:bool, extra:&[&str]) -> impl Fn(ExitCode) -> Value + 'a {
    let src = root.join("include/view.cc");
    let spec = root.join("spec.json");
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let sanitizers = [
        "-fsanitize=address",
        "-fsanitize=undefined",
        "-fsanitize=vptr",
    ];
    let mut link = vec!["-no-pie", "view.o", "-o", "app"];
    let mut args = if debug {
        link.extend(sanitizers);
        let mut flags = vec!["-g", "-gz"];
        flags.extend(sanitizers);
        flags
    } else {
        vec!["-O2"]
    };
    args.extend_from_slice(extra);
    args.extend([
        "-std=gnu++23",
        "-fvisibility=hidden",
        "-o",
        "view.o",
        "-c",
        src.to_str().unwrap(),
    ]);
    let db = root.join("compile_commands.json");
    let image = root.join("app");
    let driver = &compiler;
    let mut arguments = vec![driver.to_str().unwrap()];
    arguments.extend_from_slice(&args);
    fs::write(
        &db,
        json!([{"directory":root,"file":src,"arguments":arguments}]).to_string(),
    )
    .unwrap();
    for args in [args.as_slice(), link.as_slice()] {
        assert!(std::process::Command::new(&compiler)
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    move |expected| {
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
    }
}
#[test]
fn stored_values_require_exact_types_and_trivial_word_copies() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let src = root.join("include/view.cc");
    let side = root.join("include/view.cc.contracts.hpp");
    let spec = root.join("spec.json");
    let body = "#include <cstddef>
namespace other { struct item {}; }
namespace demo {
struct item {};
struct value { unsigned int raw; };
struct view {
 value field;
 item *ptr;
 value read() const;
 item *get() const;
};
value view::read() const {return field;}
item *view::get() const {return ptr;}
}
int main(){return 0;}
";
    let check = |body: &str, pointer_type: &str, expected: ExitCode| {
        fs::write(&src, body).unwrap();
        let mut sidecar = String::new();
        let mut methods = vec![];
        for (key, name, ty, field, sep) in [
            ("a", "read", "demo::value", "field", " "),
            ("b", "get", pointer_type, "ptr", ""),
        ] {
            let id = format!("clang:{}", key.repeat(64));
            let offset = body.rfind(&format!("{name}()")).unwrap();
            let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":body[..offset].lines().count(),
                "column":offset - body[..offset].rfind('\n').unwrap(),"offset":offset},
                "ownership":"definition","canonical_signature":format!("{ty}{sep}() const"),
                "qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
                "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
            sidecar.push_str(&format!("//@ target demo::view::{name}() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.{field}\n//@ throws false\n//@ modifies nothing\n{ty} contract_{}(const view& self);\n\n",key.repeat(20)));
            methods.push(json!({"target_id":id,"field":field,"value_type":ty}));
        }
        fs::write(&side, sidecar).unwrap();
        fs::write(&spec, json!({"methods":methods}).to_string()).unwrap();
        build(root)(expected)
    };
    let ptr = "demo::item *";
    let report = check(body, ptr, ExitCode::Pass);
    let run = build(root);
    for (i, code, assumption) in [
        (0, "8b07c3", "unsigned object representation"),
        (1, "488b4708c3", "Provenance"),
    ] {
        let b = &report["projections"][i]["binding"];
        assert_eq!(b["backend"]["body"]["code"], code);
        assert!(b["premises"].to_string().contains(assumption));
        let offset = b["backend"]["linked_image"]["locations"][i]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let image = root.join("app");
        let mut bytes = fs::read(&image).unwrap();
        bytes[offset] ^= 1;
        fs::write(&image, &bytes).unwrap();
        run(ExitCode::ToolOrIntegrityError);
        bytes[offset] ^= 1;
        fs::write(&image, &bytes).unwrap();
    }
    let fail = ExitCode::ToolOrIntegrityError;
    check(body, "other::item *", fail);
    check(body, "demo::item **", fail);
    for replacement in [
        "unsigned int raw; value(const value& x) noexcept : raw(x.raw) {}",
        "unsigned int raw, extra;",
        "volatile unsigned int raw;",
        "unsigned int raw:32;",
    ] {
        check(&body.replace("unsigned int raw;", replacement), ptr, fail);
    }
    check(&body.replace("return ptr;", "return ptr + 0;"), ptr, fail);
}

#[test]
fn virtual_bool_implementations_bind_the_header_unit_and_literal() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let header = root.join("include/flags.hh");
    let body = r#"#include <cstddef>
namespace demo {
struct base {
 virtual bool yes() const noexcept = 0;
 virtual bool no() const noexcept = 0;
 virtual bool read() = 0;
};
struct flags : base {
 const bool ready = true;
 bool yes() const noexcept override { return true; }
 bool no() const noexcept override { return false; }
 bool read() override { return ready; }
};
}
"#;
    fs::write(&header, body).unwrap();
    fs::write(
        root.join("include/view.cc"),
        "#include \"flags.hh\"\ndemo::flags instance;\nint main(){return 0;}\n",
    )
    .unwrap();
    let spec = root.join("spec.json");
    let side = root.join("include/flags.hh.contracts.hpp");
    let mut contracts = String::new();
    let mut specs = vec![];
    for (prefix, name, result) in [
        ("a", "yes", "true"),
        ("b", "no", "false"),
        ("c", "read", "self.ready"),
    ] {
        let literal = name != "read";
        let suffix = if literal { " const noexcept" } else { "" };
        let id = format!("clang:{}", prefix.repeat(64));
        let offset = body.rfind(&format!("{name}()")).unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/flags.hh","line":body[..offset].lines().count(),
            "column":offset - body[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":format!("bool (){suffix}"),
            "qualifiers":{"const":literal,"static":false,"exception_specification":if literal {4} else {0},"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        contracts.push_str(&format!("//@ target demo::flags::{name}(){suffix}\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == {result}\n//@ throws false\n//@ modifies nothing\nbool contract_{}(flags& self);\n\n",prefix.repeat(20)));
        let mut rule = if literal {
            json!({"target_id":id,"constant":name=="yes"})
        } else {
            json!({"methods":[{"target_id":id,"field":"ready"}]})
        };
        rule["translation_unit"] = json!("include/view.cc");
        specs.push(rule);
    }
    fs::write(&side, &contracts).unwrap();
    let run = build(root);
    for (rule, code) in specs.iter().zip(["b001c3", "31c0c3", "0fb64708c3"]) {
        fs::write(&spec, rule.to_string()).unwrap();
        let report = run(ExitCode::Pass);
        let item = report["projections"].get(0).unwrap_or(&report);
        let b = &item["binding"];
        assert_eq!(b["source"], "include/flags.hh");
        assert_eq!(b["translation_unit"], "include/view.cc");
        assert_eq!(b["backend"]["body"]["code"], code);
        let offset = b["backend"]["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let image = root.join("app");
        let mut bytes = fs::read(&image).unwrap();
        bytes[offset + 1] ^= 1;
        fs::write(&image, &bytes).unwrap();
        run(ExitCode::ToolOrIntegrityError);
        bytes[offset + 1] ^= 1;
        fs::write(&image, &bytes).unwrap();
    }
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let debug = build_mode(root, true);
    for rule in &specs[..2] {
        fs::write(&spec, rule.to_string()).unwrap();
        let proof = debug(ExitCode::Pass);
        let b = &proof["binding"]["backend"];
        let guard = &b["receiver_guard"];
        assert_eq!(guard["continuation"], 63);
        assert_eq!(guard["stack_bytes"], 24);
        assert_eq!(b["body"]["calls"]["59"], "__ubsan_handle_type_mismatch_v1");
        let offset = b["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let path = root.join("app");
        let mut image = fs::read(&path).unwrap();
        // Null test, alignment mask, conditional branch, handler address,
        // call displacement, result code and epilogue.
        for at in [23, 30, 43, 57, 59, 63, 70, 72] {
            image[offset + at] ^= 1;
            fs::write(&path, &image).unwrap();
            debug(ExitCode::ToolOrIntegrityError);
            image[offset + at] ^= 1;
        }
        fs::write(&path, &image).unwrap();
    }
    for (index, lhs, ok, wrong) in [
        (0, "result == true", "result", "!result"),
        (1, "result == false", "!result", "result"),
    ] {
        fs::write(&spec, specs[index].to_string()).unwrap();
        fs::write(&side, contracts.replace(lhs, ok)).unwrap();
        debug(ExitCode::Pass);
        fs::write(&side, contracts.replace(lhs, wrong)).unwrap();
        debug(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, &contracts).unwrap();
    fs::write(&spec, specs[2].to_string()).unwrap();
    debug(ExitCode::ToolOrIntegrityError);
    fs::write(&config, dev).unwrap();
    let run = build(root);
    let mut guarded = specs[0].clone();
    fs::write(
        &side,
        contracts.replacen(
            "requires true",
            "antt allowed(self) -> bool\n//@ requires allowed(self)",
            1,
        ),
    )
    .unwrap();
    fs::write(&spec, guarded.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    guarded["guards"] = json!(["allowed"]);
    fs::write(&spec, guarded.to_string()).unwrap();
    assert!(run(ExitCode::Pass)["binding"]["premises"]
        .to_string()
        .contains("allowed(self)"));
    let both = contracts.replacen(
        "requires true",
        "antt allowed(self) -> bool\n//@ antt ready(self) -> bool\n//@ requires allowed(self)\n//@ requires ready(self)",
        1,
    );
    fs::write(&side, &both).unwrap();
    for guards in [
        json!(["allowed"]),
        json!(["ready"]),
        json!(["ready", "allowed"]),
        json!(["allowed", "allowed"]),
        json!(["allowed", "other"]),
    ] {
        guarded["guards"] = guards;
        fs::write(&spec, guarded.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    guarded["guards"] = json!(["allowed", "ready"]);
    fs::write(&spec, guarded.to_string()).unwrap();
    let proof = run(ExitCode::Pass);
    let premises = proof["binding"]["premises"].as_array().unwrap();
    assert_eq!(premises.len(), 4);
    assert!(premises[2].as_str().unwrap().contains("allowed(self)"));
    assert!(premises[3].as_str().unwrap().contains("ready(self)"));
    for changed in [
        both.replace("requires ready(self)", "requires other(self)"),
        both.replace("antt ready(self) -> bool", "antt ready(self) -> nat"),
        both.replace("requires ready(self)", "requires true"),
    ] {
        fs::write(&side, changed).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, &contracts).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    let mut wrong = specs[0].clone();
    wrong["translation_unit"] = json!("include/flags.hh");
    fs::write(&spec, wrong.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, specs[0].to_string()).unwrap();
    for (from, to) in [
        ("result == true", "result == false"),
        ("requires true", "requires false"),
        ("demo::flags::yes", "other::demo::flags::yes"),
    ] {
        fs::write(&side, contracts.replacen(from, to, 1)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, &contracts).unwrap();
    // Rebuild so that even a source change optimized to identical bytes
    // must fail the literal-only check.
    for replacement in ["return false;", "if (ready) return true; return true;"] {
        fs::write(&header, body.replacen("return true;", replacement, 1)).unwrap();
        build(root)(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn pair_checks_the_declared_order_and_the_complete_truth_table() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let header = root.join("include/flags.hh");
    let body = r#"#include <cstddef>
namespace demo {
struct flags {
 bool required = false, present = false;
 virtual bool ready() noexcept {return !(required && !present);}
};
}
"#;
    fs::write(&header, body).unwrap();
    fs::write(
        root.join("include/view.cc"),
        "#include \"flags.hh\"\ndemo::flags instance;\nint main(){return 0;}\n",
    )
    .unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("ready()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/flags.hh","line":5,"column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"bool () noexcept",
        "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract=format!("//@ target demo::flags::ready() noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == !(self.required && !self.present)\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(flags& self);\n");
    let side = root.join("include/flags.hh.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let rule = json!({"target_id":id,"fields":["required","present"],"truth_table":[true,true,false,true],"translation_unit":"include/view.cc"});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let result = run(ExitCode::Pass);
    let backend = &result["binding"]["backend"];
    assert_eq!(backend["llvm_table"], rule["truth_table"]);
    assert_eq!(backend["machine_table"], rule["truth_table"]);
    assert_eq!(backend["access"][0]["offset"], 8);
    assert_eq!(backend["access"][1]["offset"], 9);
    for i in 0..4 {
        let mut wrong = rule.clone();
        wrong["truth_table"][i] = json!(!rule["truth_table"][i].as_bool().unwrap());
        fs::write(&spec, wrong.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    let mut reversed = rule.clone();
    reversed["fields"] = json!(["present", "required"]);
    fs::write(&spec, reversed.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string()).unwrap();
    fs::write(&side, contract.replace("&&", "||")).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&side, contract).unwrap();
    let path = root.join("app");
    let mut bytes = fs::read(&path).unwrap();
    let offset = backend["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    bytes[offset + 3] ^= 1;
    fs::write(&path, bytes).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

#[test]
fn empty_functions_bind_each_argument_and_the_complete_return() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let file = root.join("include/view.cc");
    let side = root.join("include/view.cc.contracts.hpp");
    let spec = root.join("spec.json");
    let body = r#"#include <cstddef>
namespace demo {
struct item {
    int v;
    static void move(item*, item* to) {}
};
namespace log {
void observe(const item& value) {}
}
}
auto keep = demo::item::move;
int main() { return 0; }
"#;
    let id = format!("clang:{}", "a".repeat(64));
    for (name, sig, stub, args, post, is_static) in [
        (
            "demo::item::move",
            "void (demo::item *, demo::item *)",
            "ptr arg0, ptr to",
            vec!["arg0", "to"],
            "arg0 == old(arg0) && to == old(to)",
            true,
        ),
        (
            "demo::log::observe",
            "void (const demo::item &)",
            "ref value",
            vec!["value"],
            "value == old(value)",
            false,
        ),
    ] {
        fs::write(&file, body).unwrap();
        let method = name.rsplit("::").next().unwrap();
        let offset = body.find(&format!("{method}(")).unwrap();
        let line = body[..offset].lines().count();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":line,"column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":sig,
            "qualifiers":{"const":false,"static":is_static,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let signature = sig.strip_prefix("void ").unwrap();
        let contract = format!("//@ target {name}{signature}\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures {post}\n//@ throws false\n//@ modifies nothing\nvoid contract_aaaaaaaaaaaaaaaaaaaa({stub});\n");
        let rule = json!({"target_id":id,"preserves_arguments":args});
        fs::write(&spec, rule.to_string()).unwrap();
        fs::write(&side, &contract).unwrap();
        let run = build(root);
        let result = run(ExitCode::Pass);
        assert_eq!(result["kind"], "empty-function-projection");
        assert_eq!(
            result["antt_receipt"]["dual_kernel"]["shown_theorems"],
            json!(["empty_function.preserve"])
        );
        let b = &result["binding"]["backend"];
        assert_eq!(b["body"]["code"], "c3");
        assert_eq!(b["projection"]["parameters"][0]["name"], args[0]);
        for bad in [
            contract.replace("requires true", "requires false"),
            contract.replace("throws false", "throws true"),
            contract.replace("modifies nothing", "modifies self"),
            contract.replace("old(", "other("),
            contract.replace("demo::item ", "other::item "),
            contract.replace(
                &format!("\"static\":{is_static}"),
                &format!("\"static\":{}", !is_static),
            ),
        ] {
            assert_ne!(bad, contract);
            fs::write(&side, bad).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        let first = args[0];
        fs::write(&side, contract.replace(first, "ghost")).unwrap();
        fs::write(&spec, rule.to_string().replace(first, "ghost")).unwrap();
        run(ExitCode::ToolOrIntegrityError);
        fs::write(&side, &contract).unwrap();
        fs::write(&spec, rule.to_string()).unwrap();
        if is_static {
            fs::write(
                &spec,
                json!({"target_id":id,"preserves_arguments":["to","arg0"]}).to_string(),
            )
            .unwrap();
            run(ExitCode::ToolOrIntegrityError);
            fs::write(&spec, rule.to_string()).unwrap();
        }
        let image = root.join("app");
        let mut bytes = fs::read(&image).unwrap();
        let off = b["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        bytes[off] = 0x90;
        fs::write(&image, bytes).unwrap();
        run(ExitCode::ToolOrIntegrityError);
        // The body disappears under optimization. It still must fail the source check.
        let changed = if is_static {
            body.replace("to) {}", "to) { (void)to; }")
        } else {
            body.replace("value) {}", "value) { (void)value; }")
        };
        fs::write(&file, changed).unwrap();
        build(root)(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn empty_override_preserves_real_fields_only() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let header = root.join("include/callback.hh");
    let body = r#"#include <cstddef>
namespace demo {
struct callback { virtual void done() noexcept = 0; };
struct deferred : callback {
 int first=0, second=1;
 void done() noexcept override {}
};
}
"#;
    fs::write(&header, body).unwrap();
    fs::write(
        root.join("include/view.cc"),
        "#include \"callback.hh\"\ndemo::deferred instance;\nint main(){return 0;}\n",
    )
    .unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.rfind("done()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/callback.hh","line":6,"column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"void () noexcept",
        "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract=format!("//@ target demo::deferred::done() noexcept\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures self.first == old(self.first) && self.second == old(self.second)\n//@ throws false\n//@ modifies nothing\nvoid contract_aaaaaaaaaaaaaaaaaaaa(deferred& self);\n");
    let side = root.join("include/callback.hh.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let rule =
        json!({"target_id":id,"preserves":["first","second"],"translation_unit":"include/view.cc"});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let result = run(ExitCode::Pass);
    assert_eq!(result["binding"]["backend"]["body"]["code"], "c3");
    assert_eq!(
        result["antt_receipt"]["dual_kernel"]["shown_theorems"],
        json!(["empty_method.preserve"])
    );
    for (before, after) in [
        ("requires true", "requires false"),
        ("modifies nothing", "modifies self.first"),
        ("old(self.first)", "old(self.second)"),
    ] {
        fs::write(&side, contract.replace(before, after)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    // Even a matching sidecar and rule cannot refer to an invented field.
    fs::write(&side, contract.replace("second", "absent")).unwrap();
    fs::write(&spec, rule.to_string().replace("second", "absent")).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&side, &contract).unwrap();
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let mut bytes = fs::read(&image).unwrap();
    let off = result["binding"]["backend"]["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    bytes[off] = 0x90;
    fs::write(&image, bytes).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    for stmt in ["first = first;", "second++;"] {
        fs::write(
            &header,
            body.replace("override {}", &format!("override {{ {stmt} }}")),
        )
        .unwrap();
        build(root)(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn free_references_bind_the_parameter_and_exact_overload() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct view { unsigned long padding[49], first, second; };
namespace detail {
const unsigned long& select(const view& item) noexcept { return item.second; }
unsigned long& select(view& item) noexcept { return item.second; }
}
}
int main(){return 0;}
"#;
    let src = root.join("include/view.cc");
    fs::write(&src, body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let spec = root.join("spec.json");
    let side = root.join("include/view.cc.contracts.hpp");
    let rule = json!({"target_id":id,"reference":"second","parameter":"item"});
    let run = build(root);
    for (cv, expected) in [
        ("const ", "_ZN4demo6detail6selectERKNS_4viewE"),
        ("", "_ZN4demo6detail6selectERNS_4viewE"),
    ] {
        let offset = body.find(&format!("select({cv}view&")).unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":body[..offset].lines().count(),
            "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":format!("{cv}unsigned long &({cv}demo::view &) noexcept"),
            "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let contract=format!("//@ target demo::detail::select({cv}demo::view &) noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == item.second\n//@ throws false\n//@ modifies nothing\n{cv}unsigned long& contract_aaaaaaaaaaaaaaaaaaaa({cv}view& item) noexcept;\n");
        fs::write(&side, &contract).unwrap();
        fs::write(&spec, rule.to_string()).unwrap();
        let proof = run(ExitCode::Pass);
        let b = &proof["binding"]["backend"];
        assert_eq!(b["body"]["symbol"], expected);
        assert_eq!(b["address"]["offset"], 400);
        assert_eq!(b["body"]["code"], "488d8790010000c3");
        assert_eq!(
            b["projection"]["parameter"]["ty"],
            format!("{cv}demo::view &")
        );
        for (from, to) in [
            ("demo::detail::select", "other::detail::select"),
            ("item.second", "item.first"),
            ("demo::view &", "other::view &"),
            ("modifies nothing", "modifies item"),
            ("unsigned long &(", "long &("),
        ] {
            fs::write(&side, contract.replace(from, to)).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&side, &contract).unwrap();
        for field in ["parameter", "reference"] {
            let mut wrong = rule.clone();
            wrong[field] = json!("other");
            fs::write(&spec, wrong.to_string()).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
    }
    fs::write(&spec, rule.to_string()).unwrap();
    for statement in [
        "return item.first;",
        "return (item.second);",
        "return *&item.second;",
    ] {
        fs::write(&src, body.replace("return item.second;", statement)).unwrap();
        build(root)(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn direct_reference_retains_identity_and_rejects_wrong_field_and_adjustments() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct info { unsigned long value; };
struct view {
 info first, second;
 const info& selected() const noexcept { return second; }
};
auto keep = &view::selected;
}
int main(){return 0;}
"#;
    let src = root.join("include/view.cc");
    fs::write(&src, body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("selected()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":6,
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"const demo::info &() const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract=format!("//@ target demo::view::selected() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.second\n//@ throws false\n//@ modifies nothing\nconst info& contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let side = root.join("include/view.cc.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let rule = json!({"target_id":id,"reference":"second"});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    let backend = &proof["binding"]["backend"];
    assert_eq!(backend["address"], json!({"offset":8,"size":8,"align":8}));
    assert_eq!(backend["body"]["code"], "488d4708c3");
    assert_eq!(
        proof["antt_receipt"]["dual_kernel"]["shown_theorems"],
        json!(["reference_source.field"])
    );
    for (before, after) in [
        ("requires true", "requires false"),
        ("modifies nothing", "modifies self.first"),
        ("self.second", "self.first"),
        ("const demo::info &()", "const demo::other &()"),
    ] {
        fs::write(&side, contract.replace(before, after)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, &contract).unwrap();
    let image = root.join("app");
    let mut data = fs::read(&image).unwrap();
    let off = backend["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    data[off + 1] = 0x8b; // MOV reads the field instead of forming its address.
    fs::write(&image, data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    for expr in [
        "first",
        "*(first.value ? &first : &second)",
        "static_cast<const info&>(second)",
    ] {
        fs::write(
            &src,
            body.replace("return second;", &format!("return {expr};")),
        )
        .unwrap();
        build(root)(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&src, body.replace("return second;", "return first;")).unwrap();
    fs::write(&spec, rule.to_string().replace("second", "first")).unwrap();
    fs::write(&side, contract.replace("second", "first")).unwrap();
    let zero = build(root)(ExitCode::Pass);
    assert_eq!(zero["binding"]["backend"]["body"]["code"], "4889f8c3");
}

#[test]
fn function_local_getter_binds_the_enclosing_function_and_linked_body() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstdint>
namespace demo {
struct api { virtual uint32_t count() const = 0; };
api* make() {
 struct view final : api {
  uint32_t n = 1;
  uint32_t count() const override { return n; }
 };
 static view item;
 return &item;
}
}
int main(){return 0;}
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.rfind("count()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":7,
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"unsigned int () const",
        "qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar = format!("//@ target demo::make::view::count() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt ready(self) -> bool\n//@ requires ready(self)\n//@ ensures result == self.n\n//@ throws false\n//@ modifies nothing\nunsigned contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let spec = root.join("spec.json");
    let mut rule =
        json!({"function_local":true,"methods":[{"target_id":id,"field":"n","guard":"ready"}]});
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    let backend = &proof["projections"][0]["binding"]["backend"];
    assert_eq!(
        backend["projection"]["symbol"],
        "_ZZN4demo4makeEvENK4view5countEv"
    );
    let location = &backend["linked_image"]["locations"][0];
    assert_eq!(location["local_file"], "view.cc");
    for bad in ["demo::other", "other::make", "make"] {
        fs::write(&src, sidecar.replace("demo::make", bad)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&src, &sidecar).unwrap();
    rule["function_local"] = json!(false);
    fs::write(&spec, rule.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    rule["function_local"] = json!(true);
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let mut data = fs::read(&image).unwrap();
    data[location["file_offset"].as_u64().unwrap() as usize] ^= 1;
    fs::write(image, data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

#[test]
fn anonymous_getter_requires_one_local_symbol_from_the_producing_file() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct api { virtual std::size_t count() const noexcept = 0; };
namespace {
struct view : api {
 const std::size_t n = 1;
 std::size_t count() const noexcept override { return n; }
};
}
api* make() { static view item; return &item; }
}
int main(){return 0;}
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.rfind("count()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":7,
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"unsigned long () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar = format!("//@ target demo::(anonymous)::view::count() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.n\n//@ throws false\n//@ modifies nothing\nsize_t contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let rule = json!({"methods":[{"target_id":id,"field":"n"}]});
    fs::write(root.join("spec.json"), rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    let backend = &proof["projections"][0]["binding"]["backend"];
    assert_eq!(backend["projection"]["local_file"], "view.cc");
    assert_eq!(
        backend["linked_image"]["locations"][0]["local_file"],
        "view.cc"
    );
    assert_eq!(backend["access"]["offset"], 8);
    fs::write(
        &src,
        sidecar.replace("demo::(anonymous)", "other::(anonymous)"),
    )
    .unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&src, &sidecar).unwrap();

    // Link the same method bytes from another file, then retain both copies.
    // Neither image should be credited to the selected source definition.
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    for both in [false, true] {
        let other = if both {
            body.replace("make()", "second()")
                .replace("int main(){return 0;}", "")
        } else {
            body.to_owned()
        };
        fs::write(root.join("other.cc"), other).unwrap();
        let mut cmd = std::process::Command::new(&compiler);
        cmd.current_dir(root).args([
            "-std=gnu++23",
            "-O2",
            "-fvisibility=hidden",
            "-no-pie",
            "other.cc",
        ]);
        if both {
            cmd.arg("view.o");
        }
        assert!(cmd.args(["-o", "app"]).status().unwrap().success());
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn inline_getter_checks_only_the_named_call_and_the_linked_instruction() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct view {
 int pad;
 bool flag;
 bool active() const noexcept { return flag; }
};
}
extern "C" bool inspect(demo::view* p) { return p->active(); }
int main() { return 0; }
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("active()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":6,"column":7,"offset":offset},
        "ownership":"definition","canonical_signature":"bool () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::view::active() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.flag\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let rule = json!({"target_id":id,"field":"flag","translation_unit":"include/view.cc",
        "inline_site":{"line":9,"column":52,"callers":["inspect"]}});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    assert_eq!(proof["kind"], "inline-field-read");
    assert_eq!(proof["site_outcome"], "conditional");
    assert_eq!(
        proof["bridge"]["dual_kernel"]["shown_theorems"],
        json!(["inline_bridge.load7"])
    );
    assert_eq!(proof["symbol_outcome"], "unproved");
    assert_eq!(proof["whole_project_complete"], false);
    for k in ["antt_receipt", "bridge"] {
        assert_eq!(proof[k]["dual_kernel"]["terminal_passed"], true);
    }
    assert!(contracts_verify::projection::check_record(&json!({"source":proof})).is_err());
    let loc = &proof["binding"]["backend"]["linked_image"]["locations"][0];
    assert_eq!(loc["receiver_register"], 7);
    assert_eq!(loc["code"], "0fb64704");
    for (key, bad) in [
        ("line", json!(5)),
        ("column", json!(51)),
        ("callers", json!(["main"])),
        ("callers", json!(["inspect", "inspect"])),
    ] {
        let mut altered = rule.clone();
        altered["inline_site"][key] = bad;
        fs::write(&spec, altered.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&spec, rule.to_string()).unwrap();
    fs::write(&src, sidecar.replace("self.flag", "self.pad")).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&src, &sidecar).unwrap();
    let image = root.join("app");
    let mut data = fs::read(&image).unwrap();
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    assert_eq!(&data[off..off + 4], &[0x0f, 0xb6, 0x47, 4]);
    // A matching load alone cannot identify an unrelated caller.
    assert_eq!(data[off + 4], 0xc3);
    data[off + 4] = 0x90;
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[off + 4] = 0xc3;
    data[off + 3] = 5;
    fs::write(&image, data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

#[test]
fn inline_branch_checks_the_boolean_edge_and_call_target() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct view {
  int pad;
  bool flag;
  bool active() const noexcept { return flag; }
};
}
extern "C" __attribute__((noinline)) int selected(demo::view* p) {
  return p->pad;
}
extern "C" int choose(demo::view* p) {
  if (p->active()) {
    return selected(p) + 1;
  }
  return 0;
}
int main() { return 0; }
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("active()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":6,"column":8,"offset":offset},
        "ownership":"definition","canonical_signature":"bool () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::view::active() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.flag\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let rule = json!({"target_id":id,"field":"flag","translation_unit":"include/view.cc",
        "inline_site":{"line":13,"column":10,"callers":["choose"],
        "fallthrough_call":{"when":true,"symbol":"selected"}}});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    assert_eq!(proof["kind"], "inline-field-branch");
    assert_eq!(proof["site_outcome"], "conditional");
    assert_eq!(proof["symbol_outcome"], "unproved");
    assert_eq!(proof["whole_project_complete"], false);
    assert_eq!(
        proof["bridge"]["dual_kernel"]["shown_theorems"],
        json!([
            "inline_bridge.load7",
            "inline_bridge.edge_0_0",
            "inline_bridge.edge_0_1"
        ])
    );
    assert!(contracts_verify::projection::check_record(&json!({"source":proof})).is_err());
    let loc = &proof["binding"]["backend"]["linked_image"]["locations"][0];
    assert!(loc.get("destination").is_none());
    let edge = &loc["branch"];
    assert_eq!(edge["calls_for_zero_one"], json!([false, true]));
    assert_eq!(edge["callee"], "selected");
    assert_eq!(edge["jump_if_equal"], false);
    assert_eq!(edge["immediate"], 1);
    for (key, bad) in [("when", json!(false)), ("symbol", json!("other"))] {
        let mut altered = rule.clone();
        altered["inline_site"]["fallthrough_call"][key] = bad;
        fs::write(&spec, altered.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    let mut altered = rule.clone();
    altered["inline_site"]["column"] = json!(11);
    fs::write(&spec, altered.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let data = fs::read(&image).unwrap();
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    let index = |name: &str| {
        off + (edge[name].as_u64().unwrap() - loc["address"].as_u64().unwrap()) as usize
    };
    let jump = index("jump_address");
    let call = index("call_address");
    assert_eq!(data[jump], 0x75);
    assert_eq!(data[call], 0xe8);
    // Change the immediate, invert the branch, move the skip destination,
    // or redirect only the relocated call operand.
    for pos in [jump - 1, jump, jump + 1, call + 1] {
        let mut changed = data.clone();
        changed[pos] ^= 1;
        fs::write(&image, changed).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn inline_choice_checks_both_mapped_strings_and_the_selected_address() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct view {
  int pad;
  bool flag;
  bool active() const noexcept { return flag; }
};
}
extern "C" const char* choose(demo::view* p) {
  return p->active() ? "enabled" : "disabled";
}
int main() { return 0; }
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("active()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":6,"column":8,"offset":offset},
        "ownership":"definition","canonical_signature":"bool () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::view::active() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.flag\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let rule = json!({"target_id":id,"field":"flag","translation_unit":"include/view.cc",
        "inline_site":{"line":10,"column":13,"callers":["choose"],
            "string_choice":{"expression_column":10,"when_true":"enabled","when_false":"disabled"}}});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    assert_eq!(proof["kind"], "inline-string-choice");
    assert_eq!(proof["site_outcome"], "conditional");
    assert_eq!(proof["symbol_outcome"], "unproved");
    assert_eq!(proof["whole_project_complete"], false);
    assert_eq!(
        proof["bridge"]["dual_kernel"]["shown_theorems"],
        json!([
            "inline_bridge.load7",
            "inline_bridge.choice_0_0",
            "inline_bridge.choice_0_1"
        ])
    );
    assert!(contracts_verify::projection::check_record(&json!({"source":proof})).is_err());
    let loc = &proof["binding"]["backend"]["linked_image"]["locations"][0];
    let choice = &loc["choice"];
    assert_eq!(choice["source"]["text"], "enabled");
    assert_eq!(choice["initial"]["text"], "disabled");
    assert_eq!(
        choice["addresses_for_zero_one"],
        json!([choice["initial"]["address"], choice["source"]["address"]])
    );
    for (key, bad) in [
        ("when_true", json!("disabled")),
        ("when_false", json!("disable")),
        ("expression_column", json!(13)),
    ] {
        let mut altered = rule.clone();
        altered["inline_site"]["string_choice"][key] = bad;
        fs::write(&spec, altered.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    let mut swapped = rule.clone();
    swapped["inline_site"]["string_choice"]["when_true"] = json!("disabled");
    swapped["inline_site"]["string_choice"]["when_false"] = json!("enabled");
    fs::write(&spec, swapped.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let data = fs::read(&image).unwrap();
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    let src = choice["source"]["file_offset"].as_u64().unwrap() as usize;
    let dst = choice["initial"]["file_offset"].as_u64().unwrap() as usize;
    assert_eq!(&data[src..src + 8], b"enabled\0");
    assert_eq!(&data[dst..dst + 9], b"disabled\0");
    assert_eq!(data[off + 11], 0x45);
    // Both relocated addresses, both data ranges and their terminators,
    // the comparison immediate and the conditional move must be checked.
    for pos in [
        off - 4,
        off + 5,
        src,
        dst,
        src + 7,
        dst + 8,
        off + 3,
        off + 11,
    ] {
        let mut changed = data.clone();
        changed[pos] ^= 1;
        fs::write(&image, changed).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn inline_guard_checks_two_fields_pointer_test_and_both_exits() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct view {
  int pad;
  bool flag;
  bool alt;
  bool active() const noexcept { return flag; }
  __attribute__((noinline)) void run(void* p);
};
int count;
void view::run(void* p) {
  if (active() && (p || alt)) {
    ++count;
  }
  alt = true;
}
}
int main() { return 0; }
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.find("active()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":7,"column":8,"offset":offset},
        "ownership":"definition","canonical_signature":"bool () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let sidecar=format!("//@ target demo::view::active() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.flag\n//@ throws false\n//@ modifies nothing\nbool contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
    let src = root.join("include/view.cc.contracts.hpp");
    fs::write(&src, &sidecar).unwrap();
    let rule = json!({"target_id":id,"field":"flag","translation_unit":"include/view.cc",
        "inline_site":{"line":12,"column":7,"callers":["_ZN4demo4view3runEPv"],
            "and_pointer_or":{"or_field":"alt","and_column":16,"pointer_column":20,"or_column":22,
            "when_true":[13,5],"when_false":[15,7]}}});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    assert_eq!(proof["kind"], "inline-pointer-guard");
    assert_eq!(proof["site_outcome"], "conditional");
    assert_eq!(proof["symbol_outcome"], "unproved");
    assert_eq!(proof["whole_project_complete"], false);
    let mut names = vec![
        "inline_bridge.load7".to_string(),
        "inline_bridge.other_7_5".to_string(),
    ];
    for n in 0..8 {
        names.push(format!(
            "inline_bridge.guard_{}_{}_{}",
            n >> 2,
            (n >> 1) & 1,
            n & 1
        ));
    }
    assert_eq!(
        proof["bridge"]["dual_kernel"]["shown_theorems"],
        json!(names)
    );
    assert!(contracts_verify::projection::check_record(&json!({"source":proof})).is_err());
    let loc = &proof["binding"]["backend"]["linked_image"]["locations"][0];
    let g = &loc["guard"];
    assert_eq!(g["pointer_register"], 6);
    assert_eq!(g["other_offset"], 5);
    assert_eq!(g["when_false_left"], g["when_false_right"]);
    assert_ne!(g["when_true"], g["when_false_right"]);
    assert_eq!(g["true_anchor"], g["when_true"]);
    for (key, bad) in [
        ("or_field", json!("flag")),
        ("or_field", json!("pad")),
        ("and_column", json!(17)),
        ("pointer_column", json!(21)),
        ("or_column", json!(23)),
        ("when_true", json!([13, 6])),
        ("when_false", json!([15, 8])),
    ] {
        let mut altered = rule.clone();
        altered["inline_site"]["and_pointer_or"][key] = bad;
        fs::write(&spec, altered.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let data = fs::read(&image).unwrap();
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    assert_eq!(g["code"], "807f0401750b4885f6750b807f05007505");
    for i in 0..17 {
        let mut changed = data.clone();
        changed[off + i] ^= 1;
        fs::write(&image, changed).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn pointer_return_checks_exact_address_storage_and_nullness() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    for null in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("contracts")).unwrap();
        fs::create_dir(root.join("include")).unwrap();
        configure(root);
        let body = r#"#include <cstddef>
namespace demo {
struct base { virtual const char* message() const noexcept = 0; };
struct view : base {
 virtual const char* missing() const noexcept { return nullptr; }
 const char* message() const noexcept override;
};
const char* view::message() const noexcept {
 return "waiting";
}
}
int main() { return 0; }
"#;
        fs::write(root.join("include/view.cc"), body).unwrap();
        let id = format!("clang:{}", "a".repeat(64));
        let (line, name, op, value) = if null {
            (5, "missing", "==", json!("null"))
        } else {
            (8, "message", "!=", json!({"literal":"waiting"}))
        };
        let offset = body.rfind(&format!("{name}()")).unwrap();
        let col = 1 + body[..offset].rsplit('\n').next().unwrap().len();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":line,"column":col,"offset":offset},
          "ownership":"definition","canonical_signature":"const char *() const noexcept",
          "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
          "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let sidecar=format!("//@ target demo::view::{name}() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result {op} nullptr\n//@ throws false\n//@ modifies nothing\nconst char* contract_aaaaaaaaaaaaaaaaaaaa(const view& self);\n");
        let side = root.join("include/view.cc.contracts.hpp");
        fs::write(&side, &sidecar).unwrap();
        let spec = root.join("spec.json");
        let rule = json!({"target_id":id,"pointer_return":value});
        fs::write(&spec, rule.to_string()).unwrap();
        let run = build(root);
        let report = run(ExitCode::Pass);
        assert_eq!(report["kind"], "pointer-return-projection");
        assert_eq!(report["symbol_outcome"], "conditional");
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["shown_theorems"],
            json!(["pointer_source.present"])
        );
        let b = &report["binding"]["backend"];
        let addr = b["returned_address"].as_u64().unwrap();
        assert_eq!(addr == 0, null);
        let off = b["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let image = root.join("app");
        let data = fs::read(&image).unwrap();
        let mut bytes: Vec<_> = (off..off + if null { 3 } else { 6 }).collect();
        if null {
            assert_eq!(b["body"]["code"], "31c0c3");
            assert!(b["literal"].is_null());
        } else {
            assert_eq!(
                addr,
                u32::from_le_bytes(data[off + 1..off + 5].try_into().unwrap()) as u64
            );
            let at = b["literal"]["file_offset"].as_u64().unwrap() as usize;
            assert_eq!(&data[at..at + 8], b"waiting\0");
            bytes.extend(at..at + 8);
        }
        for pos in bytes {
            let mut altered = data.clone();
            altered[pos] ^= 1;
            fs::write(&image, altered).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&image, data).unwrap();
        if !null {
            let config = root.join("contracts.toml");
            let dev = fs::read_to_string(&config).unwrap();
            fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
            let debug = build_mode(root, true);
            let proof = debug(ExitCode::Pass);
            let b = &proof["binding"]["backend"];
            let code = b["linked_image"]["locations"][0]["file_offset"]
                .as_u64()
                .unwrap() as usize;
            let literal = b["literal"]["file_offset"].as_u64().unwrap() as usize;
            let mut bytes = fs::read(&image).unwrap();
            assert_eq!(
                b["returned_address"],
                u64::from_le_bytes(bytes[code + 65..code + 73].try_into().unwrap())
            );
            assert_eq!(&bytes[literal..literal + 8], b"waiting\0");
            // MOVABS, both halves of the address, text, terminator and red zone.
            for pos in [
                code + 63,
                code + 65,
                code + 72,
                literal,
                literal + 7,
                literal + 31,
            ] {
                bytes[pos] ^= 1;
                fs::write(&image, &bytes).unwrap();
                debug(ExitCode::ToolOrIntegrityError);
                bytes[pos] ^= 1;
            }
            fs::write(&config, dev).unwrap();
            let run = build(root);
            run(ExitCode::Pass);
        }
        for bad in [json!({"literal":"wait"}), json!({"literal":"waiting\0"})] {
            fs::write(
                &spec,
                json!({"target_id":id,"pointer_return":bad}).to_string(),
            )
            .unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&spec, rule.to_string()).unwrap();
        fs::write(
            &side,
            sidecar.replace(
                &format!("{op} nullptr"),
                if null { "!= nullptr" } else { "== nullptr" },
            ),
        )
        .unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn empty_method_preserves_entry_invariant_and_reference() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let file = root.join("include/view.cc");
    let body = r#"#include <cstddef>
namespace demo {
struct request { unsigned payload; };
struct queue {
  int count;
  void cancel(request&) noexcept;
};
void queue::cancel(request& req) noexcept {}
}
int main() { return 0; }
"#;
    fs::write(&file, body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":8,"column":13,"offset":body.rfind("cancel(").unwrap()},
        "ownership":"definition","canonical_signature":"void (demo::request &) noexcept",
        "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract = format!(
        r#"//@ target demo::queue::cancel(demo::request &) noexcept
//@ bind {bind}
//@ status ready
//@ antt valid(self) -> bool
//@ antt external() -> bool
//@ requires valid(self)
//@ requires external()
//@ ensures valid(self)
//@ ensures self.count == old(self.count)
//@ throws false
//@ modifies self
//@ modifies req
void contract_aaaaaaaaaaaaaaaaaaaa(queue& self, request& req);
"#
    );
    let side = root.join("include/view.cc.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let spec = root.join("spec.json");
    let rule = json!({"target_id":id,"preserves":["count"],"entry_conditions":["valid(self)","external()"]});
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    assert_eq!(
        proof["antt_receipt"]["dual_kernel"]["shown_theorems"],
        json!(["empty_method.preserve", "empty_method.invariant"])
    );
    let binding = &proof["binding"];
    assert_eq!(binding["backend"]["body"]["code"], "c3");
    assert_eq!(
        binding["backend"]["projection"]["parameter"],
        json!({"name":"req","ty":"demo::request &"})
    );
    assert!(binding["premises"].as_array().unwrap().contains(&json!(
        "The caller must establish valid(self) && external() at entry."
    )));
    for conditions in [
        json!([]),
        json!(["valid(self)"]),
        json!(["external()", "valid(self)"]),
    ] {
        let mut wrong = rule.clone();
        wrong["entry_conditions"] = conditions;
        fs::write(&spec, wrong.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&spec, rule.to_string()).unwrap();
    for (from, to) in [
        ("ensures valid(self)", "ensures external()"),
        ("valid(self) -> bool", "valid(self) -> integer"),
        ("throws false", "ensures external()\n//@ throws false"),
        ("modifies req", "modifies other"),
        ("self.count == old(self.count)", "self.count == 0"),
        ("demo::request &", "demo::other &"),
    ] {
        fs::write(&side, contract.replace(from, to)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, contract).unwrap();
    // Optimizing away an expression must not turn it into an empty source body.
    fs::write(
        &file,
        body.replace("noexcept {}", "noexcept { (void)req; }"),
    )
    .unwrap();
    build(root)(ExitCode::ToolOrIntegrityError);
}

#[test]
fn debug_argument_spills_are_private_and_bound_to_the_image() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let file = root.join("include/view.cc");
    let body = r#"#include <cstddef>
namespace demo {
struct item {
    int x;
    static void move(item*, item*) {}
};
}
auto keep = demo::item::move;
int main() { return 0; }
"#;
    fs::write(&file, body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":5,"column":17,"offset":body.find("move(").unwrap()},
        "ownership":"definition","canonical_signature":"void (demo::item *, demo::item *)",
        "qualifiers":{"const":false,"static":true,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    fs::write(
        root.join("include/view.cc.contracts.hpp"),
        format!(
            r#"//@ target demo::item::move(demo::item *, demo::item *)
//@ bind {bind}
//@ status ready
//@ requires true
//@ ensures arg0 == old(arg0) && arg1 == old(arg1)
//@ throws false
//@ modifies nothing
void contract_aaaaaaaaaaaaaaaaaaaa(ptr arg0, ptr arg1);
"#
        ),
    )
    .unwrap();
    fs::write(
        root.join("spec.json"),
        json!({"target_id":id,"preserves_arguments":["arg0","arg1"]}).to_string(),
    )
    .unwrap();
    let run = build_mode(root, true);
    let report = run(ExitCode::Pass);
    let backend = &report["binding"]["backend"];
    assert_eq!(
        backend["spill_frame"]["argument_offsets"],
        json!([-16, -24])
    );
    assert_eq!(backend["body"]["code"], "554889e548897df8488975f05dc3");
    let image = root.join("app");
    let mut bytes = fs::read(&image).unwrap();
    let start = backend["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    bytes[start + 11] = 0;
    fs::write(&image, bytes).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&config, dev).unwrap();
    build_mode(root, true)(ExitCode::ToolOrIntegrityError);
}

#[test]
fn debug_static_unsigned_return_binds_actual_literal_and_width() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let src = root.join("include/view.cc");
    let side = root.join("include/view.cc.contracts.hpp");
    let spec = root.join("spec.json");
    let body = r#"#include <cstddef>
namespace demo {
struct wire {
    static constexpr unsigned short tag() noexcept { return 17; }
};
}
auto keep = demo::wire::tag;
int main() { return 0; }
"#;
    fs::write(&src, body).unwrap();
    let offset = body.find("tag()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":4,"column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"unsigned short () noexcept",
        "qualifiers":{"const":false,"static":true,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract = format!(
        r#"//@ target demo::wire::tag() noexcept
//@ bind {bind}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == 17
//@ throws false
//@ modifies nothing
unsigned short contract_aaaaaaaaaaaaaaaaaaaa();
"#
    );
    fs::write(&side, &contract).unwrap();
    let rule = json!({"target_id":id,"unsigned_constant":17,"translation_unit":"include/view.cc"});
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build_mode(root, true);
    let proof = run(ExitCode::Pass);
    assert_eq!(proof["kind"], "unsigned-constant-projection");
    let b = &proof["binding"]["backend"];
    assert_eq!(b["body"]["code"], "554889e566b811005dc3");
    for (before, after) in [
        ("result == 17", "result == 18"),
        ("unsigned short ()", "unsigned long ()"),
        ("requires true", "requires false"),
        ("throws false", "throws true"),
        ("throws false", "ensures extra()\n//@ throws false"),
    ] {
        fs::write(&side, contract.replace(before, after)).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&side, &contract).unwrap();
    let mut wrong = rule.clone();
    wrong["unsigned_constant"] = json!(18);
    fs::write(&spec, wrong.to_string()).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let mut bytes = fs::read(&image).unwrap();
    let start = b["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    bytes[start + 6] = 18;
    fs::write(&image, bytes).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    for replacement in ["return 18;", "return 16 + 1;", "(void)1; return 17;"] {
        fs::write(&src, body.replace("return 17;", replacement)).unwrap();
        build_mode(root, true)(ExitCode::ToolOrIntegrityError);
    }
}
#[test]
fn local_reference_checks_guard_owner_and_linked_address() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstdint>
namespace demo {
struct item { uint64_t id; };
struct api { virtual const item& selected() const = 0; };
api* make() {
 struct view final : api {
  item a, b;
  const item& selected() const override { return b; }
 };
 static view example;
 return &example;
}
}
int main(){return 0;}
"#;
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "b".repeat(64));
    let offset = body.rfind("selected()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":8,
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"const demo::item &() const",
        "qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract = format!("//@ target demo::make::view::selected() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt ready(self) -> bool\n//@ requires ready(self)\n//@ ensures result == self.b\n//@ throws false\n//@ modifies nothing\nconst item& contract_bbbbbbbbbbbbbbbbbbbb(const view& self);\n");
    let side = root.join("include/view.cc.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let rule = json!({"target_id":id,"function_local":true,"reference":"b","guard":"ready"});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    let b = &proof["binding"];
    assert!(b["premises"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p.as_str().unwrap().contains("ready(self)")));
    let backend = &b["backend"];
    assert_eq!(backend["address"], json!({"offset":16,"size":8,"align":8}));
    let loc = &backend["linked_image"]["locations"][0];
    assert_eq!(loc["local_file"], "view.cc");
    for (key, value) in [
        ("guard", json!("other")),
        ("reference", json!("a")),
        ("function_local", json!(false)),
        ("parameter", json!("p")),
    ] {
        let mut wrong = rule.clone();
        wrong[key] = value;
        fs::write(&spec, wrong.to_string()).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
    fs::write(&spec, rule.to_string()).unwrap();
    fs::write(&side, contract.replace("demo::make", "demo::other")).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    fs::write(&side, &contract).unwrap();
    let image = root.join("app");
    let mut data = fs::read(&image).unwrap();
    data[loc["file_offset"].as_u64().unwrap() as usize + 3] = 8;
    fs::write(image, data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
}

#[test]
fn namespace_unsigned_constant_checks_frame_and_optimized_return_bytes() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    for (debug, kind, value, expected) in [
        (true, "", 0, "554889e531c05dc3"),
        (true, "constexpr ", 16, "554889e5b8100000005dc3"),
        (false, "", 0, "31c0c3"),
        (false, "", 23, "b817000000c3"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("contracts")).unwrap();
        fs::create_dir(root.join("include")).unwrap();
        configure(root);
        if debug {
            let path = root.join("contracts.toml");
            let dev = fs::read_to_string(&path).unwrap();
            fs::write(path, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
        }
        let body=format!("#include <cstddef>\nnamespace demo {{\n{kind}std::size_t amount() {{ return {value}; }}\n}}\nauto keep=demo::amount;\nint main() {{ return 0; }}\n");
        fs::write(root.join("include/view.cc"), &body).unwrap();
        let offset = body.find("amount()").unwrap();
        let id = format!("clang:{}", "a".repeat(64));
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":3,"column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":"unsigned long ()",
            "qualifiers":{"const":false,"static":false,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let side = root.join("include/view.cc.contracts.hpp");
        let contract=format!("//@ target demo::amount()\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == {value}\n//@ throws false\n//@ modifies nothing\nunsigned long contract_aaaaaaaaaaaaaaaaaaaa();\n");
        fs::write(&side, &contract).unwrap();
        fs::write(
            root.join("spec.json"),
            json!({"target_id":id,"unsigned_constant":value,"translation_unit":"include/view.cc"})
                .to_string(),
        )
        .unwrap();
        let run = build_mode(root, debug);
        let proof = run(ExitCode::Pass);
        let b = &proof["binding"];
        assert_eq!(b["backend"]["body"]["code"], expected);
        assert_eq!(
            b["premises"][0]
                .as_str()
                .unwrap()
                .contains("private writable stack"),
            debug
        );
        for changed in [
            contract.replace("demo::", "other::"),
            contract.replace("unsigned long ()", "unsigned int ()"),
            contract.replace("requires true", "requires false"),
        ] {
            fs::write(&side, changed).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&side, &contract).unwrap();
        let offset = b["backend"]["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let app = root.join("app");
        let mut data = fs::read(&app).unwrap();
        data[offset + if debug { 5 } else { 1 }] ^= 1;
        fs::write(app, data).unwrap();
        run(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn unsigned_method_binds_receiver_guards_and_return_width() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstdint>
namespace demo {
struct channel {
 virtual uint16_t count() const noexcept { return 17; }
};
}
demo::channel instance;
int main() { return 0; }
"#;
    let offset = body.find("count()").unwrap();
    fs::write(root.join("include/view.cc"), body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":4,
        "column":offset - body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"unsigned short () const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let side = root.join("include/view.cc.contracts.hpp");
    let contract = format!("//@ target demo::channel::count() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt ready(self) -> bool\n//@ antt live(self) -> bool\n//@ requires ready(self)\n//@ requires live(self)\n//@ ensures result == 17\n//@ throws false\n//@ modifies nothing\nunsigned short contract_aaaaaaaaaaaaaaaaaaaa(const channel& self);\n");
    fs::write(&side, &contract).unwrap();
    let spec = root.join("spec.json");
    let rule = json!({"target_id":id,"translation_unit":"include/view.cc",
        "receiver":"demo::channel","guards":["ready","live"],"unsigned_constant":17});
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    for debug in [false, true] {
        if debug {
            fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
        }
        let run = build_mode(root, debug);
        fs::write(&spec, rule.to_string()).unwrap();
        let proof = run(ExitCode::Pass);
        let b = &proof["binding"];
        assert_eq!(
            b["backend"]["projection"]["entry"]["method"],
            "demo::channel"
        );
        assert_eq!(
            b["premises"].as_array().unwrap().len(),
            if debug { 5 } else { 4 }
        );
        let code = b["backend"]["body"]["code"].as_str().unwrap();
        if debug {
            assert_eq!(b["backend"]["receiver_guard"]["continuation"], 63);
            assert!(code.ends_with("66b811004883c4105dc3"));
        } else {
            assert_eq!(code, "66b81100c3");
        }
        let off = b["backend"]["linked_image"]["locations"][0]["file_offset"]
            .as_u64()
            .unwrap() as usize;
        let image = root.join("app");
        let mut data = fs::read(&image).unwrap();
        for n in [0, 2, 3] {
            let at = off + if debug { 63 } else { 0 } + n;
            data[at] ^= 1;
            fs::write(&image, &data).unwrap();
            run(ExitCode::ToolOrIntegrityError);
            data[at] ^= 1;
        }
        fs::write(&image, &data).unwrap();
        for (key, wrong) in [
            ("unsigned_constant", json!(18)),
            ("receiver", json!("demo::other")),
            ("receiver", Value::Null),
            ("guards", json!(["live", "ready"])),
            ("guards", json!(["ready"])),
        ] {
            let mut changed = rule.clone();
            changed[key] = wrong;
            fs::write(&spec, changed.to_string()).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&spec, rule.to_string()).unwrap();
        for change in [
            contract.replace("unsigned short ()", "unsigned int ()"),
            contract.replace("throws false", "throws true"),
            contract.replace("requires live(self)", "requires true"),
        ] {
            fs::write(&side, change).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        fs::write(&side, &contract).unwrap();
    }
}

#[test]
fn nested_unsigned_read_requires_exact_path_and_zero_extension() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
namespace demo {
struct config { unsigned tag, size; };
struct view {
 config first, second;
 virtual size_t get() const noexcept { return second.size; }
};
view instance;
}
int main(){return 0;}
"#;
    let id = format!("clang:{}", "a".repeat(64));
    let check = |body: &str, expected| {
        let offset = body.find("get()").unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":6,
            "column":offset - body[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":"unsigned long () const noexcept",
            "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let contract = format!("//@ target demo::view::get() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt ready(self) -> bool\n//@ requires ready(self)\n//@ ensures result == self.second.size\n//@ throws false\n//@ modifies nothing\nunsigned long contract_aaaaaaaaaaaaaaaaaaaa(const view& self) noexcept;\n");
        fs::write(root.join("include/view.cc.contracts.hpp"), contract).unwrap();
        fs::write(root.join("include/view.cc"), body).unwrap();
        let spec = json!({"methods":[{"target_id":id,"field":"second.size","guard":"ready"}]});
        fs::write(root.join("spec.json"), spec.to_string()).unwrap();
        let run = build(root);
        let proof = run(expected);
        if expected == ExitCode::Pass {
            let b = &proof["projections"][0]["binding"]["backend"];
            let image = root.join("app");
            let off = b["linked_image"]["locations"][0]["file_offset"]
                .as_u64()
                .unwrap() as usize;
            let mut bytes = fs::read(&image).unwrap();
            bytes[off + 2] = 12;
            fs::write(&image, bytes).unwrap();
            run(ExitCode::ToolOrIntegrityError);
        }
        proof
    };
    let proof = check(body, ExitCode::Pass);
    let b = &proof["projections"][0]["binding"]["backend"];
    assert_eq!(b["projection"]["nested_record"], "demo::config");
    assert_eq!(b["access"]["offset"], 20);
    assert_eq!(b["body"]["code"], "8b4714c3");
    for bad in [
        body.replace("second.size", "first.size"),
        body.replace("second.size", "second.tag"),
        body.replace("unsigned tag", "int tag"),
        body.replace("unsigned tag", "volatile unsigned tag"),
        body.replace("unsigned tag", "unsigned long tag"),
        body.replace("tag, size;", "tag, size:6;"),
        body.replace("struct config", "union config"),
        body.replace("return second.size;", "return second.size + 0;"),
    ] {
        check(&bad, ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn in_class_pointer_reads_match_receiver_and_linked_load() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let header = root.join("include/holder.hh");
    let body = r#"#include <cstddef>
namespace demo {
struct node {};
struct base { virtual node *get() noexcept = 0; };
struct holder final : base {
 node *ptr;
 node *get() noexcept override { return ptr; }
};
}
"#;
    fs::write(&header, body).unwrap();
    fs::write(
        root.join("include/view.cc"),
        "#include \"holder.hh\"\ndemo::holder instance;\nint main(){return 0;}\n",
    )
    .unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.rfind("get()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/holder.hh","line":body[..offset].lines().count(),
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"demo::node *() noexcept",
        "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract = format!("//@ target demo::holder::get() noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.ptr\n//@ throws false\n//@ modifies nothing\ntype_554dd0f36047a30b contract_aaaaaaaaaaaaaaaaaaaa(holder& self) noexcept;\n");
    let side = root.join("include/holder.hh.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let spec = json!({"translation_unit":"include/view.cc","methods":[{"target_id":id,"field":"ptr","value_type":"demo::node *"}]});
    fs::write(root.join("spec.json"), spec.to_string()).unwrap();
    let run = build(root);
    let report = run(ExitCode::Pass);
    let b = &report["projections"][0]["binding"];
    assert_eq!(b["backend"]["body"]["code"], "488b4708c3");
    assert_eq!(b["backend"]["projection"]["inline"], true);
    let fail = ExitCode::ToolOrIntegrityError;
    fs::write(
        &side,
        contract.replace("holder& self", "const holder& self"),
    )
    .unwrap();
    run(fail);
    fs::write(&side, contract).unwrap();
    let offset = b["backend"]["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let image = root.join("app");
    let mut bytes = fs::read(&image).unwrap();
    bytes[offset + 3] ^= 8;
    fs::write(image, bytes).unwrap();
    run(fail);
    fs::write(header, body.replace("return ptr;", "return ptr + 1;")).unwrap();
    build(root)(fail);
}

#[test]
fn union_address_binds_the_member_even_when_another_has_the_same_address() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let body = r#"#include <cstddef>
struct payload { unsigned int value; };
namespace demo {
struct holder {
 unsigned int flag;
 union { ::payload one; ::payload two; };
 const void *get() const noexcept;
};
const void *holder::get() const noexcept { return &one; }
}
int main(){return 0;}
"#;
    let src = root.join("include/view.cc");
    fs::write(&src, body).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    let offset = body.rfind("get()").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":9,
        "column":offset-body[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"const void *() const noexcept",
        "qualifiers":{"const":true,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract = format!("//@ target demo::holder::get() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == &self.one\n//@ throws false\n//@ modifies nothing\nconst void *contract_aaaaaaaaaaaaaaaaaaaa(const holder& self) noexcept;\n");
    let side = root.join("include/view.cc.contracts.hpp");
    fs::write(&side, &contract).unwrap();
    let rule = json!({"target_id":id,"reference":"one","union_address":true});
    let spec = root.join("spec.json");
    fs::write(&spec, rule.to_string()).unwrap();
    let run = build(root);
    let proof = run(ExitCode::Pass);
    let backend = &proof["binding"]["backend"];
    assert_eq!(backend["address"], json!({"offset":4,"size":4,"align":4}));
    assert_eq!(backend["body"]["code"], "488d4704c3");
    assert!(backend["projection"]["anonymous_union"]
        .as_str()
        .unwrap()
        .ends_with("view.cc:6:2)"));
    let fail = ExitCode::ToolOrIntegrityError;
    fs::write(&spec, rule.to_string().replace("true", "false")).unwrap();
    run(fail);
    fs::write(&spec, rule.to_string()).unwrap();
    for expr in ["self.one", "&self.two"] {
        fs::write(&side, contract.replace("&self.one", expr)).unwrap();
        run(fail);
    }
    fs::write(&side, contract).unwrap();
    let image = root.join("app");
    let mut data = fs::read(&image).unwrap();
    let off = backend["linked_image"]["locations"][0]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    data[off + 3] ^= 4;
    fs::write(image, data).unwrap();
    run(fail);
    for expr in ["&two", "static_cast<const void *>(&one)", "&one.value"] {
        fs::write(&src, body.replace("&one;", &format!("{expr};"))).unwrap();
        build(root)(fail);
    }

    fs::write(&src, body).unwrap();
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let debug = build_mode(root, true);
    let proof = debug(ExitCode::Pass);
    let backend = &proof["binding"]["backend"];
    let loc = &backend["linked_image"]["locations"][0];
    assert_eq!(loc["size"], 77);
    assert_eq!(backend["address"]["offset"], 4);
    assert_eq!(backend["receiver_guard"]["continuation"], 63);
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    let image = root.join("app");
    let original = fs::read(&image).unwrap();
    // Change the alignment mask, guard branch, handler, spill or ADD.
    for byte in [30, 43, 59, 66, 70] {
        let mut changed = original.clone();
        changed[off + byte] ^= 1;
        fs::write(&image, changed).unwrap();
        debug(fail);
    }
}

#[test]
fn zero_count_checks_every_byte_of_the_debug_specialization() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let id = format!("clang:{}", "b".repeat(64));
    let source="namespace demo {\ntemplate<class T> unsigned long zeros(T) noexcept;\ntemplate<> inline unsigned long zeros<long>(long x) noexcept { return __builtin_clzl((unsigned long)x) - 1; }\n}\n";
    fs::write(root.join("include/zeros.hh"), source).unwrap();
    fs::write(
        root.join("include/view.cc"),
        "#include \"zeros.hh\"\nint main(){ return demo::zeros(1L); }\n",
    )
    .unwrap();
    let offset = source.find("zeros<long>").unwrap();
    let bind = json!({"id":id,"owner":{"file":"include/zeros.hh","line":3,"column":offset-source[..offset].rfind('\n').unwrap(),"offset":offset},
        "ownership":"definition","canonical_signature":"unsigned long (long) noexcept",
        "qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
        "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
    let contract=format!("//@ target demo::zeros(long) noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires x > 0\n//@ ensures 0 <= result && result < 63\n//@ throws false\n//@ modifies nothing\nunsigned long contract_bbbbbbbbbbbbbbbbbbbb(long x) noexcept;\n");
    fs::write(root.join("include/zeros.hh.contracts.hpp"), contract).unwrap();
    let spec = json!({"target_id":id,"zero_count":"leading","argument":"long","translation_unit":"include/view.cc"});
    fs::write(root.join("spec.json"), spec.to_string()).unwrap();
    let check = build_flags(root, true, &["-march=x86-64-v3"]);
    let proof = check(ExitCode::Pass);
    assert_eq!(proof["kind"], "zero-count-projection");
    let b = &proof["binding"]["backend"];
    let loc = &b["linked_image"]["locations"][0];
    assert_eq!(loc["size"], 105);
    assert_eq!(b["guards"].as_array().unwrap().len(), 2);
    let off = loc["file_offset"].as_u64().unwrap() as usize;
    let image = root.join("app");
    let original = fs::read(&image).unwrap();
    // Nonzero branch, handler displacement, LZCNT, DEC, overflow branch,
    // second handler displacement and signed result extension.
    for i in [25, 37, 48, 54, 66, 90, 98] {
        let mut data = original.clone();
        data[off + i] ^= 1;
        fs::write(&image, data).unwrap();
        check(ExitCode::ToolOrIntegrityError);
    }
}

#[test]
fn debug_word_load_binds_receiver_address_shadow_and_field() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let body = "namespace demo {
struct view {
 unsigned long start;
 unsigned long count;
 unsigned long begin() const { return start; }
 unsigned long size() const { return count; }
};
auto a = &view::begin;
auto b = &view::size;
}
int main() { return 0; }
";
    fs::write(root.join("include/view.cc"), body).unwrap();
    let mut sidecar = String::new();
    let mut methods = vec![];
    for (prefix, name, field) in [("a", "begin", "start"), ("b", "size", "count")] {
        let id = format!("clang:{}", prefix.repeat(64));
        let offset = body.find(&format!("{name}()")).unwrap();
        let line = body[..offset].lines().count();
        let column = offset - body[..offset].rfind('\n').unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":line,"column":column,"offset":offset},
            "ownership":"definition","canonical_signature":"unsigned long () const","qualifiers":{"const":true,"static":false,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        sidecar.push_str(&format!("//@ target demo::view::{name}() const\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.{field}\n//@ throws false\n//@ modifies nothing\nunsigned long contract_{}(const view& self);\n\n",prefix.repeat(20)));
        methods.push(json!({"target_id":id,"field":field}));
    }
    fs::write(root.join("include/view.cc.contracts.hpp"), sidecar).unwrap();
    fs::write(
        root.join("spec.json"),
        json!({"methods":methods}).to_string(),
    )
    .unwrap();
    let check = build_mode(root, true);
    let report = check(ExitCode::Pass);
    let image = root.join("app");
    let original = fs::read(&image).unwrap();
    for (i, (len, sites)) in [
        (102, [30, 70, 73, 79, 85, 95]),
        (110, [30, 70, 78, 87, 93, 103]),
    ]
    .iter()
    .enumerate()
    {
        let b = &report["projections"][i]["binding"]["backend"];
        let loc = &b["linked_image"]["locations"][0];
        assert_eq!(loc["size"], *len);
        assert_eq!(b["access"]["offset"], i * 8);
        let offset = loc["file_offset"].as_u64().unwrap() as usize;
        for site in sites {
            let mut changed = original.clone();
            changed[offset + site] ^= 1;
            fs::write(&image, changed).unwrap();
            check(ExitCode::ToolOrIntegrityError);
        }
    }
}

#[test]
fn debug_empty_method_binds_each_preserved_field_and_alignment() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let side = root.join("include/view.cc.contracts.hpp");
    let spec = root.join("spec.json");
    let image = root.join("app");
    let id = format!("clang:{}", "a".repeat(64));
    for (word, mask) in [("unsigned long", 7), ("__int128", 15)] {
        let body = format!(
            "namespace demo {{
struct view {{
 {word} first;
 bool second;
 void done() noexcept {{}}
}};
auto keep = &view::done;
}}
int main() {{ return 0; }}
"
        );
        fs::write(root.join("include/view.cc"), &body).unwrap();
        let offset = body.find("done(").unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":5,"column":7,"offset":offset},
            "ownership":"definition","canonical_signature":"void () noexcept","qualifiers":{"const":false,"static":false,"exception_specification":4,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let contract = format!("//@ target demo::view::done() noexcept\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures self.first == old(self.first)\n//@ ensures self.second == old(self.second)\n//@ throws false\n//@ modifies nothing\nvoid contract_aaaaaaaaaaaaaaaaaaaa(view& self) noexcept;\n");
        fs::write(&side, &contract).unwrap();
        fs::write(
            &spec,
            json!({"target_id":id,"preserves":["first","second"]}).to_string(),
        )
        .unwrap();
        let check = build_mode(root, true);
        let report = check(ExitCode::Pass);
        let backend = &report["binding"]["backend"];
        assert_eq!(backend["record"]["record_align"], mask + 1);
        let loc = &backend["linked_image"]["locations"][0];
        assert_eq!(loc["size"], 69);
        let pos = loc["file_offset"].as_u64().unwrap() as usize;
        let original = fs::read(&image).unwrap();
        assert_eq!(original[pos + 30], mask);
        let fail = ExitCode::ToolOrIntegrityError;
        for site in [30, 43, 59, 68] {
            let mut altered = original.clone();
            altered[pos + site] ^= 8;
            fs::write(&image, altered).unwrap();
            check(fail);
        }
        fs::write(&image, original).unwrap();
        fs::write(
            &side,
            contract.replace("old(self.second)", "old(self.first)"),
        )
        .unwrap();
        check(fail);
        fs::write(&side, &contract).unwrap();
        fs::write(
            &spec,
            json!({"target_id":id,"preserves":["first"]}).to_string(),
        )
        .unwrap();
        check(fail);
    }
}

#[test]
fn network_order_checks_c_import_width_and_call_site() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("contracts")).unwrap();
    fs::create_dir(root.join("include")).unwrap();
    configure(root);
    let config = root.join("contracts.toml");
    let dev = fs::read_to_string(&config).unwrap();
    fs::write(&config, dev.replace("mode = \"dev\"", "mode = \"debug\"")).unwrap();
    let id = format!("clang:{}", "a".repeat(64));
    for (bits, word, callee, wrong, site) in [
        (16, "unsigned short", "htons", "ntohs", 20),
        (32, "unsigned int", "ntohl", "htonl", 15),
    ] {
        let source = format!(
            "#include <arpa/inet.h>
namespace demo {{
inline {word} flip({word} x) {{ return {callee}(x); }}
auto keep = &flip;
}}
int main() {{return 0;}}
"
        );
        fs::write(root.join("include/view.cc"), &source).unwrap();
        let offset = source.find("flip(").unwrap();
        let bind = json!({"id":id,"owner":{"file":"include/view.cc","line":3,"column":offset-source[..offset].rfind('\n').unwrap(),"offset":offset},
            "ownership":"definition","canonical_signature":format!("{word} ({word})"),"qualifiers":{"const":false,"static":false,"exception_specification":0,"ref":"none"},
            "profiles":{"demo":{}},"template_parameters":[],"template_context":[]});
        let contract = format!("//@ target demo::flip({word})\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ antt endian_swap_{bits}_bijection(x, result) -> bool\n//@ requires true\n//@ ensures endian_swap_{bits}_bijection(x, result)\n//@ throws false\n//@ modifies nothing\n{word} contract_aaaaaaaaaaaaaaaaaaaa({word} x);\n");
        let side = root.join("include/view.cc.contracts.hpp");
        fs::write(&side, &contract).unwrap();
        let spec = root.join("spec.json");
        let rule = json!({"target_id":id,"translation_unit":"include/view.cc","byte_reverse":bits,"callee":callee});
        fs::write(&spec, rule.to_string()).unwrap();
        let check = build_mode(root, true);
        let report = check(ExitCode::Pass);
        assert_eq!(report["kind"], "network-order-projection");
        let b = &report["binding"]["backend"];
        let loc = &b["linked_image"]["locations"][0];
        assert_eq!(loc["calls"][site.to_string()], callee);
        let image = root.join("app");
        let original = fs::read(&image).unwrap();
        let offset = loc["file_offset"].as_u64().unwrap() as usize;
        let slot = b["import"]["slot"].as_u64().unwrap();
        let find = |pattern: &[u8]| {
            original
                .windows(pattern.len())
                .position(|w| w == pattern)
                .unwrap()
        };
        let stub = b["import"]["stub"]
            .as_str()
            .unwrap()
            .as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
            .collect::<Vec<_>>();
        let mut rela = slot.to_le_bytes().to_vec();
        rela.extend(7u32.to_le_bytes());
        rela.extend((b["import"]["symbol_index"].as_u64().unwrap() as u32).to_le_bytes());
        let fail = ExitCode::ToolOrIntegrityError;
        for pos in [
            offset + 10,
            offset + site,
            offset + site + 9,
            find(&stub) + 2,
            find(&rela) + 8,
            find(&rela) + 12,
        ] {
            let mut bytes = original.clone();
            bytes[pos] ^= 1;
            fs::write(&image, bytes).unwrap();
            check(fail);
        }
        fs::write(&image, original).unwrap();
        fs::write(&spec, rule.to_string().replace(callee, wrong)).unwrap();
        check(fail);
        fs::write(&spec, rule.to_string()).unwrap();
        fs::write(&side, contract.replace("requires true", "requires false")).unwrap();
        check(fail);
    }
}
