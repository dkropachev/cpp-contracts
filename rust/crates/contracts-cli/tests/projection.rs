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
        request.clone(),
        &work,
        std::path::Path::new(&cache),
    )
    .unwrap();
    let proof = &proofs[0];
    use contracts_verify::projection::snapshot;
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("snapshot.json");
    let context = json!({"policy":"test"});
    let pin = snapshot::save(&file, &proofs, &context).unwrap();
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
fn direct_getters_require_exact_equations_and_linked_bytes() {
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
};
unsigned long view::size() const {return count;}
bool view::enabled() const {return flag;}
auto retained = &view::number;
unsigned char view::code() const {return tag;}
short view::difference() const noexcept {return delta;}
}
int main(){return 0;}
";
    let src = root.join("include/view.cc");
    fs::write(&src, body).unwrap();
    let mut sidecar = String::new();
    let mut getters = vec![];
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
        getters.push(json!({"target_id":id,"field":field}));
    }
    fs::write(root.join("include/view.cc.contracts.hpp"), &sidecar).unwrap();
    let spec = root.join("spec.json");
    let rule = json!({"getters":getters});
    fs::write(&spec, rule.to_string()).unwrap();
    let image = root.join("app");
    let run = build(root);
    let report = run(ExitCode::Pass);

    let reports = report["projections"].as_array().unwrap();
    assert_eq!(reports.len(), 5);
    for (r, (offset, bits)) in reports
        .iter()
        .zip([(8, 64), (16, 8), (0, 32), (17, 8), (18, 16)])
    {
        assert_eq!(r["binding"]["backend"]["access"]["bits"], bits);
        assert_eq!(r["binding"]["backend"]["access"]["offset"], offset);
    }
    assert_eq!(reports[0]["binding"]["backend"]["access"]["offset"], 8);
    assert_eq!(reports[1]["binding"]["backend"]["access"]["offset"], 16);
    let off = reports[1]["binding"]["backend"]["linked_image"]["locations"][1]["file_offset"]
        .as_u64()
        .unwrap() as usize;
    let mut data = fs::read(&image).unwrap();
    data[off + 3] ^= 8;
    fs::write(&image, &data).unwrap();
    run(ExitCode::ToolOrIntegrityError);
    data[off + 3] ^= 8;
    fs::write(&image, &data).unwrap();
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
    let src = root.join("include/view.cc");
    let spec = root.join("spec.json");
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
    for args in [args.as_slice(), &["-no-pie", "view.o", "-o", "app"]] {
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
