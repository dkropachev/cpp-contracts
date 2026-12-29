use contracts_frontend_cpp::members::extract_with_primary_methods;
use contracts_sidecar::TargetBlock;
use serde_json::{json, Value};
use std::path::Path;

fn target() -> TargetBlock {
    let bind = json!({"canonical_signature":"bool () const",
        "id":"clang:ready","owner":{"column":5,"file":"iface.hh","line":10,"offset":100},
        "ownership":"declaration","profiles":{},"qualifiers":{"const":true,"exception_specification":0,"ref":"none","static":false},
        "template_context":[],"template_parameters":[],"toolchain":"tc"});
    let sidecar=format!("//@ target demo::iface::ready() const\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures result == true\n//@ throws false\n//@ modifies nothing\nbool c1(const void* self);\n");
    contracts_sidecar::parse_sidecar_str("iface.hh.contracts.hpp", &sidecar, Some("iface.hh"))
        .unwrap()
        .target_blocks
        .remove(0)
}

fn accepted(root: &Path, block: &TargetBlock, stream: &[u8]) -> bool {
    let batch = extract_with_primary_methods(root, stream, &[block]).unwrap();
    assert!(batch.members.is_empty() && batch.primary.is_empty() && batch.empty.is_empty());
    batch.dispatch.contains_key(&block.bind.id)
}

#[test]
fn only_a_unique_bodyless_pure_declaration_matches() {
    let ast = json!({"kind":"CXXRecordDecl","name":"iface","completeDefinition":true,"tagUsed":"class",
        "definitionData":{"isAbstract":true},"loc":{"file":"/repo/iface.hh","line":1},
        "inner":[{"kind":"CXXMethodDecl","name":"ready","mangledName":"_ZNK4demo5iface5readyEv",
        "virtual":true,"pure":true,"type":{"qualType":"bool () const"},
        "loc":{"line":10,"col":5,"offset":100}}]});
    let matches = |bytes: &[u8]| accepted(Path::new("/repo"), &target(), bytes);
    let stream = serde_json::to_string_pretty(&ast).unwrap();
    assert!(matches(stream.as_bytes()));
    assert!(!matches(format!("{stream}\n{stream}").as_bytes()));
    for (path, value) in [
        ("/definitionData/isAbstract", json!(false)),
        ("/name", json!("other")),
        ("/inner/0/pure", json!(false)),
        ("/inner/0/virtual", json!(false)),
        ("/inner/0/type/qualType", json!("bool ()")),
        ("/inner/0/loc/line", json!(11)),
        ("/inner/0/loc/offset", json!(101)),
        ("/inner/0/mangledName", json!("_ZNK5other5iface5readyEv")),
    ] {
        let mut changed = ast.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(
            !matches(&serde_json::to_vec_pretty(&changed).unwrap()),
            "{path}"
        );
    }
    let mut body = ast;
    body["inner"][0]["inner"] = Value::Array(vec![json!({"kind":"CompoundStmt"})]);
    assert!(!matches(&serde_json::to_vec_pretty(&body).unwrap()));
}

#[test]
fn clang_separates_the_declaration_from_an_out_of_line_definition() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("iface.hh");
    for (ending, extra, expected) in [
        ("= 0", "", true),
        ("= 0", "bool iface::ready() const { return false; }", true),
        ("", "", false),
        ("{ return true; }", "", false),
    ] {
        let unit=format!("namespace demo {{\nstruct iface {{\n virtual bool ready() const {ending};\n virtual void other() = 0;\n}};\n{extra}\n}}\n");
        std::fs::write(&file, &unit).unwrap();
        let out = std::process::Command::new(&compiler)
            .args([
                "-x",
                "c++",
                "-std=c++23",
                "-fsyntax-only",
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                "-ast-dump-filter=demo::",
            ])
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let mut block = target();
        let pos = unit.find("ready()").unwrap();
        block.bind.owner.offset = Some(pos as u64);
        block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
        block.bind.owner.line = unit[..pos].lines().count();
        assert_eq!(
            accepted(tmp.path(), &block, &out.stdout),
            expected,
            "{unit}"
        );
    }
}
