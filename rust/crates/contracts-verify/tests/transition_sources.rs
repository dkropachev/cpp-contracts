use contracts_schema::expectations::{Implementation, Method};
use contracts_verify::expectations::CompilationInputs;
use std::fs;

#[test]
fn only_the_reviewed_live_method_supplies_operation_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = "struct Limit {\n    int limit(int x) { if(x) return x; return 0; }\n};\n";
    fs::write(root.join("limit.cc"), source).unwrap();
    fs::write(root.join("limit.cc.contracts.hpp"),r#"
//@ target Limit::limit(int)
//@ bind {"canonical_signature":"int (int)","id":"clang:limit","owner":{"column":9,"file":"limit.cc","line":2,"offset":23},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires x >= 0
//@ ensures result == x
//@ throws false
int c_limit(int x);
"#).unwrap();
    let method = Method {
        target_id: "clang:limit".into(),
        symbol: "_ZN5Limit5limitEi".into(),
        signature: "int (int)".into(),
    };
    let binding = Implementation {
        source: "limit.cc".into(),
        sidecar: "limit.cc.contracts.hpp".into(),
        record: "Limit".into(),
        methods: [("query".into(), method.clone())].into(),
    };
    let mut inputs = CompilationInputs::default();
    let mut extract = |edit: Option<&str>| {
        inputs
            .record_methods(root, &binding, "dev", &[], edit)
            .unwrap()
    };
    let mut record = extract(None);
    let evidence = record.evidence(&binding).unwrap();
    assert_eq!(extract(None).evidence(&binding).unwrap(), evidence);
    for replacement in ["return -x;", "return 0;"] {
        let changed = extract(Some(&source.replace("return x;", replacement)))
            .evidence(&binding)
            .unwrap();
        assert_ne!(
            evidence["methods"]["query"]["ast_sha256"],
            changed["methods"]["query"]["ast_sha256"]
        );
    }
    assert!(extract(Some(&source.replace("    int", "     int")))
        .evidence(&binding)
        .is_err());
    let mut wrong = method.clone();
    wrong.symbol.push('x');
    assert!(record.definition(&wrong).is_err());
    wrong = method;
    wrong.signature.push_str(" const");
    assert!(record.definition(&wrong).is_err());
    assert_eq!(fs::read_to_string(root.join("limit.cc")).unwrap(), source);
    record
        .compile_sites(&mut inputs, root, &binding, "dev", &[])
        .unwrap();
    assert_eq!(record.compiled.len(), 5);
    for ((symbol, edit), receipt) in &record.compiled {
        assert_eq!(symbol, &binding.methods["query"].symbol);
        assert_eq!(receipt["compiled"], true);
        assert_eq!(
            receipt["source_sha256"],
            contracts_schema::sha256_bytes(edit.apply(source).unwrap().as_bytes())
        );
        assert_ne!(
            receipt["ast_sha256"],
            evidence["methods"]["query"]["ast_sha256"]
        );
    }
    let first = record.compiled.clone();
    record
        .compile_sites(&mut inputs, root, &binding, "dev", &[])
        .unwrap();
    assert_eq!(record.compiled, first);
    assert_eq!(fs::read_to_string(root.join("limit.cc")).unwrap(), source);
    inputs.verify_live().unwrap();
}

#[test]
fn receiver_flow_retains_early_exits_effects_and_exception_gaps() {
    use contracts_frontend_cpp::transitions::{Edge, Predicate};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = "struct Bit {\n  bool on = false;\n  bool set() noexcept { if(on) return false; on=true; return true; }\n};\n";
    fs::write(root.join("bit.cc"), source).unwrap();
    fs::write(root.join("bit.cc.contracts.hpp"),r#"
//@ target Bit::set()
//@ bind {"canonical_signature":"bool () noexcept","id":"clang:set","owner":{"column":8,"file":"bit.cc","line":3,"offset":39},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ ensures next_on && (returned == !on)
//@ throws false
//@ modifies on
bool c_set() noexcept;
"#).unwrap();
    let method = Method {
        target_id: "clang:set".into(),
        symbol: "_ZN3Bit3setEv".into(),
        signature: "bool () noexcept".into(),
    };
    let binding = Implementation {
        source: "bit.cc".into(),
        sidecar: "bit.cc.contracts.hpp".into(),
        record: "Bit".into(),
        methods: [("activate".into(), method.clone())].into(),
    };
    let mut inputs = CompilationInputs::default();
    let mut baseline = inputs
        .record_methods(root, &binding, "dev", &[], None)
        .unwrap();
    let flow = baseline.flow(&method).unwrap();
    assert!(flow.gaps.is_empty(), "{flow:?}");
    assert_eq!(flow.initial.get("on"), Some(&false));
    let Edge::Branch {
        guard: Some(Predicate::Field(field)),
        yes,
        no,
    } = &flow.blocks[flow.entry].edge
    else {
        panic!("{flow:?}")
    };
    assert_eq!(field, "on");
    assert!(matches!(
        flow.blocks[*yes].edge,
        Edge::Return {
            value: Some(Predicate::Constant(false))
        }
    ));
    assert!(matches!(
        flow.blocks[*no].edge,
        Edge::Write {
            value: Predicate::Constant(true),
            ..
        }
    ));
    let digest = &baseline.evidence(&binding).unwrap()["methods"]["activate"]["flow"]["cfg_sha256"];
    for change in [
        "on=false;",
        "return false;",
        "throw 1;",
        "set();",
        "while(on) {}",
    ] {
        let modified = source.replace("on=true;", change);
        let record = inputs
            .record_methods(root, &binding, "dev", &[], Some(&modified))
            .unwrap();
        let changed = record.flow(&method).unwrap();
        assert_eq!(
            changed.gaps.is_empty(),
            matches!(change, "on=false;" | "return false;"),
            "{changed:?}"
        );
        if change == "throw 1;" {
            assert!(changed.blocks.iter().any(|b| matches!(b.edge, Edge::Throw)));
        }
        assert_ne!(
            digest,
            &record.evidence(&binding).unwrap()["methods"]["activate"]["flow"]["cfg_sha256"]
        );
    }
    baseline
        .compile_sites(&mut inputs, root, &binding, "dev", &[])
        .unwrap();
    assert!(!baseline.compiled.is_empty());
    for receipt in baseline.compiled.values() {
        assert_eq!(receipt["compiled"], true);
        assert!(receipt["flow"]["graph"]["blocks"].is_array());
        assert_ne!(digest, &receipt["flow"]["cfg_sha256"]);
    }
    inputs.verify_live().unwrap();
}
