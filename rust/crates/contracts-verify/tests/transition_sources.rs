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
        resource_model: None,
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
    assert_eq!(record.compiled().len(), 5);
    for ((symbol, edit), receipt) in record.compiled() {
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
    let first = record.compiled().clone();
    record
        .compile_sites(&mut inputs, root, &binding, "dev", &[])
        .unwrap();
    assert_eq!(record.compiled(), &first);
    assert_eq!(fs::read_to_string(root.join("limit.cc")).unwrap(), source);
    inputs.verify_live().unwrap();
}

#[test]
fn receiver_flow_retains_early_exits_effects_and_exception_gaps() {
    use contracts_frontend_cpp::transitions::{Edge, Predicate};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (source, binding, method) = bit(root);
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
    assert!(!baseline.compiled().is_empty());
    for receipt in baseline.compiled().values() {
        assert_eq!(receipt["compiled"], true);
        assert!(receipt["flow"]["graph"]["blocks"].is_array());
        assert_ne!(digest, &receipt["flow"]["cfg_sha256"]);
    }
    inputs.verify_live().unwrap();
}

fn bit(root: &std::path::Path) -> (&'static str, Implementation, Method) {
    let source = "struct Bit {\n  bool on = false;\n  bool set() noexcept { if(on) return false; on=true; return true; }\n};\n";
    fs::write(root.join("bit.cc"), source).unwrap();
    fs::write(root.join("bit.cc.contracts.hpp"),r#"
//@ target Bit::set()
//@ bind {"canonical_signature":"bool () noexcept","id":"clang:set","owner":{"column":8,"file":"bit.cc","line":3,"offset":39},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ invariant true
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
        resource_model: None,
        record: "Bit".into(),
        methods: [("activate".into(), method.clone())].into(),
    };
    (source, binding, method)
}

fn requirement(binding: &Implementation) -> contracts_schema::expectations::Expectation {
    serde_json::from_value(serde_json::json!({
        "id":"set","behavior":"activation succeeds exactly once","profiles":["dev"],
        "assumptions":[],"exclusions":[],"evidence":["spec.md"],"require_executable":false,
        "trigger":"true","property":"next_on && (returned == !on)",
        "binding":{"kind":"transition","variables":{"on":"bool","next_on":"bool","returned":"bool"},
        "operations":["activate"],"fairness":[],"implementation":binding}
    }))
    .unwrap()
}

#[test]
fn receiver_safety_needs_preservation_implication_and_reachability() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (source, binding, _) = bit(root);
    let e = requirement(&binding);
    let proof = |e| {
        CompilationInputs::default()
            .record_methods(root, &binding, "dev", &[], None)
            .unwrap()
            .receiver_proof(e)
            .unwrap()
    };
    if contracts_antt::AnTTRunner::discover().is_ok() {
        let result = proof(&e);
        assert_eq!(result["passed"], true, "{}", result["gaps"]);
        assert_eq!(result["steps"].as_array().unwrap().len(), 2);
        assert_eq!(result["steps"][1]["predecessor"], 0);
        assert_eq!(
            result["kernel"]["dual_kernel"]["axioms_none_count"],
            result["conditions"].as_array().unwrap().len()
        );
    }
    let path = root.join("bit.cc.contracts.hpp");
    let contract = fs::read_to_string(&path).unwrap();
    for (from, to, role) in [
        ("invariant true", "invariant !on", "preservation"),
        ("invariant true", "invariant on", "initial"),
        (
            "ensures next_on && (returned == !on)",
            "ensures next_on",
            "implication",
        ),
        ("requires true", "requires !on", "domain"),
    ] {
        fs::write(&path, contract.replace(from, to)).unwrap();
        let result = proof(&e);
        assert!(result["kernel"].is_null());
        assert!(result["gaps"].to_string().contains(role), "{result}");
    }
    fs::write(&path, contract).unwrap();
    fs::write(root.join("bit.cc"), source.replace("on=true;", "on=false;")).unwrap();
    let mut unreachable = e.clone();
    unreachable.trigger = "on".into();
    let result = proof(&unreachable);
    assert!(result["gaps"].to_string().contains("no reachable trigger"));
}

#[test]
fn proof_cannot_relabel_an_extraction_or_use_an_overlay_as_the_baseline() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (source, binding, _) = bit(root);
    let mut inputs = CompilationInputs::default();
    let mut record = inputs
        .record_methods(root, &binding, "dev", &[], None)
        .unwrap();
    let mut other = binding.clone();
    other.source = "different.cc".into();
    assert!(record.receiver_proof(&requirement(&other)).is_err());
    let mut e = requirement(&binding);
    e.profiles = vec!["release".into()];
    assert!(record.receiver_proof(&e).is_err());
    assert!(record
        .compile_sites(&mut inputs, root, &binding, "dev", &["-DOTHER".into()])
        .is_err());
    let overlay = inputs
        .record_methods(root, &binding, "dev", &[], Some(source))
        .unwrap();
    assert!(overlay.receiver_proof(&requirement(&binding)).is_err());
}

#[test]
fn equivalence_checks_every_reachable_output_even_outside_the_trigger() {
    use contracts_verify::expectations::ReceiverCampaign;
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (source, binding, _) = bit(root);
    let source = source.replace("on=true;", "on=on; on=true;");
    fs::write(root.join("bit.cc"), &source).unwrap();
    let mut inputs = CompilationInputs::default();
    let mut record = inputs
        .record_methods(root, &binding, "dev", &[], None)
        .unwrap();
    let mut e = requirement(&binding);
    e.trigger = "!on".into();
    e.property = "returned".into();
    let checked = record
        .assess_receiver(
            &mut inputs,
            root,
            &e,
            "dev",
            &[],
            Some(ReceiverCampaign::Diagnostics),
        )
        .unwrap();
    assert!(checked.passed);
    let edits = checked.receipt["mutations"].as_array().unwrap();
    use contracts_verify::expectations::validate_finite_campaign;
    validate_finite_campaign(&e, "dev", &checked.receipt).unwrap();
    assert!(validate_finite_campaign(&e, "other", &checked.receipt).is_err());
    for (outcome, path) in [
        ("detected", "/conditions"),
        ("detected", "/kernel_conditions"),
        ("detected", "/violation"),
        ("equivalent", "/comparison/kernel/receipt_sha256"),
        ("survived", "/comparison/difference"),
    ] {
        let mut bad = checked.receipt.clone();
        let site = bad["mutations"].as_array_mut().unwrap().iter_mut()
            .find(|m| m["outcome"] == outcome).unwrap();
        *site["evidence"]["result"].pointer_mut(path).unwrap() = serde_json::Value::Null;
        assert!(validate_finite_campaign(&e, "dev", &bad).is_err(), "{path}");
    }
    assert_eq!(edits.len(), 7);
    assert_eq!(checked.required, 6);
    assert_eq!(checked.detected, 3);
    let edit = |before| {
        edits
            .iter()
            .find(|m| m["before"].as_str() == Some(before))
            .unwrap()
    };
    let redundant = edit("on=on");
    assert_eq!(redundant["outcome"], "equivalent");
    let proof = &redundant["evidence"]["result"]["comparison"];
    assert_eq!(proof["steps"].as_array().unwrap().len(), 2);
    assert_eq!(proof["kernel"]["dual_kernel"]["axioms_none_count"], 2);
    // Returning a different result only on the second call still matters.
    let second = edit("false");
    assert_eq!(second["outcome"], "survived");
    let difference = &second["evidence"]["result"]["comparison"];
    assert_eq!(difference["difference"], 1);
    assert_eq!(difference["steps"][1]["predecessor"], 0);
    // Same immediate result, different receiver state.
    let lost = edit("on=true");
    assert_eq!(lost["outcome"], "survived");
    let step = &lost["evidence"]["result"]["comparison"]["steps"][0];
    assert_eq!(step["original"]["returned"], step["edited"]["returned"]);
    assert_ne!(step["original"]["post"], step["edited"]["post"]);
    assert_eq!(fs::read_to_string(root.join("bit.cc")).unwrap(), source);
    inputs.verify_live().unwrap();
}

#[test]
fn object_program_follows_utility_declarations_and_live_helper_bodies() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let original = r#"#include <utility>
namespace demo {
struct Queue {
    unsigned long pending = 0;
    struct Link {
        Queue *item;
        Queue *detach() noexcept { return std::exchange(item, nullptr); }
        Link(Link&& prev) noexcept : item(std::move(prev).detach()) {}
    };
};
}
"#;
    let method = Method {
        target_id: "clang:transfer".into(),
        symbol: "_ZN4demo5Queue4LinkC1EOS1_".into(),
        signature: "void (Link &&) noexcept".into(),
    };
    let binding = Implementation {
        source: "queue.cc".into(),
        sidecar: "queue.cc.contracts.hpp".into(),
        record: "demo::Queue".into(),
        resource_model: Some("projection.json".into()),
        methods: [("relocate".into(), method.clone())].into(),
    };
    let extract = |source: &str| {
        fs::write(root.join(&binding.source), source).unwrap();
        let offset = source.find("Link(Link&&").unwrap();
        let line = source[..offset].lines().count();
        let spec=r#"
//@ target demo::Queue::Link::Link(demo::Queue::Link &&) noexcept
//@ bind {"canonical_signature":"void (Link &&) noexcept","id":"clang:transfer","owner":{"column":9,"file":"queue.cc","line":LINE,"offset":OFFSET},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies item
void c_transfer() noexcept;
"#.replace("LINE",&line.to_string()).replace("OFFSET",&offset.to_string());
        fs::write(root.join(&binding.sidecar), spec).unwrap();
        let record = CompilationInputs::default()
            .record_methods(root, &binding, "dev", &["-std=c++20".into()], None)
            .unwrap();
        let p = record.program(&method).unwrap();
        assert!(p.gaps.is_empty(), "{:?}", p.gaps);
        assert_eq!(p.fields["demo::Queue::pending"].ty, "unsigned long");
        assert_eq!(p.functions[&method.symbol].offset, offset as u64);
        serde_json::to_value(p).unwrap()
    };
    let before = extract(original);
    assert_eq!(before, extract(original));
    let body = before["functions"].to_string();
    assert!(body.contains("exchange") && body.contains("standard") && body.contains("move"));
    let shifted = extract(&format!("\n\n{original}"));
    assert_ne!(before, shifted);
    assert_eq!(
        before["functions"]
            .as_object()
            .unwrap()
            .keys()
            .collect::<Vec<_>>(),
        shifted["functions"]
            .as_object()
            .unwrap()
            .keys()
            .collect::<Vec<_>>()
    );
    let changed = extract(&original.replace("std::move(prev).detach()", "prev.item"));
    assert_eq!(changed["functions"].as_object().unwrap().len(), 1);
    let alias=extract(&original.replace("namespace demo {","namespace demo { template<class T> T exchange(T& a, decltype(nullptr)) {return a;}").replace("std::exchange(item","demo::exchange(item"));
    let helper = &alias["functions"]["_ZN4demo5Queue4Link6detachEv"];
    assert!(helper.to_string().contains("external-call"), "{helper}");
}
