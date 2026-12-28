use contracts_frontend_rust::{
    expand_local_calls, expand_single_caller, lower_cursor_split, CompositionConfig,
    CompositionDependency, CompositionUnit, CursorBranchSpec, CursorSplitSpec, Parameter,
    SourceLocation, SourceSpan,
};
use contracts_schema::{sha256_bytes, ProofStatus};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn span(line: u32) -> SourceSpan {
    SourceSpan {
        begin: SourceLocation {
            file: "src/lib.rs".into(),
            line,
            column: 1,
            offset: line * 20,
        },
        end: SourceLocation {
            file: "src/lib.rs".into(),
            line,
            column: 15,
            offset: line * 20 + 14,
        },
    }
}

fn u32_mir() -> Value {
    json!({"kind": "integer", "bits": 32, "signed": false, "source_type": "u32"})
}

fn usize_mir() -> Value {
    json!({"kind": "integer", "bits": 64, "signed": false, "source_type": "usize"})
}

fn make_param(id: &str, name: &str, ty: Value, line: u32) -> Parameter {
    Parameter {
        id: id.into(),
        name: name.into(),
        ty,
        source: span(line),
    }
}

fn make_pure_leaf(def_hash: &str, name: &str, req: Vec<Value>) -> CompositionUnit {
    let ty = u32_mir();
    let s = json!(span(10));
    let body = json!({
        "id": "m0",
        "op": "scope",
        "type": ty,
        "source": s,
        "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
        "statements": [{
            "id": "m1",
            "op": "return",
            "type": ty,
            "source": s,
            "value": {
                "id": "m2",
                "op": "binary",
                "operator": "+",
                "type": ty,
                "source": s,
                "domain": {"arithmetic": "machine", "overflow": "modulo-2^bits", "type": ty},
                "requires": [],
                "outcomes": ["normal"],
                "left": {
                    "id": "m3",
                    "op": "parameter",
                    "parameter": "p0",
                    "type": ty,
                    "source": s,
                    "requires": ["object-alive", "initialized"]
                },
                "right": {
                    "id": "m4",
                    "op": "literal",
                    "value": 1,
                    "type": ty,
                    "source": s
                }
            }
        }]
    });
    CompositionUnit {
        target_id: format!("rustc:{}", sha256_bytes(name.as_bytes())),
        qualified_name: name.into(),
        def_hash: def_hash.into(),
        extraction_status: "extracted".into(),
        closure_status: "extracted".into(),
        unsupported_reason: None,
        parameters: vec![make_param("p0", "x", u32_mir(), 10)],
        result_type: u32_mir(),
        body: Some(body),
        dependencies: vec![],
        assumptions: vec![],
        contract_status: "ready".into(),
        contract_requires: req,
        contract_models: BTreeMap::new(),
        contract_modifies: vec![json!({"op": "empty-footprint"})],
        contract_fingerprint: sha256_bytes(format!("contract:{name}").as_bytes()),
        mutable_parameters: vec![],
        parameter_projections: vec![],
        atomic_event: None,
        expanded_calls: vec![],
        ir_fingerprint: sha256_bytes(format!("ir:{name}").as_bytes()),
        dependency_fingerprint: sha256_bytes(format!("dep:{name}").as_bytes()),
        unit_fingerprint: sha256_bytes(format!("unit:{name}").as_bytes()),
        proof_status: ProofStatus::Unproved,
    }
}

fn make_caller(
    def_hash: &str,
    name: &str,
    callee_hash: &str,
    callee_target_id: &str,
    callee_name: &str,
    dep_kind: &str,
) -> CompositionUnit {
    let ty = u32_mir();
    let s = json!(span(20));
    let body = json!({
        "id": "m0",
        "op": "scope",
        "type": ty,
        "source": s,
        "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
        "statements": [{
            "id": "m1",
            "op": "invoke",
            "callee": callee_hash,
            "slot": "r0",
            "type": ty,
            "source": s,
            "arguments": [{
                "id": "m2",
                "op": "parameter",
                "parameter": "p0",
                "type": ty,
                "source": s,
                "requires": ["object-alive", "initialized"]
            }],
            "then": {
                "id": "m3",
                "op": "return",
                "type": ty,
                "source": s,
                "value": {
                    "id": "m4",
                    "op": "call-result",
                    "slot": "r0",
                    "type": ty,
                    "source": s
                }
            }
        }]
    });
    CompositionUnit {
        target_id: format!("rustc:{}", sha256_bytes(name.as_bytes())),
        qualified_name: name.into(),
        def_hash: def_hash.into(),
        extraction_status: "extracted".into(),
        closure_status: "unsupported".into(),
        unsupported_reason: Some("calls/dependencies require checked callee correspondence".into()),
        parameters: vec![make_param("p0", "a", u32_mir(), 20)],
        result_type: u32_mir(),
        body: Some(body),
        dependencies: vec![CompositionDependency {
            target_id: callee_target_id.into(),
            qualified_name: callee_name.into(),
            kind: dep_kind.into(),
            status: "unproved".into(),
            used_as_axiom: false,
            dependency_fingerprint: None,
        }],
        assumptions: vec![],
        contract_status: "ready".into(),
        contract_requires: vec![],
        contract_models: BTreeMap::new(),
        contract_modifies: vec![json!({"op": "empty-footprint"})],
        contract_fingerprint: sha256_bytes(format!("contract:{name}").as_bytes()),
        mutable_parameters: vec![],
        parameter_projections: vec![],
        atomic_event: None,
        expanded_calls: vec![],
        ir_fingerprint: sha256_bytes(format!("ir:{name}").as_bytes()),
        dependency_fingerprint: sha256_bytes(format!("dep:{name}").as_bytes()),
        unit_fingerprint: sha256_bytes(format!("unit:{name}").as_bytes()),
        proof_status: ProofStatus::Unproved,
    }
}

#[test]
fn expand_local_calls_inlines_pure_helper_with_precondition_guard() {
    let req = vec![json!({
        "op": "<",
        "type": {"kind": "bool", "bits": 1, "signed": false},
        "left": {"op": "to-math", "type": {"kind": "mathematical-integer"}, "value": {"op": "symbol", "name": "x", "type": u32_mir()}},
        "right": {"op": "literal", "type": {"kind": "mathematical-integer"}, "value": 100}
    })];
    let leaf = make_pure_leaf("aaaa-0001", "demo::helper", req);
    let caller = make_caller(
        "aaaa-0002",
        "demo::caller",
        "aaaa-0001",
        &leaf.target_id,
        "demo::helper",
        "internal",
    );

    let mut units = vec![leaf.clone(), caller];
    expand_local_calls(&mut units, CompositionConfig::default()).unwrap();

    let expanded = &units[1];
    assert_eq!(expanded.extraction_status, "extracted");
    assert_eq!(expanded.closure_status, "extracted");
    assert!(expanded.unsupported_reason.is_none());
    assert_eq!(expanded.proof_status, ProofStatus::Unproved);
    assert_eq!(expanded.expanded_calls.len(), 1);
    assert_eq!(expanded.dependencies[0].status, "extracted");
    assert!(!expanded.dependencies[0].used_as_axiom);
    assert_eq!(
        expanded.dependencies[0].dependency_fingerprint.as_deref(),
        Some(leaf.unit_fingerprint.as_str())
    );

    // Expanded body must wrap callee body in an `assert` with `failure: "panic"` and renumber m0..
    let body = expanded.body.as_ref().unwrap();
    assert_eq!(body["id"], "m0");
    assert_eq!(body["op"], "scope");
    let stmt = &body["statements"][0];
    assert_eq!(stmt["op"], "assert");
    assert_eq!(stmt["failure"], "panic");
    assert_eq!(stmt["condition"]["operator"], "<");
    assert_eq!(stmt["then"]["op"], "return");
    assert_eq!(stmt["then"]["value"]["op"], "binary");
    assert_eq!(stmt["then"]["value"]["left"]["parameter"], "p0");
}

#[test]
fn expand_local_calls_supports_multilevel_chain_and_enforces_depth_budget_and_cycles() {
    let leaf = make_pure_leaf("bbbb-0001", "demo::leaf", vec![]);
    let mid = make_caller(
        "bbbb-0002",
        "demo::mid",
        "bbbb-0001",
        &leaf.target_id,
        "demo::leaf",
        "internal",
    );
    let top = make_caller(
        "bbbb-0003",
        "demo::top",
        "bbbb-0002",
        &mid.target_id,
        "demo::mid",
        "internal",
    );

    // Succeeds with max_depth >= 2
    let (body, calls) = expand_single_caller(
        &top,
        &[leaf.clone(), mid.clone(), top.clone()],
        CompositionConfig {
            max_depth: 2,
            node_budget: 4096,
        },
    )
    .expect("2-level chain must expand cleanly");
    assert_eq!(calls.len(), 2);
    assert_eq!(body["op"], "scope");

    // Fails closed with max_depth == 1
    let err = expand_single_caller(
        &top,
        &[leaf.clone(), mid.clone(), top.clone()],
        CompositionConfig {
            max_depth: 1,
            node_budget: 4096,
        },
    )
    .unwrap_err();
    assert!(err.to_string().contains("max_depth"));

    // Fails closed when node_budget is exhausted
    let budget_err = expand_single_caller(
        &top,
        &[leaf.clone(), mid.clone(), top.clone()],
        CompositionConfig {
            max_depth: 16,
            node_budget: 2,
        },
    )
    .unwrap_err();
    assert!(budget_err.to_string().contains("budget"));

    // Direct self-recursion cycle (`f -> f`) fails closed
    let self_rec_target = format!("rustc:{}", sha256_bytes(b"demo::self_rec"));
    let self_rec = make_caller(
        "cccc-0001",
        "demo::self_rec",
        "cccc-0001",
        &self_rec_target,
        "demo::self_rec",
        "internal",
    );
    let mut rec_units = vec![self_rec];
    expand_local_calls(&mut rec_units, CompositionConfig::default()).unwrap();
    assert_eq!(rec_units[0].extraction_status, "unsupported");
    assert!(rec_units[0].body.is_none());
    assert!(rec_units[0]
        .unsupported_reason
        .as_deref()
        .unwrap()
        .contains("cycle"));

    // Mutual recursion cycle (`a -> b -> a`) fails closed
    let a_tid = format!("rustc:{}", sha256_bytes(b"demo::mut_a"));
    let b_tid = format!("rustc:{}", sha256_bytes(b"demo::mut_b"));
    let mut_a = make_caller(
        "dddd-0001",
        "demo::mut_a",
        "dddd-0002",
        &b_tid,
        "demo::mut_b",
        "internal",
    );
    let mut_b = make_caller(
        "dddd-0002",
        "demo::mut_b",
        "dddd-0001",
        &a_tid,
        "demo::mut_a",
        "internal",
    );
    let err = expand_single_caller(&mut_a, &[mut_a.clone(), mut_b], CompositionConfig::default())
        .unwrap_err();
    assert!(err.to_string().contains("cycle"));
}

#[test]
fn expand_local_calls_rejects_unannotated_impure_mismatched_and_external_callees() {
    // 1. Pending (unannotated) callee fails closed
    let mut pending_leaf = make_pure_leaf("eeee-0001", "demo::pending", vec![]);
    pending_leaf.contract_status = "pending".into();
    let caller1 = make_caller(
        "eeee-0002",
        "demo::c1",
        "eeee-0001",
        &pending_leaf.target_id,
        "demo::pending",
        "internal",
    );
    assert!(
        expand_single_caller(&caller1, &[pending_leaf, caller1.clone()], CompositionConfig::default())
            .is_err()
    );

    // 2. Impure callee (mutable parameter) fails closed
    let mut impure_leaf = make_pure_leaf("eeee-0003", "demo::impure", vec![]);
    impure_leaf.mutable_parameters.push("p0".into());
    let caller2 = make_caller(
        "eeee-0004",
        "demo::c2",
        "eeee-0003",
        &impure_leaf.target_id,
        "demo::impure",
        "internal",
    );
    assert!(
        expand_single_caller(&caller2, &[impure_leaf, caller2.clone()], CompositionConfig::default())
            .is_err()
    );

    // 3. External dependency fails closed
    let leaf3 = make_pure_leaf("eeee-0005", "demo::ext_leaf", vec![]);
    let caller3 = make_caller(
        "eeee-0006",
        "demo::c3",
        "eeee-0005",
        &leaf3.target_id,
        "demo::ext_leaf",
        "external",
    );
    assert!(
        expand_single_caller(&caller3, &[leaf3, caller3.clone()], CompositionConfig::default())
            .is_err()
    );
}

#[test]
fn cursor_split_lowering_matches_cursor_py_semantics_and_rejects_invalid_inputs() {
    let spec = CursorSplitSpec {
        comparison: "<".into(),
        source: span(5),
        then_branch: CursorBranchSpec {
            prefix: false,
            consumed: false,
            split: false,
            source: span(6),
        },
        else_branch: CursorBranchSpec {
            prefix: true,
            consumed: true,
            split: true,
            source: span(8),
        },
    };
    let params = vec![
        make_param("p0", "requested", usize_mir(), 4),
        make_param(
            "p1",
            "cursor",
            json!({"kind": "reference", "source_type": "&mut &[u8]"}),
            4,
        ),
    ];

    let lowered = lower_cursor_split(&spec, &params, &span(4)).expect("valid cursor split");
    assert_eq!(lowered.parameters[0].name, "requested");
    assert_eq!(lowered.parameters[1].name, "cursor.len");
    assert_eq!(lowered.parameters[1].ty, usize_mir());
    assert_eq!(lowered.mutable_parameters, vec!["p1".to_string()]);
    assert_eq!(
        lowered.result_type,
        json!({"kind": "bool", "bits": 1, "signed": false})
    );

    let body = &lowered.body;
    assert_eq!(body["id"], "m0");
    assert_eq!(body["op"], "scope");
    let if_stmt = &body["statements"][0];
    assert_eq!(if_stmt["op"], "if");
    assert_eq!(if_stmt["condition"]["operator"], "<");
    assert_eq!(if_stmt["condition"]["left"]["parameter"], "p1");
    assert_eq!(if_stmt["condition"]["right"]["parameter"], "p0");

    // `then` branch (short buffer): returns false, leaves cursor.len unchanged, no split assert
    assert_eq!(if_stmt["then"]["op"], "return");
    assert_eq!(if_stmt["then"]["value"]["value"], false);
    assert_eq!(if_stmt["then"]["state"]["p1"]["op"], "parameter");
    assert_eq!(if_stmt["then"]["state"]["p1"]["parameter"], "p1");

    // `else` branch (valid split): wrapped in panic assert `requested <= cursor.len`, returns true,
    // updates cursor.len to `cursor.len - requested`
    assert_eq!(if_stmt["else"]["op"], "assert");
    assert_eq!(if_stmt["else"]["failure"], "panic");
    assert_eq!(if_stmt["else"]["condition"]["operator"], "<=");
    assert_eq!(if_stmt["else"]["condition"]["left"]["parameter"], "p0");
    assert_eq!(if_stmt["else"]["condition"]["right"]["parameter"], "p1");
    let ret = &if_stmt["else"]["then"];
    assert_eq!(ret["op"], "return");
    assert_eq!(ret["value"]["value"], true);
    assert_eq!(ret["state"]["p1"]["op"], "binary");
    assert_eq!(ret["state"]["p1"]["operator"], "-");
    assert_eq!(ret["state"]["p1"]["domain"]["overflow"], "modulo-2^bits");

    // Adversarial negatives
    let mut bad_cmp = spec.clone();
    bad_cmp.comparison = "==".into();
    assert!(lower_cursor_split(&bad_cmp, &params, &span(4)).is_err());

    // Wrong arity
    assert!(lower_cursor_split(&spec, &params[..1], &span(4)).is_err());

    // Signed requested parameter rejected
    let signed_params = vec![
        make_param(
            "p0",
            "requested",
            json!({"kind": "integer", "bits": 64, "signed": true, "source_type": "isize"}),
            4,
        ),
        params[1].clone(),
    ];
    assert!(lower_cursor_split(&spec, &signed_params, &span(4)).is_err());
}
