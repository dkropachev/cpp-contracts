use contracts_schema::ProofStatus;
use contracts_verify::{
    check_fair_leads_to,
    protocol::{check_protocol, Protocol, Report},
    FiniteModel, StateId,
};
use serde_json::{json, Value};

fn drain() -> Value {
    serde_json::from_str(include_str!("../../../../examples/protocol/drain.json")).unwrap()
}
fn request() -> Value {
    serde_json::from_str(include_str!("../../../../examples/protocol/request.json")).unwrap()
}
fn check(input: Value) -> Report {
    check_protocol(&serde_json::from_value(input).unwrap()).unwrap()
}

#[test]
fn compose_service_dependencies_and_reject_starvation() {
    let mut spec = drain();
    let report = check(spec.clone());
    assert!(report.passed);
    assert_eq!(report.scope, "model-only");
    assert_eq!(
        report.claims["drain"]
            .assumptions
            .iter()
            .collect::<Vec<_>>(),
        ["executor"]
    );
    // Both needs contribute the same environment premise.
    spec["claims"][0]["services"] = json!(["executor", "owner"]);
    assert_eq!(
        check(spec.clone()).claims["drain"].assumptions,
        report.claims["drain"].assumptions
    );
    spec["claims"][0]["services"] = json!(["owner"]);
    spec["services"][1]["provider"]["requires"] = json!([]);
    let report = check(spec.clone());
    assert!(!report.passed);
    assert_eq!(report.services["owner"].outcome, ProofStatus::Violated);
    assert_eq!(
        report.services["owner"].diagnostic.as_deref(),
        Some("service can starve on cycle through one owner")
    );
    assert_eq!(report.claims["drain"].outcome, ProofStatus::Unsupported);
    spec["transitions"]
        .as_array_mut()
        .unwrap()
        .retain(|s| s["event"] != "wait");
    let report = check(spec);
    assert!(report.passed);
    assert!(report.claims["drain"].assumptions.is_empty());
}

#[test]
fn lexicographic_descent_alone_cannot_discharge_liveness() {
    let mut spec = drain();
    spec["claims"][0]["services"] = json!([]);
    let report = check(spec);
    let f = &report.claims["drain"];
    assert_eq!(f.outcome, ProofStatus::Violated);
    assert_eq!(f.traces[0].last().unwrap().event, "wait");
    for bad in [json!([2, 1]), json!([0, 0])] {
        let mut spec = drain();
        spec["claims"][0]["rank"][1] = bad;
        assert!(!check(spec).passed);
    }
}

#[test]
fn weak_fairness_does_not_imply_any_finite_delay_bound() {
    let mut spec = drain();
    spec["claims"][0]["deadline"] = json!(u64::MAX);
    for step in spec["transitions"].as_array_mut().unwrap() {
        step["cost"] = json!(1);
    }
    let report = check(spec.clone());
    assert!(!report.passed);
    assert_eq!(
        report.claims["drain"].traces[0].last().unwrap().event,
        "wait"
    );
    for step in spec["transitions"].as_array_mut().unwrap() {
        if step["event"] == "wait" {
            step["cost"] = json!(0);
        }
    }
    let report = check(spec);
    assert!(report.passed);
    assert_eq!(report.claims["drain"].maximum_cost, Some(3));
}

#[test]
fn deadline_trace_reaches_the_trigger_and_returns_without_responding() {
    let report = check(json!({
        "name":"fair service with unbounded latency",
        "states":["idle","requested","waiting","preempted","done"],
        "initial":0, "terminal":[4],
        "transitions":[
            {"from":0,"event":"request","to":1},
            {"from":1,"event":"enqueue","to":2,"cost":0},
            {"from":2,"event":"pause","to":3,"cost":1},
            {"from":3,"event":"resume","to":2,"cost":0},
            {"from":2,"event":"finish","to":4,"cost":1},
            {"from":3,"event":"finish","to":4,"cost":1}
        ],
        "services":[{"name":"executor","events":["finish"],
            "provider":{"kind":"environment","assumption":"Ready work eventually runs."}}],
        "claims":[{"name":"finish","kind":"response","trigger":[1],"target":[4],
            "services":["executor"],"deadline":u64::MAX}]
    }));
    let f = &report.claims["finish"];
    assert_eq!(f.outcome, ProofStatus::Violated);
    assert!(f.diagnostic.as_ref().unwrap().contains("unbounded cost"));
    assert_eq!(
        f.traces[0]
            .iter()
            .map(|e| e.event.as_str())
            .collect::<Vec<_>>(),
        ["request", "enqueue", "pause", "resume"]
    );
}

#[test]
fn deadline_counts_branching_cleanup_and_recovery_without_wraparound() {
    let mut spec = request();
    let report = check(spec.clone());
    assert!(report.passed);
    assert_eq!(report.claims["local"].maximum_cost, Some(5));
    assert_eq!(report.claims["reconcile"].maximum_cost, Some(10));
    assert_eq!(report.claims["recover"].maximum_cost, Some(4));
    spec["transitions"][5]["cost"] = json!(5);
    let report = check(spec.clone());
    assert_eq!(report.claims["reconcile"].outcome, ProofStatus::Violated);
    assert_eq!(report.claims["local"].outcome, ProofStatus::Conditional);
    spec["transitions"][5]["cost"] = json!(null);
    assert_eq!(
        check(spec.clone()).claims["recover"].outcome,
        ProofStatus::Unsupported
    );
    spec["transitions"][5]["cost"] = json!(u64::MAX);
    spec["claims"][1]["deadline"] = json!(u64::MAX);
    assert_eq!(
        check(spec).claims["reconcile"].outcome,
        ProofStatus::Violated
    );
}

#[test]
fn knowledge_has_two_concrete_indistinguishable_runs() {
    let mut spec = request();
    spec["claims"][3]["report"] = json!([2]);
    let report = check(spec.clone());
    assert!(!report.passed);
    let traces = &report.claims["commit confirmed"].traces;
    assert_eq!(traces[0].len(), 2);
    assert_eq!(traces[0][0].event, "commit");
    assert_eq!(traces[0][1].event, "timeout");
    assert_eq!(traces[1].len(), 1);
    assert_eq!(traces[1][0].event, "timeout");
    spec["claims"][3]["hidden"] = json!([]);
    assert!(check(spec).passed);
}

#[test]
fn forbidden_during_recovery_and_global_invariants() {
    let mut spec = request();
    spec["claims"][1]["forbidden"] = json!([6]);
    spec["claims"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"invariant","name":"no crash","forbidden":[6]}));
    let report = check(spec);
    assert_eq!(report.claims["reconcile"].outcome, ProofStatus::Violated);
    assert_eq!(report.claims["no crash"].traces[0].len(), 3);
}

#[test]
fn invariant_failures_share_fifo_order_and_keep_one_trace_each() {
    let report = check(json!({
        "name":"ties", "initial":0, "states":["start","left","right","done","unused"],
        "terminal":[3,4],
        "transitions":[
            {"from":0,"event":"right","to":2},
            {"from":0,"event":"parallel","to":2},
            {"from":0,"event":"left","to":1},
            {"from":1,"event":"other","to":3},
            {"from":2,"event":"finish","to":3}
        ],
        "claims":[
            {"kind":"invariant","name":"siblings","forbidden":[1,2,4]},
            {"kind":"invariant","name":"root","forbidden":[0,2]},
            {"kind":"invariant","name":"diamond","forbidden":[3,4]}
        ]
    }));
    let siblings = &report.claims["siblings"];
    assert_eq!(
        siblings.diagnostic.as_deref(),
        Some("forbidden state right")
    );
    assert_eq!(siblings.traces[0][0].event, "right");
    assert_eq!(report.claims["root"].traces, [vec![]]);
    let diamond = &report.claims["diamond"];
    assert_eq!(diamond.traces[0][0].event, "right");
    assert_eq!(diamond.traces[0][1].event, "finish");
}

#[test]
fn fairness_preserves_first_disabled_source_before_later_service_edges() {
    let mut spec = json!({
        "name":"ordered witnesses", "initial":0, "states":["start","next","done"],
        "terminal":[2],
        "transitions":[
            {"from":0,"event":"move","to":1},
            {"from":1,"event":"back","to":0},
            {"from":1,"event":"serve","to":1},
            {"from":1,"event":"exit","to":2}
        ],
        "services":[{"name":"worker","events":["serve"],
            "provider":{"kind":"environment","assumption":"Ready work runs."}}],
        "claims":[{"kind":"response","name":"finish","trigger":[0],"target":[2],
            "services":["worker"],"deadline":0}]
    });
    let trace = |spec| {
        check(spec).claims["finish"].traces[0]
            .iter()
            .map(|e| e.event.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(trace(spec.clone()), ["move", "back"]);
    // An exit enables the service in the full graph but cannot be a pending witness.
    spec["transitions"]
        .as_array_mut()
        .unwrap()
        .push(json!({"from":0,"event":"serve","to":2}));
    assert_eq!(trace(spec), ["move", "serve", "back"]);
}

#[test]
fn bad_bindings_and_vacuity_fail_closed() {
    for (pointer, bad) in [
        (
            "/services/0/provider",
            json!({"kind":"internal","requires":["owner"]}),
        ),
        ("/services/1/provider/requires", json!(["unknown"])),
        ("/services/1/events", json!(["unused"])),
        ("/claims/0/trigger", json!([])),
        ("/claims/0/target", json!([0])),
        ("/claims/0/rank", json!([])),
        ("/claims/0/services", json!(["missing"])),
        ("/terminal", json!([])),
        ("/terminal", json!([1, 3])),
        ("/initial", json!(1)),
        ("/transitions/0/to", json!(6)),
    ] {
        let mut spec = drain();
        *spec.pointer_mut(pointer).unwrap() = bad;
        let spec: Protocol = serde_json::from_value(spec).unwrap();
        assert!(check_protocol(&spec).is_err(), "{pointer}");
    }
}

#[test]
fn large_linear_graph_and_late_cycle_do_not_require_quadratic_search_or_recursion() {
    let mut m = FiniteModel::new("long", StateId(0));
    const N: usize = 10_000;
    for i in 0..N {
        m.add_transition(StateId(i), "step", StateId(i + 1));
    }
    m.mark_terminal(StateId(N));
    let run = |m: &FiniteModel| check_fair_leads_to(m, |s| s.0 == 0, |s| s.0 == N, &[]).unwrap();
    assert_eq!(run(&m).status, ProofStatus::Conditional);
    m.add_transition(StateId(N - 1), "again", StateId(N / 2));
    let w = run(&m).lasso.unwrap();
    assert_eq!(w.cycle.len(), N / 2);
    assert_eq!(w.cycle.last().unwrap().to, w.cycle[0].from);
}

#[test]
fn finite_work_multiplicity_is_symbolic_but_reproduction_and_missing_exits_fail() {
    let mut spec: Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/worklist.json")).unwrap();
    spec["claims"][2]["jobs"][0]["outcomes"][1]["children"]["cleanup"] = json!(u64::MAX);
    let report = check(spec.clone());
    assert!(report.passed);
    let ranks = &report.claims["shutdown"].generations;
    assert!(ranks["worker"] > ranks["cleanup"]);
    spec["claims"][2]["jobs"][1]["outcomes"][0]["children"] = json!({"worker":1});
    assert_eq!(
        check(spec.clone()).claims["shutdown"].outcome,
        ProofStatus::Unsupported
    );
    spec["claims"][2]["jobs"][0]["outcomes"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    assert!(check_protocol(&serde_json::from_value(spec).unwrap()).is_err());
}

#[test]
fn recovery_covers_all_declared_sites_and_nondeterministic_fault_exits() {
    let mut spec = request();
    spec["claims"][4]["at"] = json!([1, 2]);
    assert_eq!(
        check(spec.clone()).claims["interruption after commit timeout"].outcome,
        ProofStatus::Unsupported
    );
    spec["transitions"]
        .as_array_mut()
        .unwrap()
        .push(json!({"from":1,"event":"crash","to":5,"cost":1}));
    assert_eq!(
        check(spec).claims["interruption after commit timeout"].outcome,
        ProofStatus::Violated
    );
}

#[test]
fn observation_budget_cannot_report_success_on_incomplete_search() {
    let n = 325;
    let mut transitions = Vec::new();
    for i in 1..n {
        transitions.push(json!({"from":0,"event":"select","to":i}));
    }
    let report = check(json!({
        "name":"many indistinguishable outcomes",
        "states":(0..n).map(|i|format!("s{i}")).collect::<Vec<_>>(),
        "initial":0,"terminal":(1..n).collect::<Vec<_>>(),
        "transitions":transitions,
        "claims":[{"kind":"knowledge","name":"known","report":[0],"truth":[0],"hidden":[]}]
    }));
    assert!(!report.passed);
    assert_eq!(report.claims["known"].outcome, ProofStatus::Unsupported);
}

#[test]
fn unreachable_bad_state_is_a_valid_invariant_but_cannot_trigger_progress() {
    let mut spec = request();
    spec["states"]
        .as_array_mut()
        .unwrap()
        .push(json!("lost durable record"));
    spec["claims"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"invariant","name":"durable","forbidden":[7]}));
    let report = check(spec.clone());
    assert!(report.passed);
    assert_eq!(report.unreachable, [StateId(7)].into());
    spec["claims"][0]["trigger"] = json!([0, 7]);
    assert!(check_protocol(&serde_json::from_value(spec).unwrap()).is_err());
}

#[test]
fn dispatch_requires_every_implementation_and_includes_call_costs() {
    let original: Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/callback.json")).unwrap();
    let report = check(original.clone());
    assert!(report.passed);
    assert_eq!(report.claims["invoke"].maximum_cost, Some(7));
    for (pointer, bad) in [
        (
            "/claims/0/implementations",
            json!({"call-first":"first callback"}),
        ),
        (
            "/claims/0/implementations/call-second",
            json!("first callback"),
        ),
        ("/claims/0/deadline", json!(6)),
        ("/claims/0/exits", json!([3])),
        ("/claims/2/forbidden", json!([])),
        ("/claims/2/deadline", json!(null)),
    ] {
        let mut input = original.clone();
        *input.pointer_mut(pointer).unwrap() = bad;
        assert!(!check(input).passed, "{pointer}");
    }
    let mut stuck = original;
    stuck["transitions"]
        .as_array_mut()
        .unwrap()
        .push(json!({"from":2,"event":"stall","to":2,"cost":0}));
    let report = check(stuck);
    assert_eq!(
        report.claims["second callback"].outcome,
        ProofStatus::Violated
    );
    assert_eq!(report.claims["invoke"].outcome, ProofStatus::Unsupported);
}

#[test]
fn transition_binding_covers_hidden_choices_terminals_and_unreachable_states() {
    use contracts_verify::protocol::TransitionDomain;
    let spec: Protocol = serde_json::from_value(json!({
        "name":"choice", "initial":0, "states":["open","ok","error","impossible"],
        "terminal":[1,2,3],
        "transitions":[{"from":0,"event":"reply","to":1},{"from":0,"event":"reply","to":2}],
        "claims":[{"kind":"invariant","name":"safe","forbidden":[3]}]
    }))
    .unwrap();
    assert!(check_protocol(&spec).unwrap().passed);
    let domain = TransitionDomain::new(&spec, &["reply".into(), "reply".into()]).unwrap();
    let correct = |s: u32, code: u32| Ok((s == 0).then_some(code + 1));
    assert_eq!(domain.compare(0, correct).outcome, ProofStatus::Conditional);
    assert_eq!(domain.compare(1, correct).outcome, ProofStatus::Violated);
    let missing = domain.compare(0, |s, _| correct(s, 0));
    assert_eq!(missing.outcome, ProofStatus::Violated);
    assert!(missing.diagnostic.unwrap().contains("missing transition"));
    for extra in 1..=3 {
        assert_eq!(
            domain
                .compare(0, |s, i| if s == extra {
                    Ok(Some(s))
                } else {
                    correct(s, i)
                })
                .outcome,
            ProofStatus::Violated
        );
    }
    assert_eq!(
        domain.compare(0, |_, _| Err("no IR".into())).outcome,
        ProofStatus::Unsupported
    );
    assert!(TransitionDomain::new(&spec, &["other".into()]).is_err());
    assert!(TransitionDomain::new(&spec, &vec!["reply".into(); 25_001]).is_err());
}

#[test]
fn finalization_keeps_ownership_until_each_exit_and_needs_progress_premises() {
    let spec: Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/finally.json")).unwrap();
    let good = check(spec.clone());
    assert!(good.passed);
    assert!(good.claims["lifetime"].assumptions.is_empty());
    assert_eq!(good.claims["cleanup"].assumptions.len(), 1);
    assert_eq!(good.claims["completion"].assumptions.len(), 2);
    for (from, event, to) in [
        (2, "destroy", 3),
        (2, "admit", 2),
        (0, "destroy", 7),
        (5, "leak", 6),
    ] {
        let mut bad = spec.clone();
        bad["transitions"]
            .as_array_mut()
            .unwrap()
            .push(json!({"from":from, "event":event, "to":to}));
        let report = check(bad);
        assert_eq!(report.claims["lifetime"].outcome, ProofStatus::Violated);
        assert!(!report.claims["lifetime"].traces.is_empty());
    }
    let mut stalled = spec;
    stalled["claims"][2]["services"] = json!(["dispatch"]);
    let report = check(stalled);
    assert_eq!(report.claims["completion"].outcome, ProofStatus::Violated);
    assert_eq!(report.claims["lifetime"].outcome, ProofStatus::Conditional);
}

#[test]
fn response_controls_keep_coverage_and_premises_separate() {
    use contracts_verify::protocol::check_model_controls;
    let mut input = drain();
    let check = |data: &Value| {
        check_model_controls(&serde_json::from_value(data.clone()).unwrap()).unwrap()
    };
    let original = check(&input);
    assert!(original.baseline.passed);
    assert_eq!(original.reachable.len(), 4);
    assert_eq!(original.omissions.len(), 1);
    let removed = &original.omissions[0];
    assert_eq!(removed.omitted_service, "owner");
    assert_eq!(removed.outcome, "model-counterexample");
    assert!(removed.finding.traces[0].iter().any(|edge| edge.event == "wait"));
    input["claims"][0]["services"] = json!(["owner", "executor"]);
    let both = check(&input);
    assert_eq!(both.omissions.len(), 2);
    for omission in &both.omissions {
        assert_eq!(omission.retained_services.len(), 1);
        assert!(!omission.retained_services.contains(&omission.omitted_service));
        assert_eq!(omission.outcome, "survived");
    }
    input["claims"].as_array_mut().unwrap().push(json!({"kind":"invariant","name":"invalid","forbidden":[0]}));
    let rejected = check(&input);
    assert!(!rejected.baseline.passed);
    assert!(rejected.omissions.is_empty());
}
