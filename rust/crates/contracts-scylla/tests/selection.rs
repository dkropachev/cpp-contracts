//! Construct both shapes of worker receipt without a compiler, a checkout,
//! or any digest of a previous selection. Mutations keep self-consistent totals.

use contracts_scylla::selection::{
    request_premises, required_projects, validate, validate_omissions,
};
use serde_json::{json, Map, Value};

fn scalar_selection(full: bool) -> Value {
    let suites: Value =
        serde_json::from_str(include_str!("../src/selection/scalars.json")).unwrap();
    let mut cases = Vec::new();
    let mut add = |name: &str, function: &str, role: &str, witness: Value| {
        let binding = format!("{:064x}", cases.len() + 1);
        let package = function.split("::").next().unwrap().replace('_', "-");
        let mode = if full { "verification/" } else { "" };
        let mutation = role == "mutation";
        cases.push(json!({
            "name":name, "function":function, "role":role, "binding":binding, "target_id":format!("rustc:{binding}"),
            "receipt":format!("{package}/{mode}{binding}/result.json"), "passed":true, "witness":witness,
            "assumptions":[], "ordinary_build_match":(role=="production").then_some(true),
            "source_contract":if mutation {"unproved"} else {"checked"}, "mir":if full {"checked"} else {"unproved"},
            "outcome":if mutation {"violated"} else if full {"proved"} else {"unproved"},
        }));
    };
    for suite in suites.as_object().unwrap().values() {
        for (area, law) in suite.as_object().unwrap() {
            let role = if law["composition"] == true {
                "composition"
            } else {
                "production"
            };
            add(area, law["function"].as_str().unwrap(), role, Value::Null);
            let module = law["mutation_module"].as_str().unwrap();
            for (control, witness) in law["mutations"].as_object().unwrap() {
                add(
                    control,
                    &format!("{module}::{control}"),
                    "mutation",
                    witness.clone(),
                );
            }
        }
    }
    assert_eq!(cases.len(), 73);
    json!({
        "cases":cases,
        "outcomes":{"proved":if full {34} else {0}, "unproved":if full {0} else {34},
                    "violated":39,"conditional":0,"unsupported":0,"tool-error":0},
        "trusted":{"scylla":["rustc"],"scylla-cql-core":["rustc"]}
    })
}

fn cycle(services: &Value) -> Value {
    json!({"justice":services, "status":"violated","cycle":[["a","poll","b"],["b","wait","a"]]})
}

fn omissions(services: &Value) -> Value {
    let mut omitted = json!({});
    for service in services.as_array().unwrap() {
        let mut fair = services.clone();
        fair.as_array_mut().unwrap().retain(|s| s != service);
        omitted[service.as_str().unwrap()] = cycle(&fair);
    }
    omitted
}

fn premises(law: &Value) -> Value {
    let mut premises = json!({});
    for (owner, statements) in law["premises"].as_object().unwrap() {
        for (name, text) in statements.as_object().unwrap() {
            premises[name] = json!({"owner":owner,"statement":text});
        }
    }
    premises
}

fn progress() -> (Value, Value) {
    let plan: Value = serde_json::from_str(include_str!("../src/selection/progress.json")).unwrap();
    let mut rows = json!({});
    let mut controls = json!({"async":plan["async_rejections"],"completion":{},
                             "untimed":{"premises":premises(&plan["untimed"]),"omitted":omissions(&plan["untimed"]["fairness"])}});
    for (name, law) in plan["asynchronous"].as_object().unwrap() {
        rows[format!("async/{name}")] = json!({
            "project":law["project"],"outcome":"conditional","theorem":"transfer.conclusion0",
            "lemmas":law["lemmas"],"premises":premises(law),"omitted":omissions(&law["fairness"])
        });
        if ["capacity", "response", "repoll", "speculation"].contains(&name.as_str()) {
            for (k, v) in premises(law).as_object().unwrap() {
                if k != "attempt" {
                    controls["untimed"]["premises"][format!("{name}.{k}")] = v.clone();
                }
            }
        }
    }
    for key in [
        "channel",
        "memory",
        "collections",
        "protocol",
        "runtime",
        "storage",
    ] {
        let value = rows["async/cancellation"]["premises"][key].clone();
        rows["async/timeout"]["premises"][format!("reservation.{key}")] = value.clone();
        controls["untimed"]["premises"][format!("reservation.{key}")] = value;
    }
    for name in plan["completion_rejections"].as_array().unwrap() {
        controls["completion"][name.as_str().unwrap()] = json!("rejected");
    }
    for (mode, law) in plan["completion"].as_object().unwrap() {
        let mut required = json!({"rust":{"owner":"library","statement":plan["runtime"]}});
        for service in law["fairness"].as_array().unwrap() {
            let key = service.as_str().unwrap();
            required[key] = json!({"owner":"environment","statement":plan["services"][key]});
        }
        let key = format!("completion/{mode}");
        rows[&key] = json!({
            "project":key,"outcome":"conditional","theorem":"transfer.conclusion0",
            "entries":law["entries"],"premises":required,"omitted":omissions(&law["fairness"])
        });
        controls["completion"][format!("stall-{mode}")] = cycle(&law["fairness"]);
    }
    assert_eq!(rows.as_object().unwrap().len(), 12);
    (rows, controls)
}

fn handoff() -> Value {
    let plan: Value = serde_json::from_str(include_str!("../src/selection/handoff.json")).unwrap();
    let mut out = json!({
        "source":"driver","source_correspondence":"selected normal MIR, suspension and destruction paths",
        "full_rust_refinement":"unproved", "properties":plan["laws"]
    });
    for law in out["properties"].as_object_mut().unwrap().values_mut() {
        law["outcome"] = json!("conditional");
        law["receipt"] = law["project"].clone();
    }
    for section in ["dependencies", "rejected", "rejected_scalars"] {
        for k in plan[section].as_array().unwrap() {
            let name = k.as_str().unwrap();
            out[section][name] = if name.starts_with("without_") {
                json!(["operation"])
            } else {
                json!("record")
            };
        }
    }
    out
}

fn selected(full: bool) -> Value {
    let mut kinds: Map<String, Value> =
        serde_json::from_str(include_str!("fixtures/selection/projects.json")).unwrap();
    if full {
        kinds.insert("public-all/model".into(), json!("safety-model"));
    }
    let mut projects = json!({});
    for (path, kind) in kinds {
        projects[&path] = json!({"kind":kind, "fingerprint":"proof","receipt":format!("{path}/report.json"),"claims":["claim"]});
    }
    let mut builds = Vec::new();
    for feature in ["default", "including unstable"]
        .iter()
        .take(if full { 2 } else { 1 })
    {
        for profile in ["dev", "release"] {
            let proof = &mut projects[format!("source-object/{profile}")];
            proof["profile"] = json!(profile);
            proof["machine"] = json!("checked");
            proof["linkage"] = json!("unproved");
            proof["premises"] = json!(["ABI"]);
            proof["claims"] = json!({"scylla::client::driver_config::positive_timeout":{}, "scylla::routing::sharding::bias_token":{}});
            builds.push(json!({
                "features":feature,"id":profile,"roots":1,"sha256":"listing","operations":"operations.jsonl",
                "definitions":3,"reachable_definitions":2,"instances":1,"aliases":1,"boundaries":2,"unsafe_impls":1,
                "annotations":{"ready":1,"pending":2},"outcomes":{"unsupported":8},
            }));
        }
    }
    let (claims, controls) = progress();
    let certs = json!({"events":"safety","progress":"service"});
    json!({
        "whole_driver":"unproved","async_clean_replay":full,"builds":builds,"projects":projects,"scalar":scalar_selection(full),
        "progress":claims,"progress_controls":controls,"handoff":handoff(),
        "stream":{"profile":"dev","outcome":"conditional","symbols":23,"paths":137,"premises":["lock"],
            "handoff":{"service":"fair"},"fairness":{"delivery":1,"scheduler":1},"certificates":certs},
        "linkage":{"entry":"_start","exchange":"proof","session":"unproved","premises":{"peer":"reply"},
            "outcome":"conditional","upstream":certs,"obligations":["entry","providers","allocation","runtime","request"]}
    })
}

fn reject(change: impl Fn(&mut Value), reason: &str) {
    for full in [false, true] {
        let mut s = selected(full);
        change(&mut s);
        let error = validate(&s, full).expect_err("accepted an altered selection");
        assert!(error.contains(reason), "{error}");
    }
}

fn case<'a>(s: &'a mut Value, name: &str) -> &'a mut Value {
    s["scalar"]["cases"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|c| c["name"] == name)
        .unwrap()
}

#[test]
fn workers_select_exactly_the_reviewed_proof_projects() {
    let mut expected: Value =
        serde_json::from_str(include_str!("fixtures/selection/projects.json")).unwrap();
    assert_eq!(required_projects(false), expected);
    expected["public-all/model"] = json!("safety-model");
    assert_eq!(required_projects(true), expected);
}

#[test]
fn source_and_full_require_distinct_scopes() {
    for full in [false, true] {
        let mut s = selected(full);
        validate(&s, full).unwrap();
        assert!(validate(&s, !full).is_err());
        s["scalar"]["cases"].as_array_mut().unwrap().reverse();
        validate(&s, full).unwrap();
    }
    reject(|s| s["whole_driver"] = json!("proved"), "whole-driver");
    reject(|s| s["builds"][1]["id"] = json!("dev"), "inventory");
    reject(
        |s| s["builds"][0]["annotations"]["pending"] = json!(3),
        "compiler",
    );
    reject(|s| s["builds"][0]["aliases"] = json!(u64::MAX), "overflow");
    reject(
        |s| s["builds"][0]["outcomes"] = json!({"done":8}),
        "outcome",
    );
    reject(
        |s| s["projects"]["writer/progress"]["kind"] = json!("safety-model"),
        "proof project",
    );
    reject(
        |s| s["projects"]["source-object/release"]["linkage"] = json!("checked"),
        "object transfer",
    );
    reject(
        |s| s["stream"]["fairness"] = json!({"delivery":1}),
        "stream",
    );
    reject(
        |s| s["linkage"]["upstream"]["progress"] = json!("other"),
        "Session",
    );
    reject(|s| s["linkage"]["session"] = json!("proved"), "Session");
}

#[test]
fn scalar_totals_cannot_authorize_missing_cases_or_relabelled_witnesses() {
    for row in scalar_selection(false)["cases"].as_array().unwrap() {
        let name = row["name"].as_str().unwrap();
        reject(
            |s| {
                let outcome = case(s, name)["outcome"].as_str().unwrap().to_owned();
                let count = &mut s["scalar"]["outcomes"][&outcome];
                *count = json!(count.as_u64().unwrap() - 1);
                s["scalar"]["cases"]
                    .as_array_mut()
                    .unwrap()
                    .retain(|c| c["name"] != name);
            },
            "missing scalar",
        );
    }
    reject(
        |s| *case(s, "wrong_port") = case(s, "wrong_bias").clone(),
        "duplicate scalar",
    );
    reject(
        |s| case(s, "wrong_bias")["witness"] = json!([false]),
        "witness",
    );
    reject(
        |s| case(s, "narrow_product")["witness"] = json!([1u64 << 63, 1]),
        "witness",
    );
    reject(
        |s| case(s, "token-bias")["ordinary_build_match"] = json!(false),
        "contract",
    );
    reject(
        |s| case(s, "token-bias")["role"] = json!("unknown"),
        "contract",
    );
    reject(
        |s| case(s, "wrong_bias")["target_id"] = case(s, "wrong_port")["target_id"].clone(),
        "receipt",
    );
    reject(
        |s| {
            case(s, "word-round-trip")
                .as_object_mut()
                .unwrap()
                .remove("witness");
        },
        "witness",
    );
    reject(
        |s| case(s, "raw-bytes")["mir"] = json!("unsupported"),
        "contract",
    );
    reject(
        |s| case(s, "raw-bytes")["assumptions"] = json!(["valid"]),
        "contract",
    );
    reject(
        |s| s["scalar"]["outcomes"]["unsupported"] = json!(false),
        "outcomes",
    );
}

#[test]
fn exact_claims_declarations_and_progress_controls_are_mandatory() {
    reject(
        |s| s["progress"]["async/response"] = s["progress"]["async/repoll"].clone(),
        "conditional",
    );
    reject(
        |s| s["progress"]["async/capacity"]["theorem"] = json!("transfer.conclusion1"),
        "conditional",
    );
    reject(
        |s| s["progress"]["completion/cold"]["entries"] = json!([]),
        "entries",
    );
    reject(
        |s| s["progress"]["completion/direct"]["premises"]["reply"]["owner"] = json!("library"),
        "conditional",
    );
    reject(
        |s| {
            s["progress"]["async/timeout"]["premises"]["reservation.protocol"]["statement"] =
                json!("none")
        },
        "conditional",
    );
    reject(
        |s| s["progress"]["async/repoll"]["omitted"]["delivery"]["status"] = json!("proved"),
        "control cycle",
    );
    reject(
        |s| s["progress_controls"]["completion"]["stall-direct"]["cycle"][1][2] = json!("open"),
        "cycle",
    );
    reject(
        |s| s["progress_controls"]["completion"]["blocked-keyspace"] = json!(""),
        "completion controls",
    );
    reject(
        |s| s["progress_controls"]["async"][1] = s["progress_controls"]["async"][0].clone(),
        "async control",
    );
    reject(
        |s| s["progress_controls"]["untimed"]["premises"]["repoll.scheduler"] = Value::Null,
        "untimed",
    );
    reject(
        |s| s["progress_controls"]["untimed"]["omitted"]["network"]["justice"] = json!([]),
        "cycle",
    );
}

#[test]
fn conditional_handoffs_do_not_substitute_for_one_another() {
    reject(
        |s| s["handoff"]["properties"]["drain"]["receipt"] = json!("handoff"),
        "reused safety",
    );
    reject(
        |s| s["handoff"]["properties"]["resume"]["premises"] = json!("anything"),
        "handoff law",
    );
    reject(
        |s| s["handoff"]["properties"]["replacement"]["receipt"] = json!("other"),
        "handoff law",
    );
    reject(
        |s| s["handoff"]["rejected_scalars"]["without_token-bias"] = json!(true),
        "handoff operations",
    );
    reject(
        |s| s["handoff"]["dependencies"]["paging"] = Value::Null,
        "handoff evidence",
    );
    reject(
        |s| s["handoff"]["full_rust_refinement"] = json!("proved"),
        "handoff selection",
    );
}

#[test]
fn nested_replay_carries_every_service_and_synchronous_segment() {
    let p = request_premises();
    assert_eq!(p.as_object().unwrap().len(), 24);
    assert_eq!(p["entry/synchronous"], p["3.ready/synchronous"]);
    assert_eq!(p["entry/synchronous"]["owner"], "library");
    assert_eq!(p["poll3/response/finite-work"]["owner"], "environment");
    assert_eq!(
        p["poll3/capacity/delivery"]["statement"],
        "Tokio delivers the reservation or closure wake to this waiter."
    );
    let mut examples = omissions(&json!(["acquisition", "delivery", "scheduler"]));
    let services = ["delivery", "acquisition", "scheduler"];
    validate_omissions("send_request", &examples, &services).unwrap();
    examples["delivery"]["cycle"] = json!([["x", "wait"]]);
    assert!(validate_omissions("send_request", &examples, &services).is_err());
}
