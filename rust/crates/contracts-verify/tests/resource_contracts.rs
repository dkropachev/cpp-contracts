//! Actual C++ object programs, independently compiled for every test.
use contracts_schema::expectations::{Implementation, Method};
use contracts_verify::expectations::{CompilationInputs, ReceiverCampaign, ScalarError};
use serde_json::{json, Value};
use std::{fs, path::Path};

const SOURCE: &str = r#"#include <optional>
#include <utility>
struct Bell { bool sounded = false; void ring() noexcept {sounded=true;} Bell* status() noexcept {return this;} };
struct Depot {
  unsigned long units = 0;
  std::optional<Bell> bell;
  Depot() noexcept {}
  bool reserve() noexcept { if (bell) return false; ++units; return true; }
  Bell *finish() noexcept { bell = std::make_optional(Bell()); if (!units) bell->ring(); return bell->status(); }
  void consume() noexcept { --units; if (!units && bell) bell->ring(); }
  struct Pass {
    Depot *depot;
    Pass(Depot& store) : depot(&store) { ++depot->units; }
    Pass(const Pass& old) noexcept : depot(old.depot) { if (depot) ++depot->units; }
    Pass(Pass&& old) noexcept : depot(std::exchange(old.depot, nullptr)) {}
    void cancel() noexcept { if (depot) { --depot->units; if (!depot->units && depot->bell) { depot->bell->ring(); } if (std::exchange(depot,nullptr)) { } } }
  };
};
"#;

fn fixture(root: &Path) -> (Implementation, Value, Method, Method) {
    fs::write(root.join("source.cc"), SOURCE).unwrap();
    let mut sidecar = String::new();
    let mut bind = |name: &str, scope: &str, symbol: &str, signature: &str, pattern: &str| {
        let start = SOURCE.find(pattern).unwrap();
        let pos = start + pattern.find(name).unwrap();
        let line = SOURCE[..pos].lines().count();
        let col = pos - SOURCE[..pos].rfind('\n').unwrap();
        let target_id = format!("clang:{symbol}");
        let data = json!({"canonical_signature":signature,"id":target_id,"owner":{"column":col,"file":"source.cc","line":line,"offset":pos},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]});
        sidecar.push_str(&format!("//@ target {scope}::{name}()\n//@ bind {data}\n//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies units\nvoid c_{symbol}() noexcept;\n\n"));
        Method {
            target_id,
            signature: signature.into(),
            symbol: symbol.into(),
        }
    };
    let init = bind(
        "Depot",
        "Depot",
        "_ZN5DepotC1Ev",
        "void () noexcept",
        "Depot() noexcept",
    );
    let manual = bind(
        "reserve",
        "Depot",
        "_ZN5Depot7reserveEv",
        "bool () noexcept",
        "bool reserve",
    );
    let acquire = bind(
        "Pass",
        "Depot::Pass",
        "_ZN5Depot4PassC1ERS_",
        "void (Depot &)",
        "Pass(Depot&",
    );
    let seal = bind(
        "finish",
        "Depot",
        "_ZN5Depot6finishEv",
        "Bell *() noexcept",
        "Bell *finish",
    );
    let consume = bind(
        "consume",
        "Depot",
        "_ZN5Depot7consumeEv",
        "void () noexcept",
        "void consume",
    );
    let copy = bind(
        "Pass",
        "Depot::Pass",
        "_ZN5Depot4PassC1ERKS0_",
        "void (const Pass &) noexcept",
        "Pass(const Pass&",
    );
    let cancel = bind(
        "cancel",
        "Depot::Pass",
        "_ZN5Depot4Pass6cancelEv",
        "void () noexcept",
        "void cancel",
    );
    fs::write(root.join("source.cc.contracts.hpp"), &sidecar).unwrap();
    let model = json!({
        "resource":"Depot","owner":"Depot::Pass","pointer":"Depot::Pass::depot",
        "counter":"Depot::units","status":"Depot::bell","value_type":"Bell",
        "signal":"ring","observe":"status","exception_factory":"unused","observers":{},
        "premises":["Serial access and successful signaling on an engaged bell."],
        "sidecar_sha256":contracts_schema::sha256_bytes(sidecar.as_bytes()),
        "initialize":init,"manual":manual,"acquire":acquire,"seal":seal,
        "operations":{"cancel":{"role":"release","method":cancel,"requires":"!live || count > 0",
        "ensures":"!next_live && (live || next_count == count) && (!live || next_count + 1 == count)"}}
    });
    let binding = Implementation {
        source: "source.cc".into(),
        sidecar: "source.cc.contracts.hpp".into(),
        record: "Depot".into(),
        resource_model: Some("object.json".into()),
        methods: [("cancel".into(), cancel)].into(),
    };
    (binding, model, copy, consume)
}

fn check(
    root: &Path,
    binding: &Implementation,
    model: &Value,
    campaign: Option<ReceiverCampaign>,
) -> Result<Value, ScalarError> {
    fs::write(root.join("object.json"), model.to_string()).unwrap();
    let e=serde_json::from_value(json!({
        "id":"cancel","behavior":"Return an outstanding unit exactly once.",
        "profiles":["dev"],"assumptions":[],"exclusions":[],"evidence":["object.json"],
        "require_executable":false,"trigger":"live && count > 0","property":"!next_live && next_count == count - 1",
        "binding":{"kind":"transition","variables":{"live":"bool","next_live":"bool","count":"integer","next_count":"integer"},
        "operations":["cancel"],"fairness":[],"implementation":binding}
    })).unwrap();
    let mut inputs = CompilationInputs::default();
    let flags = ["-std=c++20".to_owned()];
    let mut record = inputs.record_methods(root, binding, "dev", &flags, None)?;
    let result = record.assess_receiver(&mut inputs, root, &e, "dev", &flags, campaign)?;
    inputs.verify_live()?;
    Ok(result.receipt)
}

#[test]
fn resource_observations_require_live_updates_and_sufficient_contracts() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (binding, mut model, _, _) = fixture(root);
    let original = model.clone();
    model["operations"]["cancel"]["ensures"] = json!("!next_live");
    let result = check(root, &binding, &model, None).unwrap();
    assert!(
        result["safety"]["gaps"].to_string().contains("implication"),
        "{}",
        result["safety"]["gaps"]
    );
    fs::write(
        root.join("source.cc"),
        SOURCE.replace("--depot->units;", "(void)0;"),
    )
    .unwrap();
    let result = check(root, &binding, &original, None).unwrap();
    assert!(result["safety"]["gaps"]
        .to_string()
        .contains("preservation"));
    fs::write(
        root.join("source.cc"),
        SOURCE.replace("++depot->units;", "(void)0;       "),
    )
    .unwrap();
    let result = check(root, &binding, &original, None).unwrap();
    assert!(result["safety"]["gaps"].to_string().contains("reachable"));
    for (from, to, gap) in [
        (": depot(&store)", "               ", "uninitialized field"),
        ("  };\n};", "  }; int extra;\n};", "unmodeled subobject"),
    ] {
        let changed = SOURCE.replace(from, to);
        assert_eq!(changed.find("void cancel"), SOURCE.find("void cancel"));
        fs::write(root.join("source.cc"), changed).unwrap();
        let result = check(root, &binding, &original, None).unwrap();
        assert!(
            result["safety"]["gaps"].to_string().contains(gap),
            "{}",
            result["safety"]["gaps"]
        );
    }
    fs::write(root.join("source.cc"), SOURCE).unwrap();
    model["sidecar_sha256"] = json!("0".repeat(64));
    assert!(matches!(
        check(root, &binding, &model, None),
        Err(ScalarError::Unsupported(_))
    ));
}

#[test]
fn release_covers_the_full_unsigned_range_and_mutants_need_a_checked_prefix() {
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (binding, model, _, _) = fixture(root);
    let result = check(root, &binding, &model, Some(ReceiverCampaign::Diagnostics)).unwrap();
    let safety = &result["safety"];
    assert_eq!(safety["passed"], true, "{}", safety["gaps"]);
    assert!(safety["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|step| step["input"]["hi"] == u64::MAX));
    assert_eq!(
        safety["kernel"]["indices"].as_array().unwrap().len(),
        safety["conditions"].as_array().unwrap().len()
    );
    let lost = result["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["operator"] == "delete-update")
        .unwrap();
    assert_eq!(lost["outcome"], "detected", "{}", lost["reason"]);
    let r = &lost["evidence"]["result"];
    let step = &r["steps"][r["violation"].as_u64().unwrap() as usize];
    assert_eq!(step["prefix"]["delta"], 1);
    assert_eq!(step["execution"]["delta"], 0);
    let pool = &result["mutation_proof"];
    let edits = result["mutations"].as_array().unwrap();
    use contracts_verify::expectations::validate_resource_campaign;
    validate_resource_campaign(edits, pool).unwrap();
    assert!(validate_resource_campaign(edits, &Value::Null).is_err());
    for path in [
        "/observations_sha256",
        "/conditions/0/vc/goal",
        "/kernel/indices/0",
        "/kernel/batches/0/fingerprint",
        "/kernel/batches/0/receipt/receipt_sha256",
    ] {
        let mut changed = pool.clone();
        *changed.pointer_mut(path).unwrap() = Value::Null;
        assert!(
            validate_resource_campaign(edits, &changed).is_err(),
            "{path}"
        );
    }
    // Rehashing altered observations alone must not rebind the kernel receipts.
    let mut changed = edits.clone();
    changed[0]["id"] = json!("0".repeat(64));
    let mut rebound = pool.clone();
    rebound["observations_sha256"] =
        json!(contracts_schema::canonical_json_sha256(&changed).unwrap());
    assert!(validate_resource_campaign(&changed, &rebound).is_err());
    for obs in result["mutations"].as_array().unwrap() {
        let row = &obs["evidence"]["result"];
        if let Some(indices) = row["kernel_conditions"].as_array() {
            assert_eq!(row["paths"].as_array().unwrap().len(), indices.len());
            assert_eq!(row["conditions_sha256"].as_str().unwrap().len(), 64);
            assert!(indices
                .iter()
                .all(|idx| idx.as_u64().unwrap()
                    < pool["conditions"].as_array().unwrap().len() as u64));
        }
    }
    let idx = r["kernel_conditions"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
        .as_u64()
        .unwrap() as usize;
    assert!(pool["conditions"][idx]["vc"]["description"]
        .as_str()
        .unwrap()
        .ends_with(" violated"));
    assert_eq!(
        pool["observations_sha256"],
        contracts_schema::canonical_json_sha256(&result["mutations"]).unwrap()
    );
    assert_eq!(
        pool["kernel"]["batches"][0]["receipt"]["dual_kernel"]["terminal_passed"],
        true
    );
    assert_eq!(fs::read_to_string(root.join("source.cc")).unwrap(), SOURCE);
}

#[test]
fn response_requires_both_services_and_all_closed_steps() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (mut binding, mut model, copy, _) = fixture(root);
    model["copy"] = json!(copy);
    let cancel = &mut model["operations"]["cancel"];
    cancel["ensures"] = json!(format!(
        "{} && next_closed == closed && ready == (next_closed && next_count == 0)",
        cancel["ensures"].as_str().unwrap()
    ));
    for (name, key, role, requires, ensures) in [
        ("seal","seal","seal","!closed","next_closed && next_count == count && ready == (count == 0)"),
        ("reserve","manual","attempt","closed || count < 18446744073709551615","next_closed == closed && (!closed || next_count == count) && ready == (next_closed && next_count == 0)"),
        ("retain","copy","retain","!live || count < 18446744073709551615","next_closed == closed && ready == (next_closed && next_count == 0)"),
    ] {
        let method=model[key].clone();
        binding.methods.insert(name.into(),serde_json::from_value(method.clone()).unwrap());
        model["operations"][name]=json!({"role":role,"method":method,"requires":requires,"ensures":ensures});
    }
    model.as_object_mut().unwrap().remove("copy");
    model["response"] = json!({"finite_copies":"finite","matching_release":"service",
        "eventual":"done","protocol":"jobs.json","claim":"finish"});
    fs::write(root.join("object.json"), model.to_string()).unwrap();
    let spec = json!({
        "name":"service after last arrival","states":["open","waiting","done"],
        "initial":0,"terminal":[2],
        "transitions":[{"from":0,"event":"retain","to":0},{"from":0,"event":"last","to":1},
            {"from":1,"event":"idle","to":1},{"from":1,"event":"cancel","to":2}],
        "services":[
            {"name":"finite","events":["last"],"provider":{"kind":"environment","assumption":"Only finitely many more copies."}},
            {"name":"service","events":["cancel"],"provider":{"kind":"environment","assumption":"Each ticket is eventually returned."}}],
        "claims":[{"kind":"response","name":"finish","trigger":[0],"target":[2],"services":["finite","service"]}]
    });
    fs::write(root.join("jobs.json"), spec.to_string()).unwrap();
    let flags = ["-std=c++20".to_owned()];
    let mut inputs = CompilationInputs::default();
    let mut record = inputs
        .record_methods(root, &binding, "dev", &flags, None)
        .unwrap();
    let mut prove = |fairness: &[&str], binding: &Implementation| {
        let e=serde_json::from_value(json!({
            "id":"completion","behavior":"Outstanding units eventually reach zero after sealing.",
            "profiles":["dev"],"assumptions":["count >= 0"],"exclusions":[],"evidence":["object.json","jobs.json"],
            "require_executable":false,"trigger":"closed","property":"done",
            "binding":{"kind":"transition","variables":{"count":"integer","closed":"bool","done":"bool","finite":"bool","service":"bool"},
            "operations":binding.methods.keys().collect::<Vec<_>>(),"fairness":fairness,"implementation":binding}
        })).unwrap();
        record.assess_receiver(
            &mut inputs,
            root,
            &e,
            "dev",
            &flags,
            Some(ReceiverCampaign::Diagnostics),
        )
    };
    for single in [["finite"], ["service"]] {
        assert!(matches!(
            prove(&single, &binding),
            Err(ScalarError::Unsupported(_))
        ));
    }
    let both = ["finite", "service"];
    let mut incomplete = binding.clone();
    incomplete.methods.remove("reserve");
    assert!(matches!(
        prove(&both, &incomplete),
        Err(ScalarError::Unsupported(_))
    ));
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let receipt = prove(&both, &binding).unwrap().receipt;
    let safety = &receipt["safety"];
    assert_eq!(safety["passed"], true, "{}", safety["gaps"]);
    let proof = &receipt["progress"];
    assert_eq!(
        proof["steps"].as_object().unwrap().len(),
        binding.methods.len()
    );
    assert_eq!(
        proof["kernel"]["dual_kernel"]["shown_theorems"],
        json!(["progress.segment", "progress.bound", "progress.response"])
    );
    assert_eq!(proof["kernel"]["dual_kernel"]["axioms_none_count"], 3);
    let sites = receipt["mutations"].as_array().unwrap();
    let suppressed = sites
        .iter()
        .find(|s| s["operation"] == "seal" && s["operator"] == "suppress-branch")
        .unwrap();
    assert_eq!(
        suppressed["outcome"], "detected",
        "{}",
        suppressed["reason"]
    );
    let lasso = &suppressed["evidence"]["result"]["progress_counterexample"];
    assert_eq!(lasso["cycle"], "idle");
    assert_eq!(
        lasso["kernel"]["dual_kernel"]["shown_theorems"],
        json!(["progress.stalled"])
    );
    // Signaling early does not by itself violate eventual signaling.
    assert!(sites.iter().any(|s| s["operation"] == "seal"
        && s["operator"] == "remove-guard"
        && s["outcome"] != "detected"));
    inputs.verify_live().unwrap();
}

#[test]
fn a_completed_value_cannot_reopen_the_resource() {
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (mut binding, mut model, _, consume) = fixture(root);
    model["operations"] = json!({"consume":{"role":"decrement","method":consume,
        "requires":"count > 0",
        "ensures":"next_closed == closed && next_count == count - 1 && ready == (next_closed && next_count == 0)"}});
    binding.methods = [("consume".into(), consume)].into();
    fs::write(root.join("object.json"), model.to_string()).unwrap();
    let e=serde_json::from_value(json!({
        "id":"sealed","behavior":"Consuming a ticket keeps the store sealed.",
        "profiles":["dev"],"assumptions":[],"exclusions":[],"evidence":["object.json"],
        "require_executable":false,"trigger":"closed && count > 0","property":"next_closed",
        "binding":{"kind":"transition","variables":{"closed":"bool","next_closed":"bool","count":"integer"},
        "operations":["consume"],"fairness":[],"implementation":binding}
    })).unwrap();
    let flags = ["-std=c++20".to_owned()];
    let mut inputs = CompilationInputs::default();
    let mut record = inputs
        .record_methods(root, &binding, "dev", &flags, None)
        .unwrap();
    let result = record
        .assess_receiver(
            &mut inputs,
            root,
            &e,
            "dev",
            &flags,
            Some(ReceiverCampaign::Diagnostics),
        )
        .unwrap();
    let reset = result.receipt["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|site| site["operator"] == "clear-receiver")
        .unwrap();
    assert_eq!(reset["outcome"], "detected", "{}", reset["reason"]);
    let path = &reset["evidence"]["result"]["steps"][0];
    assert_eq!(path["input"]["lo"], 1);
    assert_eq!(path["prefix"]["closed"], true);
    assert_eq!(path["execution"]["closed"], false);
    assert_eq!(path["execution"]["ready"], true);
    inputs.verify_live().unwrap();
}
