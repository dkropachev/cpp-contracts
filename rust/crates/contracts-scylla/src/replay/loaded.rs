//! Keep each Cargo spelling and profile separate. The executable engine
//! captures a single build pair. Rust joins independently replayed builds
//! and checks their retained files before accepting an entry claim.
use super::{count, hash, object, string, Result, STAGES};
use crate::{canonical_digest, domain, io, runner};
use serde_json::{json, Map, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
    process::Command,
};

fn requests(space: &Value, extra: &[Value]) -> Result<Vec<Value>> {
    let axes = space["axes"].as_array().ok_or("missing stable axes")?;
    let mut result = vec![
        json!({"defaults":true,"features":[]}),
        json!({"defaults":true,"features":axes}),
    ];
    result.extend_from_slice(extra);
    let mut seen = BTreeSet::new();
    for request in &result {
        let flags = request["features"]
            .as_array()
            .ok_or("missing feature set")?;
        let sorted: BTreeSet<_> = flags.iter().map(string).collect::<Result<_>>()?;
        if object(request)?.len() != 2
            || !request["defaults"].is_boolean()
            || request["features"] != json!(sorted)
            || !flags.iter().all(|f| axes.contains(f))
            || !seen.insert(canonical_digest(request)?)
        {
            return Err("invalid or duplicate executable matrix request".into());
        }
    }
    Ok(result)
}

fn compare(cold: &Value, warm: &Value) -> Result<()> {
    let mut expected = cold["build"].clone();
    if !expected.is_object() || expected["cache"] != "empty" {
        return Err("missing cold build".into());
    }
    expected["cache"] = json!("primed");
    if warm["build"] != expected {
        return Err("changed incremental build inputs".into());
    }
    for key in [
        "checked",
        "outcomes",
        "roots",
        "instances",
        "linked_instances",
        "premises",
        "dynamic",
        "runtime_obligations",
        "executable",
    ] {
        if cold[key].is_null() || warm[key] != cold[key] {
            return Err(format!("different executable replay {key}"));
        }
    }
    Ok(())
}

fn check_cell(
    row: &Value,
    binding: &Value,
    request: &Value,
    profile: &str,
    target: &str,
) -> Result<()> {
    let build = &row["build"];
    let expected: Value =
        serde_json::from_str(include_str!("loaded.json")).expect("loaded entry boundary");
    if build["revision"] != string(&binding["driver"])?
        || build["verifier"] != string(&binding["verifier"])?
        || build["target"] != target
        || build["request"] != *request
        || row["request"] != *request
        || build["profile"] != profile
        || row["profile"] != profile
        || !["inventory", "specs", "workspace"]
            .iter()
            .all(|key| hash(&build[key]))
        || !["entries", "image", "link", "proof"]
            .iter()
            .all(|key| hash(&row[key]))
        || row["premises"] != expected["premises"]
        || row["runtime_obligations"] != expected["runtime_obligations"]
        || row["executable"] != "unproved"
        || row["outcomes"]["conditional"] != 1
        || row["checked"]["variants"] != json!((0..11).collect::<Vec<_>>())
        || !string(&row["checked"]["symbol"])?.contains("is_serial")
        || !hash(&row["checked"]["contract"])
    {
        return Err(format!(
            "missing or changed conditional entry for {profile}"
        ));
    }
    Ok(())
}

fn summarize(space: &Value, plan: &[Value], builds: &Value, binding: &Value) -> Result<Value> {
    let mut totals = BTreeMap::<String, u64>::new();
    let mut roots = 0u64;
    let mut agreement = Vec::new();
    if object(builds)?.len() != plan.len() || space["target"] != "x86_64-unknown-linux-gnu" {
        return Err("unexpected executable build count".into());
    }
    for request in plan {
        let label = canonical_digest(request)?;
        let pair = &builds[&label];
        let cells = |phase: &str| {
            pair[phase]["cells"]
                .as_array()
                .filter(|rows| rows.len() == 2)
                .ok_or("missing executable replay")
        };
        for (i, profile) in ["dev", "release"].iter().enumerate() {
            let cold = &cells("empty")?[i];
            let warm = &cells("primed")?[i];
            for cell in [cold, warm] {
                check_cell(cell, binding, request, profile, string(&space["target"])?)?;
            }
            compare(cold, warm)?;
            let mut sum = 0u64;
            for (name, n) in object(&cold["outcomes"])? {
                if !matches!(name.as_str(), "conditional" | "unsupported" | "unproved") {
                    return Err("promoted loaded outcome".into());
                }
                let n = count(n)?;
                sum = sum.checked_add(n).ok_or("loaded count overflow")?;
                let total = totals.entry(name.clone()).or_default();
                *total = total.checked_add(n).ok_or("loaded total overflow")?;
            }
            if cold["roots"] != sum {
                return Err("unaccounted executable roots".into());
            }
            roots = roots.checked_add(sum).ok_or("loaded roots overflow")?;
            agreement.push(
                json!({"profile":profile,"entry":"conditional","request":label,
                "same_image":cold["image"]==warm["image"]}),
            );
        }
    }
    let stable = count(&space["requests"])?
        .checked_mul(2)
        .ok_or("stable matrix overflow")?;
    let selected = agreement.len() as u64;
    let missing = stable
        .checked_sub(selected)
        .ok_or("invalid request count")?;
    Ok(
        json!({"stable_cells":stable, "selected_cells":selected, "missing_cells":missing,
        "roots":roots, "outcomes":totals, "excluded_targets":space["extensions"],
        "unstable":space["unstable"], "transferred":0, "whole_executable":"unproved",
        "complete":false, "agreement":agreement}),
    )
}

const PHASE_FILES: [&str; 3] = ["result.json", "specification.json", "coverage.json"];

// Every AnTT package, including each negative control, retains its inputs
// and elaboration log. Only the parent project produces a report.
fn add_package(paths: &mut Vec<String>, folder: &str, modules: &[&str]) {
    for name in ["antt-project.json", "antt.log", "src/Lib.antt"]
        .iter()
        .chain(modules)
    {
        paths.push(format!("{folder}/{name}"));
    }
}

fn profile_files(profile: &str) -> Vec<String> {
    let mut paths = vec![format!("{profile}.jsonl")];
    paths.extend(["client.rs", "link.json", "entries.json"].map(str::to_owned));
    for name in [
        "bindings.txt",
        "command.json",
        "libraries.txt",
        "link.map",
        "link.tar",
        "observations.txt",
        "session",
        "session.rs",
    ] {
        paths.push(format!("image/{name}"));
    }

    // Source transfers run the two kernels separately.
    for (dir, modules) in [
        (String::from("proof"), &["src/Scalar.antt"][..]),
        (format!("cleanup-{profile}"), &["src/Cleanup.antt"]),
        (format!("external-{profile}"), &["src/External.antt"]),
        (format!("origins-{profile}"), &[]),
        (
            format!("specializations-{profile}"),
            &["src/Specialization.antt"],
        ),
    ] {
        add_package(&mut paths, &dir, modules);
        for name in ["report.json", "spec.json", "new.log", "proved.log"] {
            paths.push(format!("{dir}/{name}"));
        }
    }
    paths.push(format!("external-{profile}/groups.json"));

    // Models retain one joint kernel log and a separate rejected package
    // for each theorem, including the imported callback module.
    for (name, modules, laws) in [
        (
            "callbacks",
            &["src/Callback.antt"][..],
            &["all_targets", "fallthrough", "forwarding", "timeout"][..],
        ),
        ("registration", &[], &["normal", "unwind"]),
        ("wake", &[], &["prior_close", "replacement", "taken"]),
    ] {
        let dir = format!("{name}{profile}");
        add_package(&mut paths, &dir, modules);
        paths.push(format!("{dir}/report.json"));
        for law in laws {
            paths.push(format!("{dir}/{law}.log"));
            add_package(&mut paths, &format!("{dir}/negative/{law}"), modules);
        }
    }
    paths
}

fn check_files(report: &Value, plan: &[Value]) -> Result<()> {
    let files = object(&report["files"])?;
    let mut unclaimed = files
        .iter()
        .map(|(k, v)| (k.as_str(), v))
        .collect::<BTreeMap<_, _>>();
    let mut require = |path: String| match unclaimed.remove(path.as_str()) {
        Some(value) if hash(value) => Ok(()),
        Some(_) => Err(format!("invalid executable file digest for {path}")),
        None => Err(format!("missing executable file {path}")),
    };
    let profiles = ["dev", "release"].map(|profile| (profile, profile_files(profile)));
    // Derive the paths from the requested builds, independently of the
    // contents of any other request, profile or cache phase.
    for request in plan {
        let label = canonical_digest(request)?;
        for phase in STAGES {
            let prefix = format!("{label}/{phase}");
            for name in PHASE_FILES {
                require(format!("{prefix}/{name}"))?;
            }
            let pair = &report["builds"][&label][phase];
            for (index, (profile, paths)) in profiles.iter().enumerate() {
                let folder = format!("{prefix}/{profile}");
                for path in paths {
                    require(format!("{folder}/{path}"))?;
                }
                let cell = &pair["cells"][index];
                let ledger = &cell["ledger"];
                let listing = format!("{profile}.jsonl");
                if ledger["id"] != *profile || ledger["listing"] != listing {
                    return Err(format!("wrong executable listing for {folder}"));
                }
                for (path, digest) in [
                    ("link.json", &cell["link"]),
                    ("entries.json", &cell["entries"]),
                    ("image/session", &cell["image"]),
                    (listing.as_str(), &ledger["sha256"]),
                ] {
                    if files.get(&format!("{folder}/{path}")) != Some(digest) {
                        return Err(format!("different {folder}/{path}"));
                    }
                }
            }
        }
    }
    if let Some((path, _)) = unclaimed.first_key_value() {
        return Err(format!("unexpected executable file {path}"));
    }
    Ok(())
}

/// The CI job always selects exactly the default and all-stable requests.
pub fn validate_loaded(report: &Value, binding: &Value) -> Result<()> {
    let plan = requests(&report["space"], &[])?;
    let expected = summarize(&report["space"], &plan, &report["builds"], binding)?;
    if report["requests"] != json!(plan)
        || report["revision"] != binding["driver"]
        || object(&expected)?.iter().any(|(k, v)| report[k] != *v)
    {
        return Err("incomplete executable matrix or promoted result".into());
    }
    check_files(report, &plan)
}

fn files(root: &Path, dir: &Path, out: &mut Map<String, Value>) -> Result<()> {
    if dir.is_symlink() {
        return Err(format!("symlink in executable evidence {}", dir.display()));
    }
    for entry in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.is_symlink() {
            return Err(format!("symlink in executable evidence {}", p.display()));
        }
        if p.is_dir() {
            files(root, &p, out)?;
        } else if p.is_file() {
            let relative = p.strip_prefix(root).map_err(|e| e.to_string())?;
            if relative.iter().any(|c| c == "proof-cache") {
                continue;
            }
            let name = relative.to_str().ok_or("non-UTF8 package path")?;
            out.insert(name.into(), json!(io::sha256(&p)?));
        } else {
            return Err(format!("invalid executable file {}", p.display()));
        }
    }
    Ok(())
}

fn retained(root: &Path, report: &Value, plan: &[Value]) -> Result<()> {
    let mut actual = Map::new();
    for request in plan {
        let label = canonical_digest(request)?;
        let base = root.join(&label);
        if base.is_symlink() {
            return Err("symlink in executable build".into());
        }
        for phase in STAGES {
            let dir = base.join(phase);
            files(root, &dir, &mut actual)?;
            if io::read(&dir.join("result.json"))? != report["builds"][&label][phase] {
                return Err(format!("changed {label}/{phase} results"));
            }
        }
    }
    if report["files"] != Value::Object(actual) {
        return Err("changed retained executable evidence".into());
    }
    Ok(())
}

pub fn reconstruct(root: &Path, binding: &Value) -> Result<Value> {
    let report = io::read(&root.join("matrix.json"))?;
    validate_loaded(&report, binding)?;
    retained(root, &report, &requests(&report["space"], &[])?)?;
    Ok(report)
}

pub fn run(driver: &Path, verifier: &Path, output: &Path, extra: &[Value]) -> Result<Value> {
    let binding = runner::binding(driver, verifier, "loaded")?;
    let space = domain::space(driver)?;
    let plan = requests(&space, extra)?;
    let dir = driver.join(output);
    let parent = dir.parent().ok_or("missing loaded parent directory")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let root = dir.canonicalize().map_err(|e| e.to_string())?;
    let mut builds = json!({});
    let mut manifest = Map::new();
    for request in &plan {
        let label = canonical_digest(request)?;
        for phase in STAGES {
            let path = root.join(&label).join(phase);
            println!("Replaying {phase} request {request}");
            let mut capture = || -> Result<Value> {
                let status = Command::new("python3")
                    .current_dir(driver)
                    .env("PYTHONPATH", verifier)
                    .env("PYTHONDONTWRITEBYTECODE", "1")
                    .env("SCYLLA_DRIVER", driver)
                    .env(
                        "CONTRACTS_SCYLLA",
                        env::current_exe().map_err(|e| e.to_string())?,
                    )
                    .arg("-u")
                    .arg(verifier.join("cpp_contracts/scylla/executable_matrix.py"))
                    .arg(&path)
                    .arg(request.to_string())
                    .status()
                    .map_err(|e| e.to_string())?;
                if !status.success() {
                    return Err(format!("executable capture failed with {status}"));
                }
                files(&root, &path, &mut manifest)?;
                io::read(&path.join("result.json"))
            };
            match capture() {
                Ok(row) => builds[&label][phase] = row,
                Err(e) => {
                    io::save(
                        &root.join("failure.json"),
                        &json!({"request":request,"cache":phase,"complete":false,"reason":e}),
                    )?;
                    return Err(e);
                }
            }
        }
    }
    if runner::binding(driver, verifier, "loaded")? != binding || domain::space(driver)? != space {
        return Err("workspace changed during executable replay".into());
    }
    let mut report = summarize(&space, &plan, &builds, &binding)?;
    report["revision"] = binding["driver"].clone();
    report["builds"] = builds;
    report["space"] = space;
    report["files"] = Value::Object(manifest);
    report["requests"] = json!(plan);
    check_files(&report, &plan)?;
    retained(&root, &report, &plan)?;
    io::save(&root.join("matrix.json"), &report)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_sorted_stable_requests_only() {
        let space = json!({"axes":["a","b"]});
        let extra = json!({"defaults":false,"features":["b"]});
        let plan = requests(&space, std::slice::from_ref(&extra)).unwrap();
        assert_eq!(plan.len(), 3);
        for bad in [
            json!({"features":[],"defaults":true}),
            json!({"features":["b","a"],"defaults":false}),
            json!({"features":["a","a"],"defaults":false}),
            json!({"features":["unstable"],"defaults":true}),
            json!({"features":["a"],"defaults":1}),
            json!({"features":["a"],"defaults":false,"target":"other"}),
            extra.clone(),
        ] {
            assert!(requests(&space, &[extra.clone(), bad]).is_err());
        }
    }

    #[test]
    fn standalone_requests_have_their_own_proof_files() {
        let extra = json!({"defaults":false,"features":["a"]});
        let plan = requests(&json!({"axes":["a","b"]}), std::slice::from_ref(&extra)).unwrap();
        let digest = "f".repeat(64);
        let mut report = json!({"files":{}, "builds":{}});
        for request in &plan {
            let label = canonical_digest(request).unwrap();
            for phase in STAGES {
                let prefix = format!("{label}/{phase}");
                for name in PHASE_FILES {
                    report["files"][format!("{prefix}/{name}")] = json!(digest);
                }
                let mut cells = Vec::new();
                for profile in ["dev", "release"] {
                    for name in profile_files(profile) {
                        report["files"][format!("{prefix}/{profile}/{name}")] = json!(digest);
                    }
                    cells.push(json!({"image":digest, "entries":digest, "link":digest,
                        "ledger":{"id":profile,"listing":format!("{profile}.jsonl"),"sha256":digest}}));
                }
                report["builds"][&label][phase] = json!({"cells":cells});
            }
        }
        check_files(&report, &plan).unwrap();
        let label = canonical_digest(&extra).unwrap();
        let path = format!("{label}/primed/release/external-release/groups.json");
        report["files"]
            .as_object_mut()
            .unwrap()
            .remove(&path)
            .unwrap();
        assert!(check_files(&report, &plan).unwrap_err().contains(&path));
    }

    #[test]
    fn changed_inputs_and_service_conditions_fail_replay() {
        let first = json!({"build":{"cache":"empty","inventory":"a"},
            "checked":{"symbol":"entry"},"outcomes":{"conditional":1},"roots":1,
            "instances":2,"linked_instances":1,"premises":["unwind"],"dynamic":["loader"],
            "runtime_obligations":{"runtime":"wake delivery"},"executable":"unproved"});
        let mut second = first.clone();
        second["build"]["cache"] = json!("primed");
        compare(&first, &second).unwrap();
        for key in [
            "/build/inventory",
            "/checked/symbol",
            "/runtime_obligations/runtime",
            "/premises",
            "/dynamic",
            "/linked_instances",
            "/executable",
        ] {
            let mut bad = second.clone();
            *bad.pointer_mut(key).unwrap() = json!("changed");
            assert!(compare(&first, &bad).is_err());
        }
    }

    #[test]
    fn manifest_rejects_unlisted_files_and_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let phase = root.join("empty");
        fs::create_dir(&phase).unwrap();
        fs::write(phase.join("unit"), b"proof").unwrap();
        let mut original = Map::new();
        files(root, &phase, &mut original).unwrap();
        assert_eq!(original.len(), 1);
        fs::write(phase.join("other"), b"extra").unwrap();
        let mut after = Map::new();
        files(root, &phase, &mut after).unwrap();
        assert_ne!(original, after);
        std::os::unix::fs::symlink("unit", phase.join("link")).unwrap();
        assert!(files(root, &phase, &mut after).is_err());
    }
}
