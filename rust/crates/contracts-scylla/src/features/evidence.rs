//! Reconstruct the decoder section of a matrix receipt from retained evidence.
//! The engine still runs Cargo, the two kernels, the complete coverage evaluator
//! and independent probe replay. These checks bind their outputs to one checkout.

use super::{
    canonical_digest, check_claims, projection, selections, validate, Result, Value, DEFAULT,
    EXTENSIONS, PACKAGES, PROFILES, VINT, ZIG_ZAG,
};
use crate::io::{read, sha256 as file_hash};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::Path;

/// The production source contracts supplied to both profile captures.
pub fn laws() -> Value {
    json!({
        VINT: {
            "requires": "arg1 <= 8",
            "ensures": "result == if arg1 == 8 { 0 } else { (255u64 ^ (255u64 >> arg1)) << 8u32.wrapping_mul(arg1) }",
            "witness": [8],
        },
        ZIG_ZAG: {
            "ensures": "result == if arg1 % 2 == 0 { arg1 / 2 } else { 0 - arg1 / 2 - 1 }",
            "witness": [1u64 << 63],
        }
    })
}

pub(crate) fn check_inputs(driver: &Path, space: &Value) -> Result<()> {
    let mut inputs = BTreeMap::new();
    for name in ["Cargo.toml", "Cargo.lock"]
        .map(String::from)
        .into_iter()
        .chain(PACKAGES.map(|p| format!("{p}/Cargo.toml")))
    {
        inputs.insert(name.clone(), file_hash(&driver.join(name))?);
    }
    if space["inputs"] != json!(inputs)
        || space["packages"] != json!(PACKAGES)
        || space["unstable"] != json!(EXTENSIONS)
        || space["default_switch"] != json!([false, true])
        || space["implications"][DEFAULT] != json!([DEFAULT])
        || space["axes"]
            .as_array()
            .ok_or("missing feature axes")?
            .iter()
            .filter(|axis| axis.as_str().is_some_and(|s| s.ends_with("/default")))
            .count()
            != 1
    {
        return Err("changed Cargo inputs or default feature spellings".into());
    }
    Ok(())
}

fn remaining(mut gate: Value, revision: &str) -> Result<Value> {
    let digest = gate
        .as_object_mut()
        .and_then(|report| report.remove("report_sha256"))
        .ok_or("missing coverage digest")?;
    if digest != canonical_digest(&gate)? {
        return Err("changed coverage report".into());
    }
    if gate["kind"] != "complete-coverage-gate-report"
        || gate["status"] != "incomplete"
        || gate["source_revision"] != revision
        || gate["source_dirty"] != false
        || gate["overall_verdict"] != "unproved"
        || gate["scope"]["whole_project_complete"] != false
        || gate["clean_incremental_equivalence"]["required"] != true
    {
        return Err("stale coverage assessment or promoted decoder evidence".into());
    }
    let mut counts = BTreeMap::new();
    for blocker in gate["blockers"]
        .as_array()
        .ok_or("missing coverage blockers")?
    {
        let code = blocker["code"]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or("missing blocker code")?;
        *counts.entry(code).or_insert(0usize) += 1;
    }
    if counts.is_empty() {
        return Err("selected decoder evidence cannot establish complete workspace replay".into());
    }
    Ok(json!(counts))
}

fn check_kernels(folder: &Path, report: &Value) -> Result<()> {
    let kernels = report["kernels"]
        .as_object()
        .filter(|m| m.len() == 2)
        .ok_or("missing decoder kernels")?;
    let theorem = report["theorem"]
        .as_str()
        .ok_or("missing decoder theorem")?;
    for name in ["new", "proved"] {
        let kernel = kernels.get(name).ok_or("missing decoder kernel")?;
        if kernel["status"] != "checked"
            || kernel["exit_code"] != 0
            || kernel["theorem"] != format!("{theorem}_{name}")
            || kernel["log_sha256"] != file_hash(&folder.join(format!("{name}.log")))?
        {
            return Err(format!("changed {name} kernel evidence"));
        }
    }
    Ok(())
}

struct Capture {
    manifest: Value,
    spec: Value,
    report: Value,
}

impl Capture {
    fn load(
        folder: &Path,
        summary: &Value,
        revision: &str,
        space: &Value,
        profile: &str,
        incremental: bool,
    ) -> Result<Self> {
        let manifest = read(&folder.join("manifest.json"))?;
        let spec = read(&folder.join("spec.json"))?;
        let report = read(&folder.join("report.json"))?;
        if manifest["source_dirty"] != false
            || manifest["source_revision"] != revision
            || manifest["cargo_inputs"] != space["inputs"]
            || manifest["incremental"] != incremental
            || manifest["profile"]["id"] != profile
            || manifest["profile"]["counts"] != summary["counts"]
            || summary["manifest"] != canonical_digest(&manifest)?
            || summary["manifest"] != spec["manifest"]
            || spec["profile"] != profile
            || spec["requested"] != laws()
            || spec["gaps"] != json!({})
            || summary["gaps"] != json!({})
            || report["binding"]["spec"] != canonical_digest(&spec)?
            || report["binding"]["refute"] != false
            || report["passed"] != true
            || report["status"] != "checked"
            || report["source_correspondence"] != "replayed"
            || summary["status"] != "checked"
            || summary["source_correspondence"] != "replayed"
            || summary["claims"] != report["claims"]
            || summary["theorem"] != report["theorem"]
            || !super::exact_laws(&report["claims"])
        {
            return Err(format!(
                "stale {profile} decoder manifest, spec or report in {}",
                folder.display()
            ));
        }
        check_kernels(folder, &report)?;
        Ok(Self {
            manifest,
            spec,
            report,
        })
    }

    fn check_request(&self, request: &Value) -> Result<()> {
        let except = &self.manifest["unexamined"]["features"]["except"];
        if except != &json!({"default_switch":request["defaults"],"requested":request["features"]})
        {
            return Err("feature request differs from the compiler manifest".into());
        }
        Ok(())
    }

    // Recompute the verifier's class identity after dropping only the Cargo
    // spelling and the two digests that depend on it. Move the large manifest.
    fn class_id(mut self, request: &Value) -> Result<String> {
        let command = self.manifest["profile"]["command"]
            .as_array_mut()
            .ok_or("missing Cargo command")?;
        let flags = request["features"]
            .as_array()
            .ok_or("missing Cargo features")?
            .iter()
            .map(|v| v.as_str().ok_or("invalid Cargo feature"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        if !flags.is_empty()
            && (command.pop() != Some(json!(flags.join(",")))
                || command.pop() != Some(json!("--features")))
        {
            return Err("different explicit Cargo features".into());
        }
        if request["defaults"] == false && command.pop() != Some(json!("--no-default-features")) {
            return Err("different Cargo defaults".into());
        }
        let packages = PACKAGES
            .into_iter()
            .flat_map(|name| [json!("-p"), json!(name)])
            .collect::<Vec<_>>();
        if !command.ends_with(&packages) {
            return Err("unexpected Cargo selection options".into());
        }
        self.manifest["unexamined"]["features"]
            .as_object_mut()
            .ok_or("missing feature domain")?
            .remove("except");
        self.spec
            .as_object_mut()
            .ok_or("missing decoder spec")?
            .remove("manifest");
        let mut binding = self.report["binding"].take();
        binding
            .as_object_mut()
            .ok_or("missing report binding")?
            .remove("spec");
        canonical_digest(&Value::Array(vec![
            self.manifest,
            self.spec,
            binding,
            self.report["premises"].take(),
        ]))
    }
}

fn profile_pair(pair: &Value, incremental: bool) -> Result<()> {
    if pair["kind"] != "rust-profile-pair"
        || pair["passed"] != true
        || pair["incremental"] != incremental
        || pair["whole_driver"] != "unproved"
        || pair["executable_preservation"] != "not-claimed"
        || pair["profiles"]
            .as_object()
            .is_none_or(|profiles| profiles.len() != PROFILES.len())
    {
        return Err("incomplete decoder profile pair".into());
    }
    Ok(())
}

fn default_replay(root: &Path, space: &Value, revision: &str) -> Result<Value> {
    let expected = json!({"contracts":laws(),"packages":PACKAGES,"features":[],"no_default_features":false,"refute":false});
    let mut cold = None;
    for stage in ["empty", "primed"] {
        let folder = root.join(stage);
        let inputs = read(&folder.join("inputs.json"))?;
        let replay = read(&folder.join("replay.json"))?;
        let pair = read(&folder.join("profiles/pair.json"))?;
        profile_pair(&pair, true)?;
        let evidence = &replay["evidence"];
        let equivalent = if stage == "empty" {
            Value::Null
        } else {
            json!(true)
        };
        if inputs["selection"] != expected
            || replay["kind"] != "rust-workspace-replay"
            || replay["cache"] != stage
            || replay["passed"] != true
            || replay["status"] != "conditional"
            || replay.get("equivalent") != Some(&equivalent)
            || replay["whole_driver"] != "unproved"
            || evidence["nodes"]["pair"]["digest"] != canonical_digest(&pair)?
        {
            return Err(format!("stale {stage} build or different selection"));
        }
        for profile in PROFILES {
            let summary = &pair["profiles"][profile];
            let capture = Capture::load(
                &folder.join("profiles").join(profile),
                summary,
                revision,
                space,
                profile,
                true,
            )?;
            capture.check_request(&json!({"defaults":true,"features":[]}))?;
            check_claims(profile, &capture.report, &evidence["claims"][profile])?;
            if summary["manifest"] != evidence["coverage"][profile]["manifest"] {
                return Err("changed default replay inventory".into());
            }
        }
        if let Some(previous) = cold {
            if &previous != evidence {
                return Err(
                    "cold and primed default inventories, claims or premises differ".into(),
                );
            }
            return Ok(evidence["claims"].clone());
        }
        cold = Some(replay["evidence"].clone());
    }
    Err("missing primed replay".into())
}

fn builds(
    root: &Path,
    revision: &str,
    partition: &Value,
    matrix: &Value,
    requests: &[Value],
) -> Result<Vec<Value>> {
    let mut builds = Vec::new();
    let members = matrix["members"]
        .as_object()
        .filter(|m| m.len() == requests.len())
        .ok_or("different feature selections")?;
    for request in requests {
        let key = canonical_digest(request)?;
        let folder = root.join("features").join(&key);
        let member = members.get(&key).ok_or("missing decoder request")?;
        let pair = read(&folder.join("pair.json"))?;
        profile_pair(&pair, false)?;
        if member["request"] != *request || member["pair"] != pair {
            return Err("feature profile pair differs from replay".into());
        }
        for profile in PROFILES {
            let summary = &pair["profiles"][profile];
            let capture = Capture::load(
                &folder.join(profile),
                summary,
                revision,
                &partition["space"],
                profile,
                false,
            )?;
            capture.check_request(request)?;
            projection::check(
                partition,
                profile,
                request,
                &capture.manifest["profile"]["unit_graph"],
            )?;
            let row = json!({
                "profile":profile, "request":request, "receipt":format!("features/{key}/{profile}/report.json"),
                "manifest":summary["manifest"], "inventory":summary["counts"], "claims":capture.report["claims"],
                "premises":capture.report["premises"], "outcome":"conditional", "class_id":member["classes"][profile]
            });
            if row["class_id"] != capture.class_id(request)? {
                return Err(format!("changed {profile} decoder class identity"));
            }
            builds.push(row);
        }
    }
    Ok(builds)
}

/// Build the decoder and coverage section of the matrix selection. The caller
/// attaches the independently validated live request replay before publishing.
pub fn summarize(driver: &Path, root: &Path, revision: &str) -> Result<Value> {
    let partition = read(&root.join("partition/partition.json"))?;
    let matrix = read(&root.join("features/matrix.json"))?;
    let space = &partition["space"];
    let requests = selections(driver, space)?;
    check_inputs(driver, space)?;
    if partition["kind"] != "rust-feature-partition"
        || partition["source_proofs"] != 0
        || partition["whole_driver"] != "unproved"
        || partition["executable_preservation"] != "not-claimed"
        || partition["profiles"]
            .as_object()
            .is_none_or(|profiles| profiles.len() != PROFILES.len())
        || partition != read(&root.join("partition-replay/partition.json"))?
    {
        return Err("feature partition differs from replay".into());
    }
    if matrix["kind"] != "rust-feature-matrix"
        || matrix["whole_driver"] != "unproved"
        || matrix["executable_preservation"] != "not-claimed"
        || matrix["selection_passed"] != true
        || matrix["all_requests_passed"] != false
        || &matrix["space"] != space
        || matrix["outcomes"]
            != json!({"dev":{"checked":requests.len()},"release":{"checked":requests.len()}})
        || matrix != read(&root.join("features-replay/matrix.json"))?
    {
        return Err("feature matrix differs from successful replay".into());
    }
    let mut probes = BTreeMap::new();
    for profile in PROFILES {
        probes.insert(
            profile,
            projection::probe_count(&partition["profiles"][profile], space)?,
        );
    }
    let remaining = remaining(read(&root.join("coverage-gate.json"))?, revision)?;
    let default = default_replay(root, space, revision)?;
    let builds = builds(root, revision, &partition, &matrix, &requests)?;
    let selection = json!({
        "space":space, "checked_classes":matrix["checked_classes"], "builds":builds,
        "unexamined_requests":matrix["unexamined_requests"], "probes":probes,
        "equivalent_default_decoders":true, "default":default, "remaining":remaining, "whole_driver":"unproved"
    });
    validate(driver, &selection)?;
    Ok(selection)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    #[ignore = "requires both default captures and the complete coverage gate"]
    fn retained_defaults_and_coverage() {
        let build = std::path::PathBuf::from(std::env::var_os("SCYLLA_REPLAY_BUILD").unwrap());
        let root = build.join("check");
        let receipt = read(&build.join("receipts/matrix.json")).unwrap();
        let revision = receipt["identity"]["driver"].as_str().unwrap();
        let partition = read(&root.join("partition/partition.json")).unwrap();
        for profile in PROFILES {
            assert_eq!(
                projection::probe_count(&partition["profiles"][profile], &partition["space"])
                    .unwrap(),
                1046
            );
        }
        let gate = read(&root.join("coverage-gate.json")).unwrap();
        let blockers = gate["blockers"].as_array().unwrap().len() as u64;
        let counts = remaining(gate, revision).unwrap();
        assert_eq!(
            counts
                .as_object()
                .unwrap()
                .values()
                .map(|value| value.as_u64().unwrap())
                .sum::<u64>(),
            blockers
        );
        let claims = default_replay(&root, &partition["space"], revision).unwrap();
        if receipt["passed"] == true {
            assert_eq!(receipt["selection"]["default"], claims);
            assert_eq!(receipt["selection"]["remaining"], counts);
        }
    }

    #[test]
    fn independent_kernel_logs_bind_both_theorems() {
        let folder = tempfile::tempdir().unwrap();
        let mut report = json!({"theorem":"exits.checked","kernels":{}});
        for name in ["new", "proved"] {
            let path = folder.path().join(format!("{name}.log"));
            fs::write(&path, name).unwrap();
            report["kernels"][name] = json!({
                "theorem":format!("exits.checked_{name}"),"status":"checked","exit_code":0,
                "log_sha256":file_hash(&path).unwrap()
            });
        }
        check_kernels(folder.path(), &report).unwrap();
        fs::write(folder.path().join("proved.log"), "new").unwrap();
        assert!(check_kernels(folder.path(), &report).is_err());
        report["kernels"].as_object_mut().unwrap().remove("proved");
        assert!(check_kernels(folder.path(), &report).is_err());
    }

    #[test]
    fn coverage_counts_are_rebuilt_and_must_stay_incomplete() {
        fn signed(mut report: Value) -> Value {
            report["report_sha256"] = json!(canonical_digest(&report).unwrap());
            report
        }
        let mut gate = json!({
            "kind":"complete-coverage-gate-report", "status":"incomplete", "overall_verdict":"unproved",
            "scope":{"whole_project_complete":false},"source_revision":"rev","source_dirty":false,
            "clean_incremental_equivalence":{"required":true},
            "blockers":[{"code":"helper"},{"code":"helper"},{"code":"closure"}]
        });
        assert_eq!(
            remaining(signed(gate.clone()), "rev").unwrap(),
            json!({"helper":2,"closure":1})
        );
        let mut changed = signed(gate.clone());
        changed["blockers"].as_array_mut().unwrap().pop();
        assert!(remaining(changed, "rev").is_err());
        assert!(remaining(signed(gate.clone()), "stale").is_err());
        gate["scope"]["whole_project_complete"] = json!(true);
        assert!(remaining(signed(gate.clone()), "rev").is_err());
        gate["scope"]["whole_project_complete"] = json!(false);
        gate["blockers"] = json!([]);
        assert!(remaining(signed(gate), "rev").is_err());
    }

    #[test]
    #[ignore = "requires the two profiles and all eight real decoder captures"]
    fn retained_decoder_captures() {
        let driver = std::path::PathBuf::from(std::env::var_os("SCYLLA_MATRIX_DRIVER").unwrap());
        let revision = std::env::var("SCYLLA_MATRIX_REVISION").unwrap();
        let root = driver.join("build/check");
        let partition = read(&root.join("partition/partition.json")).unwrap();
        let matrix = read(&root.join("features/matrix.json")).unwrap();
        let space = &partition["space"];
        let requests = selections(&driver, space).unwrap();
        check_inputs(&driver, space).unwrap();
        let default = default_replay(&root, space, &revision).unwrap();
        let builds = builds(&root, &revision, &partition, &matrix, &requests).unwrap();
        let receipt = json!({
            "space":space, "default":default, "builds":builds, "equivalent_default_decoders":true,
            "unexamined_requests":matrix["unexamined_requests"], "checked_classes":matrix["checked_classes"]
        });
        validate(&driver, &receipt).unwrap();
    }
}
