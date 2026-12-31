//! Evaluate expectation inputs from the live checkout and the integration service.
use contracts_schema::{expectations::*, read_regular_to_string, ProfileConfig};
use contracts_sidecar::expectations::{digest, inventory};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Inventory,
    Validate,
    Approvals,
    Prove,
    Mutate,
    Verify,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Assessment {
    pub adequacy: Adequacy,
    pub results: Vec<Value>,
    pub gaps: Vec<String>,
    pub conditional: bool,
    pub discovered: Vec<Value>,
}

pub fn baseline_path() -> Option<PathBuf> {
    std::env::var_os("CONTRACTS_EXPECTATION_BASELINE").map(PathBuf::from)
}

fn review_matches(
    root: &Path,
    repo: &str,
    e: &Expectation,
    approval: &Approval,
) -> Result<bool, String> {
    // Recheck the target PR and its effective review. Neither identity nor
    // approval is read from the proposed manifest.
    let api = |suffix: &str| -> Result<Value, String> {
        let out = Command::new("gh")
            .args([
                "api",
                "--hostname",
                "github.com",
                &format!("repos/{repo}/pulls/{}{suffix}", approval.pull_request),
            ])
            .output()
            .map_err(|err| err.to_string())?;
        if !out.status.success() {
            return Err("failed to fetch target PR review".into());
        }
        serde_json::from_slice(&out.stdout).map_err(|err| err.to_string())
    };
    let pr = api("")?;
    if pr["merged"] != true
        || pr["base"]["repo"]["full_name"] != repo
        || pr["head"]["sha"] != approval.reviewed_commit
        || pr["merge_commit_sha"] != approval.merge_commit
        || pr["user"]["login"] != approval.author
    {
        return Ok(false);
    }
    let mut effective = None;
    for page in 1.. {
        let reviews = api(&format!("/reviews?per_page=100&page={page}"))?;
        let entries = reviews.as_array().ok_or("invalid review response")?;
        for item in entries {
            if item["user"]["login"] == approval.reviewer
                && matches!(
                    item["state"].as_str(),
                    Some("APPROVED" | "CHANGES_REQUESTED" | "DISMISSED")
                )
            {
                effective = Some(item.clone());
            }
        }
        if entries.len() < 100 {
            break;
        }
    }
    let Some(review) = effective else {
        return Ok(false);
    };
    if review["id"] != approval.review_id {
        return Ok(false);
    }
    if review["state"] != "APPROVED"
        || review["user"]["type"] != "User"
        || review["user"]["login"] != approval.reviewer
        || review["commit_id"] != approval.reviewed_commit
    {
        return Ok(false);
    }
    let merged = Command::new("git")
        .current_dir(root)
        .args([
            "merge-base",
            "--is-ancestor",
            &approval.merge_commit,
            "HEAD",
        ])
        .status()
        .map_err(|err| err.to_string())?;
    if !merged.success() {
        return Ok(false);
    }
    for revision in [&approval.reviewed_commit, &approval.merge_commit] {
        let show = |file: &str| -> Result<Vec<u8>, String> {
            let out = Command::new("git")
                .current_dir(root)
                .args(["show", &format!("{revision}:{file}")])
                .output()
                .map_err(|err| err.to_string())?;
            if !out.status.success() {
                return Err(format!("missing reviewed object {file}"));
            }
            Ok(out.stdout)
        };
        let reviewed: Inventory =
            serde_json::from_slice(&show(MANIFEST)?).map_err(|err| err.to_string())?;
        if reviewed.repository != repo
            || reviewed
                .expectations
                .iter()
                .filter(|c| c.id == e.id)
                .collect::<Vec<_>>()
                != [e]
        {
            return Ok(false);
        }
        let config = String::from_utf8(show("contracts.toml")?).map_err(|e| e.to_string())?;
        let reviewed_config =
            contracts_schema::parse_config_str(&config).map_err(|e| e.to_string())?;
        let current = contracts_schema::load_config(&root.join("contracts.toml"))
            .map_err(|e| e.to_string())?;
        if e.profiles
            .iter()
            .any(|id| current.profiles.get(id) != reviewed_config.profiles.get(id))
        {
            return Ok(false);
        }
        for file in contracts_sidecar::expectations::review_files(e) {
            let live = contracts_schema::read_regular_bytes(&root.join(file))
                .map_err(|err| err.to_string())?;
            if show(file)? != live {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub fn assess(
    root: &Path,
    profiles: &BTreeMap<String, ProfileConfig>,
    baseline: Option<&Path>,
    stage: Stage,
) -> Result<Assessment, String> {
    let mut out = Assessment::default();
    if stage == Stage::Inventory {
        let config = contracts_schema::load_config(&root.join("contracts.toml"))
            .map_err(|e| e.to_string())?;
        out.discovered = contracts_sidecar::expectations::discover(root, &config.project)?;
    }
    let release = matches!(stage, Stage::Verify | Stage::Approvals);
    let policy = if release {
        match baseline {
            None => {
                out.gaps.push("missing trusted integration baseline".into());
                None
            }
            Some(path) => {
                if !path.is_absolute()
                    || path
                        .canonicalize()
                        .map_err(|err| err.to_string())?
                        .starts_with(root.canonicalize().map_err(|err| err.to_string())?)
                {
                    return Err(
                        "the integration baseline must be outside the target checkout".into(),
                    );
                }
                let text = read_regular_to_string(path).map_err(|err| err.to_string())?;
                let p: Integration = serde_json::from_str(&text).map_err(|err| err.to_string())?;
                out.adequacy.accepted = p.accepted.len();
                Some(p)
            }
        }
    } else {
        None
    };
    if !root
        .join(MANIFEST)
        .try_exists()
        .map_err(|err| err.to_string())?
    {
        out.gaps.push("missing expectation inventory".into());
        out.adequacy.stale_approvals = out.adequacy.accepted;
        return Ok(out);
    }
    let inv = inventory(root)?;
    for item in &mut out.discovered {
        let related = inv
            .expectations
            .iter()
            .filter(|e| {
                let Binding::Function {
                    source,
                    sidecar,
                    target_id,
                } = &e.binding
                else {
                    return false;
                };
                item["source"] == *source
                    && item["sidecar"] == *sidecar
                    && item["binding"]["id"] == *target_id
            })
            .map(|e| &e.id)
            .collect::<Vec<_>>();
        item["related_expectations"] = json!(related);
    }
    let m = &mut out.adequacy;
    m.candidates = inv.expectations.len();
    if stage != Stage::Inventory {
        let conflicts = contracts_sidecar::expectations::conflicting_transitions(&inv)?;
        m.conflicts = conflicts.len();
        out.gaps.extend(conflicts);
    }
    if let Some(p) = &policy {
        for id in p.accepted.keys() {
            if !inv.expectations.iter().any(|e| &e.id == id) {
                out.gaps.push(format!("unreviewed removal of {id}"));
                m.stale_approvals += 1;
            }
        }
    }
    for e in &inv.expectations {
        let hash = digest(root, &inv.repository, e)?;

        m.required_mutations += e.required_mutations.len();
        out.conditional |= !e.assumptions.is_empty() || !e.exclusions.is_empty();
        let mut approved = false;
        if let Some(p) = &policy {
            if p.approves(&inv.repository, &e.id, &hash) {
                approved = review_matches(root, &inv.repository, e, &p.accepted[&e.id])?;
            }
            if approved {
                m.independent_evidence += 1;
                m.approvals += 1
            } else if p.accepted.contains_key(&e.id) {
                m.stale_approvals += 1
            }
        }
        if release && !approved {
            out.gaps
                .push(format!("{} lacks current independent approval", e.id))
        }
        let mut receipts = BTreeMap::new();
        let mut valid = true;
        let mut detections = BTreeMap::new();
        let prove = matches!(stage, Stage::Verify | Stage::Prove | Stage::Mutate);
        if stage != Stage::Inventory {
            if let Binding::Transition { fairness, .. } = &e.binding {
                out.conditional |= !fairness.is_empty();
                match contracts_verify::expectations::transition_witnesses(e) {
                    Ok(witnesses) => {
                        m.satisfiable += 1;
                        m.non_vacuous += 1;
                        receipts.insert("specification", witnesses);
                    }
                    Err(reason) => {
                        valid = false;
                        out.gaps.push(format!("{} {reason}", e.id));
                    }
                }
            }
            for profile in &e.profiles {
                let Some(config) = profiles.get(profile) else {
                    out.gaps.push(format!("{} unknown profile {profile}", e.id));
                    valid = false;
                    continue;
                };
                if matches!(e.binding, Binding::Transition { .. }) {
                    if prove {
                        valid = false
                    }
                    continue;
                }
                if stage == Stage::Approvals {
                    continue;
                }
                let flags =
                    match contracts_verify::expectations::profile_flags(root, e, profile, config) {
                        Ok(flags) => flags,
                        Err(reason) => {
                            out.gaps.push(format!("{} {profile} {reason}", e.id));
                            valid = false;
                            continue;
                        }
                    };
                match contracts_verify::expectations::check(root, e, profile, &flags, prove) {
                    Ok(mut r) => {
                        if matches!(stage, Stage::Verify | Stage::Mutate) {
                            let mut mutations = vec![];
                            for path in &e.required_mutations {
                                match contracts_verify::expectations::mutate(
                                    root, e, profile, &flags, path,
                                ) {
                                    Ok(witness) => {
                                        *detections.entry(path).or_insert(0usize) += 1;
                                        mutations.push(witness);
                                    }
                                    Err(reason) => out
                                        .gaps
                                        .push(format!("{} {profile} {path}: {reason}", e.id)),
                                }
                            }
                            r["mutations"] = json!(mutations);
                        }
                        receipts.insert(profile.as_str(), r);
                    }
                    Err(reason) => {
                        out.gaps.push(format!("{} {profile} {reason}", e.id));
                        valid = false;
                    }
                }
            }
            if matches!(e.binding, Binding::Transition { .. }) && prove {
                out.gaps
                    .push(format!("{} unsupported transition correspondence", e.id));
            }
            if !valid {
                m.unsupported += 1
            }
            if valid && !receipts.is_empty() && matches!(e.binding, Binding::Function { .. }) {
                m.satisfiable += 1;
                m.non_vacuous += 1;
                if prove {
                    m.implication_proved += 1;
                    m.source_proved += 1;
                }
            }
            if stage == Stage::Verify && e.require_executable {
                out.gaps
                    .push(format!("{} missing executable preservation", e.id));
            }
            let detected = detections
                .values()
                .filter(|count| **count == e.profiles.len())
                .count();
            m.detected_mutations += detected;
            if matches!(stage, Stage::Verify | Stage::Mutate)
                && detected != e.required_mutations.len()
            {
                out.gaps
                    .push(format!("{} has outstanding behavioral mutations", e.id));
            }
        }
        let declared = e
            .profiles
            .iter()
            .map(|p| (p, profiles.get(p)))
            .collect::<BTreeMap<_, _>>();
        out.results.push(json!({"expectation":e,"configuration":declared,"review_digest":hash,"approved":approved,"profiles":receipts}));
    }
    Ok(out)
}
