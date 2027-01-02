//! Evaluate expectation inputs from the live checkout and the integration service.
mod lifecycle;
pub use lifecycle::observe_pull;
pub(crate) mod rust_boolean;
use contracts_schema::{expectations::*, read_regular_to_string, ProfileConfig};
use contracts_sidecar::expectations::ReviewBindings;
use contracts_verify::expectations::{
    mutations::Outcome, ReceiverCampaign,
    CompilationInputs, ScalarError,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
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

// Scope the cache to one checkout, repository and assessment. Never reuse
// GitHub responses across assessments, since reviews can be dismissed.
#[derive(Default)]
struct ReviewCache {
    pulls: BTreeMap<u64, Pull>,
    revisions: BTreeMap<String, ReviewedRevision>,
    ancestors: BTreeMap<String, bool>,
    current: Option<BTreeMap<String, ProfileConfig>>,
    project: Option<toml::Table>,
}

struct Pull {
    metadata: Value,
    effective: BTreeMap<String, Value>,
}

impl Pull {
    fn fetch(repo: &str, number: u64) -> Result<Self, String> {
        let api = |suffix: &str| -> Result<Value, String> {
            let out = Command::new("gh")
                .args([
                    "api",
                    "--hostname",
                    "github.com",
                    &format!("repos/{repo}/pulls/{number}{suffix}"),
                ])
                .output()
                .map_err(|err| err.to_string())?;
            if !out.status.success() {
                return Err("failed to fetch target PR review".into());
            }
            serde_json::from_slice(&out.stdout).map_err(|err| err.to_string())
        };
        let metadata = api("")?;
        let mut effective = BTreeMap::new();
        for page in 1.. {
            let reviews = api(&format!("/reviews?per_page=100&page={page}"))?;
            let entries = reviews.as_array().ok_or("invalid review response")?;
            for item in entries {
                let Some(login) = item["user"]["login"].as_str() else {
                    continue;
                };
                if matches!(
                    item["state"].as_str(),
                    Some("APPROVED" | "CHANGES_REQUESTED" | "DISMISSED")
                ) {
                    effective.insert(login.to_owned(), item.clone());
                }
            }
            if entries.len() < 100 {
                break;
            }
        }
        Ok(Self {
            metadata,
            effective,
        })
    }

    fn matches(&self, repo: &str, approval: &Approval) -> bool {
        let pr = &self.metadata;
        let Some(review) = self.effective.get(&approval.reviewer) else {
            return false;
        };
        let (Some(author),Some(reviewer)) = (pr["user"]["id"].as_u64(), review["user"]["id"].as_u64()) else {
            return false;
        };
        author != 0 && reviewer != 0 && author != reviewer
            && pr["number"] == approval.pull_request
            && review["user"]["login"] == approval.reviewer
            && pr["merged"] == true
            && pr["base"]["repo"]["full_name"] == repo
            && pr["head"]["sha"] == approval.reviewed_commit
            && pr["merge_commit_sha"] == approval.merge_commit
            && pr["user"]["login"] == approval.author
            && review["id"] == approval.review_id
            && review["state"] == "APPROVED"
            && review["user"]["type"] == "User"
            && review["commit_id"] == approval.reviewed_commit
    }
}

struct ReviewedRevision {
    inventory: Inventory,
    profiles: BTreeMap<String, ProfileConfig>,
    files: BTreeMap<String, String>,
    sidecars: ReviewBindings,
    project: Option<toml::Table>,
}

fn show(root: &Path, revision: &str, file: &str) -> Result<Vec<u8>, String> {
    let out = Command::new("git")
        .current_dir(root)
        .args(["show", &format!("{revision}:{file}")])
        .output()
        .map_err(|err| err.to_string())?;
    if !out.status.success() {
        return Err(format!("missing reviewed object {file}"));
    }
    Ok(out.stdout)
}

const PROJECTS: [&str; 2] = ["contracts/cpp-project.toml", "cpp-project.toml"];

fn current_project(root: &Path) -> Result<Option<&'static str>, String> {
    for project in PROJECTS {
        if root
            .join(project)
            .try_exists()
            .map_err(|err| err.to_string())?
        {
            return Ok(Some(project));
        }
    }
    Ok(None)
}

fn project_flags(text: &str) -> Result<toml::Table, String> {
    let project: toml::Table = toml::from_str(text).map_err(|e| e.to_string())?;
    match project.get("profile_flags") {
        None => Ok(toml::Table::new()),
        Some(toml::Value::Table(flags)) => Ok(flags.clone()),
        _ => Err("invalid project profile_flags".into()),
    }
}

fn reviewed_flags(root: &Path, revision: &str) -> Result<Option<toml::Table>, String> {
    let listed = Command::new("git")
        .current_dir(root)
        .args(["ls-tree", "--name-only", revision, "--"])
        .args(PROJECTS)
        .output()
        .map_err(|err| err.to_string())?;
    if !listed.status.success() {
        return Err("failed to inspect reviewed project flags".into());
    }
    let names = String::from_utf8(listed.stdout).map_err(|err| err.to_string())?;
    let Some(project) = PROJECTS
        .into_iter()
        .find(|name| names.lines().any(|path| path == *name))
    else {
        return Ok(None);
    };
    let text = String::from_utf8(show(root, revision, project)?).map_err(|err| err.to_string())?;
    project_flags(&text).map(Some)
}

// Match the project compiler's declared mode, then its profile naming
// convention. A single-component profile defaults to development mode.
fn flag_files<'a>(
    flags: Option<&'a toml::Table>,
    profiles: &BTreeMap<String, ProfileConfig>,
    ids: &[String],
) -> BTreeSet<&'a str> {
    let mut files = BTreeSet::new();
    let Some(project) = flags else {
        return files;
    };
    if let Some(file) = project.get("common_file").and_then(toml::Value::as_str) {
        files.insert(file);
    }
    if let Some(modes) = project.get("mode_files").and_then(toml::Value::as_table) {
        for profile in ids {
            let mode = profiles
                .get(profile)
                .and_then(|config| config.mode.as_deref())
                .unwrap_or_else(|| profile.rsplit_once('-').map_or("dev", |(_, mode)| mode));
            if let Some(file) = modes.get(mode).and_then(toml::Value::as_str) {
                files.insert(file);
            }
        }
    }
    files
}

impl ReviewCache {
    fn matches(
        &mut self,
        root: &Path,
        repo: &str,
        e: &Expectation,
        approval: &Approval,
        live_binding: Option<&str>,
    ) -> Result<bool, String> {
        use std::collections::btree_map::Entry;
        let pull = match self.pulls.entry(approval.pull_request) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(Pull::fetch(repo, approval.pull_request)?),
        };
        if !pull.matches(repo, approval) {
            return Ok(false);
        }
        let merged = match self.ancestors.entry(approval.merge_commit.clone()) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let status = Command::new("git")
                    .current_dir(root)
                    .args([
                        "merge-base",
                        "--is-ancestor",
                        &approval.merge_commit,
                        "HEAD",
                    ])
                    .status()
                    .map_err(|err| err.to_string())?;
                if !matches!(status.code(), Some(0 | 1)) {
                    return Err("failed to verify target PR merge ancestry".into());
                }
                *entry.insert(status.success())
            }
        };
        if !merged {
            return Ok(false);
        }
        let current = self
            .current
            .as_ref()
            .ok_or("missing reviewed contracts.toml configuration")?;
        let extra_files = flag_files(self.project.as_ref(), current, &e.profiles);
        for revision in [&approval.reviewed_commit, &approval.merge_commit] {
            let reviewed = match self.revisions.entry(revision.clone()) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let inventory: Inventory =
                        serde_json::from_slice(&show(root, revision, MANIFEST)?)
                            .map_err(|err| err.to_string())?;
                    let config = String::from_utf8(show(root, revision, "contracts.toml")?)
                        .map_err(|e| e.to_string())?;
                    let profiles = contracts_schema::parse_config_str(&config)
                        .map_err(|e| e.to_string())?
                        .profiles;
                    entry.insert(ReviewedRevision {
                        inventory,
                        profiles,
                        files: BTreeMap::new(),
                        sidecars: ReviewBindings::default(),
                        project: reviewed_flags(root, revision)?,
                    })
                }
            };
            if reviewed.inventory.repository != repo
                || reviewed
                    .inventory
                    .expectations
                    .iter()
                    .filter(|c| c.id == e.id)
                    .collect::<Vec<_>>()
                    != [e]
                || e.profiles.iter().any(|id| {
                    !current.contains_key(id) || current.get(id) != reviewed.profiles.get(id)
                })
            {
                return Ok(false);
            }
            if reviewed.project != self.project {
                return Ok(false);
            }
            if matches!(e.binding, Binding::Function { .. }) {
                let identity = reviewed.sidecars.function_identity(e, |sidecar| {
                    String::from_utf8(show(root, revision, sidecar)?).map_err(|err| err.to_string())
                })?;
                if Some(identity.as_str()) != live_binding {
                    return Ok(false);
                }
            }
            for file in contracts_sidecar::expectations::review_files(e)
                .map(String::as_str)
                .chain(extra_files.iter().copied())
            {
                let digest = match reviewed.files.entry(file.to_owned()) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => {
                        entry.insert(contracts_schema::sha256_bytes(&show(root, revision, file)?))
                    }
                };
                let path = contracts_schema::strict_contained_path(root, file)
                    .map_err(|err| err.to_string())?;
                let live = contracts_schema::sha256_file(&path).map_err(|err| err.to_string())?;
                if *digest != live {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

pub fn assess(
    root: &Path,
    profiles: &BTreeMap<String, ProfileConfig>,
    baseline: Option<&Path>,
    stage: Stage,
) -> Result<Assessment, String> {
    if current_project(root)?.is_some() {
        return Err("resolve C++ project flags before assessing expectations".into());
    }
    assess_with_databases(
        root,
        profiles,
        baseline,
        stage,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
}

pub fn assess_with_databases(
    root: &Path,
    profiles: &BTreeMap<String, ProfileConfig>,
    baseline: Option<&Path>,
    stage: Stage,
    databases: &BTreeMap<String, PathBuf>,
    profile_overrides: &BTreeMap<String, Vec<String>>,
) -> Result<Assessment, String> {
    assess_inputs(
        root,
        profiles,
        baseline,
        stage,
        databases,
        profile_overrides,
        None,
    )
}

pub(crate) fn assess_inputs(
    root: &Path,
    profiles: &BTreeMap<String, ProfileConfig>,
    baseline: Option<&Path>,
    stage: Stage,
    databases: &BTreeMap<String, PathBuf>,
    profile_overrides: &BTreeMap<String, Vec<String>>,
    rust: Option<&rust_boolean::Units>,
) -> Result<Assessment, String> {
    let mut reviews = ReviewCache::default();
    let mut live = ReviewBindings::default();
    let mut inputs = CompilationInputs::default();
    let mut out = Assessment::default();
    let present = root
        .join(MANIFEST)
        .try_exists()
        .map_err(|err| err.to_string())?;
    let configured = root
        .join("contracts.toml")
        .try_exists()
        .map_err(|err| err.to_string())?;
    let mut required_tables = BTreeMap::new();
    if stage == Stage::Inventory || (present && configured) {
        let text = live.read_input(root, "contracts.toml")?;
        let config = contracts_schema::parse_config_str(&text).map_err(|e| e.to_string())?;
        if stage == Stage::Verify
            && rust.is_none()
            && config.project.language == contracts_schema::ProjectLanguage::Rust
        {
            out.gaps
                .push("missing live Rust library scope for expectation verification".into());
        }
        if profiles
            .iter()
            .any(|(id, cfg)| config.profiles.get(id) != Some(cfg))
        {
            return Err("effective profiles differ from live contracts.toml".into());
        }
        for id in config
            .profiles
            .keys()
            .filter(|id| !profiles.contains_key(*id))
        {
            out.gaps.push(format!("missing declared profile {id}"));
        }
        if stage == Stage::Inventory {
            out.discovered = contracts_sidecar::expectations::discover(root, &config.project)?;
            for item in &out.discovered {
                let path = item["sidecar"]
                    .as_str()
                    .ok_or("missing discovered sidecar path")?;
                let hash = item["sidecar_sha256"]
                    .as_str()
                    .ok_or("missing discovered sidecar digest")?;
                live.record(path, hash.to_owned())?;
            }
        }
        if matches!(stage, Stage::Mutate | Stage::Verify) {
            if let Some(policy) = config.rust_checks {
                required_tables = policy.expectations;
            }
        }
        reviews.current = Some(config.profiles);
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
                inputs.record(path, &contracts_schema::sha256_bytes(text.as_bytes()))?;
                let p: Integration = serde_json::from_str(&text).map_err(|err| err.to_string())?;
                out.adequacy.accepted = p.accepted.len();
                Some(p)
            }
        }
    } else {
        None
    };
    if !present {
        rust_boolean::discover(rust, &[], stage, &mut out);
        for lead in &mut out.discovered {
            lead["state"] = json!("discovered");
        }
        out.gaps.push("missing expectation inventory".into());
        out.adequacy.stale_approvals = out.adequacy.accepted;
        inputs.verify_live()?;
        live.verify_live(root)?;
        return Ok(out);
    }
    let inv = live.inventory(root)?;
    for id in required_tables.keys() {
        match inv.expectations.iter().find(|e| &e.id == id) {
            Some(e) if matches!(e.binding, Binding::RustBoolean { .. }) => {
                for profile in profiles.keys().filter(|p| !e.profiles.contains(p)) {
                    out.gaps.push(format!("{id} missing required Rust table for {profile}"));
                }
            }
            _ => out.gaps.push(format!("{id} missing required Rust predicate")),
        }
    }
    // Enforce scope at the common release boundary, including callers
    // that do not use the standalone CLI's --all-profiles option.
    if release {
        let covered: BTreeSet<_> = inv.expectations.iter()
            .flat_map(|e| &e.profiles)
            .collect();
        for id in profiles.keys().filter(|id| !covered.contains(id)) {
            out.gaps.push(format!("no expectations cover profile {id}"));
        }
        if let Some(p) = &policy {
            if p.repository != inv.repository {
                return Err("trusted expectation baseline names a different repository".into());
            }
            if p.accepted.is_empty() {
                out.gaps.push("trusted baseline has no accepted expectations".into());
            }
        }
    }
    let project = current_project(root)?;
    if let Some(path) = project {
        reviews.project = Some(project_flags(&live.read_input(root, path)?)?);
        let mut files = BTreeSet::new();
        for e in &inv.expectations {
            files.extend(flag_files(reviews.project.as_ref(), profiles, &e.profiles));
        }
        for file in files {
            live.read_input(root, file)?;
        }
    }
    for item in &mut out.discovered {
        let declared: BTreeSet<String> =
            serde_json::from_value(item["profiles"].clone()).map_err(|err| err.to_string())?;
        let mut unmatched = declared.clone();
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
                    && e.profiles.iter().any(|p| declared.contains(p))
            })
            .map(|e| {
                for profile in &e.profiles {
                    unmatched.remove(profile);
                }
                &e.id
            })
            .collect::<Vec<_>>();
        item["related_expectations"] = json!(related);
        item["unmatched_profiles"] = json!(unmatched);
    }
    rust_boolean::discover(rust, &inv.expectations, stage, &mut out);
    for lead in &mut out.discovered {
        lead["state"] = json!(if lead["related_expectations"].as_array().is_some_and(|v| !v.is_empty()) {
            "candidate"
        } else {
            "discovered"
        });
    }
    let m = &mut out.adequacy;
    m.candidates = inv.expectations.len();
    let conflicts = contracts_sidecar::expectations::conflicting_transitions(&inv)?;
    m.conflicts = conflicts.len();
    let mut opposites: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (left, right) in conflicts {
        out.gaps.push(format!("conflicting observations {left} and {right}"));
        opposites.entry(left.clone()).or_default().push(right.clone());
        opposites.entry(right).or_default().push(left);
    }
    if let Some(p) = &policy {
        for id in p.accepted.keys() {
            if !inv.expectations.iter().any(|e| &e.id == id) {
                out.gaps.push(format!("unreviewed removal of {id}"));
                m.stale_approvals += 1;
            }
        }
    }
    let hashes = inv
        .expectations
        .iter()
        .map(|e| live.digest(root, &inv.repository, e))
        .collect::<Result<Vec<_>, _>>()?;
    let prove = matches!(stage, Stage::Verify | Stage::Prove | Stage::Mutate);
    let mut groups: BTreeMap<_, Vec<_>> = BTreeMap::new();
    let mut checks = BTreeMap::new();
    let mut records = BTreeMap::new();
    if !matches!(stage, Stage::Inventory | Stage::Approvals) {
        for e in &inv.expectations {
            if let Binding::Function {
                source, sidecar, ..
            } = &e.binding
            {
                for profile in &e.profiles {
                    groups
                        .entry((source, sidecar, profile))
                        .or_default()
                        .push(e);
                }
            }
        }
        let project_configured = project.is_some();
        for ((_, _, profile), group) in groups {
            let Some(config) = profiles.get(profile) else {
                continue;
            };
            let database = databases.get(profile).map(PathBuf::as_path);
            let overrides = profile_overrides.get(profile).map(Vec::as_slice);
            if project_configured
                && database.is_none()
                && config.compile_commands.is_none()
                && overrides.is_none()
            {
                return Err(format!("missing C++ project flags for {profile}"));
            }
            match inputs.profile_flags(root, group[0], profile, config, database, overrides) {
                Ok(flags) => {
                    let flags = std::sync::Arc::new(flags);
                    for (id, result) in inputs.check_group(root, &group, profile, &flags, prove) {
                        checks.insert((id, profile), result.map(|r| (flags.clone(), r)));
                    }
                }
                Err(err) => {
                    for e in group {
                        checks.insert((e.id.clone(), profile), Err(err.clone()));
                    }
                }
            }
        }
    }
    for (e, (hash, identity)) in inv.expectations.iter().zip(hashes) {
        let before = m.clone();
        let first_gap = out.gaps.len();
        let mut outstanding = false;
        let mutate = matches!(stage, Stage::Verify | Stage::Mutate);
        out.conditional |= !e.assumptions.is_empty() || !e.exclusions.is_empty();
        let mut approved = false;
        if let Some(p) = &policy {
            if p.approves(&inv.repository, &e.id, &hash) {
                approved = reviews.matches(
                    root,
                    &inv.repository,
                    e,
                    &p.accepted[&e.id],
                    identity.as_deref(),
                )?;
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
        let mut unsupported = false;
        let mut scalar_checks = Vec::new();
        let mut receiver_proofs = 0;
        let mut skipped_sites = false;
        if stage != Stage::Inventory {
            if let Binding::Transition { fairness, .. } = &e.binding {
                out.conditional |= !fairness.is_empty();
                if matches!(stage, Stage::Prove | Stage::Mutate | Stage::Verify) {
                    use contracts_verify::protocol::{check_model_controls, Protocol};
                    let mut models = BTreeMap::new();
                    for file in e.evidence.iter().filter(|f| f.ends_with(".json")) {
                        let data = live.read_input(root, file)?;
                        // Evidence can also contain non-protocol JSON such as
                        // source selectors. Only a full protocol is executable.
                        let Ok(spec) = serde_json::from_str::<Protocol>(&data) else {
                            continue;
                        };
                        let controls =
                            check_model_controls(&spec).map_err(|err| err.to_string())?;
                        if !controls.baseline.passed {
                            out.gaps
                                .push(format!("{} failed protocol baseline {file}", e.id));
                        }
                        for omitted in &controls.omissions {
                            if omitted.outcome != "model-counterexample" {
                                out.gaps.push(format!(
                                    "{} {} without service {} is {}",
                                    e.id,
                                    omitted.response,
                                    omitted.omitted_service,
                                    omitted.outcome
                                ));
                            }
                        }
                        models.insert(file, controls);
                    }
                    if !fairness.is_empty()
                        && !models.values().any(|r| r.challenges_fairness(fairness))
                    {
                        out.gaps
                            .push(format!("{} lacks a checked response model", e.id));
                    }
                    if !models.is_empty() {
                        receipts.insert("protocols", json!(models));
                    }
                }
                match contracts_verify::expectations::transition_witnesses(e) {
                    Ok(witnesses) => {
                        m.satisfiable += usize::from(witnesses.satisfying.is_some());
                        m.non_vacuous += usize::from(witnesses.non_vacuity.is_some());
                        if witnesses.satisfying.is_none() || witnesses.non_vacuity.is_none() {
                            unsupported = true;
                            let reason = if !witnesses.exhaustive {
                                "transition witness search inconclusive"
                            } else if witnesses.premises.is_none() {
                                "inconsistent transition premises"
                            } else if witnesses.trigger.is_none() {
                                "unreachable trigger in transition specification"
                            } else if witnesses.satisfying.is_none() {
                                "inconsistent transition observation"
                            } else {
                                "vacuous transition observation"
                            };
                            out.gaps.push(format!("{} {reason}", e.id));
                        }
                        receipts.insert("specification", json!(witnesses));
                    }
                    Err(reason) => {
                        unsupported = true;
                        out.gaps.push(format!("{} {reason}", e.id));
                    }
                }
            }
            for profile in &e.profiles {
                if !profiles.contains_key(profile) {
                    out.gaps.push(format!("{} unknown profile {profile}", e.id));
                    unsupported = true;
                    continue;
                };
                if let Binding::Transition { implementation, .. } = &e.binding {
                    if prove {
                        if let Some(i) = implementation {
                            out.conditional |= i.resource_model.is_some();
                            let Some(flags) = profile_overrides.get(profile) else {
                                // A coverage scan may run before any build has supplied
                                // its header settings. Keep that profile unverified.
                                out.gaps
                                    .push(format!("{} missing header flags for {profile}", e.id));
                                continue;
                            };
                            let record = records
                                .entry((profile, &i.source, &i.sidecar, &i.record, &i.resource_model))
                                .or_insert_with(|| {
                                    inputs.record_methods(root, i, profile, flags, None)
                                });
                            let campaign = match stage {
                                Stage::Mutate => Some(ReceiverCampaign::Diagnostics),
                                Stage::Verify => Some(ReceiverCampaign::Release),
                                _ => None,
                            };
                            let assessment = match record {
                                Ok(record) => record.assess_receiver(
                                    &mut inputs,
                                    root,
                                    e,
                                    profile,
                                    flags,
                                    campaign,
                                ),
                                Err(err) => Err(err.clone()),
                            };
                            match assessment {
                                Ok(checked) => {
                                    receiver_proofs += usize::from(checked.passed);
                                    m.required_mutations += checked.required;
                                    m.detected_mutations += checked.detected;
                                    outstanding |= mutate
                                        && (checked.skipped
                                            || checked.detected != checked.required);
                                    skipped_sites |= checked.skipped;
                                    receipts.insert(profile.as_str(), checked.receipt);
                                }
                                Err(ScalarError::Invalid(reason)) => {
                                    return Err(format!("{} {profile} {reason}", e.id));
                                }
                                Err(reason) => {
                                    out.gaps.push(format!("{} {profile} {reason}", e.id))
                                }
                            }
                        }
                    }
                    continue;
                }
                if stage == Stage::Approvals {
                    continue;
                }
                if matches!(
                    e.binding,
                    Binding::RustBoolean { .. }
                        | Binding::RustScalar { .. }
                        | Binding::RustRollback { .. }
                ) {
                    match rust_boolean::check(
                        root,
                        rust,
                        e,
                        profile,
                        prove,
                        mutate,
                        required_tables.get(&e.id),
                    ) {
                        Ok((mut checked, conditional, required, detected)) => {
                            out.conditional |= conditional;
                            unsupported |= checked.unsupported;
                            out.gaps.extend(checked.gaps.iter()
                                .map(|reason| format!("{} {profile} {reason}", e.id)));
                            m.required_mutations += required;
                            m.detected_mutations += detected;
                            outstanding |= mutate && (required == 0 || required != detected);
                            receipts.insert(profile.as_str(), checked.evidence.take());
                            scalar_checks.push(checked);
                        }
                        Err(err) => {
                            unsupported = true;
                            out.gaps.push(format!("{} {profile} {err}", e.id));
                        }
                    }
                    continue;
                }
                let checked = checks
                    .remove(&(e.id.clone(), profile))
                    .ok_or_else(|| format!("missing scalar assessment for {} {profile}", e.id))?;
                let (flags, mut r) = match checked {
                    Ok(result) => result,
                    Err(ScalarError::Invalid(reason)) => {
                        return Err(format!("{} {profile} {reason}", e.id))
                    }
                    Err(err) => {
                        unsupported |= matches!(err, ScalarError::Unsupported(_));
                        out.gaps.push(format!("{} {profile} {err}", e.id));
                        continue;
                    }
                };
                unsupported |= r.unsupported;
                out.gaps.extend(
                    r.gaps
                        .iter()
                        .map(|reason| format!("{} {profile} {reason}", e.id)),
                );
                if mutate && r.gaps.is_empty() {
                    match inputs.automatic_mutations(root, e, profile, &flags) {
                        Ok(campaign) => {
                            if r.evidence["cfg"] != campaign.baseline_cfg {
                                return Err(format!(
                                    "{} {profile} changed mutation baseline",
                                    e.id
                                ));
                            }
                            let observations = &campaign.observations;
                            outstanding |= observations.is_empty() || !campaign.skipped.is_empty();
                            unsupported |= !campaign.skipped.is_empty();
                            for observation in observations {
                                if observation.outcome != Outcome::Equivalent {
                                    m.required_mutations += 1;
                                    m.detected_mutations +=
                                        usize::from(observation.outcome == Outcome::Detected);
                                    outstanding |= observation.outcome != Outcome::Detected;
                                    unsupported |= observation.outcome == Outcome::Unsupported;
                                }
                            }
                            campaign.attach_to(&mut r.evidence)?;
                        }
                        Err(ScalarError::Invalid(reason)) => {
                            return Err(format!("{} {profile} {reason}", e.id))
                        }
                        Err(err) => {
                            unsupported |= matches!(err, ScalarError::Unsupported(_));
                            out.gaps.push(format!("{} {profile} {err}", e.id));
                        }
                    }
                }
                receipts.insert(profile.as_str(), r.evidence.take());
                scalar_checks.push(r);
            }
            if matches!(e.binding, Binding::Transition { .. }) && prove {
                if receiver_proofs == e.profiles.len() && !unsupported {
                    m.source_proved += 1;
                    m.implication_proved += 1;
                } else if receiver_proofs != e.profiles.len() {
                    unsupported = true;
                    outstanding |= mutate;
                    out.gaps
                        .push(format!("{} unsupported transition correspondence", e.id));
                }
            }
            m.unsupported += usize::from(unsupported || skipped_sites);
            if scalar_checks.len() == e.profiles.len() {
                m.satisfiable += usize::from(scalar_checks.iter().all(|r| r.satisfiable));
                m.non_vacuous += usize::from(scalar_checks.iter().all(|r| r.non_vacuous));
                m.implication_proved +=
                    usize::from(scalar_checks.iter().all(|r| r.implication_proved));
                m.source_proved += usize::from(scalar_checks.iter().all(|r| r.source_proved));
            }
            if stage == Stage::Verify && e.require_executable {
                out.gaps
                    .push(format!("{} missing executable preservation", e.id));
            }
            if outstanding {
                out.gaps
                    .push(format!("{} has outstanding behavioral mutations", e.id));
            }
        }
        let declared = e
            .profiles
            .iter()
            .map(|p| (p, profiles.get(p)))
            .collect::<BTreeMap<_, _>>();
        let approval = policy.as_ref().and_then(|p| p.accepted.get(&e.id)).filter(|_| approved);
        let mut result = json!({"expectation":e,"configuration":declared,"review_digest":hash,
            "approved":approved,"approval":approval});
        let approval_state = match &policy {
            _ if approved => "accepted",
            Some(policy) if policy.accepted.contains_key(&e.id) => "stale",
            Some(_) => "unapproved",
            None if release => "missing-baseline",
            None => "not-checked",
        };
        result["lifecycle"] = lifecycle::Status {
            stage,
            approval: approval_state,
            conflicts: opposites.get(&e.id).map(Vec::as_slice).unwrap_or_default(),
            applicable: e.profiles.iter().all(|p| profiles.contains_key(p)),
            gaps: &out.gaps[first_gap..],
        }.report(&before, m);
        result["profiles"] = Value::Object(receipts.into_iter()
            .map(|(profile, receipt)| (profile.to_owned(), receipt)).collect());
        if stage == Stage::Inventory {
            result["provenance"] = live.evidence_graph(root, e)?;
        }
        out.results.push(result);
    }
    if !required_tables.is_empty() {
        for (metric, count) in [
            ("satisfiable triggers", m.satisfiable),
            ("non-vacuous observations", m.non_vacuous),
            ("proved implications", m.implication_proved),
            ("proved sources", m.source_proved),
        ] {
            if count != m.candidates {
                out.gaps.push(format!(
                    "require {metric} for every candidate, got {count}/{}",
                    m.candidates
                ));
            }
        }
    }
    inputs.verify_live()?;
    live.verify_live(root)?;
    if current_project(root)? != project
        || root
            .join("contracts.toml")
            .try_exists()
            .map_err(|err| err.to_string())?
            != configured
    {
        return Err("project configuration changed during assessment".into());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn effective_approval_requires_distinct_accounts_and_the_same_pull_and_head() {
        let approval: Approval = serde_json::from_value(json!({
            "pull_request":3,"review_id":42,"digest":"a".repeat(64),
            "reviewed_commit":"e".repeat(40),"merge_commit":"d".repeat(40),
            "author":"author","reviewer":"reviewer","reviewer_type":"User","state":"APPROVED"
        })).unwrap();
        let repo = "example/project";
        let metadata = json!({"number":3,"merged":true,"base":{"repo":{"full_name":repo}},
            "head":{"sha":approval.reviewed_commit},"merge_commit_sha":approval.merge_commit,
            "user":{"id":1,"login":"author"}});
        let review = json!({"id":42,"state":"APPROVED","commit_id":approval.reviewed_commit,
            "user":{"type":"User","id":2,"login":"reviewer"}});
        let matches = |pr:&Value, decision:&Value| Pull {
            metadata:pr.clone(), effective:BTreeMap::from([("reviewer".into(),decision.clone())]),
        }.matches(repo,&approval);
        assert!(matches(&metadata,&review));
        for (path,value) in [("/user/id",json!(1)),("/user/id",Value::Null),
            ("/user/type",json!("Bot")),("/state",json!("DISMISSED")),
            ("/state",json!("CHANGES_REQUESTED")),("/commit_id",json!("f".repeat(40)))] {
            let mut wrong=review.clone();
            *wrong.pointer_mut(path).unwrap()=value;
            assert!(!matches(&metadata,&wrong));
        }
        for (path,value) in [("/merged",json!(false)),("/number",json!(4)),("/head/sha",json!("b".repeat(40)))] {
            let mut wrong=metadata.clone();
            *wrong.pointer_mut(path).unwrap()=value;
            assert!(!matches(&wrong,&review));
        }
    }

    #[test]
    fn review_pins_the_declared_mode_even_without_a_profile_suffix() {
        let flags = project_flags(
            r#"
            [profile_flags]
            common_file = "common.flags"
            [profile_flags.mode_files]
            dev = "dev.flags"
            release = "release.flags"
            debug = "debug.flags"
        "#,
        )
        .unwrap();
        let release: ProfileConfig = serde_json::from_value(json!({"mode":"release"})).unwrap();
        let profiles = BTreeMap::from([
            ("named".into(), release.clone()),
            ("c++23-debug".into(), release),
        ]);
        for profile in ["named", "c++23-debug"] {
            assert_eq!(
                flag_files(Some(&flags), &profiles, &[profile.into()]),
                BTreeSet::from(["common.flags", "release.flags"])
            );
        }
        assert_eq!(
            flag_files(
                Some(&flags),
                &profiles,
                &["bare".into(), "other-debug".into()]
            ),
            BTreeSet::from(["common.flags", "debug.flags", "dev.flags"])
        );
    }
}
