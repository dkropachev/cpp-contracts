//! A feature request earns coverage only through its own compiled program.
//! A class is an exact equality of checked witnesses, never an inference
//! about another build from overlapping feature names or source digests.
use super::*;
use crate::verify_cmd::{resolve_rust_driver_binary, resolve_toolchain};
use contracts_antt::AnTTRunner;
use contracts_boundaries::load_registry;
use contracts_frontend_rust::{
    encode_cargo_rustflags, verify_driver_toolchain_match, verify_toolchain, FeatureRequest,
    PinnedDriver, PINNED_NIGHTLY,
};
use contracts_gate::scorecard::rust::{feature_coverage, FeatureCoverage};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, ProfileConfig, ProjectLanguage, ProofStatus,
};
use contracts_verify::{rust_mir::source::LibraryReplay, VerificationEngine, VerificationReceipt};
use serde::Serialize;
use serde_json::json;

mod capture;

fn digest(value: &impl Serialize) -> Result<String, String> {
    canonical_json_sha256(value).map_err(|e| e.to_string())
}

struct Context<'a> {
    workspace: &'a LoadedWorkspaceFeatures,
    profile: &'a ProfileConfig,
    driver: PinnedDriver,
    env: BTreeMap<String, String>,
    scratch_name: String,
    check_warm: bool,
}

// Interleave both settings of defaults even on a bounded run. Never allocate
// the entire power set or shrink the denominator to the scheduler's budget.
fn request(space: &FeatureSpace, index: usize) -> FeatureRequest {
    FeatureRequest {
        defaults: index & 1 != 0,
        features: space
            .axes
            .iter()
            .enumerate()
            .filter_map(|(bit, axis)| (index & (2usize << bit) != 0).then_some(axis.clone()))
            .collect(),
    }
}

#[derive(Serialize)]
struct Class {
    representative: usize,
    members: Vec<usize>,
    witness: Value,
}

// The configuration gate has no mechanism for accepting external premises.
// Keep conditional and outstanding cases visible, including progress gaps.
fn proof_status(cell: &FeatureCoverage) -> ProofStatus {
    let calls = &cell.dependencies;
    let counts = &cell.counts;
    let required = [&counts.safety, &counts.functional, &counts.progress];
    if cell.target_count == 0
        || required.iter().any(|c| c.outstanding != 0)
        || calls.workspace_outstanding != 0
        || calls.provider_mismatch != 0
        || calls.unclassified != 0
        || calls.open_dispatch_targets != 0
        || calls.unresolved_drop_targets != 0
    {
        ProofStatus::Unproved
    } else if !cell.unsafe_assumptions.is_empty()
        || required.iter().any(|c| c.proved != cell.target_count)
    {
        ProofStatus::Conditional
    } else {
        ProofStatus::Proved
    }
}

impl Context<'_> {
    fn witness(
        &self,
        name: &str,
        selection: &FeatureRequest,
        engine: &VerificationEngine<AnTTRunner>,
        unseen: &mut BTreeMap<String, PathBuf>,
    ) -> Result<(ProofStatus, Value, Vec<String>), String> {
        let capture = self.capture(name, selection)?;
        let proof = LibraryReplay::run(&capture.units, engine, name).map_err(|e| e.to_string())?;
        let receipt = proof.receipt();
        if self.check_warm {
            // No proof cache is imported. Only exact AnTT projects checked
            // during this invocation can supply a cached kernel receipt.
            let warm =
                LibraryReplay::run(&capture.units, engine, name).map_err(|e| e.to_string())?;
            if warm.receipt().receipt_sha256 != receipt.receipt_sha256 {
                return Err("clean and warm verification receipts differ".into());
            }
        }
        // Each member is one genuine, joint Cargo request. Reuse scorecard
        // checks for every separate theorem and target before grouping.
        let joint = VerificationReceipt::build_with_inventory(
            &receipt.suite,
            &receipt.profile,
            receipt.verdicts.clone(),
            capture.builds,
        )
        .map_err(|e| e.to_string())?;
        let cells = feature_coverage(&joint).map_err(|e| e.to_string())?;
        let [cell] = cells.as_slice() else {
            return Err("expected one feature request".into());
        };
        let status = if capture.inventory_complete {
            proof_status(cell)
        } else {
            ProofStatus::Unproved
        };
        // The singleton scorecard index is local to this invocation.
        // Public request identities are the class member indices.
        let mut coverage = serde_json::to_value(cell).map_err(|e| e.to_string())?;
        coverage
            .as_object_mut()
            .ok_or("missing coverage")?
            .remove("request");
        // A manifest under a root is a candidate, not proof that rustc
        // loaded that root. Use the live compiler's source map, including
        // modules loaded by #[path] and only enabled in some requests.
        for path in capture
            .units
            .iter()
            .flat_map(|u| &u.extraction.source_files)
        {
            if unseen.is_empty() {
                break;
            }
            let workspace = &self.workspace.workspace_root;
            let file = path.strip_prefix("external/").map_or_else(
                || workspace.join(path),
                |absolute| Path::new("/").join(absolute),
            );
            if let Ok(file) = file.canonicalize() {
                unseen.retain(|_, dir| !file.starts_with(dir));
            }
        }
        let witness = json!({
            "compiled": capture.compiled,
            "coverage": coverage,
            "registry_sha256": proof.registry_sha256(),
            "receipt": receipt,
            "status": status,
        });
        Ok((status, witness, capture.invocation))
    }
}

fn compare(expected: &Value, actual: &Value) -> Result<(), String> {
    if actual == expected {
        return Ok(());
    }
    let requests = actual["requests"]
        .as_array()
        .ok_or("missing request inventory")?;
    for (index, request) in requests.iter().enumerate() {
        let key = request["class"].as_str().ok_or("missing request class")?;
        if expected["requests"][index] != *request
            || expected["classes"][key] != actual["classes"][key]
        {
            let affected = actual["classes"][key]["witness"]["receipt"]["verdicts"]
                .as_array()
                .ok_or("missing obligations")?
                .iter()
                .filter_map(|v| v["qualified_name"].as_str())
                .collect::<Vec<_>>();
            return Err(format!(
                "feature request {index} ({}) has missing or changed class witness {key} for {affected:?}",
                request["selection"]
            ));
        }
    }
    Err("different feature universe, configuration, totals or extra class evidence".into())
}

pub(super) fn run(
    cli: &Cli,
    root: &Path,
    name: &str,
    expected: Option<&Path>,
    limit: Option<usize>,
    out: &mut impl Write,
) -> Result<bool, String> {
    let config = load_config_optional(cli, root)?
        .filter(|cfg| cfg.project.language == ProjectLanguage::Rust)
        .ok_or("feature certification requires a Rust configuration")?;
    let profile = config
        .profiles
        .get(name)
        .ok_or_else(|| format!("unknown Rust profile {name}"))?;
    let mut workspace = load_workspace_features(cli, root, &[], &[], true)?;
    let tc = verify_toolchain(PINNED_NIGHTLY).map_err(|e| e.to_string())?;
    let target = profile
        .target_triple
        .as_ref()
        .unwrap_or(&tc.version_info["host"]);
    workspace.space = FeatureSpace::from_cargo_manifest(
        &workspace.manifest_path,
        &workspace.space.packages,
        &workspace.features_cfg.exclude,
        target,
    )
    .map_err(|e| e.to_string())?;
    let space = &workspace.space;
    let settings = &workspace.features_cfg;
    if !settings.packages.is_empty() {
        let mut declared = settings.packages.clone();
        declared.sort();
        if declared != space.packages {
            return Err(format!(
                "feature packages {declared:?} differ from Cargo inventory {:?}",
                space.packages
            ));
        }
    }
    for group in &settings.mutually_exclusive {
        let unique = group.iter().collect::<BTreeSet<_>>();
        if unique.len() != group.len() || group.iter().any(|axis| !space.axes.contains(axis)) {
            return Err(format!(
                "invalid mutually exclusive feature group {group:?}"
            ));
        }
    }
    let max = settings.max_builds_per_profile;
    // Do not accidentally run dozens of whole-workspace builds when a
    // complete partition is already known to exceed the budget.
    let count = limit
        .unwrap_or(if space.requests <= max {
            space.requests
        } else {
            0
        })
        .min(space.requests);
    if count > max {
        return Err(format!(
            "requested {count} builds exceed max_builds_per_profile={max}"
        ));
    }
    let mut requests = Vec::new();
    let mut classes: BTreeMap<String, Class> = BTreeMap::new();
    let mut direct = 0usize;
    let mut conditional = 0usize;
    let mut failure = None;
    let mut unseen = BTreeMap::new();
    for source in &config.project.source_roots {
        let path = root
            .join(source)
            .canonicalize()
            .map_err(|e| format!("cannot resolve source root {source}: {e}"))?;
        unseen.insert(source.clone(), path);
    }
    if count > 0 {
        let path = resolve_rust_driver_binary(None, root)?;
        let driver = PinnedDriver::locate_and_pin(&path, None).map_err(|e| e.to_string())?;
        let mut env = verify_driver_toolchain_match(&driver, &tc).map_err(|e| e.to_string())?;
        if let Some(flags) =
            encode_cargo_rustflags(&profile.cfgs, &profile.rustflags).map_err(|e| e.to_string())?
        {
            env.insert("CARGO_ENCODED_RUSTFLAGS".into(), flags);
        }
        env.insert("CARGO_INCREMENTAL".into(), "0".into());
        let tools = resolve_toolchain(None, None, None)?;
        // Every request starts with an empty proof cache. Reuse is checked
        // against its own clean pass, including equivalent spellings.
        let make_engine = || -> Result<_, String> {
            let runner = AnTTRunner::new(tools.clone()).with_project_cache();
            let mut engine = VerificationEngine::new(runner)
                .with_check_error_sources(true)
                .with_deny_anti_masking(config.lints.as_ref().is_some_and(|l| l.deny_anti_masking));
            if !config.boundaries.registry.is_empty() {
                let (registry, _) =
                    load_registry(&root.join(&config.boundaries.registry), root, false)
                        .map_err(|e| e.to_string())?;
                engine = engine.with_boundaries(registry, root.to_owned());
            }
            Ok(engine)
        };
        let context = Context {
            workspace: &workspace,
            profile,
            driver,
            env,
            scratch_name: format!("contracts-features-{}", digest(&(root, name))?),
            check_warm: expected.is_some(),
        };
        for index in 0..count {
            let selection = request(space, index);
            let (status, witness, invocation) =
                match context.witness(name, &selection, &make_engine()?, &mut unseen) {
                    Ok(result) => result,
                    Err(error) => {
                        failure = Some(format!("feature request {index} {selection:?}: {error}"));
                        break;
                    }
                };
            let key = digest(&witness)?;
            requests.push(
                json!({"selection":selection,"class":key, "status":status,"invocation":invocation}),
            );
            match classes.entry(key) {
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    if entry.get().witness != witness {
                        return Err(format!(
                            "different evidence in the same class at request {index}"
                        ));
                    }
                    entry.get_mut().members.push(index);
                }
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(Class {
                        representative: index,
                        members: vec![index],
                        witness,
                    });
                }
            }
            direct += usize::from(status == ProofStatus::Proved);
            conditional += usize::from(status == ProofStatus::Conditional);
        }
    }
    let examined = requests.len();
    let unseen = unseen.into_keys().collect::<Vec<_>>();
    if requests.len() == space.requests && !unseen.is_empty() {
        return Err(format!("compiler never loaded source roots {unseen:?}"));
    }
    let complete = direct == space.requests;
    let report = json!({
        "kind":"rust-compiled-feature-partition", "schema_version":1,
        "profile":name, "settings":profile, "feature_settings":settings,
        "source_roots": config.project.source_roots, "unobserved_source_roots":unseen,
        "rustc":tc.raw_version, "universe":space, "requests":requests, "classes":classes,
        "examined":examined,"failure":failure, "directly_proved":direct, "conditional":conditional,
        "unexamined":space.requests-examined, "uncovered":space.requests-direct,
        "configuration_coverage_complete":complete,
        "source_dimensions":["safety","functional","progress"],
    });
    if let Some(file) = expected.filter(|_| failure.is_none()) {
        let text = read_regular_to_string(file).map_err(|e| e.to_string())?;
        compare(
            &serde_json::from_str(&text).map_err(|e| e.to_string())?,
            &report,
        )?;
    }
    if let Some(dir) = cli
        .output
        .as_ref()
        .filter(|_| failure.is_none() || expected.is_none())
    {
        atomic_write_json(&dir.join("feature-partition.json"), &report)
            .map_err(|e| e.to_string())?;
    }
    match cli.format {
        OutputFormat::Json => {
            let json = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
            writeln!(out, "{json}")
        }
        _ => writeln!(
            out,
            "{name}   {} raw requests, {examined} examined, {} classes, {direct} proved, \
             {conditional} conditional, {} uncovered",
            space.requests,
            classes.len(),
            space.requests - direct
        ),
    }
    .map_err(|e| e.to_string())?;
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(complete)
}
