//! Cargo source-to-codegen-MIR gate. A supplied receipt is a comparison
//! target only. The inventory and proofs always come from a new build.
use contracts_antt::{
    AnTTError, AnTTProjectInput, AnTTReceipt, AnTTRunner, AnTTToolchain, DualKernelVerdict,
};
use contracts_exec::rust_m2::refinement;
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, verify_driver_toolchain_match,
    verify_toolchain, DriverConfig, DriverMode, PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::{canonical_json_sha256, read_regular_to_string, sha256_file};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

pub(super) struct Request<'a> {
    pub config: Option<&'a contracts_schema::ContractsConfig>,
    pub root: &'a Path,
    pub manifest_path: &'a Path,
    pub package: &'a str,
    pub profiles: &'a [String],
    pub features: &'a [String],
    pub no_default_features: bool,
    pub driver_bin: Option<&'a Path>,
    pub expected: Option<&'a Path>,
}

#[derive(Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Inventory {
    definitions: Vec<Value>,
    instances: Vec<Value>,
    units: Vec<String>,
    settings: Value,
    artifacts: Vec<PathBuf>,
}

#[derive(Serialize, PartialEq)]
struct Build {
    compiler: Value,
    inventory: Inventory,
}

#[derive(Serialize, PartialEq)]
#[serde(tag = "status", rename_all = "kebab-case")]
enum ResultRow {
    Proved {
        external_premises: Vec<String>,
        proof: String,
        receipt: Box<AnTTReceipt>,
    },
    Unproved {
        reason: String,
    },
}

#[derive(Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum DefinitionStatus {
    EliminationUnproved,
    InlinedUnproved,
    Unproved,
    Proved,
}

#[derive(Serialize, PartialEq)]
struct Profile {
    build_sha256: String,
    build: Build,
    definitions: BTreeMap<String, DefinitionStatus>,
    instances: BTreeMap<String, ResultRow>,
    complete: bool,
}

#[derive(Serialize)]
struct Replay {
    clean_sha256: String,
    incremental_sha256: String,
}

#[derive(Serialize)]
pub(super) struct Receipt {
    kind: &'static str,
    schema_version: u32,
    profiles: BTreeMap<String, Profile>,
    replay: BTreeMap<String, Replay>,
    progress_discharged_by_safety: bool,
    executable_proved: bool,
    pub complete: bool,
    receipt_sha256: String,
}

fn hash<T: Serialize>(v: &T) -> Result<String, String> {
    canonical_json_sha256(v).map_err(|e| e.to_string())
}

fn required<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
    row[key]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing {key} in MIR inventory"))
}

fn key(row: &Value) -> Result<String, String> {
    Ok(format!(
        "{}@{}",
        required(row, "instance_id")?,
        required(row, "unit")?
    ))
}

// Only the private target directory is allowed to vary between builds.
fn normalize(args: &mut [String], target: &Path) {
    for arg in args {
        let (prefix, path) = arg
            .rsplit_once('=')
            .map_or(("", arg.as_str()), |(k, v)| (&arg[..=k.len()], v));
        if let Ok(relative) = Path::new(path).strip_prefix(target) {
            *arg = format!("{prefix}$TARGET/{}", relative.display());
        }
    }
}

impl Request<'_> {
    fn capture(&self, profile: &str, driver: &PinnedDriver) -> Result<Build, String> {
        let selection = super::RustArtifactProfile::resolve(self.config, profile, self.features)?;
        let tc = verify_toolchain(PINNED_NIGHTLY).map_err(|e| e.to_string())?;
        let env = verify_driver_toolchain_match(driver, &tc).map_err(|e| e.to_string())?;
        let manifest_path = self.root.join(self.manifest_path);
        // OUT_DIR can appear verbatim in generated sources and in rustc's
        // metadata. Use the same private path for independent builds without
        // weakening the byte-for-byte artifact check or changing rustc flags.
        // Creation is exclusive. Never reuse or remove a pre-existing path.
        let request = hash(&(
            &manifest_path,
            self.package,
            profile,
            selection.cargo,
            &selection.features,
            &selection.cfgs,
            &selection.rustflags,
            self.no_default_features,
            &driver.sha256,
        ))?;
        let dir = tempfile::Builder::new()
            .prefix(&format!("contracts-mir-{request}"))
            .rand_bytes(0)
            .tempdir()
            .map_err(|e| format!("cannot create fresh MIR build directory: {e}"))?;
        let target = dir.path().join("target");
        let config = DriverConfig {
            manifest_path: manifest_path.clone(),
            packages: vec![self.package.to_owned()],
            profile: selection.cargo.into(),
            features: selection.features,
            no_default_features: self.no_default_features,
            toolchain: Some(PINNED_NIGHTLY.into()),
            target_dir: target.clone(),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Lib,
            extra_cfgs: selection.cfgs,
            rustflags: selection.rustflags,
        };
        let mut plan = build_driver_plan(
            &config,
            driver.clone(),
            dir.path().join("capture.json"),
            generate_random_nonce().map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        plan.env.extend(env);
        plan.env
            .insert("CPP_CONTRACTS_RUST_CHECK_MIR".into(), "1".into());
        let report = execute_driver_plan(&plan, selection.cargo).map_err(|e| e.to_string())?;
        let mut raw = report.extraction;
        super::check_artifact_target(profile, selection.target, &raw.target_triple)?;
        let mut inventory: Inventory = serde_json::from_value(raw.mir_inventory)
            .map_err(|e| format!("missing or invalid codegen inventory: {e}"))?;
        let settings = &inventory.settings;
        if settings["opt_level"] != raw.opt_level
            || settings["panic"] != raw.panic
            || settings["overflow_checks"] != raw.overflow_checks
            || settings["debug_assertions"] != raw.debug_assertions
            || settings["mir_opt_level"] != if raw.opt_level == "No" { 1 } else { 2 }
            || !settings["mir_enable_passes"]
                .as_array()
                .is_some_and(Vec::is_empty)
            || !settings["inline_mir"].is_null()
            || inventory.artifacts.is_empty()
        {
            return Err(format!(
                "{profile}: unsupported settings or missing codegen output"
            ));
        }
        let mut files = BTreeMap::new();
        for artifact in &mut inventory.artifacts {
            let digest = sha256_file(artifact).map_err(|e| e.to_string())?;
            *artifact = artifact
                .strip_prefix(&target)
                .map_err(|_| "output outside build directory")?
                .to_owned();
            files.insert(artifact.clone(), digest);
        }
        for pair in raw.rustc_args.windows(2) {
            if pair[0] == "--extern" {
                if let Some((_, path)) = pair[1].split_once('=') {
                    let path = Path::new(path);
                    let relative = path.strip_prefix(&target).unwrap_or(path);
                    files.insert(
                        relative.to_owned(),
                        sha256_file(path).map_err(|e| e.to_string())?,
                    );
                }
            }
        }
        let mut functions: BTreeMap<_, _> = raw
            .functions
            .iter()
            .zip(&report.units)
            .map(|(f, u)| (f.def_hash.as_str(), (f, u)))
            .collect();
        let mut seen = BTreeSet::new();
        for def in &mut inventory.definitions {
            let id = required(def, "def_hash")?.to_owned();
            if !seen.insert(id.clone()) {
                return Err(format!("duplicate definition {id}"));
            }
            if def["kind"] == "Closure" {
                continue;
            }
            let (f, u) = functions
                .remove(id.as_str())
                .ok_or_else(|| format!("missing definition {id}"))?;
            def["source_sha256"] = json!(u.source_sha256);
            def["source"] = json!(f.source);
            def["contract_docs"] = json!(f.contract_docs);
            def["definition_id"] = json!(u.id);
            def["eligible"] = json!(
                u.source_sha256.is_some()
                    && !f.is_async
                    && !f.is_unsafe
                    && f.mir_safety["has_unsafe_block"] == false
            );
        }
        if !functions.is_empty() {
            return Err(format!(
                "missing MIR inventory rows for {:?}",
                functions.keys()
            ));
        }
        normalize(&mut raw.rustc_args, &target);
        normalize(&mut plan.args, &target);
        Ok(Build {
            compiler: json!({
                "cargo": plan.args, "rustc": tc.raw_version, "rustc_args": raw.rustc_args,
                "target": raw.target_triple, "cfg": raw.cfg, "features": raw.features,
                "crate": raw.crate_name, "driver_sha256": driver.sha256, "profile": profile,
                "cargo_profile": config.profile, "requested_features": config.features,
                "cfgs": config.extra_cfgs, "rustflags": config.rustflags,
                "manifest_sha256": sha256_file(&manifest_path).map_err(|e| e.to_string())?,
                "artifact_sha256": files,
            }),
            inventory,
        })
    }

    pub(super) fn run(&self, tc: Option<AnTTToolchain>) -> Result<Receipt, String> {
        let runner =
            AnTTRunner::new(tc.ok_or("MIR proofs require both kernels")?).with_project_cache();
        let path = crate::verify_cmd::resolve_rust_driver_binary(self.driver_bin, self.root)?;
        let driver = PinnedDriver::locate_and_pin(&path, None).map_err(|e| e.to_string())?;
        let mut profiles = BTreeMap::new();
        let mut replay = BTreeMap::new();
        for profile in self.profiles {
            if profiles.contains_key(profile) {
                return Err(format!("duplicate profile {profile}"));
            }
            let first = verify(self.capture(profile, &driver)?, &runner)?;
            // Re-extract after proof checking. Reuse only identical successful
            // projects from this invocation and reconcile every verdict.
            let second = verify(self.capture(profile, &driver)?, &runner)?;
            if first != second {
                return Err(format!(
                    "{profile}: clean and incremental MIR results differ"
                ));
            }
            replay.insert(
                profile.to_owned(),
                Replay {
                    clean_sha256: hash(&first)?,
                    incremental_sha256: hash(&second)?,
                },
            );
            profiles.insert(profile.to_owned(), first);
        }
        if profiles.is_empty() {
            return Err("missing profiles".into());
        }
        let mut result = Receipt {
            kind: "rust-source-to-optimized-mir",
            schema_version: 1,
            complete: profiles.values().all(|p| p.complete),
            profiles,
            replay,
            progress_discharged_by_safety: false,
            executable_proved: false,
            receipt_sha256: String::new(),
        };
        result.receipt_sha256 = hash(&result)?;
        if let Some(path) = self.expected {
            let expected: Value =
                serde_json::from_str(&read_regular_to_string(path).map_err(|e| e.to_string())?)
                    .map_err(|e| e.to_string())?;
            result.compare(&expected)?;
        }
        Ok(result)
    }
}

fn check(
    obligation: &str,
    project: AnTTProjectInput,
    runner: &AnTTRunner,
) -> Result<ResultRow, String> {
    let proof = project.files["src/Lib.antt"].clone();
    let receipt = match runner.verify_project(&project) {
        Ok(receipt) => receipt,
        Err(
            AnTTError::ElaborationFailed {
                exit_code: Some(_), ..
            }
            | AnTTError::DualKernelFailed {
                exit_code: Some(_), ..
            },
        ) => {
            return Ok(ResultRow::Unproved {
                reason: format!("AnTT rejected refinement for {obligation}"),
            });
        }
        Err(e) => return Err(format!("MIR obligation {obligation}: {e}")),
    };
    receipt.verify_integrity().map_err(|e| e.to_string())?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.input_digests.get("src/Lib.antt")
            != Some(&contracts_schema::sha256_bytes(proof.as_bytes()))
    {
        return Err(format!("invalid proof for MIR obligation {obligation}"));
    }
    // This gate accepts no external premise or requirement approvals.
    Ok(ResultRow::Proved {
        proof,
        receipt: Box::new(receipt),
        external_premises: Vec::new(),
    })
}

fn verify(build: Build, runner: &AnTTRunner) -> Result<Profile, String> {
    let build_sha256 = hash(&build)?;
    let inventory = &build.inventory;
    let mut instances = BTreeMap::new();
    let mut definitions = BTreeMap::new();
    let mut eligible = BTreeSet::new();
    for def in &inventory.definitions {
        let id = required(def, "def_hash")?;
        definitions.insert(id.to_owned(), DefinitionStatus::EliminationUnproved);
        if def["eligible"] == true {
            eligible.insert(id);
        }
    }
    let mut symbols = BTreeMap::<_, BTreeSet<_>>::new();
    for row in &inventory.instances {
        symbols
            .entry(required(row, "symbol")?)
            .or_default()
            .insert(required(row, "instance_id")?);
    }
    for row in &inventory.instances {
        let obligation = key(row)?;
        let def = required(row, "def_hash")?;
        if !inventory.units.contains(&required(row, "unit")?.to_owned())
            || instances.contains_key(&obligation)
        {
            return Err(format!("duplicate or unbound instance {obligation}"));
        }
        let result = if symbols[required(row, "symbol")?].len() > 1 {
            ResultRow::Unproved {
                reason: "merged symbol without checked correspondence".into(),
            }
        } else if !eligible.contains(def) || row["local_item"] != true {
            ResultRow::Unproved {
                reason: "missing eligible local source (including external or shim)".into(),
            }
        } else if row["pair"].is_null() {
            ResultRow::Unproved {
                reason: "missing or unsupported source/MIR pair".into(),
            }
        } else {
            match refinement::project(&build_sha256, row, inventory.settings["panic"] == "unwind") {
                Err(reason) => ResultRow::Unproved { reason },
                Ok(project) => check(&obligation, project, runner)?,
            }
        };
        if let Some(status) = definitions.get_mut(def) {
            if *status != DefinitionStatus::InlinedUnproved {
                if matches!(result, ResultRow::Unproved { .. }) {
                    *status = DefinitionStatus::Unproved;
                } else if *status == DefinitionStatus::EliminationUnproved {
                    *status = DefinitionStatus::Proved;
                }
            }
        }
        for site in row["inlined"]
            .as_array()
            .ok_or("missing inline inventory")?
        {
            if let Some(status) = definitions.get_mut(required(site, "def_hash")?) {
                *status = DefinitionStatus::InlinedUnproved;
            }
        }
        instances.insert(obligation, result);
    }
    let complete = !instances.is_empty()
        && !definitions.is_empty()
        && instances
            .values()
            .all(|r| matches!(r, ResultRow::Proved { .. }))
        && definitions.values().all(|s| *s == DefinitionStatus::Proved);
    Ok(Profile {
        build_sha256,
        build,
        definitions,
        instances,
        complete,
    })
}

impl Receipt {
    fn compare(&self, expected: &Value) -> Result<(), String> {
        let actual = serde_json::to_value(self).map_err(|e| e.to_string())?;
        if &actual == expected {
            return Ok(());
        }
        for (profile, result) in &self.profiles {
            let old = &expected["profiles"][profile];
            let fresh = &actual["profiles"][profile];
            if old == fresh {
                continue;
            }
            for (i, row) in result.build.inventory.instances.iter().enumerate() {
                let id = key(row)?;
                if old["build"]["inventory"]["instances"][i] != *row
                    || old["instances"][&id] != fresh["instances"][&id]
                {
                    return Err(format!("stale MIR obligation {profile}/{id}"));
                }
            }
            return Err(format!("stale MIR inventory for {profile}"));
        }
        Err("MIR receipt or requested profile set differs".into())
    }

    pub(super) fn summary(&self) -> String {
        let mut text = String::new();
        for (name, p) in &self.profiles {
            let proved = p
                .instances
                .values()
                .filter(|r| matches!(r, ResultRow::Proved { .. }))
                .count();
            let _ = writeln!(
                text,
                "{name}: {proved}/{} MIR instances proved, {} definitions, complete={}",
                p.instances.len(),
                p.definitions.len(),
                p.complete
            );
            for def in &p.build.inventory.definitions {
                let id = def["def_hash"].as_str().expect("checked definition");
                let status = &p.definitions[id];
                if *status != DefinitionStatus::Proved {
                    let _ = writeln!(text, "  {} ({id}): {}", def["name"], json!(status));
                }
            }
            for row in &p.build.inventory.instances {
                let id = key(row).expect("checked instance");
                if let ResultRow::Unproved { reason } = &p.instances[&id] {
                    let _ = writeln!(text, "  {} ({id}): {reason}", row["instance"]);
                }
            }
        }
        text
    }
}
