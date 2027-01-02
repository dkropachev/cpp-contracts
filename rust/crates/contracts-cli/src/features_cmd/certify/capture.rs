//! Reconcile Cargo's full resolved graph, compiler artifact stream, and
//! compiler wrapper receipts from one fresh joint workspace build.
use super::*;
use crate::verify_cmd::rust_build_evidence;
use contracts_frontend_rust::{
    check_artifacts, generate_random_nonce, library_command, normalize_package_id,
    parse_driver_output, resolve_units, CargoArtifactRecord, CargoUnit, CargoUnitGraph,
    DriverConfig, DriverMode, RustExtractionReport, RustTargetKind,
};
use contracts_schema::sha256_file;
use contracts_verify::evidence::{FeatureSelection, RustBuild};

mod providers;

pub(super) struct Capture {
    pub(super) units: Vec<RustExtractionReport>,
    pub(super) builds: Vec<RustBuild>,
    pub(super) compiled: Value,
    pub(super) invocation: Vec<String>,
    pub(super) inventory_complete: bool,
}

fn cargo_artifacts(
    stdout: &[u8],
    graph: &CargoUnitGraph,
    root: &Path,
    target: &Path,
) -> Result<Vec<Value>, String> {
    let mut records = Vec::new();
    let mut artifacts = Vec::new();
    for line in stdout.split(|c| *c == b'\n').filter(|l| !l.is_empty()) {
        let value: Value = serde_json::from_slice(line).map_err(|e| e.to_string())?;
        if value["reason"] != "compiler-artifact" {
            continue;
        }
        let pkg = normalize_package_id(
            value["package_id"].as_str().ok_or("missing package ID")?,
            root,
        );
        let name = value["target"]["name"]
            .as_str()
            .ok_or("missing artifact name")?;
        let kind: Vec<String> =
            serde_json::from_value(value["target"]["kind"].clone()).map_err(|e| e.to_string())?;
        let selected = graph.roots.iter().any(|&i| {
            let u = &graph.units[i];
            u.pkg_id == pkg
                && u.target.name == name
                && u.target.kind == kind
                && value["features"] == json!(u.features)
                && value["profile"]["test"] == (u.mode == "test")
        });
        let record = CargoArtifactRecord {
            selected,
            package_id: pkg,
            crate_name: name.to_string(),
            kind,
            features: serde_json::from_value(value["features"].clone())
                .map_err(|e| e.to_string())?,
            profile: serde_json::from_value(value["profile"].clone()).map_err(|e| e.to_string())?,
        };
        let mut files = BTreeMap::new();
        for filename in value["filenames"]
            .as_array()
            .ok_or("missing Cargo filenames")?
        {
            let path = Path::new(filename.as_str().ok_or("invalid Cargo filename")?);
            let relative = path
                .strip_prefix(target)
                .map_err(|_| format!("artifact outside fresh build for {name}"))?;
            if files
                .insert(relative, sha256_file(path).map_err(|e| e.to_string())?)
                .is_some()
            {
                return Err(format!("duplicate artifact for {name}"));
            }
        }
        if files.is_empty() || value["fresh"] != false {
            return Err(format!("missing or stale Cargo artifact for {name}"));
        }
        artifacts.push(json!({"record":record,"files":files}));
        records.push(record);
    }
    check_artifacts(graph, &records).map_err(|e| e.to_string())?;
    artifacts.sort_by_cached_key(Value::to_string);
    Ok(artifacts)
}

fn matches_unit(root: &Path, unit: &CargoUnit, report: &RustExtractionReport) -> bool {
    let raw = &report.extraction;
    let Some(src) = unit.target.src_path.strip_prefix("<workspace>/") else {
        return false;
    };
    let Ok(src) = root.join(src).canonicalize() else {
        return false;
    };
    let mut features = unit.features.clone();
    features.sort();
    raw.crate_name == unit.target.name.replace('-', "_")
        && raw.rustc_args.iter().any(|arg| {
            !arg.starts_with('-') && root.join(arg).canonicalize().is_ok_and(|path| path == src)
        })
        && raw
            .cfg
            .iter()
            .any(|(key, value)| key == "test" && value.is_none())
            == (unit.mode == "test")
        && raw.features == features
        && raw.debug_assertions == unit.profile.debug_assertions
        && raw.overflow_checks == unit.profile.overflow_checks
}

fn cargo_command(
    ws: &LoadedWorkspaceFeatures,
    target: &Path,
    profile: &str,
    flags: &[String],
    defaults: bool,
) -> Result<Vec<String>, String> {
    let mut command = library_command(
        &ws.manifest_path,
        target,
        &ws.space.packages,
        profile,
        flags,
        defaults,
        None,
    )
    .map_err(|e| e.to_string())?;
    let kinds = &ws.features_cfg.target_kinds;
    if !kinds.is_empty() {
        let mut selectors = BTreeSet::new();
        for kind in kinds {
            selectors.insert(
                match kind.as_str() {
                    "lib" | "proc-macro" => "--lib",
                    "bin" => "--bins",
                    "example" => "--examples",
                    "bench" => "--benches",
                    _ => return Err(format!("unknown Cargo target kind {kind}")),
                }
                .to_owned(),
            );
        }
        let i = command
            .iter()
            .position(|a| a == "--lib")
            .ok_or("missing library selector")?;
        command.splice(i..=i, selectors);
    }
    Ok(command)
}

struct Selection {
    expected: BTreeSet<usize>,
    names: Vec<String>,
    benches: Vec<PathBuf>,
}

fn scope(
    ws: &LoadedWorkspaceFeatures,
    graph: &CargoUnitGraph,
    request: &FeatureRequest,
) -> Result<Selection, String> {
    let root = &ws.workspace_root;
    let mut expected = BTreeSet::new();
    let mut names = Vec::new();
    let mut benches = Vec::new();
    let mut enabled = BTreeSet::new();
    // Dev dependencies and normal dependencies can compile another
    // copy of a selected library with a different feature vector.
    for (i, unit) in graph.units.iter().enumerate() {
        if !graph.roots.iter().any(|&j| {
            let root = &graph.units[j];
            root.pkg_id == unit.pkg_id && root.target == unit.target && root.mode == unit.mode
        }) {
            continue;
        }
        let pkg = ws
            .space
            .package_ids
            .get(&unit.pkg_id)
            .ok_or("unexpected package in Cargo graph")?;
        let selected: BTreeSet<_> = unit.features.iter().map(|f| format!("{pkg}/{f}")).collect();
        if let Some(excluded) = ws.space.unstable.iter().find(|f| selected.contains(*f)) {
            return Err(format!("Cargo enabled excluded feature {excluded}"));
        }
        enabled.extend(selected);
        // Cargo also builds implicit library and binary test harnesses
        // for --benches. Keep their graph and artifact evidence only.
        if unit.mode == "test" {
            if unit.target.kind != ["bench"] {
                continue;
            }
            benches.push(
                root.join(
                    unit.target
                        .src_path
                        .strip_prefix("<workspace>/")
                        .ok_or("bench path outside workspace")?,
                ),
            );
        }
        expected.insert(i);
        names.push(unit.target.name.replace('-', "_"));
    }
    for axis in &request.features {
        if !enabled.contains(axis) {
            return Err(format!("Cargo did not enable requested axis {axis}"));
        }
    }
    for group in &ws.features_cfg.mutually_exclusive {
        if group.iter().filter(|axis| enabled.contains(*axis)).count() > 1 {
            return Err(format!(
                "incompatible Cargo selection in {group:?}, cannot certify"
            ));
        }
    }
    Ok(Selection {
        expected,
        names,
        benches,
    })
}

fn compiler_witness(
    key: &str,
    unit: &RustExtractionReport,
    artifacts: &[Value],
) -> Result<(bool, Value), String> {
    let raw = &unit.extraction;
    let inventory = raw
        .definition_ids
        .as_ref()
        .ok_or("missing definition inventory")?;
    let functions = raw
        .functions
        .iter()
        .map(|f| (&f.def_hash, &f.qualified_name))
        .collect::<BTreeMap<_, _>>();
    if functions
        .iter()
        .any(|(id, name)| inventory.get(*id) != Some(*name))
    {
        return Err(format!("unmatched compiler definition in {key}"));
    }
    let unsupported = inventory
        .iter()
        .filter(|(id, _)| !functions.contains_key(*id))
        .collect::<BTreeMap<_, _>>();
    let unmatched_instances = raw
        .instance_ids
        .as_deref()
        .ok_or("missing compiler instance inventory")?
        .iter()
        .filter(|(_, id)| !functions.contains_key(id))
        .count();
    let undeclared_calls = providers::calls(unit, artifacts)?;
    let complete = undeclared_calls.is_empty()
        && unsupported.is_empty()
        && unmatched_instances == 0
        && raw.proc_macros.is_empty()
        && raw.missing_error_sources.is_empty();
    let mut compiler = serde_json::to_value(raw).map_err(|e| e.to_string())?;
    compiler
        .as_object_mut()
        .ok_or("missing compiler evidence")?
        .remove("nonce");
    let witness = json!({
        "unit":key, "compiler_sha256":digest(&compiler)?,
        "undeclared_calls":undeclared_calls,
        "unsupported_definitions":unsupported,"unmatched_instances":unmatched_instances,
        "error_source_omissions":raw.missing_error_sources, "proc_macros":raw.proc_macros,
        "features":raw.features, "cfg":raw.cfg, "instance_ids":raw.instance_ids,
        "definitions":unit.units.iter().map(|d|&d.id).collect::<Vec<_>>(),
    });
    Ok((complete, witness))
}

impl Context<'_> {
    pub(super) fn capture(&self, name: &str, request: &FeatureRequest) -> Result<Capture, String> {
        let ws = self.workspace;
        let root = &ws.workspace_root;
        let profile = self
            .profile
            .cargo_profile
            .as_deref()
            .or(self.profile.mode.as_deref())
            .ok_or("missing Cargo profile")?;
        // Embedded OUT_DIR paths may affect the program. Give each request
        // the same path, but never reuse a directory or delete an existing one.
        let dir = tempfile::Builder::new()
            .prefix(&self.scratch_name)
            .rand_bytes(0)
            .tempdir()
            .map_err(|e| e.to_string())?;
        let receipts = dir.path().join("units");
        fs::create_dir(&receipts).map_err(|e| e.to_string())?;
        let target = dir.path().join("target");
        let flags = request
            .features
            .iter()
            .chain(&self.profile.features)
            .cloned()
            .collect::<Vec<_>>();
        let command = cargo_command(ws, &target, profile, &flags, request.defaults)?;
        let graph = resolve_units(&command, root, &self.env).map_err(|e| e.to_string())?;
        let Selection {
            mut expected,
            names,
            benches,
        } = scope(ws, &graph, request)?;
        let driver = PinnedDriver::locate_and_pin(&self.driver.path, Some(&self.driver.sha256))
            .map_err(|e| e.to_string())?;
        let nonce = generate_random_nonce().map_err(|e| e.to_string())?;
        let output = Command::new(&command[0])
            .args(&command[1..])
            .current_dir(root)
            .envs(&self.env)
            .env("RUSTC_WRAPPER", &driver.path)
            .env("CPP_CONTRACTS_RUST_FEATURE_TARGET", &target)
            .env("CPP_CONTRACTS_RUST_PRIMARY_UNITS", "1")
            .env_remove("CPP_CONTRACTS_RUST_LIBRARY_UNITS")
            .env(
                "CPP_CONTRACTS_RUST_BENCH_PATHS",
                std::env::join_paths(benches).map_err(|e| e.to_string())?,
            )
            .env("CPP_CONTRACTS_RUST_VERIFY_INSTANCES", "1")
            .env("CPP_CONTRACTS_RUST_VERIFY_INVENTORY", "1")
            .env("CPP_CONTRACTS_RUST_TARGET_CRATE", names.join(","))
            .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &receipts)
            .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", &nonce)
            .env_remove("CPP_CONTRACTS_RUST_MEMORY")
            .env_remove("CPP_CONTRACTS_RUST_COVERAGE")
            .env_remove("CPP_CONTRACTS_RUST_VERIFY_DEPS")
            .env_remove("CPP_CONTRACTS_RUST_SPECIALIZATIONS")
            .output()
            .map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "Cargo failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let artifacts = cargo_artifacts(&output.stdout, &graph, root, &target)?;
        let mut units = BTreeMap::new();
        let mut builds = BTreeMap::new();
        let mut evidence = BTreeMap::new();
        let mut inventory_complete = true;
        for entry in fs::read_dir(&receipts).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let data = read_regular_to_string(&path).map_err(|e| e.to_string())?;
            let unit = parse_driver_output(&data, &nonce, profile).map_err(|e| e.to_string())?;
            let raw = &unit.extraction;
            let mut metadata = raw
                .rustc_args
                .iter()
                .filter_map(|x| x.strip_prefix("metadata="));
            let id = metadata.next().ok_or("missing rustc metadata")?;
            let key = format!("{}-{id}", raw.crate_name);
            if path != receipts.join(format!("{key}.json"))
                || metadata.next().is_some()
                || raw.target_triple != ws.space.target
            {
                return Err(format!(
                    "wrong compiler identity, target or codegen inventory for {key}"
                ));
            }
            let matches = expected
                .iter()
                .copied()
                .filter(|i| matches_unit(root, &graph.units[*i], &unit))
                .collect::<Vec<_>>();
            let [i] = matches.as_slice() else {
                return Err(format!(
                    "unmatched or ambiguous compiler unit {key} with features {:?}",
                    raw.features
                ));
            };
            expected.remove(i);
            let selected = &graph.units[*i];
            let (complete, witness) = compiler_witness(&key, &unit, &artifacts)?;
            inventory_complete &= complete;
            evidence.insert(*i, witness);
            let target_name = &selected.target.name;
            let target_kind = match selected.target.kind.first().map(String::as_str) {
                Some("lib" | "rlib" | "staticlib" | "cdylib" | "dylib" | "proc-macro") => {
                    RustTargetKind::Lib
                }
                Some("bin") => RustTargetKind::Bin(target_name.clone()),
                Some("bench") => RustTargetKind::Bench(target_name.clone()),
                Some("example") => RustTargetKind::Example(target_name.clone()),
                _ => return Err(format!("unexpected Cargo root {target_name}")),
            };
            let cfg = DriverConfig {
                manifest_path: ws.manifest_path.clone(),
                packages: ws.space.packages.clone(),
                profile: profile.to_owned(),
                features: flags.clone(),
                no_default_features: !request.defaults,
                toolchain: Some(PINNED_NIGHTLY.into()),
                target_dir: target.clone(),
                mode: DriverMode::Build,
                target_kind,
                extra_cfgs: self.profile.cfgs.clone(),
                rustflags: self.profile.rustflags.clone(),
            };
            let selection = FeatureSelection {
                plan_sha256: digest(&command)?,
                request: 0,
            };
            let package = &ws.space.package_ids[&selected.pkg_id];
            builds.insert(
                *i,
                rust_build_evidence(&unit, &driver, &cfg, package, name, Some(selection), None)?,
            );
            units.insert(*i, unit);
        }
        if !expected.is_empty() || units.is_empty() {
            return Err(format!("missing compiler roots {expected:?}"));
        }
        Ok(Capture {
            units: units.into_values().collect(),
            builds: builds.into_values().collect(),
            invocation: command,
            inventory_complete,
            compiled: json!({
                "driver_sha256":driver.sha256,
                "graph":graph,"artifacts":artifacts,"roots":evidence,
            }),
        })
    }
}
