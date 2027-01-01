//! Repeat the inventory's joint Cargo selection with ordinary MIR extraction.
//! Compiler output is always fresh. No verdict comes from the coverage graph.
use super::*;
use contracts_frontend_rust::{
    library_command, parse_driver_output, validate_coverage, ProfileCoverage, RustExtractionReport,
    WorkspaceCoverageReport,
};

pub(super) fn read_inventory(path: &Path) -> Result<WorkspaceCoverageReport, String> {
    let inventory: WorkspaceCoverageReport =
        serde_json::from_str(&read_regular_to_string(path).map_err(|e| e.to_string())?)
            .map_err(|e| format!("invalid library inventory: {e}"))?;
    validate_coverage(&inventory, None).map_err(|e| e.to_string())?;
    Ok(inventory)
}

pub(super) fn extract(
    inventory: &WorkspaceCoverageReport,
    manifest: &Path,
    profile: &str,
    libraries: BTreeSet<&str>,
    driver: &PinnedDriver,
    env: BTreeMap<String, String>,
    flags: Option<String>,
) -> Result<Vec<RustExtractionReport>, String> {
    let selected = inventory
        .profiles
        .iter()
        .find(|p| p.id == profile)
        .ok_or_else(|| format!("inventory does not cover Cargo profile {profile}"))?;
    let packages: Vec<_> = inventory
        .packages
        .values()
        .map(|p| p.package.clone())
        .collect();
    if libraries.is_empty() || libraries != packages.iter().map(String::as_str).collect() {
        return Err("library inventory and workspace library selection differ".into());
    }
    let root = manifest.parent().ok_or("missing manifest parent")?;
    check_inputs(root, inventory, selected)?;
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    let receipts = work.path().join("units");
    fs::create_dir(&receipts).map_err(|e| e.to_string())?;
    let nonce = generate_random_nonce().map_err(|e| e.to_string())?;
    let args = library_command(
        manifest,
        &work.path().join("target"),
        &packages,
        profile,
        &[],
        true,
        Some(PINNED_NIGHTLY),
    )
    .map_err(|e| e.to_string())?;
    let mut cmd = Command::new(&args[0]);
    cmd.args(&args[1..])
        .current_dir(root)
        .envs(env)
        .env("RUSTC_WRAPPER", &driver.path)
        .env("CARGO_INCREMENTAL", "0")
        .env("CPP_CONTRACTS_RUST_LIBRARY_UNITS", "1")
        .env(
            "CPP_CONTRACTS_RUST_TARGET_CRATE",
            inventory
                .packages
                .keys()
                .cloned()
                .collect::<Vec<_>>()
                .join(","),
        )
        .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &receipts)
        .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", &nonce)
        .env_remove("CPP_CONTRACTS_RUST_COVERAGE")
        .env_remove("CPP_CONTRACTS_RUST_VERIFY_DEPS");
    if let Some(flags) = flags {
        cmd.env("CARGO_ENCODED_RUSTFLAGS", flags);
    }
    let result = cmd.output().map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "joint library build failed: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    let mut units = BTreeMap::new();
    for entry in fs::read_dir(&receipts).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let raw = read_regular_to_string(&path).map_err(|e| e.to_string())?;
        let report = parse_driver_output(&raw, &nonce, profile).map_err(|e| e.to_string())?;
        let compiler = &report.extraction;
        let mut hashes = compiler
            .rustc_args
            .iter()
            .filter_map(|s| s.strip_prefix("metadata="));
        let hash = hashes.next().ok_or("missing Cargo metadata")?;
        let key = format!("{}-{hash}", compiler.crate_name);
        if hashes.next().is_some() || path != receipts.join(format!("{key}.json")) {
            return Err(format!("unexpected compiler output for {key}"));
        }
        validate_unit(selected, &key, &report)?;
        if units.insert(key.clone(), report).is_some() {
            return Err(format!("duplicate compiler unit {key}"));
        }
    }
    if !units.keys().eq(selected.invocations.keys()) || units.is_empty() {
        return Err(format!("incomplete compiler unit set for {profile}"));
    }
    check_inputs(root, inventory, selected)?;
    Ok(units.into_values().collect())
}

fn validate_unit(
    profile: &ProfileCoverage,
    key: &str,
    report: &RustExtractionReport,
) -> Result<(), String> {
    let expected = profile
        .invocations
        .get(key)
        .ok_or_else(|| format!("unrecognized compiler unit {key}"))?;
    let compiler = &report.extraction;
    if compiler.crate_name != expected.crate_name
        || compiler.target_triple != expected.target_triple
        || compiler.pointer_width != expected.pointer_width
        || compiler.opt_level != expected.opt_level
        || compiler.debug_assertions != expected.debug_assertions
        || compiler.overflow_checks != expected.overflow_checks
        || compiler.panic != expected.panic
        || compiler.features != expected.features
        || compiler.mir_stage != expected.mir_stage
    {
        return Err(format!("configuration mismatch for {key}"));
    }
    for item in &compiler.compiler_items {
        let Some(def) = profile.definitions.get(&item.def_hash) else {
            return Err(format!("unrecognized compiler item {}", item.def_hash));
        };
        if def.unit != key
            || def.name != item.qualified_name
            || def.kind != item.kind
            || def.stage != item.stage
            || (item.stage == "declaration"
                && def.visibility.as_deref() != item.details["visibility"].as_str())
            || def.source_file != item.source.begin.file
        {
            return Err(format!("compiler item mismatch for {}", item.def_hash));
        }
    }
    let mut bodies: BTreeMap<_, _> = profile
        .definitions
        .iter()
        .filter(|(_, d)| {
            d.unit == key && matches!(d.kind.as_str(), "Fn" | "AssocFn") && d.stage != "declaration"
        })
        .collect();
    for unit in &report.units {
        let raw = &compiler.functions[unit.function_index];
        let definition = bodies
            .remove(&raw.def_hash)
            .ok_or_else(|| format!("unrecognized rustc definition {}", raw.def_hash))?;
        let annotation = unit
            .annotation
            .as_ref()
            .map(contracts_schema::canonical_json_sha256)
            .transpose()
            .map_err(|e| e.to_string())?;
        if definition.name != raw.qualified_name || annotation != definition.annotation {
            return Err(format!(
                "definition or contract mismatch for {}",
                raw.def_hash
            ));
        }
    }
    if !bodies.is_empty() {
        return Err(format!("{} missing bodies for {key}", bodies.len()));
    }
    Ok(())
}

fn check_inputs(
    root: &Path,
    inventory: &WorkspaceCoverageReport,
    profile: &ProfileCoverage,
) -> Result<(), String> {
    let sources = profile
        .invocations
        .values()
        .flat_map(|c| c.inputs.iter())
        .filter_map(|(file, digest)| file.strip_prefix("<workspace>/").map(|rel| (rel, digest)));
    let manifests = inventory
        .cargo_inputs
        .iter()
        .map(|(file, digest)| (file.as_str(), digest));
    let mut seen = BTreeMap::new();
    for (rel, expected) in sources.chain(manifests) {
        let path = Path::new(rel);
        if path
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
        {
            return Err(format!("invalid inventory input path {rel}"));
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = seen.entry(rel) {
            let file = input_path(root, path, inventory.cargo_inputs.contains_key(rel))?;
            entry.insert(sha256_file(&file).map_err(|e| e.to_string())?);
        }
        if &seen[rel] != expected {
            return Err(format!("inventory input changed: {rel}"));
        }
    }
    Ok(())
}

fn input_path(root: &Path, path: &Path, manifest: bool) -> Result<PathBuf, String> {
    let file = root.join(path);
    // Match coverage's handling of compiler inputs such as include_str!
    // documentation links. Manifests and parent directories stay strict.
    let file = if file.is_symlink() && !manifest {
        reject_symlink_ancestors(file.parent().ok_or("missing input parent")?, None)
            .map_err(|e| e.to_string())?;
        let resolved = fs::canonicalize(&file).map_err(|e| e.to_string())?;
        if !resolved.starts_with(root) {
            return Err(format!(
                "compiler input escapes workspace: {}",
                path.display()
            ));
        }
        resolved
    } else {
        file
    };
    reject_symlink_ancestors(&file, None).map_err(|e| e.to_string())?;
    Ok(file)
}

/// Gate mode never reads a verdict from disk. Repeat the joint selection
/// and keep the proof result in memory through policy evaluation.
pub(crate) fn replay_gate(
    req: &mut contracts_gate::CoverageGateRequest,
    output: &Path,
) -> Result<(), String> {
    replay_libraries(req,output,false)
}

/// Standalone assessments can deduplicate identical kernel inputs within a
/// process. The release gate always invokes the uncached path above.
pub(crate) fn replay_libraries(
    req: &mut contracts_gate::CoverageGateRequest,
    output: &Path,
    deduplicate: bool,
) -> Result<(), String> {
    let root = &req.repo_root;
    let path = req
        .rust_coverage_path
        .as_ref()
        .ok_or("missing Rust inventory")?;
    let manifest = root.join("Cargo.toml");
    reject_symlink_ancestors(&manifest, None).map_err(|e| e.to_string())?;
    reject_symlink_ancestors(output, None).map_err(|e| e.to_string())?;
    let registry_path = req
        .boundary_registry_path
        .as_ref()
        .ok_or("missing boundary registry")?;
    let (registry, _) = load_registry(registry_path, root, false).map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(resolve_toolchain(None, None, None)?);
    let runner = if deduplicate { runner.with_project_cache() } else { runner };
    let engine = VerificationEngine::new(runner)
        .with_check_error_sources(true)
        .with_deny_anti_masking(true)
        .with_boundaries(registry, root.clone());
    let driver = resolve_rust_driver_binary(None, root)?;
    let pinned = PinnedDriver::locate_and_pin(&driver, None).map_err(|e| e.to_string())?;
    let tc = verify_toolchain(PINNED_NIGHTLY).map_err(|e| e.to_string())?;
    let env = verify_driver_toolchain_match(&pinned, &tc).map_err(|e| e.to_string())?;
    let targets = resolve_manifest_targets(&manifest, None, true, false, false, false, None)?;
    let libraries: BTreeSet<_> = targets
        .iter()
        .filter(|(_, kind, _)| matches!(kind, RustTargetKind::Lib))
        .map(|(name, _, _)| name.as_str())
        .collect();
    let inventory = read_inventory(path)?;
    fs::create_dir(output).map_err(|e| format!("cannot create {}: {e}", output.display()))?;
    let mut proofs = Vec::new();
    for (name, config) in &req.declared_profiles {
        if name.is_empty()
            || !name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
        {
            return Err(format!("invalid Rust profile {name}"));
        }
        let cargo = config
            .cargo_profile
            .as_deref()
            .or(config.mode.as_deref())
            .unwrap_or_else(|| name.strip_prefix("rust-").unwrap_or(name));
        let flags =
            contracts_frontend_rust::encode_cargo_rustflags(&config.cfgs, &config.rustflags)
                .map_err(|e| e.to_string())?;
        let units = extract(
            &inventory,
            &manifest,
            cargo,
            libraries.clone(),
            &pinned,
            env.clone(),
            flags,
        )?;
        let proof = contracts_verify::rust_mir::source::LibraryReplay::run(&units, &engine, name)
            .map_err(|e| e.to_string())?;
        atomic_write_json(&output.join(format!("{name}.json")), proof.receipt())
            .map_err(|e| e.to_string())?;
        atomic_write_json(
            &output.join(format!("{name}.exits.json")),
            proof.nested_certificates(),
        )
        .map_err(|e| e.to_string())?;
        proofs.push(proof);
    }
    req.install_rust_replays(inventory, proofs)
        .map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn live_gate_proofs_cannot_be_combined_with_imported_claims() {
        let base = ["contracts", "gate", "--rust-library-proofs", "proofs"];
        assert!(Cli::try_parse_from(base).is_err());
        let args = [base.as_slice(), &["--rust-coverage", "inventory.json"]].concat();
        Cli::try_parse_from(&args).unwrap();
        for flag in [
            "--profile-reports",
            "--boundary-report",
            "--clean-reference",
            "--incremental",
        ] {
            let mut hybrid = args.clone();
            hybrid.extend([flag, "import.json"]);
            assert!(Cli::try_parse_from(hybrid).is_err());
        }
    }

    #[cfg(unix)]
    #[test]
    fn only_compiler_inputs_can_link_to_files_within_the_workspace() {
        use std::os::unix::fs::symlink;
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("workspace");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("guide.md"), "guide").unwrap();
        fs::write(tmp.path().join("outside.md"), "outside").unwrap();
        symlink("guide.md", root.join("readme.md")).unwrap();
        symlink("../outside.md", root.join("external.md")).unwrap();
        let doc = Path::new("readme.md");
        assert_eq!(
            input_path(&root, doc, false).unwrap(),
            root.join("guide.md")
        );
        assert!(input_path(&root, doc, true).is_err());
        assert!(input_path(&root, Path::new("external.md"), false).is_err());
    }

    #[test]
    fn joint_build_requires_full_selection_and_forwards_inventory() {
        let tmp = tempfile::tempdir().unwrap();
        let args = [
            "contracts",
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--library-inventory",
            "coverage.json",
        ];
        let cli = Cli::try_parse_from(args).unwrap();
        let crate::cli::Commands::Verify(verify) = &cli.command else {
            panic!()
        };
        let mapped = build_delegated_verify_args(&cli, verify, tmp.path()).unwrap();
        assert!(mapped
            .windows(2)
            .any(|p| p[0] == "--library-inventory" && p[1].ends_with("/coverage.json")));
        for incompatible in ["--all-targets", "--cargo-check", "--feature-plan"] {
            assert!(Cli::try_parse_from(args.into_iter().chain([incompatible])).is_err());
        }
    }
}
