//! Repeat the inventory's joint Cargo selection with ordinary MIR extraction.
//! Compiler output is always fresh. No verdict comes from the coverage graph.
use super::*;
use contracts_frontend_rust::{
    library_command, parse_driver_output, validate_coverage, ProfileCoverage, RustExtractionReport,
    WorkspaceCoverageReport,
};

pub(super) fn extract(
    path: &Path,
    manifest: &Path,
    profile: &str,
    libraries: BTreeSet<&str>,
    driver: &PinnedDriver,
    env: BTreeMap<String, String>,
    flags: Option<String>,
) -> Result<Vec<RustExtractionReport>, String> {
    let inventory: WorkspaceCoverageReport =
        serde_json::from_str(&read_regular_to_string(path).map_err(|e| e.to_string())?)
            .map_err(|e| format!("invalid library inventory: {e}"))?;
    validate_coverage(&inventory, None).map_err(|e| e.to_string())?;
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
    check_inputs(root, &inventory, selected)?;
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
    check_inputs(root, &inventory, selected)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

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
