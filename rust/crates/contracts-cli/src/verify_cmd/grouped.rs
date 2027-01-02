//! Cargo accepts several example or benchmark targets for the same package and feature
//! selection. Keep a separate compiler receipt for each of them.
use super::*;
use contracts_frontend_rust::{parse_driver_output, DriverInvocationPlan, RustExtractionReport};

pub(super) fn group(
    start: usize,
    builds: &[(usize, Vec<String>)],
    targets: &[(String, RustTargetKind, Vec<String>)],
) -> Vec<usize> {
    let (first, features) = &builds[start];
    let (package, initial, _) = &targets[*first];
    let mut names = BTreeSet::new();
    builds[start..]
        .iter()
        .take_while(|(index, selected)| {
            let (pkg, kind, _) = &targets[*index];
            selected == features
                && package == pkg
                && matches!(
                    (initial, kind),
                    (RustTargetKind::Example(_), RustTargetKind::Example(_))
                        | (RustTargetKind::Bench(_), RustTargetKind::Bench(_))
                )
                && names.insert(kind.target_crate_name(pkg))
        })
        .map(|(index, _)| *index)
        .collect()
}

pub(super) fn extract(
    config: &DriverConfig,
    plan: &DriverInvocationPlan,
    group: &[usize],
    targets: &[(String, RustTargetKind, Vec<String>)],
) -> Result<BTreeMap<usize, RustExtractionReport>, String> {
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    let mut expected = BTreeMap::new();
    let mut cmd = Command::new(&plan.program);
    cmd.args(&plan.args);
    for (position, &index) in group.iter().enumerate() {
        let (package, kind, _) = &targets[index];
        // Apply the same validation to every target before extending the
        // first Cargo invocation with additional target selections.
        if position != 0 {
            let mut next = config.clone();
            next.target_kind = kind.clone();
            build_driver_plan(
                &next,
                plan.driver.clone(),
                plan.output_path.clone(),
                &plan.nonce,
            )
            .map_err(|e| e.to_string())?;
            cmd.args(kind.cargo_args());
        }
        let name = kind.target_crate_name(package);
        if expected.insert(name.clone(), index).is_some() {
            return Err(format!("ambiguous target crate {name}"));
        }
    }
    PinnedDriver::locate_and_pin(&plan.driver.path, Some(&plan.driver.sha256))
        .map_err(|e| e.to_string())?;
    let result = cmd
        .envs(&plan.env)
        .env_remove("CPP_CONTRACTS_RUST_COVERAGE")
        .env_remove("CPP_CONTRACTS_RUST_VERIFY_INSTANCES")
        .env_remove("CPP_CONTRACTS_RUST_SPECIALIZATIONS")
        .env_remove("CPP_CONTRACTS_RUST_MEMORY")
        .env_remove("CPP_CONTRACTS_RUST_VERIFY_DEPS")
        .env_remove("CPP_CONTRACTS_RUST_LIBRARY_UNITS")
        .env("CPP_CONTRACTS_RUST_PRIMARY_UNITS", "1")
        .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", work.path())
        .env(
            "CPP_CONTRACTS_RUST_TARGET_CRATE",
            expected.keys().cloned().collect::<Vec<_>>().join(","),
        )
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "grouped Cargo extraction failed: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    // Cargo's target metadata identifies the primary source independently
    // of the compiler wrapper. A dependency with a matching crate name
    // must never satisfy the request.
    let cargo_kind = match &config.target_kind {
        RustTargetKind::Example(_) => "example",
        RustTargetKind::Bench(_) => "bench",
        _ => return Err("unexpected target kind for grouped Cargo extraction".into()),
    };
    let mut sources = BTreeMap::new();
    for line in result
        .stdout
        .split(|b| *b == b'\n')
        .filter(|s| !s.is_empty())
    {
        let message: serde_json::Value = serde_json::from_slice(line).map_err(|e| e.to_string())?;
        if message["reason"] != "compiler-artifact"
            || message["target"]["kind"] != serde_json::json!([cargo_kind])
        {
            continue;
        }
        let name = message["target"]["name"]
            .as_str()
            .ok_or("missing target name")?
            .replace('-', "_");
        let source = message["target"]["src_path"]
            .as_str()
            .ok_or("missing target source")?;
        if message["fresh"] != false
            || !expected.contains_key(&name)
            || sources
                .insert(name.clone(), PathBuf::from(source))
                .is_some()
        {
            return Err(format!(
                "stale, unexpected or duplicate Cargo target {name}"
            ));
        }
    }
    let root = config
        .manifest_path
        .parent()
        .ok_or("missing workspace root")?;
    let mut reports = BTreeMap::new();
    for file in fs::read_dir(work.path()).map_err(|e| e.to_string())? {
        let path = file.map_err(|e| e.to_string())?.path();
        let raw = read_regular_to_string(&path).map_err(|e| e.to_string())?;
        let report =
            parse_driver_output(&raw, &plan.nonce, &config.profile).map_err(|e| e.to_string())?;
        let unit = &report.extraction;
        let name = &unit.crate_name;
        let index = expected
            .remove(name)
            .ok_or_else(|| format!("unexpected or duplicate target {name}"))?;
        let mut metadata = unit
            .rustc_args
            .iter()
            .filter_map(|s| s.strip_prefix("metadata="));
        let hash = metadata.next().ok_or("missing target metadata")?;
        if metadata.next().is_some()
            || path != work.path().join(format!("{name}-{hash}.json"))
            || !sources
                .get(name)
                .is_some_and(|src| unit.rustc_args.iter().any(|arg| root.join(arg) == *src))
        {
            return Err(format!("wrong compiler unit for target {name}"));
        }
        reports.insert(index, report);
    }
    if !expected.is_empty() {
        return Err(format!("missing target receipts for {:?}", expected.keys()));
    }
    Ok(reports)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_join_distinct_examples_of_one_package_and_feature_selection() {
        let example = |pkg: &str, name: &str| {
            (
                pkg.to_string(),
                RustTargetKind::Example(name.into()),
                vec![],
            )
        };
        let targets = vec![
            example("a", "one"),
            example("a", "two-words"),
            example("a", "two_words"),
            example("b", "other"),
            example("b", "extra"),
            ("b".into(), RustTargetKind::Lib, vec![]),
        ];
        let builds = vec![
            (0, vec![]),
            (1, vec![]),
            (2, vec![]),
            (3, vec![]),
            (4, vec!["x".into()]),
            (5, vec!["x".into()]),
        ];
        assert_eq!(group(0, &builds, &targets), [0, 1]);
        assert_eq!(group(2, &builds, &targets), [2]);
        assert_eq!(group(3, &builds, &targets), [3]);
        assert_eq!(group(4, &builds, &targets), [4]);
        assert!(group(5, &builds, &targets).is_empty());
        let targets = vec![
            example("a", "demo"),
            ("a".into(), RustTargetKind::Bench("fast".into()), vec![]),
            ("a".into(), RustTargetKind::Bench("slow".into()), vec![]),
        ];
        assert_eq!(group(0, &builds[..3], &targets), [0]);
        assert_eq!(group(1, &builds[..3], &targets), [1, 2]);
    }
}
