//! Set reconciliation is independent of report order. In particular the
//! verdict count cannot serve as the denominator for a live workspace.
use super::*;
use contracts_verify::evidence::RustBuild;
use std::collections::BTreeSet;

pub(super) fn check_profiles<'a>(
    expected: impl Iterator<Item = &'a String>,
    submitted: impl Iterator<Item = &'a String>,
) -> Result<(), String> {
    let live: BTreeSet<_> = expected.collect();
    let provided: BTreeSet<_> = submitted.collect();
    if live != provided {
        return Err(json!({
            "obligation": "Rust profile inventory",
            "missing": live.difference(&provided).collect::<Vec<_>>(),
            "unexpected": provided.difference(&live).collect::<Vec<_>>(),
        })
        .to_string());
    }
    Ok(())
}

type CargoKey<'a> = (&'a str, &'a [String]);

fn index(report: &VerificationReceipt) -> Result<BTreeMap<CargoKey<'_>, &RustBuild>, String> {
    let mut builds = BTreeMap::new();
    let mut ids = BTreeSet::new();
    for build in &report.rust_builds {
        let key = (build.package.as_str(), build.target.as_slice());
        if builds.insert(key, build).is_some() {
            return Err(format!(
                "duplicate Cargo build {key:?} in {}",
                report.profile
            ));
        }
        let n = build.target_ids.len();
        if n != build.annotations.len()
            || n != build.delegations.len()
            || n != build.structured.len()
        {
            return Err(format!(
                "incomplete target metadata for {key:?} in {}",
                report.profile
            ));
        }
        for id in &build.target_ids {
            if !ids.insert(id) {
                return Err(format!("duplicate target {id} in {}", report.profile));
            }
        }
    }
    Ok(builds)
}

fn compare_build(a: &RustBuild, b: &RustBuild, differences: &mut Vec<Value>) {
    let build = (&b.package, &b.target);
    if a.profile != b.profile
        || a.cargo_profile != b.cargo_profile
        || a.crate_name != b.crate_name
        || a.target_triple != b.target_triple
        || a.cargo_check != b.cargo_check
        || a.feature_selection != b.feature_selection
        || a.features != b.features
        || a.no_default_features != b.no_default_features
        || a.dependencies != b.dependencies
        || a.resolved_providers != b.resolved_providers
        || a.direct_contracts != b.direct_contracts
        || a.compiler_sha256 != b.compiler_sha256
    {
        differences.push(json!({
            "obligation": "compiler inputs, dependency or MIR evidence",
            "build": build, "crate": b.crate_name,
            "submitted": a.compiler_sha256, "live": b.compiler_sha256
        }));
    }
    if a.poll_dispatch != b.poll_dispatch {
        differences.push(json!({"build": build, "reason": "changed concrete poll dispatch"}));
    }
    if a.memory != b.memory {
        differences.push(json!({"build": build, "reason": "missing or changed Rust memory evidence"}));
    }
    let specialization = match (&a.specializations, &b.specializations) {
        (Some(old), Some(live)) => old.difference(live),
        (None, None) => None,
        _ => Some("missing or unexpected specialization evidence".to_owned()),
    };
    if let Some(reason) = specialization {
        differences.push(json!({"build": build, "reason": reason}));
    }
    if a.instance_ids != b.instance_ids {
        let submitted = a.instance_ids.iter().flatten().collect::<BTreeSet<_>>();
        let live = b.instance_ids.iter().flatten().collect::<BTreeSet<_>>();
        if submitted != live
            || a.instance_ids.as_ref().map(Vec::len) != b.instance_ids.as_ref().map(Vec::len)
        {
            differences.push(json!({
                "obligation": "rustc codegen instances",
                "build": build,
                "missing": live.difference(&submitted).collect::<Vec<_>>(),
                "unexpected": submitted.difference(&live).collect::<Vec<_>>(),
                "submitted": a.instance_ids.as_ref().map(Vec::len),
                "live": b.instance_ids.as_ref().map(Vec::len),
            }));
        }
    }
    let mut submitted = a
        .target_ids
        .iter()
        .enumerate()
        .map(|(i, id)| (id, i))
        .collect::<BTreeMap<_, _>>();
    for (i, id) in b.target_ids.iter().enumerate() {
        let reason = match submitted.remove(id) {
            None => "missing definition",
            Some(j) if a.annotations[j] != b.annotations[i] => "changed specification",
            Some(j) if a.structured[j] != b.structured[i] => "changed structured obligation",
            Some(_) if a.registrations.get(id) != b.registrations.get(id) => {
                "changed pending registration"
            }
            Some(_) if a.resolutions.get(id) != b.resolutions.get(id) => "changed waker resolution",
            Some(j) if a.delegations[j] != b.delegations[i] => "changed call or drop evidence",
            Some(_) => continue,
        };
        differences.push(json!({"build": build, "target": id, "reason": reason}));
    }
    for id in submitted.keys() {
        differences.push(json!({"build": build, "target": id, "reason": "unexpected definition"}));
    }
}

/// The caller first checks the submitted seal and counters. The live receipt
/// comes from fresh verification with the declared profile's compiler flags.
pub(super) fn compare(
    submitted: &VerificationReceipt,
    live: &VerificationReceipt,
) -> Result<(), String> {
    let mut differences = Vec::new();
    if submitted.profile != live.profile
        || submitted.suite != live.suite
        || submitted.library_manifest_sha256 != live.library_manifest_sha256
    {
        differences.push(json!({"reason": "profile, suite or AnTT manifest differs"}));
    }
    let mut builds = index(submitted)?;
    for (key, build) in index(live)? {
        match builds.remove(&key) {
            Some(other) => compare_build(other, build, &mut differences),
            None => differences.push(json!({"build": key, "reason": "missing Cargo build"})),
        }
    }
    for key in builds.keys() {
        differences.push(json!({"build": key, "reason": "unexpected Cargo build"}));
    }
    let mut targets = BTreeMap::new();
    for verdict in &submitted.verdicts {
        if targets.insert(&verdict.target_id, verdict).is_some() {
            return Err(format!(
                "duplicate verdict for {} in {}",
                verdict.target_id, live.profile
            ));
        }
    }
    for v in &live.verdicts {
        let reason = match targets.remove(&v.target_id) {
            None => "missing verdict",
            Some(other) if other == v => continue,
            Some(other) if other.progress != v.progress => "changed progress verdict",
            Some(other) if other.active_boundaries != v.active_boundaries => "changed premise",
            Some(other) if other.domain != v.domain => "changed verification domain",
            Some(_) => "changed verdict or proof evidence",
        };
        differences
            .push(json!({"target": v.target_id, "name": v.qualified_name, "reason": reason}));
    }
    for id in targets.keys() {
        differences.push(json!({"target": id, "reason": "unexpected verdict"}));
    }
    if differences.is_empty() {
        Ok(())
    } else {
        Err(json!({
            "obligation": "Rust target inventory",
            "profile": live.profile,
            "differences": differences
        })
        .to_string())
    }
}
