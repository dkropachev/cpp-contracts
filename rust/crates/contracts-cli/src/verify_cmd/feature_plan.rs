use super::{parse_shard_spec, ContractsConfig, RustTargetKind};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Cell {
    pub profile: usize,
    pub request: usize,
    pub builds: Vec<(usize, Vec<String>)>,
}

pub(super) fn plan(
    profiles: &[(String, String)],
    requests: &[(Vec<String>, bool)],
    targets: &[(String, RustTargetKind, Vec<String>)],
    config: Option<&ContractsConfig>,
    shard: Option<&str>,
) -> Result<Vec<Cell>, String> {
    let (k, n) = shard.map(parse_shard_spec).transpose()?.unwrap_or((1, 1));
    if n > requests.len() {
        return Err(format!("too few feature-plan requests for {n} shards"));
    }
    // The final request of each round-robin partition supplements missing
    // required features. These are exactly the last N requests of the final
    // profile. Preserve those inputs independently of where we schedule them.
    let mut cells = Vec::new();
    let mut seen = BTreeSet::new();
    for (profile, (label, cargo_profile)) in profiles.iter().enumerate() {
        let flags = config
            .and_then(|c| c.profiles.get(label))
            .map(|p| (&p.cfgs, &p.rustflags));
        for (request, (features, no_default)) in requests.iter().enumerate() {
            let supplement = profile + 1 == profiles.len() && request >= requests.len() - n;
            let mut builds = Vec::new();
            for (target, (pkg, kind, required)) in targets.iter().enumerate() {
                let mut projected: Vec<String> = features
                    .iter()
                    .filter_map(|f| match f.split_once('/') {
                        Some((p, feat)) if p == pkg => Some(feat.to_string()),
                        Some(_) => None,
                        None => Some(f.clone()),
                    })
                    .collect();
                if supplement {
                    projected.extend(required.iter().cloned());
                } else if !required.iter().all(|f| projected.contains(f)) {
                    continue;
                }
                projected.sort();
                projected.dedup();
                // The target index identifies the package, kind and target name.
                // CLI cfgs apply equally to every profile in this invocation.
                // Library extractions also supply callee proofs for other
                // targets in the same cell. Keep the original partition's
                // library context even when a different worker owns the cell.
                // Executable targets can be deduplicated across partitions.
                let partition = matches!(kind, RustTargetKind::Lib).then_some(request % n);
                if seen.insert((
                    cargo_profile,
                    flags,
                    target,
                    no_default,
                    projected.clone(),
                    partition,
                )) {
                    builds.push((target, projected));
                }
            }
            if !builds.is_empty() {
                cells.push(Cell {
                    profile,
                    request,
                    builds,
                });
            }
        }
    }
    if n > cells.len() {
        return Err(format!(
            "only {} distinct nonempty feature-plan cells for {n} shards",
            cells.len()
        ));
    }
    if n == 1 {
        return Ok(cells);
    }

    // Keep each cell together for workspace call graph closure. Spread variants
    // of each Cargo target across workers, using total builds as a tie-breaker.
    // Schedule the largest cells first, then execute in original plan order.
    cells.sort_by_key(|c| Reverse(c.builds.len()));
    let mut loads = vec![BTreeMap::<usize, usize>::new(); n];
    let mut totals = vec![0; n];
    cells.retain(|cell| {
        let owner = (0..n)
            .min_by_key(|&i| {
                let variants: usize = cell
                    .builds
                    .iter()
                    .filter_map(|(t, _)| loads[i].get(t))
                    .sum();
                (variants, totals[i])
            })
            .expect("at least one shard");
        for (target, _) in &cell.builds {
            *loads[owner].entry(*target).or_default() += 1;
        }
        totals[owner] += cell.builds.len();
        owner == k - 1
    });
    cells.sort_by_key(|c| (c.profile, c.request));
    Ok(cells)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shards_partition_executable_builds_and_keep_cells_together() {
        let profiles = [
            ("dev".into(), "dev".into()),
            ("release".into(), "release".into()),
        ];
        let targets = [
            ("a".into(), RustTargetKind::Bin("app".into()), vec![]),
            ("b".into(), RustTargetKind::Example("demo".into()), vec![]),
            ("b".into(), RustTargetKind::Bin("tool".into()), vec![]),
        ];
        let requests = [
            (vec![], false),
            (vec![], true),
            (vec!["a/x".into(), "a/x".into()], true),
            (vec!["b/y".into()], true),
            (vec!["a/x".into(), "b/y".into()], true),
        ];
        let run = |shard| plan(&profiles, &requests, &targets, None, shard).unwrap();
        let full = run(None);
        assert_eq!(full.len(), 8);
        assert_eq!(full[2].builds, [(0, vec!["x".to_string()])]);
        assert_eq!(
            full[3].builds,
            [(1, vec!["y".to_string()]), (2, vec!["y".to_string()])]
        );
        let mut combined = Vec::new();
        for spec in ["1/3", "2/3", "3/3"] {
            let shard = run(Some(spec));
            assert_eq!(shard, run(Some(spec)));
            assert_eq!(shard.iter().map(|c| c.builds.len()).sum::<usize>(), 6);
            combined.extend(shard);
        }
        combined.sort_by_key(|cell| (cell.profile, cell.request));
        assert_eq!(combined, full);
    }

    #[test]
    fn keep_library_callees_with_each_partitions_first_caller() {
        let profiles = [("dev".into(), "dev".into())];
        let targets = [
            ("caller".into(), RustTargetKind::Lib, vec![]),
            ("callee".into(), RustTargetKind::Lib, vec![]),
            ("other".into(), RustTargetKind::Bin("app".into()), vec![]),
        ];
        let requests = [
            (vec![], true),
            (vec!["caller/a".into()], true),
            (vec!["caller/b".into()], true),
        ];
        let mut cells: Vec<_> = ["1/2", "2/2"]
            .into_iter()
            .flat_map(|spec| plan(&profiles, &requests, &targets, None, Some(spec)).unwrap())
            .collect();
        cells.sort_by_key(|c| c.request);
        assert_eq!(cells.len(), 3);
        assert_eq!(cells[0].builds, [(0, vec![]), (1, vec![]), (2, vec![])]);
        assert_eq!(cells[1].builds, [(0, vec!["a".into()]), (1, vec![])]);
        assert_eq!(cells[2].builds, [(0, vec!["b".into()])]);
    }

    #[test]
    fn preserve_required_feature_variants_at_each_partition_tail() {
        let profiles = [("default".into(), "dev".into())];
        let targets = [
            ("p".into(), RustTargetKind::Lib, vec![]),
            (
                "p".into(),
                RustTargetKind::Bench("bench".into()),
                vec!["z".into()],
            ),
        ];
        let requests = ["a", "z", "b", "c"].map(|f| (vec![f.into()], true));
        let mut variants = Vec::new();
        for spec in ["1/2", "2/2"] {
            let cells = plan(&profiles, &requests, &targets, None, Some(spec)).unwrap();
            for cell in cells {
                for (target, features) in cell.builds {
                    if target == 1 {
                        variants.push(features.join(","));
                    }
                }
            }
        }
        variants.sort();
        assert_eq!(variants, ["b,z", "c,z", "z"]);
    }

    #[test]
    fn reject_empty_partitions_after_projection() {
        let profiles = [("default".into(), "dev".into())];
        let targets = [("p".into(), RustTargetKind::Bin("app".into()), vec![])];
        let requests = [(vec![], true), (vec!["other/x".into()], true)];
        for spec in ["1/2", "2/2", "1/3"] {
            assert!(plan(&profiles, &requests, &targets, None, Some(spec)).is_err());
        }
    }
}
