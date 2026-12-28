//! Cargo requests include every explicit switch plus the default-feature bit.
//! Forwarding between unconditional dependencies only helps schedule probes.
//! It cannot establish that the selected builds produce equivalent code.
use crate::{
    features::{self, EXTENSIONS, PACKAGES},
    io, Result,
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Deserialize)]
struct Metadata {
    workspace_root: PathBuf,
    packages: Vec<Package>,
}
#[derive(Deserialize)]
struct Package {
    name: String,
    id: String,
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
    features: BTreeMap<String, Vec<String>>,
}
#[derive(Deserialize)]
struct Dependency {
    name: String,
    rename: Option<String>,
    kind: Option<String>,
    target: Option<String>,
    optional: bool,
    path: Option<PathBuf>,
}
type Edges = BTreeMap<String, BTreeSet<String>>;

fn implications(packages: &[Package], axes: &BTreeSet<String>) -> (Edges, BTreeSet<String>) {
    let by_path: BTreeMap<_, _> = packages
        .iter()
        .map(|p| (p.manifest_path.parent().unwrap(), p.name.as_str()))
        .collect();
    let mut edges: Edges = axes
        .iter()
        .map(|a| (a.clone(), BTreeSet::from([a.clone()])))
        .collect();
    let mut external = BTreeSet::new();
    for p in packages {
        let local: BTreeMap<_, _> = p
            .dependencies
            .iter()
            .filter(|d| d.kind.is_none() && d.target.is_none() && !d.optional)
            .filter_map(|d| {
                Some((
                    d.rename.as_ref().unwrap_or(&d.name).as_str(),
                    *by_path.get(d.path.as_deref()?)?,
                ))
            })
            .collect();
        for (flag, enables) in &p.features {
            let name = format!("{}/{flag}", p.name);
            let Some(implied) = edges.get_mut(&name) else {
                continue;
            };
            for expr in enables {
                let target = if let Some((dep, feature)) = expr.split_once('/') {
                    format!("{}/{feature}", local.get(dep).copied().unwrap_or_default())
                } else {
                    format!("{}/{expr}", p.name)
                };
                if axes.contains(&target) {
                    implied.insert(target);
                } else {
                    external.insert(name.clone());
                }
            }
        }
    }
    for middle in axes {
        let onward = edges[middle].clone();
        for implied in edges.values_mut() {
            if implied.contains(middle) {
                implied.extend(onward.iter().cloned())
            }
        }
    }
    (edges, external)
}

// Count closed sets without enumerating billions of raw Cargo requests.
fn count(edges: &Edges) -> u64 {
    let axes: Vec<_> = edges.keys().collect();
    let forward: Vec<u64> = edges
        .values()
        .map(|row| {
            axes.iter()
                .enumerate()
                .filter(|(_, axis)| row.contains(**axis))
                .map(|(i, _)| 1u64 << i)
                .sum()
        })
        .collect();
    let backward: Vec<u64> = (0..axes.len())
        .map(|i| {
            forward
                .iter()
                .enumerate()
                .filter(|(_, bits)| *bits & (1 << i) != 0)
                .map(|(j, _)| 1u64 << j)
                .sum()
        })
        .collect();
    fn visit(
        remaining: u64,
        forward: &[u64],
        backward: &[u64],
        seen: &mut HashMap<u64, u64>,
    ) -> u64 {
        if remaining == 0 {
            return 1;
        }
        if let Some(n) = seen.get(&remaining) {
            return *n;
        }
        let i = (0..forward.len())
            .filter(|&n| remaining & (1 << n) != 0)
            .max_by_key(|&n| forward[n].count_ones())
            .unwrap();
        let n = visit(remaining & !forward[i], forward, backward, seen)
            + visit(remaining & !backward[i], forward, backward, seen);
        seen.insert(remaining, n);
        n
    }
    visit(
        (1 << axes.len()) - 1,
        &forward,
        &backward,
        &mut HashMap::new(),
    )
}

pub fn space(driver: &Path) -> Result<Value> {
    let output = Command::new("cargo")
        .current_dir(driver)
        .args([
            "+nightly-2026-08-20",
            "metadata",
            "--locked",
            "--no-deps",
            "--format-version",
            "1",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let metadata: Metadata = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
    if metadata.workspace_root != driver {
        return Err("different Cargo workspace".into());
    }
    let packages: Vec<_> = metadata
        .packages
        .into_iter()
        .filter(|p| PACKAGES.contains(&p.name.as_str()))
        .collect();
    let mut ids = BTreeMap::new();
    let mut inputs = BTreeMap::new();
    let mut axes = BTreeSet::new();
    for p in &packages {
        let suffix =
            p.id.rsplit_once('#')
                .ok_or("missing Cargo package fragment")?
                .1;
        let manifest = format!("{}/Cargo.toml", p.name);
        if p.manifest_path != driver.join(&manifest) || !p.id.starts_with("path+file:") {
            return Err("unexpected driver package".into());
        }
        ids.insert(format!("path+<workspace>/{}#{suffix}", p.name), &p.name);
        inputs.insert(manifest, io::sha256(&p.manifest_path)?);
        axes.extend(p.features.keys().map(|flag| format!("{}/{flag}", p.name)));
    }
    for name in ["Cargo.toml", "Cargo.lock"] {
        inputs.insert(name.to_string(), io::sha256(&driver.join(name))?);
    }
    if packages.len() != PACKAGES.len()
        || ids.len() != PACKAGES.len()
        || !EXTENSIONS.iter().all(|name| axes.remove(*name))
        || axes.len() >= 63
    {
        return Err("unexpected Cargo packages or extension flags".into());
    }
    let (edges, external) = implications(&packages, &axes);
    let space = json!({"packages":PACKAGES,"axes":axes,"unstable":EXTENSIONS,
        "target":"x86_64-unknown-linux-gnu","extensions":"all other targets and unstable features",
        "inputs":inputs,"implications":edges,"external_axes":external,"default_switch":[false,true],
        "package_ids":ids,"requests":1u64<<(axes.len()+1),"candidate_classes":count(&edges)});
    features::requests(driver, &space)?;
    Ok(space)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn implications_distinguish_optional_dependencies() {
        let packages:Vec<Package>=serde_json::from_value(json!([
            {"name":"app","id":"a","manifest_path":"/src/app/Cargo.toml",
            "dependencies":[{"name":"lib","path":"/src/lib","optional":false,"rename":"direct"},
                {"name":"lib","path":"/src/lib","optional":true,"rename":"opt"}],
            "features":{"a":["b"],"b":["direct/f"],"c":["opt/f"]}},
            {"name":"lib","id":"l","manifest_path":"/src/lib/Cargo.toml","dependencies":[],"features":{"f":[]}}
        ])).unwrap();
        let axes = BTreeSet::from(["app/a", "app/b", "app/c", "lib/f"].map(String::from));
        let (edges, external) = implications(&packages, &axes);
        assert_eq!(external, BTreeSet::from(["app/c".to_owned()]));
        assert_eq!(edges["app/a"].len(), 3);
        assert_eq!(count(&edges), 8);
    }
}
