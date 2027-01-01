//! Cleaning a library after its dependants have built makes Cargo rebuild
//! those dependants. Prefer dependencies first, without changing which
//! targets, features or compiler invocations the plan selects.
use super::*;

pub(super) fn package_order(
    metadata: &serde_json::Value,
    targets: &[(String, RustTargetKind, Vec<String>)],
) -> BTreeMap<String, usize> {
    let mut pending = BTreeMap::new();
    for (name, _, _) in targets {
        pending.entry(name.as_str()).or_insert_with(BTreeSet::new);
    }
    for package in metadata["packages"].as_array().into_iter().flatten() {
        let Some(name) = package["name"].as_str() else {
            continue;
        };
        let Some(deps) = pending.get_mut(name) else {
            continue;
        };
        for dep in package["dependencies"].as_array().into_iter().flatten() {
            if dep["kind"] != "dev" && dep["path"].is_string() {
                if let Some(id) = dep["name"].as_str() {
                    deps.insert(id);
                }
            }
        }
    }
    let mut result = BTreeMap::new();
    while !pending.is_empty() {
        // Optional and target-specific dependency declarations can form a
        // cycle even for valid builds. They are only scheduling hints.
        let next = pending
            .iter()
            .find(|(_, deps)| deps.iter().all(|d| !pending.contains_key(d)))
            .or_else(|| pending.first_key_value())
            .unwrap()
            .0;
        result.insert((*next).to_owned(), result.len());
        pending.remove(*next);
    }
    result
}
