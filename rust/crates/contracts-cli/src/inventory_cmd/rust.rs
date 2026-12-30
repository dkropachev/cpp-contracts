//! One ordinary rustc receipt names one primary library. Keep the package
//! selection and the per-package artifacts explicit for workspace manifests.
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, PinnedDriver,
    Translation,
};
use contracts_schema::RunManager;
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
}
#[derive(Deserialize)]
struct Package {
    name: String,
    targets: Vec<Target>,
}
#[derive(Deserialize)]
struct Target {
    kind: Vec<String>,
    src_path: PathBuf,
}

pub(super) struct Selection {
    pub packages: Vec<String>,
    libraries: Vec<String>,
    pub unobserved: Vec<String>,
}

pub(super) fn select(root: &Path, roots: &[String]) -> Result<Selection, String> {
    let output = Command::new("cargo")
        .current_dir(root)
        .args(["metadata", "--format-version", "1", "--no-deps", "--locked"])
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let metadata: Metadata = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
    let root = root.canonicalize().map_err(|e| e.to_string())?;
    let mut packages = Vec::new();
    let mut libraries = Vec::new();
    let mut unobserved = Vec::new();
    for package in metadata.packages {
        let mut selected = false;
        let mut library = false;
        for target in package.targets {
            let Ok(file) = target.src_path.strip_prefix(&root) else {
                continue;
            };
            if !roots.is_empty()
                && !roots
                    .iter()
                    .any(|prefix| prefix == "." || file.starts_with(prefix))
            {
                continue;
            }
            selected = true;
            if target.kind.iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "rlib" | "dylib" | "cdylib" | "staticlib"
                )
            }) {
                library = true;
            } else {
                // The ordinary wrapper excludes proc macros and build scripts.
                // A --lib build never selects binaries or integration tests.
                unobserved.push(file.to_string_lossy().into_owned());
            }
        }
        if selected {
            packages.push(package.name.clone());
        }
        if library {
            libraries.push(package.name);
        }
    }
    if libraries.is_empty() {
        return Err("no ordinary Cargo library under the selected source roots".into());
    }
    libraries.sort();
    packages.sort();
    unobserved.sort();
    unobserved.dedup();
    Ok(Selection {
        packages,
        libraries,
        unobserved,
    })
}

impl Selection {
    pub fn extract(
        &self,
        manager: &mut RunManager,
        manifest: &Path,
        driver: &PinnedDriver,
        profile_index: usize,
        profile: &str,
        features: &[String],
    ) -> Result<(usize, Value), String> {
        let toolchain: toml::Table =
            toml::from_str(include_str!("../../../../driver/rust-toolchain.toml"))
                .map_err(|e| e.to_string())?;
        let channel = toolchain["toolchain"]["channel"]
            .as_str()
            .ok_or("missing pinned driver toolchain")?;
        let mut rows = BTreeMap::new();
        let mut count = 0;
        for (index, name) in self.libraries.iter().enumerate() {
            let tag = format!("{profile_index}-{index}");
            let cfg = DriverConfig {
                manifest_path: manifest.to_owned(),
                packages: vec![name.clone()],
                profile: profile.into(),
                features: features.to_vec(),
                no_default_features: false,
                toolchain: Some(channel.into()),
                target_dir: manager.directory().join(format!("driver-target-{tag}")),
                coverage_mode: false,
                target_kind: contracts_frontend_rust::RustTargetKind::Lib,
                extra_cfgs: Vec::new(),
                rustflags: Vec::new(),
            };
            let output = manager.directory().join(format!("driver-raw-{tag}.json"));
            let nonce = generate_random_nonce().map_err(|e| e.to_string())?;
            let plan = build_driver_plan(&cfg, driver.clone(), output, nonce)
                .map_err(|e| e.to_string())?;
            let report = execute_driver_plan(&plan, profile).map_err(|e| format!("{name}: {e}"))?;
            let artifact = format!("rustc-{tag}.json");
            manager
                .add_artifact(&artifact, &report)
                .map_err(|e| e.to_string())?;
            let translated = report
                .units
                .iter()
                .filter(|row| matches!(&row.translation, Translation::Shared { .. }))
                .count();
            count += report.units.len();
            rows.insert(name,json!({"artifact":artifact, "fingerprint":report.fingerprint, "functions":report.units.len(),
                "translated":translated,"unsupported":report.units.len()-translated,"proof_status":report.proof_status}));
        }
        Ok((count, json!(rows)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn select_ordinary_libraries_and_keep_skipped_targets_visible() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::write(
            root.join("Cargo.toml"),
            r#"[workspace]
members = ["client", "codec", "macros", "tools"]
resolver = "2"
"#,
        )
        .unwrap();
        for name in ["client", "codec", "macros", "tools"] {
            let pkg = root.join(name);
            fs::create_dir_all(pkg.join("src")).unwrap();
            let library = if name == "macros" {
                "[lib]\nproc-macro = true\n"
            } else {
                ""
            };
            fs::write(
                pkg.join("Cargo.toml"),
                format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n{library}"),
            )
            .unwrap();
            fs::write(pkg.join("src/lib.rs"), "").unwrap();
        }
        assert!(Command::new("cargo")
            .args(["generate-lockfile", "--offline"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
        let roots = ["client/src", "codec/src", "macros/src"].map(String::from);
        let selected = select(root, &roots).unwrap();
        assert_eq!(selected.packages, ["client", "codec", "macros"]);
        assert_eq!(selected.libraries, ["client", "codec"]);
        assert_eq!(selected.unobserved, ["macros/src/lib.rs"]);
        assert!(select(root, &["macros/src".into()]).is_err());
        assert!(select(root, &["missing".into()]).is_err());
        assert_eq!(select(root, &[".".into()]).unwrap().libraries.len(), 3);
    }
}
