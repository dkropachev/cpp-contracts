//! One ordinary rustc receipt names one primary library. Keep the package
//! selection and the per-package artifacts explicit for workspace manifests.
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode, PinnedDriver,
    Translation,
};
use contracts_schema::RunManager;
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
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

/// Select workspace packages that provide a library or proc-macro target for
/// `--workspace-coverage`. When `configured_packages` is non-empty (for
/// example `[features].packages` in a multi-target workspace that also lists
/// binary-only or example-only packages), validate every configured package
/// name against workspace metadata and retain only packages with a `lib`,
/// `rlib`, or `proc-macro` target.
pub(super) fn select_coverage_packages(
    root: &Path,
    configured_packages: Option<&[String]>,
    roots: &[String],
) -> Result<Vec<String>, String> {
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

    let mut all_names = BTreeSet::new();
    let mut coverage_eligible = BTreeSet::new();
    let mut root_selected = BTreeSet::new();

    for package in &metadata.packages {
        all_names.insert(package.name.clone());
        let has_cov_target = package.targets.iter().any(|t| {
            t.kind
                .iter()
                .any(|k| matches!(k.as_str(), "lib" | "rlib" | "proc-macro"))
        });
        if has_cov_target {
            coverage_eligible.insert(package.name.clone());
        }
        let in_roots = package.targets.iter().any(|t| {
            let Ok(file) = t.src_path.strip_prefix(&root) else {
                return false;
            };
            roots.is_empty()
                || roots
                    .iter()
                    .any(|prefix| prefix == "." || file.starts_with(prefix))
        });
        if has_cov_target && in_roots {
            root_selected.insert(package.name.clone());
        }
    }

    let selected: Vec<String> = match configured_packages {
        Some(configured) if !configured.is_empty() => {
            let mut unknown = Vec::new();
            let mut out = BTreeSet::new();
            for name in configured {
                if !all_names.contains(name) {
                    unknown.push(name.clone());
                } else if coverage_eligible.contains(name) {
                    out.insert(name.clone());
                }
            }
            if !unknown.is_empty() {
                unknown.sort();
                return Err(format!(
                    "unknown workspace package(s) configured for coverage: {}",
                    unknown.join(", ")
                ));
            }
            out.into_iter().collect()
        }
        _ => root_selected.into_iter().collect(),
    };

    if selected.is_empty() {
        return Err("no workspace library or proc-macro package under the selected scope".into());
    }
    Ok(selected)
}

fn shared_probe_target_dir(run_dir: &Path, profile_index: usize) -> PathBuf {
    run_dir.join(format!("driver-target-{profile_index}"))
}

/// Remove only the target library package's artifacts inside a shared Cargo target
/// directory so `RUSTC_WRAPPER` is guaranteed to re-run for `package` with the fresh
/// nonce even if an earlier library in the workspace compiled it as a dependency,
/// while preserving all compiled third-party dependencies.
fn clean_package_in_shared_target(
    channel: &str,
    manifest: &Path,
    target_dir: &Path,
    profile: &str,
    package: &str,
) {
    if !target_dir.exists() {
        return;
    }
    let tag_path = target_dir.join("CACHEDIR.TAG");
    if !tag_path.exists() {
        let _ = fs::write(
            &tag_path,
            "Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by contracts-cli.\n",
        );
    }
    let _ = Command::new("cargo")
        .arg(format!("+{channel}"))
        .arg("clean")
        .arg("--manifest-path")
        .arg(manifest)
        .arg("--target-dir")
        .arg(target_dir)
        .arg("--profile")
        .arg(profile)
        .arg("-p")
        .arg(package)
        .output();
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
        let shared_target_dir = shared_probe_target_dir(manager.directory(), profile_index);
        let mut rows = BTreeMap::new();
        let mut count = 0;
        for (index, name) in self.libraries.iter().enumerate() {
            if index > 0 {
                clean_package_in_shared_target(
                    channel,
                    manifest,
                    &shared_target_dir,
                    profile,
                    name,
                );
            }
            let tag = format!("{profile_index}-{index}");
            let cfg = DriverConfig {
                manifest_path: manifest.to_owned(),
                packages: vec![name.clone()],
                profile: profile.into(),
                features: features.to_vec(),
                no_default_features: false,
                toolchain: Some(channel.into()),
                target_dir: shared_target_dir.clone(),
                mode: DriverMode::Build,
                target_kind: contracts_frontend_rust::RustTargetKind::Lib,
                extra_cfgs: Vec::new(),
                rustflags: Vec::new(),
            };
            let output = manager.directory().join(format!("driver-raw-{tag}.json"));
            let nonce = generate_random_nonce().map_err(|e| e.to_string())?;
            let plan = build_driver_plan(&cfg, driver.clone(), output, nonce)
                .map_err(|e| e.to_string())?;
            let report = execute_driver_plan(&plan, profile).map_err(|e| format!("{name}: {e}"))?;
            let published = report
                .inventory_artifact()
                .map_err(|e| format!("{name}: {e}"))?;
            let artifact = format!("rustc-{tag}.json");
            manager
                .add_artifact(&artifact, &published)
                .map_err(|e| e.to_string())?;
            let translated = report
                .units
                .iter()
                .filter(|row| matches!(&row.translation, Translation::Shared { .. }))
                .count();
            count += report.units.len();
            rows.insert(
                name,
                json!({
                    "artifact": artifact,
                    "fingerprint": published.fingerprint(),
                    "functions": report.units.len(),
                    "translated": translated,
                    "unsupported": report.units.len() - translated,
                    "proof_status": report.proof_status,
                }),
            );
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

    #[test]
    fn select_coverage_packages_filters_bin_and_example_only_members() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::write(
            root.join("Cargo.toml"),
            r#"[workspace]
members = ["core", "macros", "cli-tool", "samples"]
resolver = "2"
"#,
        )
        .unwrap();

        for (name, manifest, src_rel, src_body) in [
            (
                "core",
                "[package]\nname = \"core\"\nversion = \"1.0.0\"\nedition = \"2021\"\n",
                "src/lib.rs",
                "",
            ),
            (
                "macros",
                "[package]\nname = \"macros\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[lib]\nproc-macro = true\n",
                "src/lib.rs",
                "",
            ),
            (
                "cli-tool",
                "[package]\nname = \"cli-tool\"\nversion = \"1.0.0\"\nedition = \"2021\"\n",
                "src/main.rs",
                "fn main() {}\n",
            ),
            (
                "samples",
                "[package]\nname = \"samples\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[[example]]\nname = \"demo\"\npath = \"examples/demo.rs\"\n",
                "examples/demo.rs",
                "fn main() {}\n",
            ),
        ] {
            let pkg = root.join(name);
            let src = pkg.join(src_rel);
            fs::create_dir_all(src.parent().unwrap()).unwrap();
            fs::write(pkg.join("Cargo.toml"), manifest).unwrap();
            fs::write(src, src_body).unwrap();
        }
        assert!(Command::new("cargo")
            .args(["generate-lockfile", "--offline"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());

        let configured = ["core", "macros", "cli-tool", "samples"].map(String::from);
        let selected = select_coverage_packages(root, Some(&configured), &[]).unwrap();
        assert_eq!(selected, ["core", "macros"]);

        let root_filtered = select_coverage_packages(
            root,
            None,
            &["core/src".into(), "macros/src".into(), "cli-tool/src".into()],
        )
        .unwrap();
        assert_eq!(root_filtered, ["core", "macros"]);

        // Non-existent configured package must fail closed.
        let bad = ["core", "nonexistent"].map(String::from);
        assert!(select_coverage_packages(root, Some(&bad), &[]).is_err());

        // Bin-only selection with no library or proc-macro must fail closed.
        let bins_only = ["cli-tool", "samples"].map(String::from);
        assert!(select_coverage_packages(root, Some(&bins_only), &[]).is_err());
    }

    #[test]
    fn shared_probe_target_dir_is_scoped_per_profile_and_clean_helper_is_safe() {
        let tmp = tempfile::tempdir().unwrap();
        let run_dir = tmp.path();
        let p0_a = shared_probe_target_dir(run_dir, 0);
        let p0_b = shared_probe_target_dir(run_dir, 0);
        let p1 = shared_probe_target_dir(run_dir, 1);
        assert_eq!(p0_a, p0_b);
        assert_ne!(p0_a, p1);
        assert_eq!(p0_a, run_dir.join("driver-target-0"));

        // Non-existent target dir is a no-op and does not create directories.
        clean_package_in_shared_target("nightly", &run_dir.join("Cargo.toml"), &p0_a, "dev", "a");
        assert!(!p0_a.exists());

        // Existing target dir gets CACHEDIR.TAG before invoking cargo clean.
        fs::create_dir_all(&p0_a).unwrap();
        clean_package_in_shared_target("nightly", &run_dir.join("Cargo.toml"), &p0_a, "dev", "a");
        assert!(p0_a.join("CACHEDIR.TAG").is_file());
    }
}
