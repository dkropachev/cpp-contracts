//! Inputs for cross-process replay of the source probes. A digest from an
//! independently trusted run pins the complete batch, including its claims.

use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_antt::AnTTRunner;
use contracts_incremental::{
    obligations::{DeclarationWitness, Evidence, Fact, M2PreservationWitness},
    IncrementalError,
};
use contracts_schema::{sha256_file, strict_contained_path};
use contracts_sidecar::SidecarFile;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Scoped {
    pub entries: Vec<Evidence>,
    pub declaration_witnesses: Vec<DeclarationWitness>,
    pub m2_witnesses: Vec<(M2PreservationWitness, Fact)>,
    pub callback_reports: BTreeMap<String, Value>,
    pub gate_method_reports: BTreeMap<String, Value>,
    pub deleted_overload_checks: BTreeMap<String, Value>,
    pub deleted_declaration_reports: BTreeMap<String, Value>,
    pub member_reports: BTreeMap<String, Value>,
    pub source_tu_reports: BTreeMap<String, Value>,
    pub exit_reports: BTreeMap<String, Value>,
    pub generated_reports: BTreeMap<String, Value>,
    pub decision_reports: BTreeMap<String, Value>,
}

fn owner_policy_sha256(
    root: &Path,
    project: &CppProjectConfig,
) -> Result<Option<String>, CppError> {
    let Some(cfg) = &project.reviewed_checks.gate_methods else {
        return Ok(None);
    };
    Ok(Some(sha256_file(&strict_contained_path(
        root,
        &cfg.owner_shapes,
    )?)?))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn context(
    root: &Path,
    contracts_root: &Path,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    sidecars: &[SidecarFile],
    profiles: &BTreeMap<String, Value>,
    runner: &AnTTRunner,
    boundary: &Path,
    lock: &str,
    compile_commands: Option<&Path>,
) -> Result<Value, CppError> {
    let exe = std::env::current_exe().map_err(|e| CppError::FullVerify(e.to_string()))?;
    let tools = runner.toolchain();
    let mut inputs = BTreeMap::new();
    for sc in sidecars {
        let live_sc = sha256_file(&strict_contained_path(contracts_root, &sc.relpath)?)?;
        if live_sc != sc.sha256 {
            return Err(CppError::FullVerify(format!(
                "changed sidecar {}",
                sc.relpath
            )));
        }
        inputs.insert(&sc.relpath, live_sc);
        let live_src = sha256_file(&strict_contained_path(root, &sc.source_relpath)?)?;
        inputs.insert(&sc.source_relpath, live_src);
    }
    let mut generated_repo_inputs = BTreeMap::new();
    for spec in &project.generated_sources {
        for rel in [&spec.generator_input, &spec.sidecar_path] {
            let live = sha256_file(&strict_contained_path(root, rel)?)?;
            generated_repo_inputs.insert(rel.as_str(), live);
        }
        if let Some(ref tu) = spec.translation_unit_anchor {
            let live = sha256_file(&strict_contained_path(root, tu)?)?;
            generated_repo_inputs.insert(tu.as_str(), live);
        }
    }
    let flags = declared_profiles
        .iter()
        .map(|p| project.profile_flags(contracts_root, p))
        .collect::<Result<Vec<_>, _>>()?;
    let project_manifest_sha = if contracts_root
        .join(crate::CPP_PROJECT_MANIFEST_RELPATH)
        .exists()
    {
        Some(sha256_file(&strict_contained_path(
            contracts_root,
            crate::CPP_PROJECT_MANIFEST_RELPATH,
        )?)?)
    } else if contracts_root.join("cpp-project.toml").exists() {
        Some(sha256_file(&strict_contained_path(
            contracts_root,
            "cpp-project.toml",
        )?)?)
    } else {
        None
    };
    let cdb_sha = compile_commands.map(sha256_file).transpose()?;
    Ok(json!({
        "adapter": "cpp-scoped-v1",
        "verifier": sha256_file(&exe)?,
        "config": sha256_file(&strict_contained_path(contracts_root, "contracts.toml")?)?,
        "project_manifest": project_manifest_sha,
        "owner_policy_sha256": owner_policy_sha256(root, project)?,
        "boundaries": sha256_file(boundary)?,
        "lock": lock,
        "compile_commands": cdb_sha,
        "files": inputs,
        "generated_repo_inputs": generated_repo_inputs,
        "profiles": profiles,
        "flags": flags,
        "antt": sha256_file(&tools.antt_bin)?,
        "core": sha256_file(&tools.antt_core_bin)?,
    }))
}

impl Scoped {
    #[allow(clippy::too_many_arguments)]
    pub fn replay(
        &self,
        root: &Path,
        contracts_root: &Path,
        project: &CppProjectConfig,
        declared_profiles: &[String],
        builds: Option<&Path>,
        compile_commands: Option<&Path>,
    ) -> Result<(), IncrementalError> {
        let missing = || IncrementalError::Integrity("missing scoped profile".into());
        let owner_policy = owner_policy_sha256(root, project)
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
        for profile in declared_profiles {
            match (self.gate_method_reports.get(profile), &owner_policy) {
                (None, None) => (),
                (Some(report), Some(digest))
                    if report["evidence"]["owner_policy_sha256"] == *digest => {}
                _ => {
                    return Err(IncrementalError::Integrity(format!(
                        "ownership policy mismatch for {profile}"
                    )))
                }
            }
            let batch = crate::probes::Batch::new(contracts_root, project, profile, builds)
                .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::callbacks::replay(root, project, profile, self.callback_reports.get(profile))?;
            crate::probes::replay(
                root,
                contracts_root,
                project,
                &batch,
                self.gate_method_reports.get(profile),
                self.member_reports.get(profile).ok_or_else(missing)?,
                self.deleted_overload_checks.get(profile),
                self.deleted_declaration_reports
                    .get(profile)
                    .ok_or_else(missing)?,
                self.decision_reports.get(profile),
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::sources::replay(
                root,
                project,
                &batch,
                self.source_tu_reports.get(profile).ok_or_else(missing)?,
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            let database = crate::project::profile_database(
                root,
                contracts_root,
                profile,
                builds,
                compile_commands,
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::exits::replay(
                root,
                project,
                &batch,
                self.exit_reports.get(profile).ok_or_else(missing)?,
                database.as_deref(),
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::generated::replay(
                root,
                project,
                &batch,
                builds,
                self.generated_reports.get(profile),
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn extract(
        root: &Path,
        contracts_root: &Path,
        project: &CppProjectConfig,
        declared_profiles: &[String],
        sidecars: &[SidecarFile],
        registry: &contracts_boundaries::BoundaryRegistry,
        runner: &AnTTRunner,
        builds: Option<&Path>,
        compile_commands: Option<&Path>,
        source_roots: &[String],
        exclude_prefixes: &[String],
    ) -> Result<Self, CppError> {
        let mut deleted_overload_checks = BTreeMap::new();
        let mut gate_method_reports = BTreeMap::new();
        for profile in declared_profiles {
            if let Some(report) = crate::gate::verify_optional_gate_methods(root, project, profile)? {
                gate_method_reports.insert(profile.clone(), report);
            }
            if let Some(check) = crate::deleted::verify(root, project, profile)? {
                deleted_overload_checks.insert(profile.clone(), check);
            }
        }
        let mut entries = Vec::new();
        for profile in declared_profiles {
            entries.extend(crate::obligations::checked(
                profile,
                gate_method_reports.get(profile),
                deleted_overload_checks.get(profile),
            )?);
        }
        let mut deleted_declaration_reports = BTreeMap::new();
        for profile in declared_profiles {
            deleted_declaration_reports.insert(
                profile.clone(),
                crate::deleted::verify_batch(
                    root,
                    contracts_root,
                    project,
                    sidecars,
                    profile,
                    &mut entries,
                    builds,
                )?,
            );
        }
        let mut decision_reports = BTreeMap::new();
        if contracts_root
            .join("contracts/decisions.json")
            .try_exists()
            .map_err(|e| CppError::FullVerify(e.to_string()))?
        {
            for profile in declared_profiles {
                let report = crate::decisions::register(root, profile, &mut entries)?;
                decision_reports.insert(profile.clone(), report);
            }
        }
        let mut callback_reports = BTreeMap::new();
        if contracts_root
            .join("contracts/callbacks.json")
            .try_exists()
            .map_err(|e| CppError::FullVerify(e.to_string()))?
        {
            for profile in declared_profiles {
                callback_reports.insert(
                    profile.clone(),
                    crate::callbacks::register(root, project, sidecars, profile, &mut entries)?,
                );
            }
        }
        let mut member_reports = BTreeMap::new();
        for profile in declared_profiles {
            member_reports.insert(
                profile.clone(),
                crate::members::verify(
                    root,
                    contracts_root,
                    project,
                    sidecars,
                    profile,
                    &mut entries,
                    builds,
                )?,
            );
        }
        let mut source_tu_reports = BTreeMap::new();
        for profile in declared_profiles {
            source_tu_reports.insert(
                profile.clone(),
                crate::sources::verify(
                    root,
                    contracts_root,
                    project,
                    sidecars,
                    profile,
                    &mut entries,
                    builds,
                )?,
            );
        }
        let mut exit_reports = BTreeMap::new();
        let mut generated_reports = BTreeMap::new();
        let mut declaration_witnesses = Vec::new();
        let mut m2_witnesses = Vec::new();
        for profile in declared_profiles {
            let database = crate::project::profile_database(
                root,
                contracts_root,
                profile,
                builds,
                compile_commands,
            )?;
            exit_reports.insert(
                profile.clone(),
                crate::exits::verify(
                    root,
                    contracts_root,
                    project,
                    sidecars,
                    registry,
                    runner,
                    profile,
                    &mut entries,
                    &mut declaration_witnesses,
                    &mut m2_witnesses,
                    builds,
                    database.as_deref(),
                    source_roots,
                    exclude_prefixes,
                )?,
            );
            if let Some(gen_report) = crate::generated::verify_profile(
                root,
                project,
                registry,
                runner,
                profile,
                builds,
                None,
                None,
                None,
                None,
            )? {
                generated_reports.insert(profile.clone(), gen_report);
            }
        }
        Ok(Self {
            callback_reports,
            entries,
            declaration_witnesses,
            m2_witnesses,
            gate_method_reports,
            deleted_overload_checks,
            deleted_declaration_reports,
            member_reports,
            source_tu_reports,
            exit_reports,
            generated_reports,
            decision_reports,
        })
    }
}
