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

#[allow(clippy::too_many_arguments)]
pub(crate) fn context(
    root: &Path,
    project: &CppProjectConfig,
    declared_profiles: &[String],
    sidecars: &[SidecarFile],
    profiles: &BTreeMap<String, Value>,
    runner: &AnTTRunner,
    boundary: &Path,
    lock: &str,
) -> Result<Value, CppError> {
    let exe = std::env::current_exe().map_err(|e| CppError::FullVerify(e.to_string()))?;
    let tools = runner.toolchain();
    let mut inputs = BTreeMap::new();
    for sc in sidecars {
        for rel in [&sc.relpath, &sc.source_relpath] {
            let live = sha256_file(&strict_contained_path(root, rel)?)?;
            if rel == &sc.relpath && live != sc.sha256 {
                return Err(CppError::FullVerify(format!("changed sidecar {rel}")));
            }
            inputs.insert(rel, live);
        }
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
        .map(|p| project.profile_flags(root, p))
        .collect::<Result<Vec<_>, _>>()?;
    let project_manifest_sha = root
        .join(crate::CPP_PROJECT_MANIFEST_RELPATH)
        .exists()
        .then(|| strict_contained_path(root, crate::CPP_PROJECT_MANIFEST_RELPATH).and_then(|p| sha256_file(&p)))
        .transpose()?;
    Ok(json!({
        "adapter": "cpp-scoped-v1",
        "verifier": sha256_file(&exe)?,
        "config": sha256_file(&strict_contained_path(root, "contracts.toml")?)?,
        "project_manifest": project_manifest_sha,
        "boundaries": sha256_file(boundary)?,
        "lock": lock,
        "files": inputs,
        "generated_repo_inputs": generated_repo_inputs,
        "profiles": profiles,
        "flags": flags,
        "antt": sha256_file(&tools.antt_bin)?,
        "core": sha256_file(&tools.antt_core_bin)?,
    }))
}

impl Scoped {
    pub fn replay(
        &self,
        root: &Path,
        project: &CppProjectConfig,
        declared_profiles: &[String],
        builds: Option<&Path>,
    ) -> Result<(), IncrementalError> {
        let missing = || IncrementalError::Integrity("missing scoped profile".into());
        for profile in declared_profiles {
            let batch = crate::probes::Batch::new(root, project, profile, builds)
                .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::callbacks::replay(root, project, profile, self.callback_reports.get(profile))?;
            crate::probes::replay(
                root,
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
            crate::exits::replay(
                root,
                project,
                &batch,
                self.exit_reports.get(profile).ok_or_else(missing)?,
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

    pub fn extract(
        root: &Path,
        project: &CppProjectConfig,
        declared_profiles: &[String],
        sidecars: &[SidecarFile],
        registry: &contracts_boundaries::BoundaryRegistry,
        runner: &AnTTRunner,
        builds: Option<&Path>,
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
                crate::deleted::verify_batch(root, project, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut decision_reports = BTreeMap::new();
        if root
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
        if root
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
                crate::members::verify(root, project, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut source_tu_reports = BTreeMap::new();
        for profile in declared_profiles {
            source_tu_reports.insert(
                profile.clone(),
                crate::sources::verify(root, project, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut exit_reports = BTreeMap::new();
        let mut generated_reports = BTreeMap::new();
        let mut declaration_witnesses = Vec::new();
        let mut m2_witnesses = Vec::new();
        for profile in declared_profiles {
            exit_reports.insert(
                profile.clone(),
                crate::exits::verify(
                    root,
                    project,
                    sidecars,
                    registry,
                    runner,
                    profile,
                    &mut entries,
                    &mut declaration_witnesses,
                    &mut m2_witnesses,
                    builds,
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
