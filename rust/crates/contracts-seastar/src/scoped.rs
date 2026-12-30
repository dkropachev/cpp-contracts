//! Inputs for cross-process replay of the source probes. A digest from an
//! independently trusted run pins the complete batch, including its claims.
use crate::{coverage::SEASTAR_DECLARED_PROFILES, SeastarError};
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
    pub decision_reports: BTreeMap<String, Value>,
}

pub(crate) fn context(
    root: &Path,
    sidecars: &[SidecarFile],
    profiles: &BTreeMap<String, Value>,
    runner: &AnTTRunner,
    boundary: &Path,
    lock: &str,
) -> Result<Value, SeastarError> {
    let exe = std::env::current_exe().map_err(|e| SeastarError::FullVerify(e.to_string()))?;
    let tools = runner.toolchain();
    let mut inputs = BTreeMap::new();
    for sc in sidecars {
        for rel in [&sc.relpath, &sc.source_relpath] {
            let live = sha256_file(&strict_contained_path(root, rel)?)?;
            if rel == &sc.relpath && live != sc.sha256 {
                return Err(SeastarError::FullVerify(format!("changed sidecar {rel}")));
            }
            inputs.insert(rel, live);
        }
    }
    let flags = SEASTAR_DECLARED_PROFILES
        .iter()
        .map(|p| crate::gate::flags(p))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({
        "adapter":"seastar-scoped-v1","verifier":sha256_file(&exe)?,
        "config":sha256_file(&strict_contained_path(root,"contracts.toml")?)?,
        "boundaries":sha256_file(boundary)?, "lock":lock, "files":inputs,
        "profiles":profiles, "flags":flags,
        "antt":sha256_file(&tools.antt_bin)?, "core":sha256_file(&tools.antt_core_bin)?,
    }))
}

impl Scoped {
    pub fn replay(&self, root: &Path, builds: Option<&Path>) -> Result<(), IncrementalError> {
        let missing = || IncrementalError::Integrity("missing scoped profile".into());
        for &profile in SEASTAR_DECLARED_PROFILES {
            let batch = crate::probes::Batch::new(profile, builds)
                .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::callbacks::replay(root, profile, self.callback_reports.get(profile))?;
            crate::probes::replay(
                root,
                &batch,
                self.gate_method_reports.get(profile).ok_or_else(missing)?,
                self.member_reports.get(profile).ok_or_else(missing)?,
                self.deleted_overload_checks
                    .get(profile)
                    .ok_or_else(missing)?,
                self.deleted_declaration_reports
                    .get(profile)
                    .ok_or_else(missing)?,
                self.decision_reports.get(profile),
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::sources::replay(
                root,
                &batch,
                self.source_tu_reports.get(profile).ok_or_else(missing)?,
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
            crate::exits::replay(
                root,
                &batch,
                self.exit_reports.get(profile).ok_or_else(missing)?,
            )
            .map_err(|e| IncrementalError::Integrity(e.to_string()))?;
        }
        Ok(())
    }
    pub fn extract(
        root: &Path,
        sidecars: &[SidecarFile],
        registry: &contracts_boundaries::BoundaryRegistry,
        runner: &AnTTRunner,
        builds: Option<&Path>,
    ) -> Result<Self, SeastarError> {
        let mut deleted_overload_checks = BTreeMap::new();
        let mut gate_method_reports = BTreeMap::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            let report = crate::gate::verify_gate_methods(root, profile)?;
            let check = crate::deleted::verify(root, profile)?;
            deleted_overload_checks.insert(profile.to_owned(), check);
            gate_method_reports.insert(profile.to_owned(), report);
        }
        let mut entries = Vec::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            entries.extend(crate::obligations::checked(
                profile,
                &gate_method_reports[profile],
                &deleted_overload_checks[profile],
            )?);
        }
        let mut deleted_declaration_reports = BTreeMap::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            deleted_declaration_reports.insert(
                profile.to_owned(),
                crate::deleted::verify_batch(root, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut decision_reports = BTreeMap::new();
        if root
            .join("contracts/decisions.json")
            .try_exists()
            .map_err(|e| SeastarError::FullVerify(e.to_string()))?
        {
            for &profile in SEASTAR_DECLARED_PROFILES {
                let report = crate::decisions::register(root, profile, &mut entries)?;
                decision_reports.insert(profile.to_string(), report);
            }
        }
        let mut callback_reports = BTreeMap::new();
        if root
            .join("contracts/callbacks.json")
            .try_exists()
            .map_err(|e| SeastarError::FullVerify(e.to_string()))?
        {
            for &profile in SEASTAR_DECLARED_PROFILES {
                callback_reports.insert(
                    profile.into(),
                    crate::callbacks::register(root, sidecars, profile, &mut entries)?,
                );
            }
        }
        let mut member_reports = BTreeMap::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            member_reports.insert(
                profile.to_owned(),
                crate::members::verify(root, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut source_tu_reports = BTreeMap::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            source_tu_reports.insert(
                profile.to_owned(),
                crate::sources::verify(root, sidecars, profile, &mut entries, builds)?,
            );
        }
        let mut exit_reports = BTreeMap::new();
        let mut declaration_witnesses = Vec::new();
        let mut m2_witnesses = Vec::new();
        for &profile in SEASTAR_DECLARED_PROFILES {
            exit_reports.insert(
                profile.to_owned(),
                crate::exits::verify(
                    root,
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
            decision_reports,
        })
    }
}
