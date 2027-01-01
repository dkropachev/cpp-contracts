//! A changed target must be lowered again, even when that lowering emits
//! exactly the same mathematical obligation. Reuse only the kernel check.
use super::*;
use contracts_antt::{AnTTError, AnTTProjectInput, AnTTReceipt, AnTTToolchain, DualKernelVerdict};
use contracts_schema::sha256_bytes;

impl RustMirProofCache {
    /// The caller binds these tools and their mounted library bytes into
    /// the cache namespace and holds them fixed for the verification run.
    pub fn with_project_reuse(mut self, toolchain: AnTTToolchain) -> Self {
        self.project_toolchain = Some(toolchain);
        self
    }

    /// Disk project hits while reconstructing verdicts. Never count these
    /// as target hits or omit a target from re-verification telemetry.
    pub fn project_hits(&self) -> usize {
        self.project_hits.load(Ordering::Relaxed)
    }

    pub(in crate::rust_mir) fn check_project(
        &self,
        receipt: &AnTTReceipt,
        project: &AnTTProjectInput,
    ) -> Result<(), AnTTError> {
        super::super::check_project(receipt, project)
            .map_err(|e| AnTTError::ReceiptIntegrity(e.to_string()))?;
        if let Some(tc) = &self.project_toolchain {
            let manifest = tc.project_manifest(project)?;
            if receipt.tools != tc.probe_tool_identity()?
                || receipt.input_digests["antt-project.json"] != sha256_bytes(manifest.as_bytes())
                || receipt.library_digests != project.library_digests()?
            {
                return Err(AnTTError::ReceiptIntegrity(
                    "cached project tools, mounts or packaged libraries differ".into(),
                ));
            }
        }
        Ok(())
    }

    fn project_path(&self, project: &AnTTProjectInput) -> Result<PathBuf, AnTTError> {
        let key = canonical_json_sha256(&(
            &self.toolchain_digest,
            &self.library_manifest_sha256,
            &self.policy_sha256,
            &project.project_name,
            &project.native_extensions,
            &project.packaged_libraries,
            &project.shown_theorems,
            &project.files,
        ))?;
        let dir = self.store_dir.join("projects").join(&key[..2]);
        let path = dir.join(format!("{key}.json"));
        reject_symlink_ancestors(&path, None)?;
        Ok(path)
    }
}

pub(in crate::rust_mir) struct Executor<'a, E> {
    pub(in crate::rust_mir) backend: &'a E,
    pub(in crate::rust_mir) store: Option<&'a RustMirProofCache>,
}

impl<E: AnTTExecutor> AnTTExecutor for Executor<'_, E> {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let Some(store) = self
            .store
            .filter(|s| s.project_toolchain.is_some() && project.extra_mounts.is_empty())
        else {
            return self.backend.execute(project);
        };
        let path = store.project_path(project)?;
        if path.try_exists().map_err(|source| AnTTError::Io {
            path: path.clone(),
            source,
        })? {
            let receipt = serde_json::from_str(&read_regular_to_string(&path)?)?;
            store.check_project(&receipt, project)?;
            store.project_hits.fetch_add(1, Ordering::Relaxed);
            return Ok(receipt);
        }
        let receipt = self.backend.execute(project)?;
        if receipt.verdict == DualKernelVerdict::Passed {
            store.check_project(&receipt, project)?;
            let dir = path.parent().expect("project shard");
            fs::create_dir_all(dir).map_err(|source| AnTTError::Io {
                path: dir.to_owned(),
                source,
            })?;
            atomic_write_json(&path, &receipt)?;
        }
        Ok(receipt)
    }
}
