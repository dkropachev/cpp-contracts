//! Fail-closed, content-addressed incremental proof cache for source-linked
//! Rust MIR verification (#527 G-1).
//!
//! Each entry is keyed by a canonical SHA-256 (`rmc:v1:<64-hex>`) over:
//! - crate name, `opt_level`, `overflow_checks`, `pointer_width`
//! - target ID, `source_sha256`, full canonical `RawRustFunction` MIR digest
//!   (including `mir_sha256`, `contract_docs`, `body`, `mir_safety`,
//!   `synchronization`, `coroutines`, `guarded_take`, `reader_paths`,
//!   `extern_boundaries`, `closures`, `dependencies`)
//! - lowered `Translation` and parsed `ContractMetadata`. Shared scalar units
//!   validate the fresh extraction receipt before excluding its per-run digest.
//! - loaded `#219` `BoundaryRegistry` digest
//! - verifier toolchain digest (driver binary + `antt` + `antt-core` + embedded
//!   AnTT library manifest digest)
//!
//! Entries store pre-closure `TargetVerdict`s (never `ToolError`), sealed with
//! `record_sha256`. On lookup, symlinks, malformed JSON, hash mismatches, or
//! invalid verdicts/AnTT receipts fail closed with `VerifyError::IntegrityViolation`.
//! Workspace call-graph closure (`B-2`) always runs freshly after per-definition
//! lookup/verification.

mod inputs;
pub(super) mod projects;
pub(super) use inputs::CacheInputs;

use crate::engine::{AnTTExecutor, VerificationEngine};
use contracts_antt::embedded_manifest_sha256;
use contracts_frontend_rust::{RawRustFunction, RustDefinition, RustExtractionReport, Translation};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string,
    reject_symlink_ancestors, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::borrow::Borrow;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use crate::classify::validate_target_verdict;
use crate::error::VerifyError;
use crate::model::TargetVerdict;

/// Schema version for on-disk Rust MIR proof cache entries.
pub const RUST_MIR_CACHE_SCHEMA_VERSION: u32 = 10;

/// Prefix for Rust MIR proof cache keys.
pub const RUST_MIR_CACHE_KEY_PREFIX: &str = "rmc:v1:";

/// Summary telemetry for a cached Rust MIR verification run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RustMirCacheStats {
    pub total_targets: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub elapsed_ms: u64,
}

impl RustMirCacheStats {
    /// Fraction of targets served from verified cache entries (`0.0` if no targets).
    pub fn hit_rate(&self) -> f64 {
        if self.total_targets == 0 {
            0.0
        } else {
            self.cache_hits as f64 / self.total_targets as f64
        }
    }

    /// Fraction of targets that required fresh verification (`0.0` if no targets).
    pub fn reverified_ratio(&self) -> f64 {
        if self.total_targets == 0 {
            0.0
        } else {
            self.cache_misses as f64 / self.total_targets as f64
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RustMirCacheEntry<K = String, V = TargetVerdict> {
    schema_version: u32,
    cache_key: K,
    verdict: V,
    record_sha256: String,
}

#[derive(Serialize)]
struct RustMirCacheEntryPayload<'a> {
    cache_key: &'a str,
    schema_version: u32,
    verdict: &'a TargetVerdict,
}

impl<K: AsRef<str>, V: Borrow<TargetVerdict>> RustMirCacheEntry<K, V> {
    fn compute_sha256(&self) -> Result<String, VerifyError> {
        let payload = RustMirCacheEntryPayload {
            cache_key: self.cache_key.as_ref(),
            schema_version: self.schema_version,
            verdict: self.verdict.borrow(),
        };
        Ok(canonical_json_sha256(&payload)?)
    }
}

#[derive(Serialize)]
struct RustMirCacheKeyPayload<'a> {
    annotation_sha256: &'a str,
    policy_sha256: &'a str,
    crate_name: &'a str,
    debug_assertions: bool,
    cfg: &'a [(String, Option<String>)],
    features: &'a [String],
    driver_version: &'a str,
    mir_stage: &'a str,
    profile: &'a str,
    target_id: &'a str,
    library_manifest_sha256: &'a str,
    opt_level: &'a str,
    overflow_checks: bool,
    panic: &'a str,
    pointer_width: u16,
    qualified_name: &'a str,
    raw_function_sha256: &'a str,
    schema_version: u32,
    source_sha256: Option<&'a str>,
    target_triple: &'a str,
    toolchain_digest: &'a str,
    translation_sha256: &'a str,
}

/// Optional per-target telemetry for diagnosing changes in reuse.
#[derive(Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct CacheDecision {
    pub target_id: String,
    pub qualified_name: String,
    pub cache_key: Option<String>,
    pub hit: bool,
}

fn policy_digest<E: AnTTExecutor>(engine: &VerificationEngine<E>) -> Result<String, VerifyError> {
    Ok(canonical_json_sha256(&(
        engine.boundary_registry_sha256()?,
        engine.deny_anti_masking(),
        engine.check_error_sources(),
    ))?)
}

pub(super) fn normalize_scalar(
    unit: &mut contracts_frontend_rust::SharedVerificationUnit,
    def: &RustDefinition,
    report: &RustExtractionReport,
    raw: &RawRustFunction,
) -> Result<(), VerifyError> {
    // The receipt covers the extraction nonce and every other function
    // in the crate. Validate it against the live report before removing
    // it from the key copy. Keep the exact rustc identity, full MIR,
    // lowered body (including inlined callees), and all other extensions.
    unit.validate()?;
    let receipt = unit.lifetime_extensions.remove("rustc_receipt_sha256");
    if !is_valid_sha256_hex(&report.receipt_sha256)
        || receipt.as_ref().and_then(|v| v.as_str()) != Some(report.receipt_sha256.as_str())
        || unit.id != def.id
        || unit.qualified_name != raw.qualified_name
        || unit
            .lifetime_extensions
            .get("rustc_def_hash")
            .and_then(|v| v.as_str())
            != Some(raw.def_hash.as_str())
        || Some(&unit.source_sha256) != def.source_sha256.as_ref()
    {
        return Err(VerifyError::IntegrityViolation(format!(
            "scalar unit does not match the current Rust extraction for `{}`",
            def.id
        )));
    }
    unit.fingerprint.clear();
    Ok(())
}

/// Fail-closed, thread-safe content-addressed cache for Rust MIR verification verdicts.
pub struct RustMirProofCache {
    store_dir: PathBuf,
    toolchain_digest: String,
    policy_sha256: String,
    library_manifest_sha256: String,
    project_toolchain: Option<contracts_antt::AnTTToolchain>,
    project_hits: AtomicUsize,
    hits: AtomicUsize,
    misses: AtomicUsize,
    trace: Option<Mutex<Vec<CacheDecision>>>,
}

impl RustMirProofCache {
    /// Open or initialize a fail-closed Rust MIR cache under `root_dir`.
    pub fn open<E: AnTTExecutor>(
        root_dir: impl AsRef<Path>,
        toolchain_digest: String,
        engine: &VerificationEngine<E>,
    ) -> Result<Self, VerifyError> {
        if !is_valid_sha256_hex(&toolchain_digest) {
            return Err(VerifyError::IntegrityViolation(format!(
                "RustMirProofCache toolchain_digest must be a 64-char lowercase SHA-256 hex digest (got `{toolchain_digest}`)"
            )));
        }
        let policy_sha256 = policy_digest(engine)?;
        let root = root_dir.as_ref();
        reject_symlink_ancestors(root, None)?;
        let store_dir = root.join(format!("rust-mir-v{RUST_MIR_CACHE_SCHEMA_VERSION}"));
        fs::create_dir_all(&store_dir).map_err(|e| {
            VerifyError::RustMir(format!(
                "failed to create Rust MIR cache directory `{}`: {e}",
                store_dir.display()
            ))
        })?;
        reject_symlink_ancestors(&store_dir, None)?;
        Ok(Self {
            store_dir,
            toolchain_digest,
            policy_sha256,
            library_manifest_sha256: embedded_manifest_sha256(),
            project_toolchain: None,
            project_hits: AtomicUsize::new(0),
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
            trace: None,
        })
    }

    /// Root versioned directory holding sharded cache entry JSON files.
    pub fn store_dir(&self) -> &Path {
        &self.store_dir
    }

    pub(super) fn check_policy<E: AnTTExecutor>(
        &self,
        engine: &VerificationEngine<E>,
    ) -> Result<(), VerifyError> {
        if policy_digest(engine)? != self.policy_sha256 {
            return Err(VerifyError::IntegrityViolation(
                "Rust proof cache opened with a different verification policy or boundary registry"
                    .into(),
            ));
        }
        Ok(())
    }

    /// Compute the canonical `rmc:v1:<64-hex>` key for a single extracted Rust definition.
    pub fn compute_key(
        &self,
        def: &RustDefinition,
        report: &RustExtractionReport,
    ) -> Result<String, VerifyError> {
        let calls = report
            .extraction
            .functions
            .get(def.function_index)
            .and_then(|raw| super::progress::termination::calls(raw, report));
        self.compute_key_with_inputs(def, report, &CacheInputs::new(report), calls.as_deref())
    }

    pub(super) fn compute_key_with_inputs(
        &self,
        def: &RustDefinition,
        report: &RustExtractionReport,
        inputs: &CacheInputs<'_>,
        calls: Option<&str>,
    ) -> Result<String, VerifyError> {
        let raw = report
            .extraction
            .functions
            .get(def.function_index)
            .ok_or_else(|| {
                VerifyError::RustMir(format!(
                    "definition `{}` references out-of-bounds function index {}",
                    def.id, def.function_index
                ))
            })?;
        let mut norm_translation = def.translation.clone();
        if let Translation::Shared { ref mut unit } = norm_translation {
            normalize_scalar(unit, def, report, raw)?;
        }
        let raw_function_sha256 = inputs.digest(def.function_index)?;
        let translation_sha256 = canonical_json_sha256(&norm_translation)?;
        let annotation_sha256 = canonical_json_sha256(&def.annotation)?;
        let payload = RustMirCacheKeyPayload {
            annotation_sha256: &annotation_sha256,
            policy_sha256: &self.policy_sha256,
            crate_name: &report.extraction.crate_name,
            debug_assertions: report.extraction.debug_assertions,
            cfg: &report.extraction.cfg,
            features: &report.extraction.features,
            driver_version: &report.extraction.driver_version,
            mir_stage: &report.extraction.mir_stage,
            profile: &report.profile,
            target_id: &def.id,
            library_manifest_sha256: &self.library_manifest_sha256,
            opt_level: &report.extraction.opt_level,
            overflow_checks: report.extraction.overflow_checks,
            panic: &report.extraction.panic,
            pointer_width: report.extraction.pointer_width,
            qualified_name: &raw.qualified_name,
            raw_function_sha256: &raw_function_sha256,
            schema_version: RUST_MIR_CACHE_SCHEMA_VERSION,
            source_sha256: def.source_sha256.as_deref(),
            target_triple: &report.extraction.target_triple,
            toolchain_digest: &self.toolchain_digest,
            translation_sha256: &translation_sha256,
        };
        // A change to a transitive callee must invalidate the caller even
        // when its own MIR and direct callee identities are unchanged.
        let structured = super::functional::structured_obligation(raw, def)?;
        let digest = canonical_json_sha256(&(&payload, calls, structured))?;
        Ok(format!("{RUST_MIR_CACHE_KEY_PREFIX}{digest}"))
    }

    fn entry_path(&self, key: &str) -> Result<PathBuf, VerifyError> {
        let hex_part = key.strip_prefix(RUST_MIR_CACHE_KEY_PREFIX).ok_or_else(|| {
            VerifyError::IntegrityViolation(format!(
                "invalid Rust MIR cache key `{key}`: missing `{RUST_MIR_CACHE_KEY_PREFIX}` prefix"
            ))
        })?;
        if !is_valid_sha256_hex(hex_part) {
            return Err(VerifyError::IntegrityViolation(format!(
                "invalid Rust MIR cache key `{key}`: expected 64 lowercase hex chars"
            )));
        }
        Ok(self
            .store_dir
            .join(&hex_part[..2])
            .join(format!("{hex_part}.json")))
    }

    /// Look up a cached pre-closure `TargetVerdict`, failing closed on any tamper/corruption.
    pub fn lookup(&self, key: &str) -> Result<Option<TargetVerdict>, VerifyError> {
        let path = self.entry_path(key)?;
        if !path.exists() {
            // Still check for broken symlink at `path`.
            if let Ok(meta) = fs::symlink_metadata(&path) {
                if meta.file_type().is_symlink() {
                    return Err(VerifyError::IntegrityViolation(format!(
                        "symlink rejected in Rust MIR cache at `{}`",
                        path.display()
                    )));
                }
            }
            return Ok(None);
        }
        reject_symlink_ancestors(&path, Some(&self.store_dir))?;
        let text = read_regular_to_string(&path).map_err(|e| {
            VerifyError::IntegrityViolation(format!(
                "failed to read Rust MIR cache entry `{}`: {e}",
                path.display()
            ))
        })?;
        // TargetVerdict::deserialize validates the verdict and any AnTT receipt.
        // The cache-specific checks below cover the enclosing record separately.
        let entry: RustMirCacheEntry = serde_json::from_str(&text).map_err(|e| {
            VerifyError::IntegrityViolation(format!(
                "corrupt Rust MIR cache entry `{}`: {e}",
                path.display()
            ))
        })?;
        if entry.schema_version != RUST_MIR_CACHE_SCHEMA_VERSION {
            return Err(VerifyError::IntegrityViolation(format!(
                "Rust MIR cache entry `{}` has unsupported schema_version {}",
                path.display(),
                entry.schema_version
            )));
        }
        if entry.cache_key != key {
            return Err(VerifyError::IntegrityViolation(format!(
                "Rust MIR cache key mismatch at `{}`: expected `{key}`, found `{}`",
                path.display(),
                entry.cache_key
            )));
        }
        if !is_valid_sha256_hex(&entry.record_sha256) {
            return Err(VerifyError::IntegrityViolation(format!(
                "Rust MIR cache entry `{}` has invalid record_sha256",
                path.display()
            )));
        }
        let expected_sha = entry.compute_sha256()?;
        if entry.record_sha256 != expected_sha {
            return Err(VerifyError::IntegrityViolation(format!(
                "tampered Rust MIR cache entry `{}`: expected record_sha256 `{expected_sha}`, found `{}`",
                path.display(),
                entry.record_sha256
            )));
        }
        if entry.verdict.proof_status == ProofStatus::ToolError {
            return Err(VerifyError::IntegrityViolation(format!(
                "Rust MIR cache entry `{}` must not cache ToolError verdicts",
                path.display()
            )));
        }
        Ok(Some(entry.verdict))
    }

    /// Seal and atomically store a pre-closure `TargetVerdict` (skips `ToolError`).
    pub fn store(&self, key: &str, verdict: &TargetVerdict) -> Result<(), VerifyError> {
        if verdict.proof_status == ProofStatus::ToolError {
            return Ok(());
        }
        validate_target_verdict(verdict)?;
        let path = self.entry_path(key)?;
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                VerifyError::RustMir(format!(
                    "failed to create Rust MIR cache shard dir `{}`: {e}",
                    parent.display()
                ))
            })?;
            reject_symlink_ancestors(parent, Some(&self.store_dir))?;
        }
        let mut entry = RustMirCacheEntry {
            schema_version: RUST_MIR_CACHE_SCHEMA_VERSION,
            cache_key: key,
            verdict,
            record_sha256: String::new(),
        };
        entry.record_sha256 = entry.compute_sha256()?;
        atomic_write_json(&path, &entry)?;
        Ok(())
    }

    /// Include a deterministic record of every lookup or bypass.
    pub fn with_trace(mut self) -> Self {
        self.trace = Some(Mutex::new(Vec::new()));
        self
    }

    /// Consume diagnostic telemetry separately from verification evidence.
    pub fn take_trace(&self) -> Vec<CacheDecision> {
        let Some(trace) = &self.trace else {
            return Vec::new();
        };
        let mut rows = std::mem::take(&mut *trace.lock().unwrap());
        rows.sort_unstable();
        rows
    }

    pub(super) fn record(&self, verdict: &TargetVerdict, key: Option<&str>, hit: bool) {
        let counter = if hit { &self.hits } else { &self.misses };
        counter.fetch_add(1, Ordering::Relaxed);
        if let Some(trace) = &self.trace {
            trace.lock().unwrap().push(CacheDecision {
                target_id: verdict.target_id.clone(),
                qualified_name: verdict.qualified_name.clone(),
                cache_key: key.map(str::to_owned),
                hit,
            });
        }
    }

    /// Snapshot accumulated hit/miss telemetry with caller-supplied elapsed duration.
    pub fn stats(&self, elapsed_ms: u64) -> RustMirCacheStats {
        let cache_hits = self.hits.load(Ordering::Relaxed);
        let cache_misses = self.misses.load(Ordering::Relaxed);
        RustMirCacheStats {
            total_targets: cache_hits + cache_misses,
            cache_hits,
            cache_misses,
            elapsed_ms,
        }
    }

    /// Reset hit/miss counters for a subsequent phase measurement.
    pub fn reset_stats(&self) {
        self.project_hits.store(0, Ordering::Relaxed);
        self.hits.store(0, Ordering::Relaxed);
        self.misses.store(0, Ordering::Relaxed);
        if let Some(trace) = &self.trace {
            trace.lock().unwrap().clear();
        }
    }
}
