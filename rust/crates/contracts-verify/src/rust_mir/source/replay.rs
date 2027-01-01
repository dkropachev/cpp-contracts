//! Bind cache hits to every project requested by the fresh MIR
//! lowering. The cache key and entry seal alone cannot establish that join.
use super::*;
use contracts_antt::{AnTTError, AnTTProjectInput, AnTTReceipt};

/// Lookup has already validated each receipt's integrity. Reuse it only for
/// the identical generated sources and kernel checks. Never manufacture a
/// receipt for an obligation missing from the cache.
struct CachedProjects<'a> {
    verdict: &'a TargetVerdict,
    cache: &'a RustMirProofCache,
}

impl AnTTExecutor for CachedProjects<'_> {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        self.verdict
            .antt_receipt
            .iter()
            .chain(&self.verdict.conjunct_receipts)
            .find(|r| {
                r.dual_kernel.shown_theorems == project.shown_theorems
                    && self.cache.check_project(r, project).is_ok()
            })
            .cloned()
            .ok_or_else(|| {
                AnTTError::ReceiptIntegrity(format!(
                    "missing matching cached receipt for {:?}",
                    project.shown_theorems
                ))
            })
    }
}

pub(super) fn check<E: AnTTExecutor + Sync>(
    def: &RustDefinition,
    report: &RustExtractionReport,
    batch: &MirBatch<'_, E>,
    calls: Option<String>,
    cached: &TargetVerdict,
    cache: &RustMirProofCache,
) -> Result<(), VerifyError> {
    let raw = &report.extraction.functions[def.function_index];
    let engine = batch.engine.with_executor(CachedProjects {
        verdict: cached,
        cache,
    });
    let mut replay = MirBatch::new(&engine);
    replay.nested = batch.nested;
    let prepare = |raw: &RawRustFunction, id: &str, existing| {
        batch.active_boundaries(raw, id, existing)
    };
    replay.prepared = Some(&prepare);
    // Recompute the entire pre-closure verdict, including diagnostics and
    // progress. A rejected or unsupported result can lack intermediate
    // proofs, so recheck it with the regular executor instead of trusting it.
    let stale = || {
        VerifyError::IntegrityViolation(format!(
            "stale {:?} proof, progress or classification for {} ({})",
            cached.domain, def.id, raw.qualified_name
        ))
    };
    let expected = if cached.proof_status.is_discharged() {
        verify_one_fresh(def, report, &replay, calls)
            .map_err(|err| VerifyError::IntegrityViolation(format!("{}: {err}", stale())))?
    } else {
        verify_one_fresh(def, report, batch, calls)?
    };
    if expected != *cached {
        return Err(stale());
    }
    Ok(())
}
