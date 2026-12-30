//! Cross-repository compositional FFI dependency loader and ABI matcher (`#596`).
//!
//! Validates `[[verified_dependencies]]` entries declared in `contracts/cpp-project.toml`
//! fail-closed using `contracts_incremental::validate_compositional_bundle`, pins
//! bundle SHA-256 and compiled library ELF SHA-256 digests, checks exact C/C++ ABI
//! signature compatibility for caller `extern` declarations, and propagates all
//! `residual_boundary_ids` into caller trust accounting.

use contracts_incremental::{
    validate_compositional_bundle, CompositionalImportOptions, DependencyImportReceipt,
    ImportedAbiSymbol, VerifiedDependencySpec,
};
use contracts_schema::{
    abi_signatures_compatible, canonicalize_abi_signature, read_regular_bytes,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::error::CppError;

/// Resolved compositional FFI match for a caller `extern` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComposedExternResolution {
    pub dependency_name: String,
    pub bundle_sha256: String,
    pub symbol: ImportedAbiSymbol,
    pub composed_verdict: ProofStatus,
    pub residual_boundary_ids: Vec<String>,
}

/// Validated set of imported cross-repository compositional proof bundles for a C++ project.
#[derive(Debug, Clone, Default)]
pub struct ComposedDependencySet {
    pub receipts: Vec<(String, DependencyImportReceipt)>,
    by_symbol: BTreeMap<String, (String, String, ImportedAbiSymbol)>,
    pub residual_boundary_ids: Vec<String>,
}

impl ComposedDependencySet {
    /// Load and validate all `[[verified_dependencies]]` entries fail-closed.
    ///
    /// Rejects:
    /// - Duplicate dependency names or invalid specs,
    /// - Symlinks or path traversal in `bundle_path` / `library_path`,
    /// - Bundle SHA-256 mismatches or Phase 1 replay failures,
    /// - Live library `.a`/`.so`/`.o` ELF SHA-256 mismatches against either
    ///   `cpp-project.toml` or the bundle's `library_artifacts`,
    /// - Unproved/unverified exported symbols or silent residual boundary drops,
    /// - Conflicting duplicate exported symbols across distinct dependency bundles.
    pub fn load(repo_root: &Path, specs: &[VerifiedDependencySpec]) -> Result<Self, CppError> {
        let mut seen_names: BTreeSet<&str> = BTreeSet::new();
        let mut receipts = Vec::with_capacity(specs.len());
        let mut by_symbol: BTreeMap<String, (String, String, ImportedAbiSymbol)> = BTreeMap::new();
        let mut residual_set: BTreeSet<String> = BTreeSet::new();

        for spec in specs {
            spec.validate()?;
            if !seen_names.insert(spec.name.as_str()) {
                return Err(CppError::Project(format!(
                    "duplicate verified_dependencies entry `{}`",
                    spec.name
                )));
            }

            let bundle_full = strict_contained_path(repo_root, &spec.bundle_path)?;
            let mut verify_libraries = Vec::new();
            if let (Some(lib_path_str), Some(expected_elf_sha)) =
                (&spec.library_path, &spec.library_elf_sha256)
            {
                let lib_path = resolve_dependency_library_path(repo_root, lib_path_str)?;
                let live_bytes = read_regular_bytes(&lib_path)?;
                let live_sha = sha256_bytes(&live_bytes);
                if live_sha != *expected_elf_sha {
                    return Err(CppError::Project(format!(
                        "verified dependency `{}` library `{}` ELF SHA-256 mismatch: manifest pins `{expected_elf_sha}`, live file has `{live_sha}`",
                        spec.name, lib_path_str
                    )));
                }
                verify_libraries.push(lib_path);
            }

            let import_opts = CompositionalImportOptions {
                expected_bundle_sha256: Some(spec.bundle_sha256.clone()),
                verify_libraries,
                expected_symbols: Vec::new(),
                verify_against_source: None,
                strict: true,
            };
            let receipt = validate_compositional_bundle(&bundle_full, &import_opts)?;

            for bid in &receipt.residual_boundary_ids {
                residual_set.insert(bid.clone());
            }

            for sym in &receipt.verified_symbols {
                if let Some((prev_dep, prev_sha, prev_sym)) = by_symbol.get(&sym.symbol_name) {
                    if prev_sym.canonical_signature != sym.canonical_signature
                        || prev_sym.antt_receipt_sha256 != sym.antt_receipt_sha256
                        || prev_sha != &receipt.bundle_sha256
                    {
                        return Err(CppError::Project(format!(
                            "conflicting exported ABI symbol `{}` between verified dependencies `{prev_dep}` and `{}`",
                            sym.symbol_name, spec.name
                        )));
                    }
                } else {
                    by_symbol.insert(
                        sym.symbol_name.clone(),
                        (spec.name.clone(), receipt.bundle_sha256.clone(), sym.clone()),
                    );
                }
            }

            receipts.push((spec.name.clone(), receipt));
        }

        Ok(Self {
            receipts,
            by_symbol,
            residual_boundary_ids: residual_set.into_iter().collect(),
        })
    }

    /// Resolve a caller's `extern` declaration against imported verified dependencies.
    ///
    /// - Returns `Ok(None)` if `symbol_name` is not exported by any imported bundle.
    /// - Fails closed (`Err`) if `symbol_name` matches an exported symbol whose
    ///   linkage or canonical ABI signature disagrees with the caller's declaration!
    /// - Returns `Ok(Some(ComposedExternResolution))` with `Proved` (when 0 residual
    ///   boundaries and callee is `Proved`) or `Conditional` (when any residual
    ///   boundary exists, propagating all `residual_boundary_ids`).
    pub fn resolve_extern_symbol(
        &self,
        symbol_name: &str,
        linkage: &str,
        caller_signature: &str,
    ) -> Result<Option<ComposedExternResolution>, CppError> {
        let Some((dep_name, bundle_sha, sym)) = self.by_symbol.get(symbol_name) else {
            return Ok(None);
        };
        if sym.linkage != linkage {
            return Err(CppError::FullVerify(format!(
                "ABI linkage mismatch for extern symbol `{symbol_name}`: caller declares {:?}, dependency `{dep_name}` exports {:?}",
                linkage, sym.linkage
            )));
        }
        let compatible = abi_signatures_compatible(caller_signature, &sym.signature)?;
        if !compatible {
            let caller_canon = canonicalize_abi_signature(caller_signature)?;
            return Err(CppError::FullVerify(format!(
                "ABI signature mismatch for extern symbol `{symbol_name}`: caller declares `{caller_canon}`, dependency `{dep_name}` exports `{}`",
                sym.canonical_signature
            )));
        }

        let composed_verdict = if !sym.residual_boundary_ids.is_empty()
            || sym.composed_verdict == ProofStatus::Conditional
        {
            ProofStatus::Conditional
        } else {
            ProofStatus::Proved
        };

        Ok(Some(ComposedExternResolution {
            dependency_name: dep_name.clone(),
            bundle_sha256: bundle_sha.clone(),
            symbol: sym.clone(),
            composed_verdict,
            residual_boundary_ids: sym.residual_boundary_ids.clone(),
        }))
    }

    /// Upgrade an `extern` declaration (`AssumedBoundary` or `Unproved`) using a
    /// validated compositional bundle match, propagating every residual boundary
    /// and never silently dropping existing caller assumptions.
    ///
    /// Returns `(upgraded_verdict, merged_assumptions, merged_boundaries)`.
    pub fn upgrade_extern_declaration(
        &self,
        symbol_name: &str,
        linkage: &str,
        caller_signature: &str,
        current_status: ProofStatus,
        existing_assumptions: &[String],
        existing_boundaries: &[String],
    ) -> Result<(ProofStatus, Vec<String>, Vec<String>), CppError> {
        let Some(res) = self.resolve_extern_symbol(symbol_name, linkage, caller_signature)? else {
            return Ok((
                current_status,
                existing_assumptions.to_vec(),
                existing_boundaries.to_vec(),
            ));
        };

        let mut merged_boundaries: BTreeSet<String> = existing_boundaries
            .iter()
            .filter(|b| !b.starts_with("ffi/"))
            .cloned()
            .collect();
        for bid in &res.residual_boundary_ids {
            merged_boundaries.insert(bid.clone());
        }

        let mut merged_assumptions: BTreeSet<String> = existing_assumptions
            .iter()
            .filter(|a| !a.starts_with("ffi/"))
            .cloned()
            .collect();
        for bid in &res.residual_boundary_ids {
            merged_assumptions.insert(format!("dependency-residual-boundary:{bid}"));
        }

        let upgraded = if !merged_boundaries.is_empty()
            || !merged_assumptions.is_empty()
            || res.composed_verdict == ProofStatus::Conditional
        {
            ProofStatus::Conditional
        } else {
            ProofStatus::Proved
        };

        Ok((
            upgraded,
            merged_assumptions.into_iter().collect(),
            merged_boundaries.into_iter().collect(),
        ))
    }

    /// Return whether `unconditional_proved` is permitted across all imported dependencies.
    pub fn allows_unconditional_proved(&self) -> bool {
        self.residual_boundary_ids.is_empty()
            && self
                .receipts
                .iter()
                .all(|(_, r)| r.unconditional_proved && r.overall_verdict == ProofStatus::Proved)
    }
}

fn resolve_dependency_library_path(repo_root: &Path, raw: &str) -> Result<PathBuf, CppError> {
    let p = Path::new(raw);
    if p.is_absolute() {
        reject_symlink_ancestors(p, None)?;
        Ok(p.to_path_buf())
    } else {
        Ok(strict_contained_path(repo_root, raw)?)
    }
}
