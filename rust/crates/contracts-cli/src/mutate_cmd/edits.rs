//! Re-extract each source edit and its restoration with the same Cargo target
//! and proof cache. The manifest selects obligations, never proof evidence.
use super::*;
use crate::cli::VerifyArgs;
use crate::verify_cmd::verify_rust_manifest;
use contracts_antt::AnTTToolchain;
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, load_config, read_regular_to_string,
    strict_contained_path, ProofStatus,
};
use contracts_verify::{
    model::{TargetVerdict, VerificationDomain},
    VerificationReceipt,
};
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeSet, fs};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    schema_version: u32,
    profile: String,
    package: String,
    edit: Vec<Edit>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edit {
    id: String,
    file: String,
    target_id: String,
    definition: String,
    before: String,
    after: String,
    expect: Expected,
    diagnostic_contains: Option<String>,
    recursive_callee: Option<String>,
}

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum Expected {
    Source,
    Payload,
    Precondition,
    Progress,
}

// Preserve contents of in-tree file links (for example include_str! assets)
// without allowing the copy to write through links to the original checkout.
fn copy_sources(root: &Path, dir: &Path, dest: &Path) -> std::io::Result<()> {
    fs::create_dir(dest)?;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if dir == root && [".git", "build", "target"].iter().any(|item| name == *item) {
            continue;
        }
        let path = entry.path();
        let output = dest.join(&name);
        if entry.file_type()?.is_dir() {
            copy_sources(root, &path, &output)?;
        } else {
            let source = path.canonicalize()?;
            if !source.starts_with(root) || !source.is_file() {
                return Err(std::io::Error::other(format!(
                    "invalid source entry {}",
                    path.display()
                )));
            }
            fs::copy(source, output)?;
        }
    }
    Ok(())
}

impl Edit {
    fn apply(&self, text: &str) -> Result<String, String> {
        if self.before.trim().is_empty()
            || self.before == self.after
            || text.match_indices(&self.before).count() != 1
            || self
                .diagnostic_contains
                .as_ref()
                .is_some_and(|s| s.trim().is_empty())
            || (self.expect == Expected::Precondition && self.diagnostic_contains.is_none())
            || (self.expect == Expected::Progress) != self.recursive_callee.is_some()
        {
            return Err(format!(
                "{} needs one unambiguous, nonempty source change and a specific expected result",
                self.id
            ));
        }
        Ok(text.replacen(&self.before, &self.after, 1))
    }

    fn check_binding(&self, report: &VerificationReceipt, plan: &Plan) -> Result<usize, String> {
        let inventory = rust::inventory(report)?;
        let bad = || {
            format!(
                "{} needs exactly one compiler-bound definition for {} in {}",
                self.id, self.target_id, self.file
            )
        };
        let index = report
            .verdicts
            .iter()
            .position(|v| v.target_id == self.target_id)
            .ok_or_else(bad)?;
        let row = &report.verdicts[index];
        let [build] = report.rust_builds.as_slice() else {
            return Err(bad());
        };
        if build.package != plan.package
            || build.profile != plan.profile
            || !build.cargo_check
            || inventory.get(self.target_id.as_str()).copied() != Some(build.target.as_slice())
            || row.source_file != self.file
            || row.qualified_name != self.definition
            || row.progress.discharged_by_safety
        {
            return Err(bad());
        }
        if report.unlowered_clause_count != 0
            || report.tool_error_count != 0
            || report.unproved_count != 0
        {
            return Err(format!(
                "{}: incomplete package proof ({} unlowered clauses, {} tool errors, {} unproved)",
                self.id,
                report.unlowered_clause_count,
                report.tool_error_count,
                report.unproved_count
            ));
        }
        Ok(index)
    }

    // A missing proof by itself is never a progress counterexample. Require
    // the compiler to identify the same direct callee in both builds, and
    // a new direct recursive call in the edited body. Retain its independent
    // source verdict even when recursion is outside the functional fragment.
    fn recursion(
        &self,
        report: &VerificationReceipt,
        changed: bool,
    ) -> Result<Option<serde_json::Value>, String> {
        use contracts_verify::rust_mir::delegations::{Delegations, Kind};
        let incomplete = || {
            format!("{}: {} unsupported definitions, expected complete evidence outside the declared recursive edit",self.id,report.unsupported_count)
        };
        let Some(id) = &self.recursive_callee else {
            return if report.unsupported_count == 0 {
                Ok(None)
            } else {
                Err(incomplete())
            };
        };
        let missing = || {
            format!(
                "{}: missing compiler evidence for direct call to {id} (edited={changed})",
                self.id
            )
        };
        let build = &report.rust_builds[0];
        let find = |id: &str| {
            let idx = build.target_ids.iter().position(|s| s == id)?;
            build.delegations.get(idx)
        };
        let caller = find(&self.target_id).ok_or_else(missing)?;
        let callee = find(id).ok_or_else(missing)?;
        let row = report
            .verdicts
            .iter()
            .find(|r| &r.target_id == id)
            .ok_or_else(missing)?;
        let direct = |d: &Delegations| {
            d.provider == callee.provider
                && d.calls.get(&callee.definition) == Some(&callee.provider)
                && d.sites.iter().any(|s| {
                    s.kind == Kind::Call
                        && !s.cleanup
                        && s.caller == d.definition
                        && s.callee.as_ref() == Some(&callee.definition)
                        && s.provider.as_ref() == Some(&callee.provider)
                        && s.normal.is_some()
                })
        };
        if caller.definition == callee.definition
            || row.source_file != self.file
            || row.progress.discharged_by_safety
            || !direct(caller)
            || direct(callee) != changed
            || (!changed
                && (row.proof_status != ProofStatus::Proved
                    || row.progress.outcome != ProofStatus::Proved))
            || (changed && row.progress.outcome != ProofStatus::Unproved)
        {
            return Err(missing());
        }
        let recursive = changed && row.proof_status == ProofStatus::Unsupported;
        if report.unsupported_count != usize::from(recursive) || report.violated_count != 0 {
            return Err(incomplete());
        }
        Ok(Some(json!({
            "id": id, "definition": row.qualified_name, "caller_hash": caller.definition,
            "callee_hash": callee.definition, "provider": callee.provider, "recursive": changed,
            "source": row.proof_status, "progress": row.progress, "diagnostic": row.diagnostic
        })))
    }

    fn baseline(&self, row: &TargetVerdict) -> bool {
        let has = |name: &str| row.theorem_names.iter().any(|t| t == name);
        let proof = row.antt_receipt.as_ref().is_some_and(|a| {
            a.verify_integrity().is_ok()
                && a.dual_kernel.terminal_passed
                && !a.allow_axioms_used
                && !a.allow_holes_used
        });
        let proved = row.proof_status == ProofStatus::Proved && row.active_boundaries.is_empty();
        let returns =
            row.progress.outcome == ProofStatus::Proved && has("obligations.mir_cfg_returns");
        proof
            && match self.expect {
                Expected::Source => proved && has("obligations.source_contract"),
                Expected::Payload => {
                    proved
                        && row.domain == VerificationDomain::Structured
                        && row.progress.outcome == ProofStatus::Proved
                        && row.theorem_names.iter().any(|t| {
                            t.strip_prefix("obligations.payload_").is_some_and(|hash| {
                                hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit())
                            })
                        })
                }
                Expected::Precondition => {
                    (proved || row.proof_status == ProofStatus::Conditional)
                        && has("obligations.mir_call_preconditions")
                }
                Expected::Progress => proved && returns,
            }
    }

    fn detected(&self, row: &TargetVerdict) -> bool {
        let why = row.diagnostic.as_deref().unwrap_or_default();
        if self
            .diagnostic_contains
            .as_ref()
            .is_some_and(|s| !why.contains(s))
        {
            return false;
        }
        match self.expect {
            Expected::Progress => {
                row.progress.outcome == ProofStatus::Unproved
                    && matches!(
                        row.proof_status,
                        ProofStatus::Proved | ProofStatus::Conditional
                    )
                    && !row
                        .theorem_names
                        .iter()
                        .any(|t| t == "obligations.mir_cfg_returns")
            }
            _ => {
                row.proof_status == ProofStatus::Violated
                    && !why.is_empty()
                    && (self.expect != Expected::Precondition
                        || why.contains("call-site precondition"))
                    && (self.expect != Expected::Payload
                        || row.domain == VerificationDomain::Structured)
            }
        }
    }
}

pub(super) fn run(
    cli: &Cli,
    args: &MutateArgs,
    root: &Path,
    path: &Path,
    toolchain: &AnTTToolchain,
    out: &mut impl Write,
) -> Result<bool, String> {
    if cli.contracts_dir.is_some() {
        return Err("Rust edits require the checkout's own configuration".into());
    }
    let text = read_regular_to_string(&root.join(path)).map_err(|e| e.to_string())?;
    let plan: Plan = toml::from_str(&text).map_err(|e| format!("invalid Rust edit plan: {e}"))?;
    if plan.schema_version != 1
        || plan.edit.is_empty()
        || plan.package.trim().is_empty()
        || plan.profile.trim().is_empty()
    {
        return Err("expected a nonempty version 1 Rust edit plan".into());
    }
    let root = root.canonicalize().map_err(|e| e.to_string())?;
    // Cargo includes build paths in the compiler fingerprint. A random
    // directory would invalidate a fresh replay. Create exclusively and
    // reject a concurrent run or a leftover directory, never reuse it.
    let digest = contracts_schema::sha256_bytes(text.as_bytes());
    let work = tempfile::Builder::new()
        .prefix(&format!("contracts-edits-{digest}"))
        .rand_bytes(0)
        .tempdir()
        .map_err(|e| format!("create isolated edit workspace: {e}"))?;
    if work.path().starts_with(&root) {
        return Err("temporary sources must be outside the checkout".into());
    }
    let copy = work.path().join("source");
    copy_sources(&root, &root, &copy).map_err(|e| format!("copy source checkout: {e}"))?;
    let config = load_config(&copy.join("contracts.toml")).map_err(|e| e.to_string())?;
    let (registry, _) =
        contracts_boundaries::load_registry(&copy.join(&config.boundaries.registry), &copy, false)
            .map_err(|e| e.to_string())?;
    let engine = VerificationEngine::new(AnTTRunner::new(toolchain.clone()))
        .with_check_error_sources(true)
        .with_deny_anti_masking(config.lints.as_ref().is_some_and(|l| l.deny_anti_masking))
        .with_boundaries(registry, copy.clone());
    let mut ids = BTreeSet::new();
    let mut edits = BTreeSet::new();
    let mut controls = Vec::new();
    let mut failures = Vec::new();
    for edit in &plan.edit {
        if edit.id.trim().is_empty()
            || !ids.insert(&edit.id)
            || !edits.insert((&edit.target_id, &edit.file, &edit.before, &edit.after))
            || !edit.file.ends_with(".rs")
        {
            return Err(format!(
                "invalid or duplicate Rust source edit: {}",
                edit.id
            ));
        }
        let source = strict_contained_path(&root, &edit.file).map_err(|e| e.to_string())?;
        let file = strict_contained_path(&copy, &edit.file).map_err(|e| e.to_string())?;
        let original = read_regular_to_string(&source).map_err(|e| e.to_string())?;
        let changed = edit.apply(&original)?;
        let args = VerifyArgs {
            package: Some(plan.package.clone()),
            profile: plan.profile.clone(),
            // Full local closure matters. A target-only extraction can
            // leave a proved caller conditional when its callee is omitted.
            all_targets: true,
            cargo_check: true,
            check_error_sources: true,
            target_dir: Some(work.path().join("cargo")),
            cache_dir: Some(work.path().join("cache")),
            ..Default::default()
        };
        let verify = |expected: &str| {
            let unchanged = || read_regular_to_string(&file).is_ok_and(|s| s == expected);
            if !unchanged() {
                return Err(format!("{}: source differs before extraction", edit.id));
            }
            let (report, _) = verify_rust_manifest(
                cli,
                &copy,
                &args,
                &engine,
                toolchain,
                Some(&config),
                Path::new("Cargo.toml"),
            )
            .map_err(|e| format!("{}: {e}", edit.id))?;
            if !unchanged() {
                return Err(format!("{}: source changed during extraction", edit.id));
            }
            let index = edit.check_binding(&report, &plan)?;
            Ok((report, index))
        };
        let (baseline, original_index) = verify(&original)?;
        let original_callee = edit.recursion(&baseline, false)?;
        atomic_write_text(&file, &changed).map_err(|e| e.to_string())?;
        let (variant, changed_index) = verify(&changed)?;
        atomic_write_text(&file, &original).map_err(|e| e.to_string())?;
        let (restored, _) = verify(&original)?;
        let modified_callee = edit.recursion(&variant, true)?;
        let initial = &baseline.rust_builds[0];
        let modified = &variant.rust_builds[0];
        if baseline != restored
            || initial.compiler_sha256 == modified.compiler_sha256
            || initial.target != modified.target
            || initial.target_triple != modified.target_triple
            || initial.features != modified.features
            || initial.cargo_profile != modified.cargo_profile
            || initial.no_default_features != modified.no_default_features
        {
            return Err(format!("{}: expected a distinct extraction of the same build and an identical restored receipt",edit.id));
        }
        let original_row = &baseline.verdicts[original_index];
        let changed_row = &variant.verdicts[changed_index];
        let passed = baseline.violated_count == 0
            && edit.baseline(original_row)
            && edit.detected(changed_row);
        if !passed {
            failures.push(format!(
                "{}: missing baseline proof or expected mutation outcome for {}",
                edit.id, edit.definition
            ));
        }
        controls.push(json!({
            "original_callee":original_callee, "modified_callee":modified_callee,
            "id":edit.id, "file":edit.file,"target":edit.target_id,"definition":edit.definition,
            "baseline":original_row.proof_status, "theorems":original_row.theorem_names,
            "compiler_sha256":initial.compiler_sha256, "modified_compiler_sha256":modified.compiler_sha256,
            "baseline_receipt":baseline.receipt_sha256, "modified_receipt":variant.receipt_sha256,
            "restored_receipt":restored.receipt_sha256, "observed":changed_row.proof_status,
            "progress":changed_row.progress,"diagnostic":changed_row.diagnostic,"passed":passed
        }));
    }
    let report = json!({
        "kind":"rust-source-edit-controls","schema_version":1,"package":plan.package,"profile":plan.profile,
        "plan_sha256":contracts_schema::sha256_bytes(text.as_bytes()),
        "configuration_sha256":canonical_json_sha256(&config).map_err(|e|e.to_string())?,
        "controls":controls,"failures":failures,"passed":failures.is_empty()
    });
    rust::emit(
        cli,
        args,
        &root,
        "Rust source edits",
        &report,
        &failures,
        out,
    )
}
