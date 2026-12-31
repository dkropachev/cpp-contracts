//! Live expectation verification for total scalar functions.
pub mod mutations;
use crate::vc::*;
use contracts_antt::AnTTRunner;
pub mod sources;
use contracts_frontend_cpp::{compile_commands::CompileDatabase, exits::CppExitSummary};
use contracts_ir::{CfgFunction, CfgStmt, CfgTerminator};
use contracts_schema::{
    expectations::*, read_regular_to_string, sha256_file, strict_contained_path, ProofStatus,
};
use contracts_sidecar::{parse_sidecar_str, TargetBlock};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::BufReader,
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, ExitStatus, Stdio},
    sync::mpsc,
    time::{Duration, Instant},
};

#[derive(Clone, Debug, thiserror::Error)]
pub enum ScalarError {
    #[error("{0}")]
    Unsupported(String),
    #[error("{0}")]
    Failed(String),
    #[error("{0}")]
    Invalid(String),
}

impl From<String> for ScalarError {
    fn from(reason: String) -> Self {
        Self::Invalid(reason)
    }
}

#[derive(Default)]
pub struct CompilationInputs {
    databases: BTreeMap<PathBuf, CompileDatabase>,
    files: BTreeMap<PathBuf, (PathBuf, String)>,
}

impl CompilationInputs {
    /// Record the exact bytes consumed by this assessment. System headers
    /// may be symlinks, so retain both their spelling and resolved location.
    pub fn record(&mut self, path: &Path, hash: &str) -> Result<(), String> {
        use std::collections::btree_map::Entry;
        let absolute = std::path::absolute(path).map_err(|err| err.to_string())?;
        let resolved = absolute.canonicalize().map_err(|err| err.to_string())?;
        match self.files.entry(absolute) {
            Entry::Occupied(entry) => {
                let (previous, digest) = entry.get();
                if previous != &resolved || digest != hash {
                    return Err(format!("{} changed during assessment", path.display()));
                }
            }
            Entry::Vacant(entry) => {
                entry.insert((resolved, hash.to_owned()));
            }
        }
        Ok(())
    }

    /// Run after the last proof and mutation, including those on other TUs.
    pub fn verify_live(&self) -> Result<(), String> {
        for (path, (resolved, hash)) in &self.files {
            if path.canonicalize().map_err(|err| err.to_string())? != *resolved
                || sha256_file(resolved).map_err(|err| err.to_string())? != *hash
            {
                return Err(format!("{} changed during assessment", path.display()));
            }
        }
        for (path, db) in &self.databases {
            if sha256_file(path).map_err(|err| err.to_string())? != db.sha256 {
                return Err(format!("{} changed during assessment", path.display()));
            }
        }
        Ok(())
    }

    pub fn profile_flags(
        &mut self,
        root: &Path,
        e: &Expectation,
        profile: &str,
        config: &contracts_schema::ProfileConfig,
        database: Option<&Path>,
        overrides: Option<&[String]>,
    ) -> Result<Vec<String>, ScalarError> {
        use contracts_frontend_cpp::compile_commands::{
            load_compile_commands, ProfileSpec, ScopeFilter,
        };
        let Binding::Function { source, .. } = &e.binding else {
            return Err(ScalarError::Invalid("expected function binding".into()));
        };
        if !config.features.is_empty()
            || !config.cfgs.is_empty()
            || !config.rustflags.is_empty()
            || config.cargo_profile.is_some()
        {
            return Err(ScalarError::Unsupported(
                "unsupported feature profile".into(),
            ));
        }
        let (dialect, mode) =
            ProfileSpec::resolve_settings(profile, config.std.as_deref(), config.mode.as_deref());
        if !matches!(mode, "debug" | "dev" | "release" | "") {
            return Err(ScalarError::Unsupported(
                "unsupported compilation mode".into(),
            ));
        }
        let db_path = match database {
            Some(db) => Some(db.to_owned()),
            None => config
                .compile_commands
                .as_ref()
                .map(|file| strict_contained_path(root, file))
                .transpose()
                .map_err(|e| e.to_string())?,
        };
        if let Some(db_path) = db_path {
            use std::collections::btree_map::Entry;
            let db = match self.databases.entry(db_path) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let scope = ScopeFilter::new(root, vec![".".into()], vec![])
                        .map_err(|e| e.to_string())?;
                    let db =
                        load_compile_commands(entry.key(), &scope).map_err(|e| e.to_string())?;
                    entry.insert(db)
                }
            };
            let entries = db
                .selected_entries(false)
                .into_iter()
                .filter(|entry| entry.rel_path.as_ref() == Some(source))
                .collect::<Vec<_>>();
            let [entry] = entries.as_slice() else {
                return Err(ScalarError::Unsupported(
                    "missing or ambiguous translation unit".into(),
                ));
            };
            let mut spec = ProfileSpec::new(
                profile,
                dialect,
                mode,
                ProfileSpec::default_mode_flags(mode),
            );
            if let Some(target) = config.target_triple.as_ref().filter(|s| !s.is_empty()) {
                spec.target_triple = target.clone()
            }
            return Ok(entry.arguments_for_profile(&spec, None));
        }
        if let Some(flags) = overrides {
            return Ok(flags.to_vec());
        }
        // Match CppProjectConfig's isolated probe defaults when the caller
        // has no project-specific flags. Database entries use ProfileSpec.
        let mut flags = match mode {
            "dev" | "release" => vec!["-O2".to_owned()],
            "debug" => vec!["-g".to_owned()],
            _ => Vec::new(),
        };
        if let Some(triple) = config.target_triple.as_deref().filter(|s| !s.is_empty()) {
            flags.push(format!("--target={triple}"));
        }
        if !dialect.is_empty() {
            flags.push(format!("-std={dialect}"));
        }
        let root = root.canonicalize().map_err(|err| err.to_string())?;
        for dir in [&root, &root.join("include"), &root.join("src")] {
            flags.push("-I".into());
            flags.push(dir.display().to_string());
        }
        Ok(flags)
    }
}

const CLANG_TIMEOUT: Duration = Duration::from_secs(60);

/// Wait for both pipe consumption and process exit. Waiting for the reader
/// first keeps the leader's PID reserved if a subprocess still owns stdout.
fn wait_for_compiler(
    mut child: Child,
    consumed: mpsc::Receiver<()>,
    deadline: Instant,
) -> Result<ExitStatus, ScalarError> {
    let error = match consumed.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
        Ok(()) => loop {
            match child.try_wait() {
                Ok(Some(status)) => return Ok(status),
                Err(err) => break err.to_string(),
                Ok(None) => {
                    let remaining = deadline.saturating_duration_since(Instant::now());
                    if remaining.is_zero() {
                        break "Clang timed out".into();
                    }
                    std::thread::sleep(remaining.min(Duration::from_millis(5)));
                }
            }
        },
        Err(mpsc::RecvTimeoutError::Timeout) => "Clang timed out".into(),
        Err(mpsc::RecvTimeoutError::Disconnected) => "Clang AST reader stopped".into(),
    };
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        // SAFETY: The compiler is the unreaped leader of an isolated process
        // group created below. Kill inherited pipe writers as well as Clang.
        unsafe {
            libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
        }
    }
    let _ = child.kill();
    child.wait().map_err(|err| err.to_string())?;
    Err(ScalarError::Invalid(error))
}

fn stream_compiler<T>(
    command: &mut Command,
    timeout: Duration,
    read: impl FnOnce(BufReader<ChildStdout>) -> T,
) -> Result<(T, ExitStatus), ScalarError> {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|err| err.to_string())?;
    let deadline = Instant::now() + timeout;
    let reader = BufReader::new(child.stdout.take().expect("piped Clang output"));
    std::thread::scope(|scope| {
        let (done, consumed) = mpsc::channel();
        let watchdog = scope.spawn(move || wait_for_compiler(child, consumed, deadline));
        let result = read(reader);
        let _ = done.send(());
        let status = watchdog.join().expect("compiler watchdog panicked")?;
        Ok((result, status))
    })
}

struct TranslationUnit {
    summaries: BTreeMap<String, CppExitSummary>,
    targets: BTreeMap<String, TargetBlock>,
    source_digest: String,
    input_digest: String,
}

fn extract(
    inputs: &mut CompilationInputs,
    root: &Path,
    group: &[&Expectation],
    profile: &str,
    flags: &[String],
    mutation: Option<&str>,
) -> Result<TranslationUnit, ScalarError> {
    contracts_frontend_cpp::exits::check_streamed_abi(flags)
        .map_err(|e| ScalarError::Unsupported(e.to_string()))?;
    let root = std::path::absolute(root).map_err(|err| err.to_string())?;
    let root = root.as_path();
    let Some(Expectation {
        binding: Binding::Function {
            source, sidecar, ..
        },
        ..
    }) = group.first().copied()
    else {
        return Err(ScalarError::Invalid("expected function binding".into()));
    };
    let src = strict_contained_path(root, source).map_err(|err| err.to_string())?;
    let spec = strict_contained_path(root, sidecar).map_err(|err| err.to_string())?;
    let text = read_regular_to_string(&spec).map_err(|err| err.to_string())?;
    let sc = parse_sidecar_str(sidecar, &text, Some(source)).map_err(|err| err.to_string())?;
    inputs.record(&spec, &sc.sha256)?;
    let mut ids = BTreeSet::new();
    for e in group {
        match &e.binding {
            Binding::Function {
                source: s,
                sidecar: c,
                target_id,
            } if s == source && c == sidecar => {
                ids.insert(target_id.as_str());
            }
            _ => return Err(ScalarError::Invalid("mixed translation units".into())),
        }
    }
    let mut targets = BTreeMap::new();
    for t in sc.target_blocks.into_iter().filter(|t| {
        ids.contains(t.bind.id.as_str())
            && t.bind.owner.file == *source
            && t.effective_profiles.iter().any(|p| p == profile)
    }) {
        if targets.insert(t.bind.id.clone(), t).is_some() {
            return Err(ScalarError::Invalid(
                "ambiguous target/profile binding".into(),
            ));
        }
    }
    let wanted: Vec<_> = targets.values().collect();
    let (summaries, input_sha, input_digest) = ast(
        Compile {
            inputs,
            root,
            src: &src,
            profile,
            flags,
            sidecar_sha: &sc.sha256,
        },
        mutation,
        None,
        |reader| {
            contracts_frontend_cpp::exits::extract_from_reader(root, reader, &wanted)
                .map_err(|e| e.to_string())
        },
    )?;
    Ok(TranslationUnit {
        summaries,
        targets,
        source_digest: input_sha,
        input_digest,
    })
}

struct Compile<'a> {
    inputs: &'a mut CompilationInputs,
    root: &'a Path,
    src: &'a Path,
    profile: &'a str,
    flags: &'a [String],
    sidecar_sha: &'a str,
}

fn ast<T>(
    request: Compile<'_>,
    mutation: Option<&str>,
    record: Option<&str>,
    read: impl FnOnce(BufReader<ChildStdout>) -> Result<T, String>,
) -> Result<(T, String, String), ScalarError> {
    let Compile {
        inputs,
        root,
        src,
        profile,
        flags,
        sidecar_sha,
    } = request;
    let before = sha256_file(src).map_err(|err| err.to_string())?;
    inputs.record(src, &before)?;
    use contracts_exec::llvm_ir::extract::{
        compiler_command, discover_compiler, probe_compiler_identity,
    };
    let compiler =
        probe_compiler_identity(&discover_compiler("clang++").map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    inputs.record(Path::new(&compiler.binary_path), &compiler.binary_sha256)?;
    let mut cmd = compiler_command(&compiler);
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let depfile = temp.path().join("depfile");
    cmd.args(["-MD", "-MT", "expectation", "-MF"]).arg(&depfile);
    cmd.current_dir(root).args(flags);
    // Overlay the complete translation unit at its original path so includes
    // and the definition selector still resolve in the target checkout.

    let input_sha = if let Some(edit) = mutation {
        let dir = &temp;
        let changed = dir.path().join("source");
        let overlay = dir.path().join("overlay.json");
        std::fs::write(&changed, edit).map_err(|e| e.to_string())?;
        std::fs::write(
            &overlay,
            json!({"version":0,"use-external-names":false,
         "roots":[{"type":"file","name":src,"external-contents":changed}]})
            .to_string(),
        )
        .map_err(|e| e.to_string())?;
        cmd.arg("-ivfsoverlay").arg(overlay);
        contracts_schema::sha256_bytes(edit.as_bytes())
    } else {
        before.clone()
    };
    // Keep the AST on a pipe and let Clang write diagnostics independently.
    // Dropping the reader before wait also unblocks Clang on a parse failure.
    let diagnostics = temp.path().join("diagnostics");
    cmd.args(["-fsyntax-only", "-Xclang", "-ast-dump=json"])
        .arg(src)
        .stderr(std::fs::File::create(&diagnostics).map_err(|e| e.to_string())?);
    if let Some(record) = record {
        cmd.args(["-Xclang", &format!("-ast-dump-filter={record}")]);
    }
    let (summaries, status) = stream_compiler(&mut cmd, CLANG_TIMEOUT, read)?;
    if !status.success() {
        let stderr = std::fs::read(&diagnostics).map_err(|e| e.to_string())?;
        if status.code() != Some(1) || String::from_utf8_lossy(&stderr).contains("PLEASE submit a bug report") {
            return Err(ScalarError::Invalid(format!("Clang process failed: {status}")));
        }
        return Err(ScalarError::Failed(format!(
            "compilation failed: {}",
            String::from_utf8_lossy(&stderr)
        )));
    }
    let summaries = summaries?;
    if sha256_file(src).map_err(|err| err.to_string())? != before {
        return Err(ScalarError::Invalid(
            "source changed during extraction".into(),
        ));
    }
    let deps = read_regular_to_string(&depfile).map_err(|e| e.to_string())?;
    let mut closure = std::collections::BTreeMap::new();
    let mut found = false;
    for dep in contracts_frontend_cpp::native_replay::parse_make_depfile(&deps, "expectation:")
        .map_err(|e| e.to_string())?
    {
        let path = Path::new(&dep);
        if path == src {
            found = true;
            continue;
        }
        if !path.is_absolute() {
            return Err(ScalarError::Invalid(format!("unresolved dependency {dep}")));
        }
        let resolved = path.canonicalize().map_err(|e| e.to_string())?;
        let digest = sha256_file(&resolved).map_err(|e| e.to_string())?;
        inputs.record(path, &digest)?;
        closure.insert(dep, digest);
    }
    if !found {
        return Err(ScalarError::Invalid(
            "translation unit absent from dependency closure".into(),
        ));
    }
    let input_digest =
        contracts_schema::canonical_json_sha256(&(profile, flags, compiler, closure, sidecar_sha))
            .map_err(|e| e.to_string())?;
    Ok((summaries, input_sha, input_digest))
}

impl TranslationUnit {
    fn lower(&self, e: &Expectation, profile: &str) -> Result<CfgFunction, ScalarError> {
        let Binding::Function { target_id, .. } = &e.binding else {
            return Err(ScalarError::Invalid("expected function binding".into()));
        };
        let target = self
            .targets
            .get(target_id)
            .filter(|t| t.status == contracts_schema::AnnotationStatus::Ready)
            .ok_or_else(|| {
                ScalarError::Unsupported("missing ready target/profile binding".into())
            })?;
        if !target.models().is_empty() {
            return Err(ScalarError::Unsupported(
                "untranslated model clauses".into(),
            ));
        }
        let summary = self
            .summaries
            .get(target_id)
            .ok_or_else(|| ScalarError::Unsupported("unmatched definition".into()))?;
        let mut cfg = summary
            .lower_definition(target, profile, &self.source_digest)
            .map_err(|err| ScalarError::Unsupported(err.to_string()))?;
        if !crate::cpp_functional::live_parameters_match(&cfg, target) {
            return Err(ScalarError::Unsupported(
                "live parameter identity differs from sidecar".into(),
            ));
        }
        let key = contracts_schema::canonical_json_sha256(&(e, &self.input_digest))
            .map_err(|err| err.to_string())?;
        cfg.metadata
            .attributes
            .insert("expectation.inputs".into(), key);
        cfg.contract = parse_sidecar_contract_for_cfg(&cfg, target, None)
            .map_err(|errors| errors.join(", "))?;
        cfg.seal()
            .map_err(|err| ScalarError::Invalid(err.to_string()))
    }
}

fn total(cfg: &CfgFunction) -> bool {
    // The specification interprets a parameter as its entry value. The
    // implementation uses its latest SSA value in postconditions. Require
    // the two to coincide and keep the symbolic return value independent.
    let params: BTreeSet<_> = cfg.params.iter().map(|p| p.name.as_str()).collect();
    if params.contains("result") || params.len() != cfg.params.len() {
        return false;
    }
    let blocks: BTreeMap<_, _> = cfg.blocks.iter().map(|b| (b.id, b)).collect();
    let mut active = BTreeSet::new();
    let mut done = BTreeSet::new();
    let mut todo = vec![(cfg.entry_block, false)];
    while let Some((id, leaving)) = todo.pop() {
        if leaving {
            active.remove(&id);
            done.insert(id);
            continue;
        }
        if done.contains(&id) {
            continue;
        }
        if !active.insert(id) {
            return false;
        }
        let Some(b) = blocks.get(&id) else {
            return false;
        };
        if b.loop_header.is_some()
            || !matches!(
                b.terminator,
                CfgTerminator::Return { value: Some(_), .. }
                    | CfgTerminator::Branch { .. }
                    | CfgTerminator::Goto { .. }
                    | CfgTerminator::Switch { .. }
            )
            || b.phis
                .iter()
                .any(|phi| params.contains(phi.target.name.as_str()))
            || b.statements.iter().any(|s| match s {
                CfgStmt::Assign { target, .. } => params.contains(target.name.as_str()),
                CfgStmt::Assert { .. } => false,
                _ => true,
            })
        {
            return false;
        }
        todo.push((id, true));
        todo.extend(b.successors().into_iter().map(|next| (next, false)));
    }
    true
}

#[derive(Debug, Default)]
pub struct ScalarCheck {
    pub satisfiable: bool,
    pub non_vacuous: bool,
    pub implication_proved: bool,
    pub source_proved: bool,
    pub unsupported: bool,
    pub gaps: Vec<String>,
    pub evidence: Value,
}

pub fn check(
    root: &Path,
    e: &Expectation,
    profile: &str,
    flags: &[String],
    prove: bool,
) -> Result<ScalarCheck, ScalarError> {
    let mut inputs = CompilationInputs::default();
    let unit = extract(&mut inputs, root, &[e], profile, flags, None)?;
    let result = check_cfg(unit.lower(e, profile)?, e, prove)?;
    inputs.verify_live()?;
    Ok(result)
}

impl CompilationInputs {
    /// Extract each unchanged translation unit once. The distinct expectation
    /// inputs still receive separate sealed CFGs, conditions and kernel receipts.
    pub fn check_group(
        &mut self,
        root: &Path,
        group: &[&Expectation],
        profile: &str,
        flags: &[String],
        prove: bool,
    ) -> BTreeMap<String, Result<ScalarCheck, ScalarError>> {
        let unit = extract(self, root, group, profile, flags, None);
        group
            .iter()
            .map(|e| {
                let checked = unit
                    .as_ref()
                    .map_err(Clone::clone)
                    .and_then(|unit| unit.lower(e, profile))
                    .and_then(|cfg| check_cfg(cfg, e, prove));
                (e.id.clone(), checked)
            })
            .collect()
    }
}

fn check_cfg(cfg: CfgFunction, e: &Expectation, prove: bool) -> Result<ScalarCheck, ScalarError> {
    if !total(&cfg) {
        return Err(ScalarError::Unsupported(
            "requires total scalar control flow with immutable parameters and a distinct result"
                .into(),
        ));
    }
    let vcs = vcgen::expectation_conditions(&cfg, e)?;
    let mut report = ScalarCheck::default();
    let mut witnesses = BTreeMap::new();
    use vcgen::ExpectationRole::*;
    let mut proofs = BTreeMap::new();
    let mut obligations = BTreeMap::new();
    for (role, vc) in vcs {
        let witness = role.is_witness();
        if !witness && !prove {
            continue;
        }
        let outcome = solve_vc(&vc, &Default::default());
        // Retain the original premises and countermodels even when there
        // is no pair of successful conditions to send to the kernels.
        obligations.insert(role, json!({"vc":vc,"outcome":outcome}));
        match outcome {
            VcOutcome::Refuted(cex) => {
                if !verify_counterexample_against_vc(&vc, &cex) {
                    return Err(ScalarError::Invalid(format!(
                        "invalid {} counterexample",
                        vc.description
                    )));
                }
                if witness {
                    witnesses.insert(role, cex);
                } else {
                    report
                        .gaps
                        .push(format!("{} refuted: {}", vc.description, json!(cex)));
                }
            }
            VcOutcome::Proved(_) if !witness => {
                proofs.insert(role, VcResult { vc, outcome });
            }
            _ => {
                report.unsupported |= matches!(
                    outcome,
                    VcOutcome::Unsupported { .. } | VcOutcome::Unknown { .. }
                );
                report.gaps.push(if witness {
                    format!("missing checked {} witness", vc.description)
                } else {
                    format!("{} unproved", vc.description)
                });
            }
        }
    }
    report.satisfiable = witnesses.contains_key(&Reachable) && witnesses.contains_key(&Consistent);
    report.non_vacuous = witnesses.contains_key(&NonVacuous);
    report.evidence = json!({"cfg":cfg.fingerprint,"witnesses":witnesses,"obligations":obligations});
    if !prove {
        return Ok(report);
    }
    let runner = AnTTRunner::discover().map_err(|err| err.to_string())?;
    let implementation = verify_cfg_function_with_antt(&cfg, &Default::default(), &runner)
        .map_err(|err| err.to_string())?;
    report.evidence["implementation_conditions"] = json!(implementation.vc_results);
    let status = implementation.overall_status;
    if status == ProofStatus::ToolError
        || (status == ProofStatus::Proved
            && implementation.to_target_verdict().proof_status != ProofStatus::Proved)
    {
        return Err(ScalarError::Invalid(
            "invalid implementation proof receipt".into(),
        ));
    }
    report.source_proved = status == ProofStatus::Proved
        && implementation
            .vc_results
            .iter()
            .any(|r| r.vc.kind == VcKind::Postcondition);
    if report.source_proved {
        report.evidence["implementation"] = json!(implementation.antt_receipt);
    } else {
        report.unsupported |= matches!(status, ProofStatus::Unsupported | ProofStatus::Unproved);
        report.gaps.push(format!(
            "implementation {status:?}: {}",
            json!(implementation.counterexamples)
        ));
    }

    // A source counterexample does not invalidate an independently proved
    // implication. Conversely, a refuted implication retains the source proof.
    if let (Some(domain), Some(implication)) = (proofs.remove(&Domain), proofs.remove(&Implication))
    {
        let proofs = [domain, implication];
        let project = match build_vc_antt_project("expectation", &cfg, &proofs) {
            Ok(project) => project,
            Err(crate::VerifyError::Unsupported { reason, .. }) => {
                report.unsupported = true;
                report.gaps.push(reason);
                return Ok(report);
            }
            Err(err) => return Err(ScalarError::Invalid(err.to_string())),
        };
        let receipt = runner
            .verify_project(&project.project)
            .map_err(|err| err.to_string())?;
        if !crate::vc::receipt_matches_vcs(
            Some(&project.project),
            &implementation.cfg_fingerprint,
            &proofs,
            &receipt,
        ) {
            return Err(ScalarError::Invalid(
                "kernel receipt does not match implication and domain".into(),
            ));
        }
        report.implication_proved = report.satisfiable && report.non_vacuous;
        report.evidence["conditions"] = json!(proofs);
        report.evidence["expectation"] = json!(receipt);
    } else if report.gaps.is_empty() {
        return Err(ScalarError::Invalid(
            "missing domain or implication condition".into(),
        ));
    }
    Ok(report)
}

impl CompilationInputs {
    /// Run after the unchanged source and contract have passed. An implementation
    /// mutant must falsify the expectation itself, not merely an auxiliary clause.
    pub fn mutate(
        &mut self,
        root: &Path,
        e: &Expectation,
        profile: &str,
        flags: &[String],
        path: &str,
    ) -> Result<Value, ScalarError> {
        use contracts_sidecar::{parse_contract_expr, ClausePhase};
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Edit {
            before: String,
            after: String,
        }
        let Binding::Function { source, .. } = &e.binding else {
            return Err(ScalarError::Unsupported(
                "unsupported transition mutation".into(),
            ));
        };
        let mut read = |name: &str| -> Result<String, String> {
            let file = strict_contained_path(root, name).map_err(|e| e.to_string())?;
            let text = read_regular_to_string(&file).map_err(|e| e.to_string())?;
            self.record(&file, &contracts_schema::sha256_bytes(text.as_bytes()))?;
            Ok(text)
        };
        let edit: Edit = serde_json::from_str(&read(path)?).map_err(|e| e.to_string())?;
        let original = read(source)?;
        if edit.before.is_empty()
            || edit.before == edit.after
            || original.matches(&edit.before).count() != 1
        {
            return Err(ScalarError::Invalid("stale or ambiguous mutation".into()));
        }
        let changed = original.replacen(&edit.before, &edit.after, 1);
        let mut cfg =
            extract(self, root, &[e], profile, flags, Some(&changed))?.lower(e, profile)?;
        if !total(&cfg) {
            return Err(ScalarError::Unsupported(
                "unsupported mutant control flow".into(),
            ));
        }
        let env = build_contract_env_from_cfg(&cfg);
        cfg.contract.requires = e
            .assumptions
            .iter()
            .chain([&e.trigger])
            .map(|p| {
                parse_contract_expr(p, ClausePhase::Requires, &env).map_err(|err| err.to_string())
            })
            .collect::<Result<_, _>>()?;
        cfg.contract.ensures = vec![parse_contract_expr(&e.property, ClausePhase::Ensures, &env)
            .map_err(|e| e.to_string())?];
        let cfg = cfg.seal().map_err(|e| e.to_string())?;
        let report =
            verify_cfg_function(&cfg, &VcVerifyOptions::default()).map_err(|e| e.to_string())?;
        if !report.unsupported_constructs.is_empty() || !report.unknown_reasons.is_empty() {
            return Err(ScalarError::Unsupported(
                "unsupported mutant verification".into(),
            ));
        }
        for r in &report.vc_results {
            if r.vc.kind != VcKind::Postcondition && !r.outcome.is_proved() {
                return Err(ScalarError::Failed(
                    "mutant safety obligations incomplete".into(),
                ));
            }
        }
        for r in &report.vc_results {
            if let VcOutcome::Refuted(cex) = &r.outcome {
                if r.vc.kind == VcKind::Postcondition
                    && verify_counterexample_against_vc(&r.vc, cex)
                {
                    return Ok(
                        json!({"mutant":path,"source_sha256":contracts_schema::sha256_bytes(changed.as_bytes()),
                    "cfg":report.cfg_fingerprint,"obligation":r.vc,"counterexample":cex}),
                    );
                }
            }
        }
        Err(ScalarError::Failed("mutation survived".into()))
    }
}

#[derive(Debug, serde::Serialize)]
pub struct TransitionWitnesses {
    pub premises: Option<BTreeMap<String, ConcreteValue>>,
    pub trigger: Option<BTreeMap<String, ConcreteValue>>,
    pub exhaustive: bool,
    pub satisfying: Option<BTreeMap<String, ConcreteValue>>,
    pub non_vacuity: Option<BTreeMap<String, ConcreteValue>>,
}

/// Search for models of the specification alone. These witnesses cannot
/// establish reachability in any particular program or temporal progress.
pub fn transition_witnesses(e: &Expectation) -> Result<TransitionWitnesses, String> {
    use contracts_ir::{OverflowMode, SharedExpr};
    use contracts_sidecar::{parse_contract_expr, ClausePhase};
    fn lower(expr: &SharedExpr) -> Result<VcExpr, String> {
        Ok(match expr {
            SharedExpr::Literal { value, ty } => vcgen::lower_literal(value, ty),
            SharedExpr::Parameter { name, ty } => VcExpr::var(name, VcType::from_shared(ty)),
            SharedExpr::Unary {
                operator, operand, ..
            } if operator == "!" => VcExpr::not(lower(operand)?),
            SharedExpr::Binary {
                operator,
                left,
                right,
                ..
            } => {
                let (l, r) = (lower(left)?, lower(right)?);
                match operator.as_str() {
                    "&&" => VcExpr::and(vec![l, r]),
                    "||" => VcExpr::or(vec![l, r]),
                    "==" => VcExpr::cmp(CmpOp::Eq, l, r),
                    "!=" => VcExpr::cmp(CmpOp::Ne, l, r),
                    "<" => VcExpr::cmp(CmpOp::Lt, l, r),
                    "<=" => VcExpr::cmp(CmpOp::Le, l, r),
                    ">" => VcExpr::cmp(CmpOp::Gt, l, r),
                    ">=" => VcExpr::cmp(CmpOp::Ge, l, r),
                    "+" | "-" => VcExpr::Arith {
                        op: if operator == "+" {
                            ArithOp::Add
                        } else {
                            ArithOp::Sub
                        },
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    },
                    _ => return Err(format!("unsupported transition operator {operator}")),
                }
            }
            SharedExpr::Convert {
                operand,
                ty: contracts_ir::SharedType::MathematicalInteger,
                ..
            } => lower(operand)?,
            _ => return Err("unsupported transition expression".into()),
        })
    }
    let env = contracts_sidecar::expectations::transition_env(e)?;
    let Binding::Transition { fairness, .. } = &e.binding else {
        return Err("expected a transition".into());
    };
    let parse = |p: &String| {
        lower(&parse_contract_expr(p, ClausePhase::Ensures, &env).map_err(|err| err.to_string())?)
    };
    let premises = e
        .assumptions
        .iter()
        .chain(fairness)
        .chain([&e.trigger])
        .map(parse)
        .collect::<Result<Vec<_>, _>>()?;
    let goal = parse(&e.property)?;
    let free = env
        .variables
        .iter()
        .map(|(k, t)| (k.clone(), VcType::from_shared(t)))
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut premise_witness = None;
    let mut trigger_witness = None;
    let mut exhaustive = free.values().all(VcType::is_bool);
    let mut yes = None;
    let mut no = None;
    // Bound the search, never infer unsatisfiability from exhaustion.
    let samples = [0, 1, 2, -1, 3];
    let size = free.values().fold(1usize, |n, t| {
        n.saturating_mul(if t.is_bool() { 2 } else { samples.len() })
    });
    exhaustive &= size <= 65536;
    let (trigger,assumptions) = premises.split_last().ok_or("missing trigger")?;
    for index in 0..size.min(65536) {
        let mut i = index;
        let mut model = ConcreteModel::new();
        for (name, ty) in &free {
            let value = if ty.is_bool() {
                let value = i % 2 == 1;
                i /= 2;
                ConcreteValue::Bool { value }
            } else {
                let value = samples[i % samples.len()];
                i /= samples.len();
                ConcreteValue::int(value)
            };
            model.values.insert(name.clone(), value);
        }
        match eval_vc_under_model(assumptions, trigger, &free, &model) {
            ModelEvalOutcome::PremisesNotSatisfied => continue,
            ModelEvalOutcome::Indeterminate => {
                exhaustive = false;
                continue;
            }
            ModelEvalOutcome::ViolatesGoal => {
                premise_witness.get_or_insert_with(|| model.values.clone());
                continue;
            }
            ModelEvalOutcome::SatisfiesGoal => {
                premise_witness.get_or_insert_with(|| model.values.clone());
                trigger_witness.get_or_insert_with(|| model.values.clone());
            }
        }
        match eval_vc_under_model(&[], &goal, &free, &model) {
            ModelEvalOutcome::SatisfiesGoal => yes = Some(model.values),
            ModelEvalOutcome::ViolatesGoal => no = Some(model.values),
            _ => exhaustive = false,
        }
        if yes.is_some() && no.is_some() {
            exhaustive &= index == size - 1;
            break;
        }
    }
    Ok(TransitionWitnesses {
        premises: premise_witness,
        trigger: trigger_witness,
        exhaustive,
        satisfying: yes,
        non_vacuity: no,
    })
}

#[cfg(all(test, target_os = "linux", target_env = "gnu"))]
mod tests {
    use super::*;
    use std::io::{BufRead, Read};

    #[test]
    fn timeout_reaps_compiler_with_stalled_or_closed_stdout() {
        for close in ["", "exec >&-;"] {
            let mut cmd = Command::new("/bin/sh");
            cmd.arg("-c")
                .arg(format!("echo $$; printf '{{'; {close} sleep 10; :"));
            let mut pid = String::new();
            let mut partial = String::new();
            let started = Instant::now();
            let outcome = stream_compiler(&mut cmd, Duration::from_millis(300), |mut reader| {
                reader.read_line(&mut pid).unwrap();
                reader.read_to_string(&mut partial).unwrap();
            });
            assert!(
                matches!(outcome,Err(ScalarError::Invalid(reason)) if reason.contains("timed out"))
            );
            assert_eq!(partial, "{");
            assert!(started.elapsed() < Duration::from_secs(4));
            let pid: u32 = pid.trim().parse().unwrap();
            assert!(!Path::new(&format!("/proc/{pid}")).exists());
        }
    }
}
