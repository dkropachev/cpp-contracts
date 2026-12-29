pub mod snapshot;
mod source;
use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_exec::{
    direct::{self, DirectProjection},
    llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity},
    optional::{check, Projection},
};
use contracts_frontend_cpp::{probe::dependencies, split_shell_command, RawCompileCommand};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, sha256_bytes, sha256_file, strict_contained_path,
};
use contracts_sidecar::{scan_and_parse, ScanOptions};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct NullableSpec {
    target_id: String,
    relation: String,
    pointer: String,
    pointee: String,
    field: String,
    width: u32,
    absent: u8,
}

#[derive(Serialize, Deserialize)]
enum DirectKind {
    #[serde(rename = "direct-field")]
    DirectField,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct DirectSpec {
    kind: DirectKind,
    target_id: String,
    field: String,
    bits: u32,
}

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum Spec {
    Nullable(NullableSpec),
    Direct(DirectSpec),
}

impl Spec {
    fn target_id(&self) -> &str {
        match self {
            Self::Nullable(s) => &s.target_id,
            Self::Direct(s) => &s.target_id,
        }
    }
}

// Reproduce the build without invoking a shell or executing arbitrary
// compile-database commands. Accept only the understood driver switches.
fn flags(args: &[String], dialect: &str, mode: &str) -> Result<()> {
    let mut includes = false;
    let mut optimization = None;
    let mut standard = None;
    for a in args {
        if includes {
            if !Path::new(a).is_absolute() {
                return Err("expected absolute include path".into());
            }
            includes = false;
        } else if a == "-isystem" || a == "-I" {
            includes = true
        } else if a.starts_with("-D")
            || a.starts_with("-I/")
            || a.starts_with("-Wno-")
            || a.starts_with("-Werror=")
            || matches!(
                a.as_str(),
                "-Wall"
                    | "-Werror"
                    | "-Wimplicit-fallthrough"
                    | "-Wdeprecated"
                    | "-g"
                    | "-gz"
                    | "-fvisibility=hidden"
                    | "-fstack-clash-protection"
                    | "-fno-semantic-interposition"
                    | "-march=x86-64-v3"
            )
        {
            continue;
        } else if matches!(a.as_str(), "-O2" | "-O3") {
            optimization = Some(a)
        } else if let Some(s) = a.strip_prefix("-std=") {
            standard = Some(s)
        } else {
            return Err(format!("unsupported build argument {a}").into());
        }
    }
    if includes
        || optimization.is_none()
        || args.iter().filter(|a| a.starts_with("-std=")).count() != 1
        || args.iter().filter(|a| a.starts_with("-O")).count() != 1
        || !matches!(mode, "dev" | "release")
        || args.iter().any(|a| a == "-DNDEBUG") != (mode == "release")
        || standard != Some(dialect.replace("c++", "gnu++").as_str())
    {
        return Err("profile does not match this build".into());
    }
    Ok(())
}

fn prove_project(binding: &Value, absent: u8) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("nullable");
    let code = format!(
        "
pub read : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (branch (cell (literal 4))
       (finish 1 (cell (literal 8)) (literal 0))
       (finish 1 (literal {absent}) (literal 0))) args m ≡
    cond (truth (m 4)) (put (put (put m 0 1) 1 (m 8)) 3 0)
                       (put (put (put m 0 1) 1 {absent}) 3 0)
read args frame = refl
"
    );
    project.add_file("src/Lib.antt", crate::members::source_text(binding, &code)?);
    project.show_theorem("nullable.read".to_string());
    Ok(project)
}

fn prove_direct_project(binding: &Value) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("direct");
    let code = "
pub read : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 (cell (literal 4)) (literal 0)) args m ≡
    put (put (put m 0 1) 1 (m 4)) 3 0
read args frame = refl
";
    project.add_file("src/Lib.antt", crate::members::source_text(binding, code)?);
    project.show_theorem("direct.read".to_string());
    Ok(project)
}

fn direct_bridge_project(source: &Value) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("projection_bridge");
    let code = "
pub direct : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 (cell (literal 4)) (literal 0)) args m ≡
    put (put (put m 0 1) 1 (m 4)) 3 0
direct args frame = refl
";
    project.add_file("src/Lib.antt", crate::members::source_text(source, code)?);
    project.show_theorem("projection_bridge.direct".to_string());
    Ok(project)
}

/// Live evidence for one build. Both the translation unit and the linked
/// image are supplied by the caller and never executed.
pub fn verify(
    root: &Path,
    config: &Path,
    profile: &str,
    spec_file: &Path,
    database: &Path,
    image: &Path,
) -> Result<Value> {
    let root = root.canonicalize()?;
    let config_sha = sha256_file(config)?;
    let cfg = contracts_schema::load_config(config)?;
    let p = cfg.profiles.get(profile).ok_or("unknown profile")?;
    let spec_bytes = read_regular_bytes(spec_file)?;
    let spec: Spec = serde_json::from_slice(&spec_bytes)?;
    let (sidecars, _) = scan_and_parse(
        &root,
        &ScanOptions {
            source_roots: cfg.project.source_roots,
            exclude_prefixes: cfg.project.exclude_prefixes,
            paths: vec![],
        },
    )?;
    let targets = sidecars
        .iter()
        .flat_map(|sc| sc.target_blocks.iter().map(move |t| (sc, t)))
        .filter(|(_, t)| {
            t.bind.id == spec.target_id() && t.effective_profiles.iter().any(|v| v == profile)
        })
        .collect::<Vec<_>>();
    let [(sc, t)] = targets.as_slice() else {
        return Err("expected one active target".into());
    };
    if sc.source_relpath != t.bind.owner.file {
        return Err("foreign source".into());
    }
    if !t.is_pure {
        return Err("expected an explicit pure method contract".into());
    }
    let source = strict_contained_path(&root, &sc.source_relpath)?;
    let source_sha = sha256_file(&source)?;
    let db = read_regular_bytes(database)?;
    let rows: Vec<RawCompileCommand> = serde_json::from_slice(&db)?;
    let selected = rows
        .iter()
        .filter(|e| Path::new(&e.file) == source)
        .collect::<Vec<_>>();
    let [row] = selected.as_slice() else {
        return Err("expected one exact compile command".into());
    };
    let args = match (&row.arguments, &row.command) {
        (Some(a), None) => a.clone(),
        (None, Some(s)) => split_shell_command(s)?,
        _ => return Err("ambiguous compiler invocation".into()),
    };
    let [driver, options @ .., o, obj, c, src] = args.as_slice() else {
        return Err("invalid compiler command".into());
    };
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if !Path::new(driver).is_absolute()
        || !Path::new(&row.directory).is_absolute()
        || o != "-o"
        || c != "-c"
        || src != &row.file
        || Path::new(driver).canonicalize()? != Path::new(&compiler.binary_path)
        || p.target_triple.as_deref() != Some("x86_64-unknown-linux-gnu")
    {
        return Err("compiler, target or source mismatch".into());
    }
    flags(
        options,
        p.std.as_deref().ok_or("missing dialect")?,
        p.mode.as_deref().ok_or("missing mode")?,
    )?;
    let build = Path::new(&row.directory);
    let object = strict_contained_path(build, obj)?;
    let work = tempfile::tempdir()?;
    let dep = work.path().join("deps");
    let ll = work.path().join("unit.ll");
    let rebuilt = work.path().join("unit.o");
    let compile = |extra: &[&str], dest: Option<&Path>| -> Result<_> {
        let mut cmd = compiler_command(&compiler);
        cmd.current_dir(build)
            .args(options)
            .args(extra)
            .args(["-MD", "-MT", "unit", "-MF"])
            .arg(&dep);
        if let Some(dest) = dest {
            cmd.arg("-o").arg(dest);
        }
        let output = cmd.arg(&source).output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        Ok((output.stdout, dependencies(&root, &source, &dep, "unit:")?))
    };
    let ns = match &spec {
        Spec::Nullable(s) => s.pointee.rsplit_once("::").ok_or("missing namespace")?.0,
        Spec::Direct(_) => {
            t.qualified_name
                .rsplit_once("::")
                .and_then(|(owner, _)| owner.rsplit_once("::"))
                .ok_or("missing namespace")?
                .0
        }
    };
    if ns.is_empty()
        || !ns
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b':' || c == b'_')
    {
        return Err("invalid namespace".into());
    }
    let (expanded, initial_deps) = compile(&["-E"], None)?;
    let (ast, deps) = compile(
        &[
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            &format!("-ast-dump-filter={ns}"),
        ],
        None,
    )?;
    enum Extracted {
        Nullable(Projection, u8),
        Direct(DirectProjection),
    }
    let extracted = match &spec {
        Spec::Nullable(s) => Extracted::Nullable(
            source::extract(s, t, &source, &ast).ok_or("unsupported source or contract shape")?,
            s.absent,
        ),
        Spec::Direct(s) => Extracted::Direct(
            source::extract_direct(s, t, &source, &ast)
                .ok_or("unsupported source or contract shape")?,
        ),
    };
    let (layout, llvm_deps) = compile(
        &["-S", "-emit-llvm", "-Xclang", "-fdump-record-layouts"],
        Some(&ll),
    )?;
    let (_, obj_deps) = compile(&["-c"], Some(&rebuilt))?;
    if initial_deps != deps
        || llvm_deps != deps
        || obj_deps != deps
        || sha256_file(&rebuilt)? != sha256_file(&object)?
    {
        return Err("build object or dependency mismatch".into());
    }
    let layout_str = std::str::from_utf8(&layout)?;
    let ll_str = contracts_schema::read_regular_to_string(&ll)?;
    let (backend, kind_name, premises) = match &extracted {
        Extracted::Nullable(projection, _) => (
            check(projection, layout_str, &ll_str, &rebuilt, image)?,
            "nullable-field-projection",
            vec![
                "The supplied relation defines the contract predicate for this build.",
                "Slot 4 is pointer presence. Slot 8 is the initialized unsigned field when present.",
                "Live, aligned objects, standard unique_ptr semantics and no interfering writes.",
                "Clang layout, System V entry, instruction interpretation and unchanged loaded code apply.",
            ],
        ),
        Extracted::Direct(projection) => (
            direct::check(projection, layout_str, &ll_str, &rebuilt, image)?,
            "direct-field-projection",
            vec![
                "Slot 4 is the initialized non-volatile scalar field of the live receiver.",
                "Live, aligned object and no interfering writes.",
                "Clang layout, System V entry, instruction interpretation and unchanged loaded code apply.",
            ],
        ),
    };
    let binding = json!({"specification":spec,"profile":profile,"config_sha256":config_sha,"compiler":compiler,"source":sc.source_relpath,
        "source_sha256":source_sha,"sidecar_sha256":sc.sha256,"contract_sha256":t.block_sha256,"owner":t.bind.owner,
        "directory":build,"sidecar":sc.relpath,"name":t.qualified_name,"database_sha256":contracts_schema::sha256_bytes(&db),"arguments":args,
        "preprocessed_sha256":sha256_bytes(&expanded),"dependencies_sha256":canonical_json_sha256(&deps)?,"backend":backend,
        "premises":premises});
    let receipt = match extracted {
        Extracted::Nullable(_, absent) => run(prove_project(&binding, absent)?)?,
        Extracted::Direct(_) => run(prove_direct_project(&binding)?)?,
    };
    if config_sha != sha256_file(config)?
        || compiler != probe_compiler_identity(&discover_compiler("clang++")?)?
        || source_sha != sha256_file(&source)?
        || sha256_file(&strict_contained_path(&root, &sc.relpath)?)? != sc.sha256
        || sha256_file(&object)? != backend["object_sha256"]
        || sha256_file(image)? != backend["linked_image"]["sha256"]
        || db != read_regular_bytes(database)?
        || spec_bytes != read_regular_bytes(spec_file)?
        || compile(&["-E"], None)? != (expanded, deps)
    {
        return Err("input changed during verification".into());
    }
    Ok(json!({"kind":kind_name,"binding":binding,
        "antt_receipt":receipt,"symbol_outcome":"conditional","whole_project_complete":false}))
}

/// Caller-selected production inputs. The specification is always relative
/// to the repository, never supplied by a prior report.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub profile: String,
    pub spec: String,
    pub database: std::path::PathBuf,
    pub image: std::path::PathBuf,
}

/// Constructed only after both compiler checks and the verified build.
/// Restoration requires an independently trusted snapshot digest and live checks.
pub struct Checked {
    root: std::path::PathBuf,
    request: Request,
    project: std::path::PathBuf,
    report: Value,
}

fn bridge_project(source: &Value, fallback: u8) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("projection_bridge");
    let mut code = String::new();
    for present in 0..=1 {
        let name = format!("branch_{present}");
        code.push_str(&format!(
            "
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put frame 4 {present}) 0 0 in
    run (branch (cell (literal 4))
      (finish 1 (cell (literal 8)) (literal 0))
      (finish 1 (literal {fallback}) (literal 0))) args m ≡
    put (put (put m 0 1) 1 (cond (eqb {present} 0) {fallback} (m 8))) 3 0
{name} args frame = refl
"
        ));
        project.show_theorem(format!("projection_bridge.{name}"));
    }
    project.add_file("src/Lib.antt", crate::members::source_text(source, &code)?);
    Ok(project)
}

impl Checked {
    pub fn build(root: &Path, request: Request, work: &Path, cache: &Path) -> Result<Self> {
        let root = root.canonicalize()?;
        let spec = strict_contained_path(&root, &request.spec)?;
        let source = verify(
            &root,
            &root.join("contracts.toml"),
            &request.profile,
            &spec,
            &request.database,
            &request.image,
        )?;
        let (bridge, backend, assumptions) = match source["kind"].as_str() {
            Some("nullable-field-projection") => {
                let fallback =
                    serde_json::from_value(source["binding"]["specification"]["absent"].clone())?;
                let bridge = run(bridge_project(&source, fallback)?)?;
                let binding = canonical_json_sha256(&(&source, &bridge))?;
                let backend = crate::getter_backend::nullable(binding, fallback, work, cache)?;
                (
                    bridge,
                    backend,
                    vec![
                        "The supplied build and linked image define the deployment being checked.",
                        "The normalized inputs are pointer presence (0 or 1) and the extracted unsigned field.",
                        "The Rattle theorem covers this normalized function. The C++ mapping uses checked Clang and System V instruction forms.",
                    ],
                )
            }
            Some("direct-field-projection") => {
                let bits =
                    serde_json::from_value(source["binding"]["specification"]["bits"].clone())?;
                let bridge = run(direct_bridge_project(&source)?)?;
                let binding = canonical_json_sha256(&(&source, &bridge))?;
                let backend = crate::getter_backend::direct_scalar(binding, bits, work, cache)?;
                (
                    bridge,
                    backend,
                    vec![
                        "The supplied build and linked image define the deployment being checked.",
                        "The normalized input is the initialized non-volatile scalar field value.",
                        "The Rattle theorem covers this normalized identity projection. The C++ mapping uses checked Clang and System V load instructions.",
                    ],
                )
            }
            _ => return Err("unsupported projection kind".into()),
        };
        let report = json!({"source":source,"bridge":bridge,"backend":backend,
            "assumptions":assumptions});
        // Keep the checked files in distinct directories while allowing
        // Bazel to reuse the same workspace path for subsequent targets.
        let parent = work.parent().ok_or("missing production workspace parent")?;
        let retained = tempfile::Builder::new()
            .prefix("projection-")
            .tempdir_in(parent)?;
        let project = retained.path().join("project");
        for entry in std::fs::read_dir(work)? {
            let entry = entry?;
            if entry.file_type()?.is_symlink()
                && entry.file_name().to_string_lossy().starts_with("bazel-")
            {
                std::fs::remove_file(entry.path())?;
            }
        }
        std::fs::rename(work, &project)?;
        let _ = retained.keep();
        let mut report = report;
        report["retained_project"] = json!(project);
        let result = Self {
            root,
            request,
            project,
            report,
        };
        result.recheck()?;
        Ok(result)
    }

    pub fn report(&self) -> &Value {
        &self.report
    }

    /// Re-resolve includes even on a warm proof hit, then re-pin the live
    /// binary, generated inputs, action graph and retained theorem.
    pub fn recheck(&self) -> Result<()> {
        check_record(&self.report)?;
        let b = &self.report["source"]["binding"];
        let r = &self.request;
        let get = |k: &str| b[k].as_str().ok_or("missing projection binding");
        let src = strict_contained_path(&self.root, get("source")?)?;
        let side = strict_contained_path(&self.root, get("sidecar")?)?;
        let rule = strict_contained_path(&self.root, &r.spec)?;
        let args: Vec<String> = serde_json::from_value(b["arguments"].clone())?;
        let [_, opts @ .., _, obj, _, _] = args.as_slice() else {
            return Err("missing compiler args".into());
        };
        let directory = Path::new(get("directory")?);
        let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
        let tools = contracts_antt::AnTTToolchain::discover()?;
        let source_tools = &self.report["source"]["antt_receipt"]["tools"];
        if source_tools != &self.report["bridge"]["tools"]
            || sha256_file(&tools.antt_bin)? != source_tools["antt_sha256"]
            || sha256_file(&tools.antt_core_bin)? != source_tools["antt_core_sha256"]
            || r.profile != b["profile"]
            || json!(compiler) != b["compiler"]
            || sha256_file(&src)? != b["source_sha256"]
            || sha256_file(&side)? != b["sidecar_sha256"]
            || sha256_file(&self.root.join("contracts.toml"))? != b["config_sha256"]
            || sha256_file(&r.database)? != b["database_sha256"]
            || sha256_file(&r.image)? != b["backend"]["linked_image"]["sha256"]
            || sha256_file(&strict_contained_path(directory, obj)?)?
                != b["backend"]["object_sha256"]
            || serde_json::from_slice::<Value>(&read_regular_bytes(&rule)?)? != b["specification"]
        {
            return Err("stale production projection".into());
        }
        let tmp = tempfile::tempdir()?;
        let dep = tmp.path().join("unit.d");
        let result = compiler_command(&compiler)
            .current_dir(directory)
            .args(opts)
            .args(["-E", "-MT", "unit", "-MD", "-MF"])
            .arg(&dep)
            .arg(&src)
            .output()?;
        if !result.status.success()
            || sha256_bytes(&result.stdout) != b["preprocessed_sha256"]
            || canonical_json_sha256(&dependencies(&self.root, &src, &dep, "unit:")?)?
                != b["dependencies_sha256"]
        {
            return Err("projection include closure changed".into());
        }
        let data = &self.report["backend"]["evidence"];
        for (k, prefix) in [("inputs", ""), ("artifacts", "checked-artifacts/")] {
            for (rel, hash) in data[k].as_object().ok_or("missing backend files")? {
                let file = strict_contained_path(&self.project, &format!("{prefix}{rel}"))?;
                if sha256_file(&file)? != *hash {
                    return Err(format!("changed projection artifact {rel}").into());
                }
            }
        }
        crate::getter_backend::replay_tools(&self.project, data)?;
        if sha256_file(&self.project.join("build.log"))? != data["build_log_sha256"] {
            return Err("changed build evidence".into());
        }
        Ok(())
    }
}

fn validate(project: &AnTTProjectInput, receipt: &AnTTReceipt) -> Result<()> {
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.project_name != project.project_name
        || receipt.native_extensions != project.native_extensions
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != project.shown_theorems.len()
        || project.files.iter().any(|(path, code)| {
            receipt.input_digests.get(path) != Some(&sha256_bytes(code.as_bytes()))
        })
    {
        return Err("projection receipt does not prove this program".into());
    }
    Ok(())
}

fn run(project: AnTTProjectInput) -> Result<Value> {
    let receipt = AnTTRunner::discover()?.verify_project(&project)?;
    validate(&project, &receipt)?;
    Ok(json!(receipt))
}

/// Check structural integrity without opening any paths supplied by a bundle.
/// Admission to the live catalog separately requires a checked build.
pub fn check_record(report: &Value) -> Result<()> {
    let source = &report["source"];
    let b = &source["binding"];
    let bridge = &report["bridge"];
    let backend = &report["backend"];
    let data = &backend["evidence"];
    let binding = canonical_json_sha256(&(source, bridge))?;
    let artifacts = &data["artifacts"];
    let (expected_scope, expected_sources) = match source["kind"].as_str() {
        Some("nullable-field-projection") => {
            let fallback = serde_json::from_value(b["specification"]["absent"].clone())?;
            validate(
                &prove_project(b, fallback)?,
                &serde_json::from_value(source["antt_receipt"].clone())?,
            )?;
            validate(
                &bridge_project(source, fallback)?,
                &serde_json::from_value(bridge.clone())?,
            )?;
            (
                "generated-nullable-projection",
                crate::getter_backend::nullable_sources(&binding, fallback),
            )
        }
        Some("direct-field-projection") => {
            let bits = serde_json::from_value(b["specification"]["bits"].clone())?;
            validate(
                &prove_direct_project(b)?,
                &serde_json::from_value(source["antt_receipt"].clone())?,
            )?;
            validate(
                &direct_bridge_project(source)?,
                &serde_json::from_value(bridge.clone())?,
            )?;
            (
                "generated-direct-projection",
                crate::getter_backend::direct_scalar_sources(&binding, bits)?,
            )
        }
        _ => return Err("unsupported projection kind".into()),
    };
    if source["symbol_outcome"] != "conditional"
        || backend["scope"] != expected_scope
        || data["projection_binding"] != binding
        || backend["evidence_sha256"] != canonical_json_sha256(data)?
        || artifacts["checked"] != artifacts["checked.verdict"]
        || ["checked", "checked.theorem"].iter().any(|k| {
            !artifacts[*k]
                .as_str()
                .is_some_and(contracts_schema::is_valid_sha256_hex)
        })
        || expected_sources
            .iter()
            .any(|(key, code)| data["inputs"][*key] != sha256_bytes(code.as_bytes()))
    {
        return Err("mismatched projection backend".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bridge_cannot_move_between_programs() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let source = json!({"field":"value"});
        let project = bridge_project(&source, 31).unwrap();
        let receipt = AnTTRunner::discover()
            .unwrap()
            .verify_project(&project)
            .unwrap();
        validate(&project, &receipt).unwrap();
        assert!(validate(&bridge_project(&source, 32).unwrap(), &receipt).is_err());
        assert!(validate(
            &bridge_project(&json!({"field":"other"}), 31).unwrap(),
            &receipt
        )
        .is_err());
        assert!(validate(&prove_project(&source, 31).unwrap(), &receipt).is_err());

        let direct_proj = direct_bridge_project(&source).unwrap();
        let direct_receipt = AnTTRunner::discover()
            .unwrap()
            .verify_project(&direct_proj)
            .unwrap();
        validate(&direct_proj, &direct_receipt).unwrap();
        assert!(validate(
            &direct_bridge_project(&json!({"field":"other"})).unwrap(),
            &direct_receipt
        )
        .is_err());
        assert!(validate(&prove_direct_project(&source).unwrap(), &direct_receipt).is_err());
        assert!(validate(&bridge_project(&source, 31).unwrap(), &direct_receipt).is_err());
    }
}
