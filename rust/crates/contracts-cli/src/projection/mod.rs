mod source;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::{
    llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity},
    optional::{check, Projection},
};
use contracts_frontend_cpp::{probe::dependencies, split_shell_command, RawCompileCommand};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, sha256_file, strict_contained_path,
};
use contracts_sidecar::{scan_and_parse, ScanOptions};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{io::Write, path::Path};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    target_id: String,
    relation: String,
    pointer: String,
    pointee: String,
    field: String,
    width: u32,
    absent: u8,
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

fn prove(binding: &Value, absent: u8) -> Result<Value> {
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
    project.add_file(
        "src/Lib.antt",
        contracts_verify::members::source_text(binding, &code)?,
    );
    project.show_theorem("nullable.read".to_string());
    let receipt = AnTTRunner::discover()?.verify_project(&project)?;
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != 1
    {
        return Err(format!("nullable field theorem rejected: {:?}", receipt.elaboration).into());
    }
    Ok(json!(receipt))
}

pub fn run(
    cli: &crate::cli::Cli,
    profile: &str,
    spec_file: &Path,
    database: &Path,
    image: &Path,
    out: &mut impl Write,
) -> Result<()> {
    if cli.container == crate::container::ContainerMode::Always {
        return Err("run projection in the selected build environment".into());
    }
    let root = crate::resolve_root(cli)?.canonicalize()?;
    let config = cli
        .config
        .clone()
        .unwrap_or_else(|| root.join("contracts.toml"));
    let config_sha = sha256_file(&config)?;
    let cfg = contracts_schema::load_config(&config)?;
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
            t.bind.id == spec.target_id && t.effective_profiles.iter().any(|v| v == profile)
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
    let ns = spec.pointee.rsplit_once("::").ok_or("missing namespace")?.0;
    if ns.is_empty()
        || !ns
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b':' || c == b'_')
    {
        return Err("invalid namespace".into());
    }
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
    let projection =
        source::extract(&spec, t, &source, &ast).ok_or("unsupported source or contract shape")?;
    let (layout, llvm_deps) = compile(
        &["-S", "-emit-llvm", "-Xclang", "-fdump-record-layouts"],
        Some(&ll),
    )?;
    let (_, obj_deps) = compile(&["-c"], Some(&rebuilt))?;
    if llvm_deps != deps || obj_deps != deps || sha256_file(&rebuilt)? != sha256_file(&object)? {
        return Err("build object or dependency mismatch".into());
    }
    let backend = check(
        &projection,
        std::str::from_utf8(&layout)?,
        &contracts_schema::read_regular_to_string(&ll)?,
        &rebuilt,
        image,
    )?;
    let binding = json!({"specification":spec,"profile":profile,"config_sha256":config_sha,"compiler":compiler,"source":sc.source_relpath,
        "source_sha256":source_sha,"sidecar_sha256":sc.sha256,"contract_sha256":t.block_sha256,"owner":t.bind.owner,
        "name":t.qualified_name,"database_sha256":contracts_schema::sha256_bytes(&db),"arguments":args,
        "dependencies_sha256":canonical_json_sha256(&deps)?,"backend":backend,
        "premises":["The supplied relation defines the contract predicate for this build.",
         "Slot 4 is pointer presence. Slot 8 is the initialized unsigned field when present.",
         "Live, aligned objects, standard unique_ptr semantics and no interfering writes.",
         "Clang layout, System V entry, instruction interpretation and unchanged loaded code apply."]});
    let receipt = prove(&binding, spec.absent)?;
    if config_sha != sha256_file(&config)?
        || compiler != probe_compiler_identity(&discover_compiler("clang++")?)?
        || source_sha != sha256_file(&source)?
        || sha256_file(&strict_contained_path(&root, &sc.relpath)?)? != sc.sha256
        || sha256_file(&object)? != backend["object_sha256"]
        || sha256_file(image)? != backend["linked_image"]["sha256"]
        || db != read_regular_bytes(database)?
        || spec_bytes != read_regular_bytes(spec_file)?
        || dependencies(&root, &source, &dep, "unit:")? != deps
    {
        return Err("input changed during verification".into());
    }
    serde_json::to_writer_pretty(
        &mut *out,
        &json!({"kind":"nullable-field-projection","binding":binding,
        "antt_receipt":receipt,"symbol_outcome":"conditional","whole_project_complete":false}),
    )?;
    writeln!(out)?;
    Ok(())
}
