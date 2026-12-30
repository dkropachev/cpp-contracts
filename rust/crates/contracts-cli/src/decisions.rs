use crate::{cli::Cli, resolve_root};
use contracts_exec::llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity};
use contracts_verify::decision::probe::Probe;

pub fn run(
    cli: &Cli,
    profile: &str,
    define: &[String],
    out: &mut impl std::io::Write,
) -> Result<bool, Box<dyn std::error::Error>> {
    if cli.container == crate::container::ContainerMode::Always {
        return Err("run header checks inside the selected proof environment".into());
    }
    let root = resolve_root(cli)?.canonicalize()?;
    let cfg = contracts_schema::load_config(
        &cli.config
            .clone()
            .unwrap_or_else(|| root.join("contracts.toml")),
    )?;
    let dialect = cfg
        .profiles
        .get(profile)
        .and_then(|p| p.std.as_deref())
        .ok_or("missing C++ profile or dialect")?;
    if !matches!(dialect, "c++17" | "c++20" | "c++23" | "c++26") {
        return Err("unsupported C++ dialect".into());
    }
    let mut flags = vec![format!("-std={dialect}")];
    for d in define {
        if d.is_empty() || d.contains(['\r', '\n']) {
            return Err("invalid macro definition".into());
        }
        flags.push(format!("-D{d}"));
    }
    let lowering = matches!(
        cli.command,
        crate::cli::Commands::Decisions {
            check_lowering: true,
            ..
        }
    );
    if lowering {
        flags.extend(["-O2".to_string(), "-fvisibility=hidden".to_string()]);
    }
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    let probe = Probe {
        root: &root,
        include: &root.join("include"),
        compiler: &serde_json::json!(compiler),
        flags: &flags,
        profile,
    };
    if matches!(cli.command, crate::cli::Commands::Callbacks { .. }) {
        let (sidecars, _) = contracts_sidecar::scan_and_parse(
            &root,
            &contracts_sidecar::ScanOptions {
                source_roots: cfg.project.source_roots,
                exclude_prefixes: cfg.project.exclude_prefixes,
                paths: vec![],
                sidecar_root: cli.contracts_dir.clone(),
            },
        )?;
        let report =
            contracts_verify::callback::verify(&probe, &sidecars, || compiler_command(&compiler))?;
        serde_json::to_writer_pretty(&mut *out, &report)?;
        writeln!(out)?;
        return Ok(report["status"] == "conditional");
    }
    let result = probe.verify_file(
        || compiler_command(&compiler),
        lowering.then_some(&compiler),
    )?;
    serde_json::to_writer_pretty(&mut *out, &result)?;
    writeln!(out)?;
    Ok(result["checks"]
        .as_object()
        .is_some_and(|c| !c.is_empty() && c.values().all(|v| v["status"] == "conditional")))
}
