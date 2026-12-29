use std::{io::Write, path::Path};
pub fn run(
    cli: &crate::cli::Cli,
    profile: &str,
    spec_file: &Path,
    database: &Path,
    image: &Path,
    out: &mut impl Write,
) -> Result<(), Box<dyn std::error::Error>> {
    if cli.container == crate::container::ContainerMode::Always {
        return Err("run projection in the selected build environment".into());
    }
    let root = crate::resolve_root(cli)?.canonicalize()?;
    let config = cli
        .config
        .clone()
        .unwrap_or_else(|| root.join("contracts.toml"));
    let report =
        contracts_verify::projection::verify(&root, &config, profile, spec_file, database, image)?;
    serde_json::to_writer_pretty(&mut *out, &report)?;
    writeln!(out)?;
    Ok(())
}
