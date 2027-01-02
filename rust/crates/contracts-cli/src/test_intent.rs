use crate::cli::OutputFormat;
use contracts_frontend_cpp::{detect_git_provenance, load_compile_commands, LibClang, ScopeFilter};
use contracts_schema::{read_regular_to_string, sha256_file, ExitCode};
use std::{io::Write, path::Path};

pub(crate) fn discover(
    root: &Path,
    source: &str,
    database: &Path,
    replay: Option<&Path>,
    format: OutputFormat,
    out: &mut impl Write,
) -> Result<ExitCode, String> {
    let revision = detect_git_provenance(root);
    let mut scope =
        ScopeFilter::new(root, vec![source.to_owned()], vec![]).map_err(|e| e.to_string())?;
    // The production inventory excludes tests. Only opt in this exact file.
    scope.excluded_components.remove("test");
    scope.excluded_components.remove("tests");
    let db = load_compile_commands(database, &scope).map_err(|e| e.to_string())?;
    let selected: Vec<_> = db
        .selected_entries(false)
        .into_iter()
        .filter(|e| e.rel_path.as_deref() == Some(source))
        .collect();
    let [entry] = selected.as_slice() else {
        return Err(format!(
            "expected one compilation command for {source}, got {}",
            selected.len()
        ));
    };
    let clang = LibClang::load(None).map_err(|e| e.to_string())?;
    let test = clang
        .discover_test_assertions(entry, &scope)
        .map_err(|e| e.to_string())?;
    if sha256_file(database).map_err(|e| e.to_string())? != db.sha256
        || detect_git_provenance(root) != revision
    {
        return Err("discovery inputs changed during extraction".into());
    }
    let report = serde_json::json!({
        "stage":"Discover","review_only":true,"checkout":revision,
        "compilation_database_sha256":db.sha256,"compiler":clang.identity(),"test":test
    })
    .to_string();
    if let Some(path) = replay {
        if read_regular_to_string(path)
            .map_err(|e| e.to_string())?
            .trim()
            != report
        {
            return Err("test assertions differ from fresh discovery".into());
        }
    }
    if format == OutputFormat::Table {
        writeln!(out, "{} test assertions for review", test.assertions.len())
            .map_err(|e| e.to_string())?;
        for a in test.assertions {
            writeln!(
                out,
                "{source}:{}:{}    {}",
                a.expansion.line, a.expansion.column, a.invocation
            )
            .map_err(|e| e.to_string())?;
        }
    } else {
        writeln!(out, "{report}").map_err(|e| e.to_string())?;
    }
    Ok(ExitCode::Pass)
}
