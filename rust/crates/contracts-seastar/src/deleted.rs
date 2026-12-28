//! A compile-time API restriction has no executable body. Keep the inventory
//! row and its full proof obligation separate from this pair of call probes.
use crate::SeastarError;
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity,
};
use contracts_schema::{
    read_regular_to_string, sha256_file, strict_contained_path, AnnotationStatus,
};
use contracts_sidecar::parse_sidecar_str;
use serde_json::{json, Value};
use std::path::Path;

const HEADER: &str = "include/seastar/coroutine/exception.hh";
const SIDECAR: &str = "include/seastar/coroutine/exception.hh.contracts.hpp";
pub(crate) const ID: &str =
    "clang:2debf0de1018d6387754dddf5687bc86171a12fba8b1bdeb506b8bc6ca3e55ca";
const PROBE: &str = "#include <seastar/coroutine/exception.hh>\nvoid probe(std::exception_ptr p) {\n    (void) seastar::coroutine::return_exception(p);\n}\n";

fn expected_rejection(stderr: &str, header: &Path) -> bool {
    let diagnostic = "probe.cc:3:12: error: call to deleted function 'return_exception'";
    let note = format!(
        "{}:127:11: note: candidate function has been explicitly deleted",
        header.display()
    );
    let mut lines = stderr.lines();
    lines.next() == Some(diagnostic)
        && lines.next().is_some_and(|s| {
            s.starts_with(&format!(
                "{}:118:11: note: candidate function [with T = ",
                header.display()
            ))
        })
        && lines.next() == Some(note.as_str())
        && lines.next().is_none()
}

fn fail(message: impl Into<String>) -> SeastarError {
    SeastarError::FullVerify(message.into())
}

pub(crate) fn verify(root: &Path, profile: &str) -> Result<Value, SeastarError> {
    let args = crate::gate::flags(profile)?;
    let header = strict_contained_path(root, HEADER)?;
    let sidecar = strict_contained_path(root, SIDECAR)?;
    let header_sha256 = sha256_file(&header)?;
    let sidecar_sha256 = sha256_file(&sidecar)?;
    if header_sha256 != "305ac1ffa2e1497e6b98bb2353eaf75e960ead99dcba5c15c3fea5c72dcfe891"
        || sidecar_sha256 != "a87ba09c912f612257c49f89f108a685ab405d34acb30ea7ac802d271986381f"
    {
        return Err(fail("review the changed exception overload and sidecar"));
    }
    let parsed = parse_sidecar_str(SIDECAR, &read_regular_to_string(&sidecar)?, Some(HEADER))?;
    let block = parsed
        .target_blocks
        .iter()
        .find(|b| {
            b.bind.id == ID
                && b.bind.owner.file == HEADER
                && b.bind.owner.line == 127
                && b.bind.owner.column == Some(11)
                && b.effective_profiles.iter().any(|p| p == profile)
                && b.status == AnnotationStatus::Ready
        })
        .ok_or_else(|| fail(format!("missing deleted exception overload in {profile}")))?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("exception call probes require pinned Clang"));
    }
    let work = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let compile = |source: &str| {
        std::fs::write(work.path().join("probe.cc"), source).map_err(|e| fail(e.to_string()))?;
        compiler_command(&compiler)
            .current_dir(work.path())
            .args(&args)
            .arg("-I")
            .arg(root.join("include"))
            .args([
                "-fsyntax-only",
                "-fno-caret-diagnostics",
                "-fno-color-diagnostics",
                "probe.cc",
            ])
            .output()
            .map_err(|e| fail(e.to_string()))
    };
    let positive = PROBE.replace("return_exception(", "return_exception_ptr(");
    let accepted = compile(&positive)?;
    if !accepted.status.success() {
        return Err(fail(format!(
            "return_exception_ptr failed in {profile}: {}",
            String::from_utf8_lossy(&accepted.stderr)
        )));
    }
    let rejected = compile(PROBE)?;
    let diagnostics = String::from_utf8_lossy(&rejected.stderr);
    if rejected.status.code() != Some(1) || !expected_rejection(&diagnostics, &header) {
        return Err(fail(format!(
            "unexpected deleted-call result in {profile}: {diagnostics}"
        )));
    }
    Ok(
        json!({"profile":profile,"target_id":ID,"owner":block.bind.owner,
        "header_sha256":header_sha256,"sidecar_sha256":sidecar_sha256,"contract_sha256":block.block_sha256,
        "compiler_sha256":compiler.binary_sha256,"flags":args,"positive_probe":positive,"negative_probe":PROBE,
        "positive_control":"accepted","deleted_call":"rejected","diagnostics":diagnostics,
        "executable_outcome":"unproved"}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unrelated_errors_or_another_declaration_do_not_count() {
        let h = Path::new(HEADER);
        let log = format!("probe.cc:3:12: error: call to deleted function 'return_exception'\n{HEADER}:118:11: note: candidate function [with T = std::exception_ptr &]\n{HEADER}:127:11: note: candidate function has been explicitly deleted\n");
        assert!(expected_rejection(&log, h));
        for bad in [
            log.replace("127:11", "128:11"),
            log.replace("return_exception", "other"),
            format!("{log}fatal error: header missing\n"),
            String::new(),
        ] {
            assert!(!expected_rejection(&bad, h));
        }
    }

    #[test]
    fn paired_call_probes() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
        for profile in crate::SEASTAR_DECLARED_PROFILES {
            let check = verify(&root, profile).unwrap();
            assert_eq!(check["executable_outcome"], "unproved");
            assert_eq!(check["profile"], *profile);
        }
    }
}
