//! Paired C++ API probes. Each batch costs two compiler invocations regardless
//! of the number of negative cases. Only the exact calls are checked. These
//! observations cannot establish a universal restriction or executable proof.
use crate::{
    llvm_ir::extract::{compiler_command, CompilerIdentity},
    ExecError,
};
use contracts_schema::sha256_file;
use std::{collections::BTreeMap, path::Path};

#[derive(Clone, Copy, Debug)]
pub enum Restriction {
    Deleted,
    Private,
    Protected,
    Constraints,
}

#[derive(Debug)]
pub struct Rejection<'a> {
    /// One-based (line, column) in the negative translation unit.
    pub call: (usize, usize),
    pub header: &'a Path,
    /// One-based (line, column) of the declaration note.
    pub declaration: (usize, usize),
    /// Exact primary diagnostic, without the location or "error: " prefix.
    pub error: &'a str,
    pub restriction: Restriction,
}

impl Rejection<'_> {
    fn matches(&self, primary: &str, notes: &[&str]) -> bool {
        if primary
            != format!(
                "probe.cc:{}:{}: error: {}",
                self.call.0, self.call.1, self.error
            )
        {
            return false;
        }
        let anchor = format!(
            "{}:{}:{}: note: ",
            self.header.display(),
            self.declaration.0,
            self.declaration.1
        );
        let mut matched = notes.iter().filter_map(|n| n.strip_prefix(&anchor));
        let Some(note) = matched.next() else {
            return false;
        };
        if matched.next().is_some() {
            return false;
        }
        match self.restriction {
            Restriction::Deleted => {
                self.error.contains("deleted")
                    && (note == "candidate function has been explicitly deleted"
                        || note.ends_with(" has been explicitly marked deleted here"))
            }
            Restriction::Private => {
                self.error.contains("private") && note == "declared private here"
            }
            Restriction::Protected => {
                self.error.contains("protected") && note == "declared protected here"
            }
            Restriction::Constraints => {
                self.error.starts_with("no matching function for call to ")
                    && note.starts_with("candidate template ignored: constraints not satisfied")
            }
        }
    }
}

fn expected_diagnostics(stderr: &str, cases: &[Rejection<'_>]) -> bool {
    let mut lines = stderr.lines().peekable();
    for case in cases {
        let Some(primary) = lines.next() else {
            return false;
        };
        let mut notes = Vec::new();
        while let Some(line) =
            lines.next_if(|line| line.contains(": note: ") && !line.contains(": error: "))
        {
            notes.push(line);
        }
        if !case.matches(primary, &notes) {
            return false;
        }
    }
    lines.next().is_none()
}

/// The caller supplies trusted build flags, binds each probe and header to
/// a specific profile and contract, and retains the diagnostics as evidence.
pub fn check_restrictions(
    compiler: &CompilerIdentity,
    flags: &[String],
    include: &Path,
    positive: &str,
    negative: &str,
    cases: &[Rejection<'_>],
) -> Result<String, ExecError> {
    let fail = |why: &str| ExecError::Extraction(format!("C++ declaration probe: {why}"));
    if cases.is_empty()
        || positive.trim().is_empty()
        || negative.trim().is_empty()
        || positive == negative
        || cases.windows(2).any(|pair| pair[0].call >= pair[1].call)
    {
        return Err(fail("expected distinct controls and ordered call sites"));
    }
    let mut headers = BTreeMap::new();
    for case in cases {
        if let std::collections::btree_map::Entry::Vacant(entry) = headers.entry(case.header) {
            entry.insert(sha256_file(case.header)?);
        }
    }
    let work = tempfile::tempdir().map_err(|e| fail(&e.to_string()))?;
    let compile = |source: &str| {
        std::fs::write(work.path().join("probe.cc"), source).map_err(|e| fail(&e.to_string()))?;
        compiler_command(compiler)
            .current_dir(work.path())
            .args(flags)
            .arg("-I")
            .arg(include)
            .args([
                "-fsyntax-only",
                "-fno-caret-diagnostics",
                "-fno-color-diagnostics",
                "-ferror-limit=0",
                "probe.cc",
            ])
            .output()
            .map_err(|e| fail(&e.to_string()))
    };
    let accepted = compile(positive)?;
    if !accepted.status.success() {
        return Err(fail(&format!(
            "positive control failed: {}",
            String::from_utf8_lossy(&accepted.stderr)
        )));
    }
    let rejected = compile(negative)?;
    let diagnostics =
        String::from_utf8(rejected.stderr).map_err(|_| fail("non-UTF8 diagnostics"))?;
    if rejected.status.code() != Some(1) || !expected_diagnostics(&diagnostics, cases) {
        return Err(fail(&format!(
            "unexpected rejection diagnostics: {diagnostics}"
        )));
    }
    for (path, digest) in headers {
        if sha256_file(path)? != digest {
            return Err(fail("header changed during compilation"));
        }
    }
    Ok(diagnostics)
}

/// Bind an explicitly deleted member to an already extracted Clang JSON
/// record. The caller must first identify the enclosing definition and file.
/// Clang omits repeated file locations for members in the same header.
#[derive(Debug)]
pub struct DeletedMember<'a> {
    pub kind: &'a str,
    pub name: &'a str,
    pub signature: &'a str,
    pub line: usize,
    pub column: u64,
    pub offset: u64,
}

impl DeletedMember<'_> {
    pub fn check(&self, record: &serde_json::Value) -> Result<(), ExecError> {
        let fail = || {
            ExecError::Extraction(format!(
                "expected a unique explicitly deleted {} {} at {}:{}",
                self.name, self.signature, self.line, self.column
            ))
        };
        if record["kind"] != "CXXRecordDecl"
            || record["completeDefinition"] != true
            || !matches!(
                self.kind,
                "CXXConstructorDecl" | "CXXMethodDecl" | "CXXDestructorDecl" | "CXXConversionDecl"
            )
        {
            return Err(fail());
        }
        let mut matches = record["inner"]
            .as_array()
            .ok_or_else(fail)?
            .iter()
            .filter(|node| {
                node["kind"] == self.kind
                    && node["name"] == self.name
                    && node["type"]["qualType"] == self.signature
            });
        let member = matches.next().ok_or_else(fail)?;
        let loc = &member["loc"];
        if matches.next().is_some()
            || member["explicitlyDeleted"] != true
            || member["isImplicit"] == true
            || loc["line"] != self.line
            || loc["col"] != self.column
            || loc["offset"] != self.offset
            || (loc.get("file").is_some() && loc["file"] != record["loc"]["file"])
        {
            return Err(fail());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_ir::extract::{discover_compiler, probe_compiler_identity};

    #[test]
    fn batch_restrictions_match_real_declarations() {
        let Ok(path) = discover_compiler("clang++") else {
            assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
            return;
        };
        let compiler = probe_compiler_identity(&path).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let header = dir.path().join("api.hh");
        std::fs::write(&header,"void f(int) = delete;\nvoid f(double);\nstruct X {\n X()=delete;\n void m() = delete;\n private: void p();\n};\ntemplate<class T> requires (sizeof(T)>8) void g(T);\n").unwrap();
        let positive = "#include <api.hh>\nvoid probe(){ f(1.0); }";
        let negative =
            "#include <api.hh>\nvoid probe(X& x) {\n f(1);\n X z;\n x.m();\n x.p();\n g(1);\n}";
        let mut cases = [
            (
                (3, 2),
                (1, 6),
                "call to deleted function 'f'",
                Restriction::Deleted,
            ),
            (
                (4, 4),
                (4, 2),
                "call to deleted constructor of 'X'",
                Restriction::Deleted,
            ),
            (
                (5, 4),
                (5, 7),
                "attempt to use a deleted function",
                Restriction::Deleted,
            ),
            (
                (6, 4),
                (6, 16),
                "'p' is a private member of 'X'",
                Restriction::Private,
            ),
            (
                (7, 2),
                (8, 47),
                "no matching function for call to 'g'",
                Restriction::Constraints,
            ),
        ]
        .map(|(call, declaration, error, restriction)| Rejection {
            call,
            declaration,
            error,
            restriction,
            header: &header,
        });
        let run = |control: &str, cases: &[Rejection<'_>]| {
            check_restrictions(
                &compiler,
                &["-std=c++20".into()],
                dir.path(),
                control,
                negative,
                cases,
            )
        };
        let log = run(positive, &cases).unwrap();
        assert!(!expected_diagnostics(
            &format!("{log}fatal error: missing include\n"),
            &cases
        ));
        assert!(!expected_diagnostics(&log, &cases[..4]));
        assert!(run("bad control", &cases).is_err());
        cases[0].declaration = (2, 6);
        assert!(!expected_diagnostics(&log, &cases));
    }
}
