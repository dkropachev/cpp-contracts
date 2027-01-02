//! Discovery is independent of the implementation inventory. Correlate a
//! macro invocation in the test with a resolved assertion call in its AST.
use super::*;
use crate::native_replay::validate_replay_arguments;
use contracts_schema::read_regular_to_string;

#[derive(Debug, Serialize)]
pub struct TestAssertion {
    pub expansion: MacroOwner,
    pub invocation: String,
    pub callees: BTreeSet<String>,
    pub revision: String,
}

#[derive(Debug, Serialize)]
pub struct TestDiscovery {
    pub source: String,
    pub source_sha256: String,
    pub arguments: Vec<String>,
    pub dependencies_sha256: String,
    pub assertions: Vec<TestAssertion>,
}

impl LibClang {
    // Match the resolved reporting function, including namespace and origin.
    // Disabled assertions, local lookalikes and comments supply no call.
    fn assertion_target(&self, call: CXCursor) -> Option<String> {
        let decl = unsafe { (self.vt.clang_getCursorReferenced)(call) };
        if decl.kind == 0 || !is_function_kind(&self.cursor_kind_spelling(decl)) {
            return None;
        }
        let name = self.cursor_spelling(decl);
        let namespaces: &[&str] = match name.as_str() {
            "__assert_fail" => &[],
            "report_assertion" | "check_frwd" => &["tt_detail", "test_tools", "boost"],
            _ => return None,
        };
        if self.system_namespaces(decl)? != namespaces {
            return None;
        }
        let usr = self.cursor_usr(unsafe { (self.vt.clang_getCanonicalCursor)(decl) });
        (!usr.is_empty()).then_some(usr)
    }

    /// Extract review leads using only the selected test's compilation context.
    /// Never evaluate an assertion or infer that its path is reachable.
    pub fn discover_test_assertions(
        &self,
        entry: &CompileCommandEntry,
        scope: &ScopeFilter,
    ) -> Result<TestDiscovery, CppFrontendError> {
        let invalid = |why: &str| CppFrontendError::Extraction(why.to_owned());
        let source = entry
            .rel_path
            .as_deref()
            .filter(|p| scope.is_rel_in_scope(p) && entry.exclusion_reason.is_none())
            .ok_or_else(|| invalid("expected an in-scope test translation unit"))?;
        let path = strict_contained_path(&scope.source_root, source)?;
        let text = read_regular_to_string(&path)?;
        let source_sha256 = sha256_bytes(text.as_bytes());
        validate_replay_arguments(&entry.cleaned_args)?;
        // Leave dialect, defines and target to the actual test build.
        let mut profile = ProfileSpec::new("test", "", "", vec![]);
        profile.target_triple.clear();
        let (guard, arguments) =
            self.parse_translation_unit(entry, &profile, CX_TU_DETAILED_PREPROCESSING_RECORD)?;
        let tu = guard.tu;
        let mut cache = TuFileCache::default();
        if let Some(d) = self
            .collect_diagnostics(tu, scope, &mut cache)
            .into_iter()
            .find(|d| d.severity >= 3)
        {
            return Err(CppFrontendError::Extraction(format!(
                "{source}: {}",
                d.message
            )));
        }
        let deps = self.collect_dependencies(tu, &entry.file, scope, &mut cache)?;
        if !deps
            .iter()
            .any(|d| d.path == source && d.sha256 == source_sha256)
        {
            return Err(invalid("test source differs from the Clang input"));
        }
        let dependencies_sha256 = canonical_json_sha256(&deps)?;
        let file = CString::new(entry.file.to_string_lossy().as_bytes())
            .map_err(|_| invalid("invalid test path"))?;
        let main = unsafe { (self.vt.clang_getFile)(tu, file.as_ptr()) };
        if main.is_null() {
            return Err(invalid("missing test input in Clang"));
        }
        let here = |loc| self.cx_location(loc, false).filter(|(f, ..)| *f == main);
        let mut macros = BTreeMap::new();
        let mut calls = BTreeMap::<u32, BTreeSet<String>>::new();
        let mut stack =
            self.cursor_children(unsafe { (self.vt.clang_getTranslationUnitCursor)(tu) });
        while let Some(node) = stack.pop() {
            let Some((_, line, column, offset)) =
                here(unsafe { (self.vt.clang_getCursorLocation)(node) })
            else {
                continue;
            };
            let kind = self.cursor_kind_spelling(node);
            if kind == "macro expansion" {
                let extent = unsafe { (self.vt.clang_getCursorExtent)(node) };
                let Some((_, _, _, end_offset)) =
                    here(unsafe { (self.vt.clang_getRangeEnd)(extent) })
                else {
                    continue;
                };
                let expansion = MacroOwner {
                    name: self.cursor_spelling(node),
                    file: source.to_owned(),
                    line,
                    column,
                    begin_offset: offset,
                    end_offset,
                };
                if macros.insert(offset, expansion).is_some() {
                    return Err(invalid("ambiguous test expansion"));
                }
            } else if !is_preprocessing(&kind) {
                if kind == "CallExpr" {
                    if let Some(usr) = self.assertion_target(node) {
                        calls.entry(offset).or_default().insert(usr);
                    }
                }
                stack.extend(self.cursor_children(node));
            }
        }
        let mut assertions = Vec::new();
        for (offset, callees) in calls {
            let Some(expansion) = macros.remove(&offset) else {
                continue;
            };
            let invocation = text
                .get(offset as usize..expansion.end_offset as usize)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| invalid("invalid assertion span"))?
                .to_owned();
            let revision =
                canonical_json_sha256(&(&source_sha256, &expansion, &invocation, &callees))?;
            assertions.push(TestAssertion {
                expansion,
                invocation,
                callees,
                revision,
            });
        }
        if sha256_file(&path)? != source_sha256 {
            return Err(invalid("test changed during discovery"));
        }
        Ok(TestDiscovery {
            source: source.to_owned(),
            source_sha256,
            arguments,
            dependencies_sha256,
            assertions,
        })
    }
}
