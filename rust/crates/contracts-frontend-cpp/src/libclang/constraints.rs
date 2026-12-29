//! Type constraints belong to the parameter head. The default argument
//! and the parameter's own name are outside that range.
use super::*;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Constraint {
    RequiresClause {
        tokens: Vec<String>,
    },
    TypeConstraint {
        concepts: Vec<String>,
        tokens: Vec<String>,
    },
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct CXToken {
    int_data: [c_uint; 4],
    ptr_data: *mut c_void,
}

struct Tokens<'a> {
    clang: &'a LibClang,
    tu: CXTranslationUnit,
    data: *mut CXToken,
    count: c_uint,
}

impl Drop for Tokens<'_> {
    fn drop(&mut self) {
        if !self.data.is_null() {
            // SAFETY: The translation unit outlives this token buffer. No
            // tokens or annotations escape the synchronous extraction.
            unsafe { (self.clang.vt.clang_disposeTokens)(self.tu, self.data, self.count) };
        }
    }
}

fn parameter(kind: &str) -> bool {
    matches!(
        kind,
        "TemplateTypeParameter"
            | "NonTypeTemplateParameter"
            | "TemplateTemplateParameter"
            | "ParmDecl"
    )
}

impl LibClang {
    fn file_offset(&self, loc: CXSourceLocation) -> (CXFile, c_uint) {
        let mut file = ptr::null_mut();
        let mut offset = 0;
        unsafe {
            (self.vt.clang_getExpansionLocation)(
                loc,
                &mut file,
                ptr::null_mut(),
                ptr::null_mut(),
                &mut offset,
            )
        };
        (file, offset)
    }

    fn bind_parameters(&self, cursor: CXCursor, prefix: &str, map: &mut HashMap<CXCursor, String>) {
        for (index, child) in self
            .cursor_children(cursor)
            .into_iter()
            .filter(|c| parameter(&self.cursor_kind_spelling(*c)))
            .enumerate()
        {
            let canonical = unsafe { (self.vt.clang_getCanonicalCursor)(child) };
            map.insert(canonical, format!("{prefix}{index}"));
        }
    }

    fn bindings(&self, cursor: CXCursor) -> HashMap<CXCursor, String> {
        let mut map = HashMap::new();
        self.bind_parameters(cursor, "$B", &mut map);
        let mut parent = unsafe { (self.vt.clang_getCursorSemanticParent)(cursor) };
        for depth in 0.. {
            let kind = self.cursor_kind_spelling(parent);
            if matches!(
                kind.as_str(),
                "TranslationUnit" | "InvalidFile" | "NoDeclFound" | "" | "Namespace"
            ) {
                break;
            }
            self.bind_parameters(parent, &format!("$C{depth}."), &mut map);
            let next = unsafe { (self.vt.clang_getCursorSemanticParent)(parent) };
            if next == parent {
                break;
            }
            parent = next;
        }
        map
    }

    pub(super) fn type_constraints(
        &self,
        cursor: CXCursor,
    ) -> Result<Vec<Constraint>, CppFrontendError> {
        let mut out = Vec::new();
        let mut bindings = None;
        let loc = |c| self.file_offset(unsafe { (self.vt.clang_getCursorLocation)(c) });
        for child in self.cursor_children(cursor) {
            if !parameter(&self.cursor_kind_spelling(child)) {
                continue;
            }
            let extent = unsafe { (self.vt.clang_getCursorExtent)(child) };
            let (file, start) = self.file_offset(unsafe { (self.vt.clang_getRangeStart)(extent) });
            let (_, end) = loc(child);
            let mut stack = self.cursor_children(child);
            stack.reverse();
            let mut concepts = Vec::new();
            while let Some(node) = stack.pop() {
                let (owner, offset) = loc(node);
                if owner == file && !(start..=end).contains(&offset) {
                    continue;
                }
                let referenced = unsafe { (self.vt.clang_getCursorReferenced)(node) };
                if self.cursor_kind_spelling(referenced) == "ConceptDecl" {
                    let canonical = unsafe { (self.vt.clang_getCanonicalCursor)(referenced) };
                    let usr = self.cursor_usr(canonical);
                    if usr.is_empty() {
                        return Err(CppFrontendError::Extraction(
                            "unnamed concept constraint".into(),
                        ));
                    }
                    if !concepts.contains(&usr) {
                        concepts.push(usr);
                    }
                }
                stack.extend(self.cursor_children(node).into_iter().rev());
            }
            if concepts.is_empty() {
                continue;
            }
            let map = bindings.get_or_insert_with(|| self.bindings(cursor));
            let tokens = self.head_tokens(child, extent, end, map)?;
            out.push(Constraint::TypeConstraint { concepts, tokens });
        }
        Ok(out)
    }

    fn head_tokens(
        &self,
        child: CXCursor,
        extent: CXSourceRange,
        end: c_uint,
        bindings: &HashMap<CXCursor, String>,
    ) -> Result<Vec<String>, CppFrontendError> {
        let tu = unsafe { (self.vt.clang_Cursor_getTranslationUnit)(child) };
        let mut buffer = Tokens {
            clang: self,
            tu,
            data: ptr::null_mut(),
            count: 0,
        };
        // SAFETY: child and its extent come from this live translation
        // unit. Libclang returns a contiguous array of exactly count tokens.
        unsafe { (self.vt.clang_tokenize)(tu, extent, &mut buffer.data, &mut buffer.count) };
        if buffer.data.is_null() || buffer.count == 0 {
            return Err(CppFrontendError::Extraction(
                "missing type constraint tokens".into(),
            ));
        }
        let mut cursors = vec![
            CXCursor {
                kind: 0,
                xdata: 0,
                data: [ptr::null(); 3]
            };
            buffer.count as usize
        ];
        unsafe {
            (self.vt.clang_annotateTokens)(tu, buffer.data, buffer.count, cursors.as_mut_ptr())
        };
        let tokens = unsafe { std::slice::from_raw_parts(buffer.data, buffer.count as usize) };
        let mut result = Vec::new();
        for (&token, node) in tokens.iter().zip(cursors) {
            let (_, offset) =
                self.file_offset(unsafe { (self.vt.clang_getTokenLocation)(tu, token) });
            if offset >= end {
                continue;
            }
            let reference = unsafe { (self.vt.clang_getCursorReferenced)(node) };
            let canonical = unsafe { (self.vt.clang_getCanonicalCursor)(reference) };
            let text = bindings.get(&canonical).cloned().unwrap_or_else(|| unsafe {
                cx_string_to_rust(&self.vt, (self.vt.clang_getTokenSpelling)(tu, token))
            });
            result.push(text);
        }
        Ok(result)
    }
}
