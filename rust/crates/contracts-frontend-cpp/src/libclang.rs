//! Native Rust dynamic FFI loader for pinned `libclang.so` (CINDEX 0.64 / Clang 22.1.8)
//! using `libc::dlopen`/`dlsym`/`dladdr` with zero extra FFI crates.
//!
//! Extracts C++ functions, canonical USR/IDs (`clang:<sha256>`), signatures,
//! return/parameter types, qualifiers (`const`, `static`, `virtual`, `pure_virtual`,
//! `noexcept` EST `{1, 4, 9}` vs `{5, 6, 7, 8}`), source locations (`owner`),
//! macro owners, class/record layouts, and diagnostics in parallel via `rayon`.

mod constraints;
use constraints::CXToken;
pub use constraints::Constraint;

use contracts_schema::{canonical_json_sha256, sha256_bytes, sha256_file, strict_contained_path};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::cell::OnceCell;
use std::collections::{hash_map::Entry, BTreeMap, BTreeSet, HashMap, HashSet};
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_longlong, c_uint, c_void};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr;

use crate::compile_commands::{
    compute_unobserved_source_files, CompileCommandEntry, CompileDatabase, ProfileSpec, ScopeFilter,
};
use crate::error::CppFrontendError;

/// Unconditional `noexcept` Clang exception specification types (`DynamicNone=1`,
/// `BasicNoexcept=4`, `NoThrow=9` per Clang 22.1.8 `CXCursor_ExceptionSpecificationKind`).
pub const UNCONDITIONAL_NOEXCEPT_EST: &[i32] = &[1, 4, 9];

/// Conditional, computed, unevaluated, uninstantiated, or unparsed exception
/// specification types (`ComputedNoexcept=5`, `Unevaluated=6`, `Uninstantiated=7`,
/// `Unparsed=8`).
pub const COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST: &[i32] = &[5, 6, 7, 8];

/// Default search paths for `libclang.so` when `LIBCLANG_LIBRARY` is unset.
pub const DEFAULT_LIBCLANG_CANDIDATES: &[&str] = &[
    "/usr/local/lib64/libclang.so",
    "/usr/local/lib/libclang.so",
    "/usr/lib/llvm-22/lib/libclang.so",
    "/usr/lib/llvm-21/lib/libclang.so",
    "/usr/lib/x86_64-linux-gnu/libclang.so",
    "/usr/lib64/libclang.so",
    "libclang.so",
];

// --- Raw CINDEX ABI Structs ---

#[repr(C)]
#[derive(Clone, Copy)]
struct CXString {
    data: *const c_void,
    private_flags: c_uint,
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CXCursor {
    kind: c_uint,
    xdata: c_int,
    data: [*const c_void; 3],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CXType {
    kind: c_uint,
    data: [*const c_void; 2],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CXSourceLocation {
    ptr_data: [*const c_void; 2],
    int_data: c_uint,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CXSourceRange {
    ptr_data: [*const c_void; 2],
    begin_int_data: c_uint,
    end_int_data: c_uint,
}

type CXIndex = *mut c_void;
type CXTranslationUnit = *mut c_void;
type CXFile = *mut c_void;
type CXDiagnostic = *mut c_void;
type CXPrintingPolicy = *mut c_void;

type CXCursorVisitor =
    extern "C" fn(cursor: CXCursor, parent: CXCursor, client_data: *mut c_void) -> c_uint;
type CXInclusionVisitor = extern "C" fn(
    included_file: CXFile,
    inclusion_stack: *const CXSourceLocation,
    include_len: c_uint,
    client_data: *mut c_void,
);

const CX_CHILD_VISIT_CONTINUE: c_uint = 1;
const CX_TU_DETAILED_PREPROCESSING_RECORD: c_uint = 0x01;

// --- Public Extracted Data Types ---

/// Resolved `libclang` shared library identity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LibClangIdentity {
    pub requested_path: String,
    pub resolved_path: Option<String>,
    pub sha256: Option<String>,
    pub clang_version: String,
    pub resource_dir: Option<String>,
}

/// Source location matching `owner` schema in `contracts-sidecar`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceLoc {
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub offset: u32,
}

/// Per-TU cache from `CXFile` pointer (and raw path fallback) to normalized path + scope status.
/// Avoids calling `clang_getFileName` and `std::fs::canonicalize` repeatedly on every AST location.
#[derive(Clone, Debug, PartialEq, Eq)]
struct CachedFilePath {
    rel_posix: Option<String>,
    display_path: String,
    in_scope: bool,
}

#[derive(Default)]
struct TuFileCache {
    by_cx_file: HashMap<usize, Option<CachedFilePath>>,
    by_raw_path: HashMap<String, CachedFilePath>,
    #[cfg(test)]
    canonicalize_calls: usize,
}

impl TuFileCache {
    fn resolve_raw_path(&mut self, raw: &str, scope: &ScopeFilter) -> &CachedFilePath {
        if !self.by_raw_path.contains_key(raw) {
            #[cfg(test)]
            {
                self.canonicalize_calls += 1;
            }
            let rel_posix = scope.relative_posix(Path::new(raw));
            let display_path = rel_posix.clone().unwrap_or_else(|| raw.to_string());
            let in_scope = scope.is_rel_in_scope(&display_path);
            self.by_raw_path.insert(
                raw.to_string(),
                CachedFilePath {
                    rel_posix,
                    display_path,
                    in_scope,
                },
            );
        }
        &self.by_raw_path[raw]
    }

    fn resolve_cx_file(
        &mut self,
        vt: &ClangVtable,
        file: CXFile,
        scope: &ScopeFilter,
    ) -> Option<&CachedFilePath> {
        if file.is_null() {
            return None;
        }
        let key = file as usize;
        if !self.by_cx_file.contains_key(&key) {
            let raw_file = unsafe { cx_string_to_rust(vt, (vt.clang_getFileName)(file)) };
            let entry = if raw_file.is_empty() {
                None
            } else {
                Some(self.resolve_raw_path(&raw_file, scope).clone())
            };
            self.by_cx_file.insert(key, entry);
        }
        self.by_cx_file[&key].as_ref()
    }
}

// Reuse path resolution within the TU via `TuFileCache`. Different spellings can
// still refer to one file, so compare those after normalization.
#[cfg(test)]
fn macro_range(
    start: SourceLoc,
    end: SourceLoc,
    scope: &ScopeFilter,
    cache: &mut TuFileCache,
) -> Option<(SourceLoc, u32)> {
    let same_path = start.file == end.file;
    let start_file = cache.resolve_raw_path(&start.file, scope).display_path.clone();
    let end_offset = end.offset;
    let matches = same_path
        || start_file == cache.resolve_raw_path(&end.file, scope).display_path;
    if matches {
        Some((
            SourceLoc {
                file: start_file,
                ..start
            },
            end_offset,
        ))
    } else {
        None
    }
}

/// Function qualifiers extracted from libclang.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionQualifiers {
    #[serde(rename = "const")]
    pub is_const: bool,
    #[serde(rename = "static")]
    pub is_static: bool,
    #[serde(rename = "virtual", default)]
    pub is_virtual: bool,
    #[serde(rename = "pure_virtual", default)]
    pub is_pure_virtual: bool,
    #[serde(rename = "ref")]
    pub ref_qualifier: String,
    pub exception_specification: i32,
}

impl FunctionQualifiers {
    /// True iff `exception_specification` is in unconditional noexcept EST `{1, 4, 9}`.
    pub fn is_unconditional_noexcept(&self) -> bool {
        UNCONDITIONAL_NOEXCEPT_EST.contains(&self.exception_specification)
    }

    /// True iff `exception_specification` is in computed/unevaluated/uninstantiated/unparsed EST `{5, 6, 7, 8}`.
    pub fn is_computed_or_unevaluated_noexcept(&self) -> bool {
        COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST.contains(&self.exception_specification)
    }
}

/// Extracted C++ function parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionParam {
    pub name: String,
    #[serde(rename = "type")]
    pub cpp_type: String,
    pub canonical_type: String,
}

/// Extracted C++ template parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemplateParam {
    pub kind: String,
    pub name: String,
}

/// Enclosing semantic context entry (namespace/class/template).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContextEntry {
    pub kind: String,
    pub name: String,
    pub usr: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constraints: Vec<Constraint>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anonymous_anchor: Option<SourceLoc>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spelling_anchor: Option<SourceLoc>,
}

/// Macro expansion overlapping a declaration.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroOwner {
    pub name: String,
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub begin_offset: u32,
    pub end_offset: u32,
}

/// Collected in preprocessing order, then queried during this TU's AST walk.
#[derive(Default)]
struct MacroExpansions {
    ranges: Vec<MacroOwner>,
    ordered: OnceCell<bool>,
}

impl MacroExpansions {
    fn owners_at(&self, offset: u32) -> Vec<MacroOwner> {
        // The intersecting ranges form a contiguous slice only if both
        // endpoints are monotone. Nested expansions may violate this.
        if *self.ordered.get_or_init(|| {
            self.ranges.windows(2).all(|w| {
                w[0].begin_offset <= w[1].begin_offset && w[0].end_offset <= w[1].end_offset
            })
        }) {
            let first = self.ranges.partition_point(|m| m.end_offset < offset);
            let tail = &self.ranges[first..];
            let count = tail.partition_point(|m| m.begin_offset <= offset);
            tail[..count].to_vec()
        } else {
            self.ranges
                .iter()
                .filter(|m| m.begin_offset <= offset && offset <= m.end_offset)
                .cloned()
                .collect()
        }
    }
}

/// Extracted concrete template argument.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemplateArgInfo {
    pub index: u32,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cpp_type: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub integral_value: Option<i64>,
}

/// Extracted C++ function inventory entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedFunction {
    pub id: String,
    pub usr: String,
    pub kind: String,
    pub qualified_name: String,
    pub display_name: String,
    pub signature: String,
    pub canonical_signature: String,
    pub result_type: String,
    pub canonical_result_type: String,
    pub parameters: Vec<FunctionParam>,
    pub template_parameters: Vec<TemplateParam>,
    pub template_context: Vec<ContextEntry>,
    pub qualifiers: FunctionQualifiers,
    pub access: String,
    pub classification: String,
    pub owner: SourceLoc,
    pub spelling_location: SourceLoc,
    pub ownership: String,
    pub macro_owners: Vec<MacroOwner>,
    pub translation_units: Vec<String>,
    pub source_fingerprint: String,
    pub dependency_fingerprint: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub template_args: Vec<TemplateArgInfo>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub primary_template_usr: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constraints: Vec<Constraint>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub references: Vec<String>,
}

/// Extracted class/struct/union field layout info.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedField {
    pub name: String,
    #[serde(rename = "type")]
    pub cpp_type: String,
    pub canonical_type: String,
    pub offset_bits: i64,
    pub size_bytes: i64,
    pub align_bytes: i64,
    pub has_default_initializer: bool,
}

/// Extracted C++ base class specifier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedBase {
    #[serde(rename = "type")]
    pub cpp_type: String,
    pub canonical_type: String,
    pub usr: String,
}

/// Extracted C++ record (class/struct/union/template) entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedRecord {
    pub id: String,
    pub usr: String,
    pub kind: String,
    pub cpp: String,
    pub qualified_name: String,
    pub size_bytes: i64,
    pub align_bytes: i64,
    pub bases: Vec<ExtractedBase>,
    pub fields: Vec<ExtractedField>,
    pub owner: SourceLoc,
    pub is_template_specialization: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub primary_template_usr: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub template_args: Vec<TemplateArgInfo>,
}

/// Extracted Clang diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedDiagnostic {
    pub severity: u32,
    pub message: String,
    pub location: Option<SourceLoc>,
}

/// Included file with SHA-256 of Clang's parsed file buffer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncludedFile {
    pub path: String,
    pub sha256: String,
}

/// Lightweight parse-only diagnostic check outcome for a single translation unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TuDiagnosticsResult {
    pub file: String,
    pub diagnostics: Vec<ExtractedDiagnostic>,
}

/// Extraction outcome for a single translation unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TuExtractionResult {
    pub context_id: String,
    pub file: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exclusion_reason: Option<String>,
    pub arguments: Vec<String>,
    pub diagnostics: Vec<ExtractedDiagnostic>,
    pub dependencies: Vec<IncludedFile>,
    pub functions: Vec<ExtractedFunction>,
    pub records: Vec<ExtractedRecord>,
}

/// Complete extraction result for a single profile (`dialect` × `mode`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileInventory {
    pub id: String,
    pub dialect: String,
    pub mode: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    pub translation_units: Vec<TuExtractionResult>,
    pub functions: Vec<ExtractedFunction>,
    pub records: Vec<ExtractedRecord>,
    pub unobserved_source_files: Vec<String>,
    pub error_diagnostic_count: usize,
    pub input_fingerprint: String,
}

// --- Dynamic FFI Table ---

#[allow(non_snake_case)]
struct ClangVtable {
    clang_getCString: unsafe extern "C" fn(CXString) -> *const c_char,
    clang_disposeString: unsafe extern "C" fn(CXString),
    clang_getClangVersion: unsafe extern "C" fn() -> CXString,
    clang_createIndex: unsafe extern "C" fn(c_int, c_int) -> CXIndex,
    clang_disposeIndex: unsafe extern "C" fn(CXIndex),
    clang_parseTranslationUnit2: unsafe extern "C" fn(
        CXIndex,
        *const c_char,
        *const *const c_char,
        c_int,
        *mut c_void,
        c_uint,
        c_uint,
        *mut CXTranslationUnit,
    ) -> c_int,
    clang_disposeTranslationUnit: unsafe extern "C" fn(CXTranslationUnit),
    clang_Cursor_getTranslationUnit: unsafe extern "C" fn(CXCursor) -> CXTranslationUnit,
    clang_tokenize: unsafe extern "C" fn(CXTranslationUnit, CXSourceRange, *mut *mut CXToken, *mut c_uint),
    clang_disposeTokens: unsafe extern "C" fn(CXTranslationUnit, *mut CXToken, c_uint),
    clang_getTokenSpelling: unsafe extern "C" fn(CXTranslationUnit, CXToken) -> CXString,
    clang_getTokenLocation: unsafe extern "C" fn(CXTranslationUnit, CXToken) -> CXSourceLocation,
    clang_annotateTokens: unsafe extern "C" fn(CXTranslationUnit, *mut CXToken, c_uint, *mut CXCursor),
    clang_getTranslationUnitCursor: unsafe extern "C" fn(CXTranslationUnit) -> CXCursor,
    clang_visitChildren: unsafe extern "C" fn(CXCursor, CXCursorVisitor, *mut c_void) -> c_uint,
    clang_getCursorKindSpelling: unsafe extern "C" fn(c_uint) -> CXString,
    clang_getCursorSpelling: unsafe extern "C" fn(CXCursor) -> CXString,
    clang_getCursorDisplayName: unsafe extern "C" fn(CXCursor) -> CXString,
    clang_getCursorUSR: unsafe extern "C" fn(CXCursor) -> CXString,
    clang_getCanonicalCursor: unsafe extern "C" fn(CXCursor) -> CXCursor,
    clang_getCursorSemanticParent: unsafe extern "C" fn(CXCursor) -> CXCursor,
    clang_getCursorReferenced: unsafe extern "C" fn(CXCursor) -> CXCursor,
    clang_getNumOverloadedDecls: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_getOverloadedDecl: unsafe extern "C" fn(CXCursor, c_uint) -> CXCursor,
    clang_getCursorLinkage: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_getSpecializedCursorTemplate: unsafe extern "C" fn(CXCursor) -> CXCursor,
    clang_isCursorDefinition: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isDefaulted: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isDeleted: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isStatic: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isConst: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isVirtual: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_CXXMethod_isPureVirtual: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_getCXXAccessSpecifier: unsafe extern "C" fn(CXCursor) -> c_uint,
    clang_getCursorExceptionSpecificationType: unsafe extern "C" fn(CXCursor) -> c_int,
    clang_getCursorType: unsafe extern "C" fn(CXCursor) -> CXType,
    clang_getCursorResultType: unsafe extern "C" fn(CXCursor) -> CXType,
    clang_getCanonicalType: unsafe extern "C" fn(CXType) -> CXType,
    clang_getTypeSpelling: unsafe extern "C" fn(CXType) -> CXString,
    clang_getTypeDeclaration: unsafe extern "C" fn(CXType) -> CXCursor,
    clang_Type_getCXXRefQualifier: unsafe extern "C" fn(CXType) -> c_uint,
    clang_Type_getSizeOf: unsafe extern "C" fn(CXType) -> c_longlong,
    clang_Type_getAlignOf: unsafe extern "C" fn(CXType) -> c_longlong,
    clang_Cursor_getOffsetOfField: unsafe extern "C" fn(CXCursor) -> c_longlong,
    clang_Cursor_getNumTemplateArguments: unsafe extern "C" fn(CXCursor) -> c_int,
    clang_Cursor_getTemplateArgumentKind: unsafe extern "C" fn(CXCursor, c_uint) -> c_int,
    clang_Cursor_getTemplateArgumentType: unsafe extern "C" fn(CXCursor, c_uint) -> CXType,
    clang_Cursor_getTemplateArgumentValue: unsafe extern "C" fn(CXCursor, c_uint) -> c_longlong,
    clang_getCursorLocation: unsafe extern "C" fn(CXCursor) -> CXSourceLocation,
    clang_getCursorExtent: unsafe extern "C" fn(CXCursor) -> CXSourceRange,
    clang_getRangeStart: unsafe extern "C" fn(CXSourceRange) -> CXSourceLocation,
    clang_getRangeEnd: unsafe extern "C" fn(CXSourceRange) -> CXSourceLocation,
    clang_getSpellingLocation: unsafe extern "C" fn(
        CXSourceLocation,
        *mut CXFile,
        *mut c_uint,
        *mut c_uint,
        *mut c_uint,
    ),
    clang_getExpansionLocation: unsafe extern "C" fn(
        CXSourceLocation,
        *mut CXFile,
        *mut c_uint,
        *mut c_uint,
        *mut c_uint,
    ),
    clang_Location_isInSystemHeader: unsafe extern "C" fn(CXSourceLocation) -> c_int,
    clang_getFileName: unsafe extern "C" fn(CXFile) -> CXString,
    clang_getFile: unsafe extern "C" fn(CXTranslationUnit, *const c_char) -> CXFile,
    clang_getFileContents:
        unsafe extern "C" fn(CXTranslationUnit, CXFile, *mut libc::size_t) -> *const c_char,
    clang_getInclusions: unsafe extern "C" fn(CXTranslationUnit, CXInclusionVisitor, *mut c_void),
    clang_getNumDiagnostics: unsafe extern "C" fn(CXTranslationUnit) -> c_uint,
    clang_getDiagnostic: unsafe extern "C" fn(CXTranslationUnit, c_uint) -> CXDiagnostic,
    clang_getDiagnosticSeverity: unsafe extern "C" fn(CXDiagnostic) -> c_uint,
    clang_getDiagnosticSpelling: unsafe extern "C" fn(CXDiagnostic) -> CXString,
    clang_getDiagnosticLocation: unsafe extern "C" fn(CXDiagnostic) -> CXSourceLocation,
    clang_disposeDiagnostic: unsafe extern "C" fn(CXDiagnostic),
    clang_getCursorPrintingPolicy: unsafe extern "C" fn(CXCursor) -> CXPrintingPolicy,
    clang_PrintingPolicy_setProperty: unsafe extern "C" fn(CXPrintingPolicy, c_uint, c_uint),
    clang_PrintingPolicy_dispose: unsafe extern "C" fn(CXPrintingPolicy),
    clang_getCursorPrettyPrinted: unsafe extern "C" fn(CXCursor, CXPrintingPolicy) -> CXString,
}

/// Thread-safe dynamically loaded `libclang` handle.
pub struct LibClang {
    handle: *mut c_void,
    vt: ClangVtable,
    identity: LibClangIdentity,
}

// SAFETY: The `dlopen` handle and resolved C function pointers are immutable after
// construction. Every TU parse allocates and disposes its own `CXIndex` and
// `CXTranslationUnit` on the calling thread, never sharing mutable CINDEX state
// across threads.
unsafe impl Send for LibClang {}
unsafe impl Sync for LibClang {}

impl Drop for LibClang {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe {
                libc::dlclose(self.handle);
            }
            self.handle = ptr::null_mut();
        }
    }
}

unsafe fn load_sym<T>(handle: *mut c_void, name: &str) -> Result<T, CppFrontendError> {
    let c_name = CString::new(name).map_err(|_| CppFrontendError::LibClangSymbol {
        symbol: name.to_string(),
        reason: "symbol name contains NUL".to_string(),
    })?;
    let ptr = libc::dlsym(handle, c_name.as_ptr());
    if ptr.is_null() {
        let err = libc::dlerror();
        let reason = if err.is_null() {
            "dlsym returned NULL".to_string()
        } else {
            CStr::from_ptr(err).to_string_lossy().into_owned()
        };
        return Err(CppFrontendError::LibClangSymbol {
            symbol: name.to_string(),
            reason,
        });
    }
    Ok(std::mem::transmute_copy(&ptr))
}

fn detect_clang_resource_dir() -> Option<String> {
    if let Ok(val) = std::env::var("CPP_CONTRACTS_CLANG_RESOURCE_DIR") {
        if !val.trim().is_empty() && Path::new(&val).is_dir() {
            return Some(val);
        }
    }
    for bin in ["/usr/local/bin/clang++", "clang++"] {
        if let Ok(out) = Command::new(bin).arg("-print-resource-dir").output() {
            if out.status.success() {
                let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
                if !s.is_empty() && Path::new(&s).is_dir() {
                    return Some(s);
                }
            }
        }
    }
    None
}

impl LibClang {
    /// Discover the candidate `libclang.so` path without loading it.
    pub fn find_library_path(explicit: Option<&Path>) -> Option<PathBuf> {
        if let Some(p) = explicit {
            return Some(p.to_path_buf());
        }
        if let Ok(env_path) = std::env::var("LIBCLANG_LIBRARY") {
            if !env_path.trim().is_empty() {
                return Some(PathBuf::from(env_path));
            }
        }
        for cand in DEFAULT_LIBCLANG_CANDIDATES {
            let p = Path::new(cand);
            if p.exists() {
                return Some(p.to_path_buf());
            }
        }
        None
    }

    /// Dynamically load `libclang.so`, bind all required CINDEX symbols, and compute
    /// its `dladdr` + SHA-256 identity receipt.
    pub fn load(explicit: Option<&Path>) -> Result<Self, CppFrontendError> {
        let candidate = Self::find_library_path(explicit).ok_or_else(|| {
            CppFrontendError::LibClangUnavailable(
                "libclang.so not found; set LIBCLANG_LIBRARY or pass --libclang".to_string(),
            )
        })?;
        let requested_str = candidate.to_string_lossy().into_owned();
        let c_path = CString::new(requested_str.as_str()).map_err(|_| {
            CppFrontendError::LibClangUnavailable("libclang path contains NUL byte".to_string())
        })?;

        let handle = unsafe { libc::dlopen(c_path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if handle.is_null() {
            let err = unsafe { libc::dlerror() };
            let msg = if err.is_null() {
                "dlopen failed".to_string()
            } else {
                unsafe { CStr::from_ptr(err) }
                    .to_string_lossy()
                    .into_owned()
            };
            return Err(CppFrontendError::LibClangUnavailable(format!(
                "failed to load `{requested_str}`: {msg}"
            )));
        }

        let vt_res = unsafe {
            Ok::<ClangVtable, CppFrontendError>(ClangVtable {
                clang_getCString: load_sym(handle, "clang_getCString")?,
                clang_disposeString: load_sym(handle, "clang_disposeString")?,
                clang_getClangVersion: load_sym(handle, "clang_getClangVersion")?,
                clang_createIndex: load_sym(handle, "clang_createIndex")?,
                clang_disposeIndex: load_sym(handle, "clang_disposeIndex")?,
                clang_parseTranslationUnit2: load_sym(handle, "clang_parseTranslationUnit2")?,
                clang_disposeTranslationUnit: load_sym(handle, "clang_disposeTranslationUnit")?,
                clang_Cursor_getTranslationUnit: load_sym(handle, "clang_Cursor_getTranslationUnit")?,
                clang_tokenize: load_sym(handle, "clang_tokenize")?,
                clang_disposeTokens: load_sym(handle, "clang_disposeTokens")?,
                clang_getTokenSpelling: load_sym(handle, "clang_getTokenSpelling")?,
                clang_getTokenLocation: load_sym(handle, "clang_getTokenLocation")?,
                clang_annotateTokens: load_sym(handle, "clang_annotateTokens")?,
                clang_getTranslationUnitCursor: load_sym(handle, "clang_getTranslationUnitCursor")?,
                clang_visitChildren: load_sym(handle, "clang_visitChildren")?,
                clang_getCursorKindSpelling: load_sym(handle, "clang_getCursorKindSpelling")?,
                clang_getCursorSpelling: load_sym(handle, "clang_getCursorSpelling")?,
                clang_getCursorDisplayName: load_sym(handle, "clang_getCursorDisplayName")?,
                clang_getCursorUSR: load_sym(handle, "clang_getCursorUSR")?,
                clang_getCanonicalCursor: load_sym(handle, "clang_getCanonicalCursor")?,
                clang_getCursorSemanticParent: load_sym(handle, "clang_getCursorSemanticParent")?,
                clang_getCursorReferenced: load_sym(handle, "clang_getCursorReferenced")?,
                clang_getNumOverloadedDecls: load_sym(handle, "clang_getNumOverloadedDecls")?,
                clang_getOverloadedDecl: load_sym(handle, "clang_getOverloadedDecl")?,
                clang_getCursorLinkage: load_sym(handle, "clang_getCursorLinkage")?,
                clang_getSpecializedCursorTemplate: load_sym(
                    handle,
                    "clang_getSpecializedCursorTemplate",
                )?,
                clang_isCursorDefinition: load_sym(handle, "clang_isCursorDefinition")?,
                clang_CXXMethod_isDefaulted: load_sym(handle, "clang_CXXMethod_isDefaulted")?,
                clang_CXXMethod_isDeleted: load_sym(handle, "clang_CXXMethod_isDeleted")?,
                clang_CXXMethod_isStatic: load_sym(handle, "clang_CXXMethod_isStatic")?,
                clang_CXXMethod_isConst: load_sym(handle, "clang_CXXMethod_isConst")?,
                clang_CXXMethod_isVirtual: load_sym(handle, "clang_CXXMethod_isVirtual")?,
                clang_CXXMethod_isPureVirtual: load_sym(handle, "clang_CXXMethod_isPureVirtual")?,
                clang_getCXXAccessSpecifier: load_sym(handle, "clang_getCXXAccessSpecifier")?,
                clang_getCursorExceptionSpecificationType: load_sym(
                    handle,
                    "clang_getCursorExceptionSpecificationType",
                )?,
                clang_getCursorType: load_sym(handle, "clang_getCursorType")?,
                clang_getCursorResultType: load_sym(handle, "clang_getCursorResultType")?,
                clang_getCanonicalType: load_sym(handle, "clang_getCanonicalType")?,
                clang_getTypeSpelling: load_sym(handle, "clang_getTypeSpelling")?,
                clang_getTypeDeclaration: load_sym(handle, "clang_getTypeDeclaration")?,
                clang_Type_getCXXRefQualifier: load_sym(handle, "clang_Type_getCXXRefQualifier")?,
                clang_Type_getSizeOf: load_sym(handle, "clang_Type_getSizeOf")?,
                clang_Type_getAlignOf: load_sym(handle, "clang_Type_getAlignOf")?,
                clang_Cursor_getOffsetOfField: load_sym(handle, "clang_Cursor_getOffsetOfField")?,
                clang_Cursor_getNumTemplateArguments: load_sym(
                    handle,
                    "clang_Cursor_getNumTemplateArguments",
                )?,
                clang_Cursor_getTemplateArgumentKind: load_sym(
                    handle,
                    "clang_Cursor_getTemplateArgumentKind",
                )?,
                clang_Cursor_getTemplateArgumentType: load_sym(
                    handle,
                    "clang_Cursor_getTemplateArgumentType",
                )?,
                clang_Cursor_getTemplateArgumentValue: load_sym(
                    handle,
                    "clang_Cursor_getTemplateArgumentValue",
                )?,
                clang_getCursorLocation: load_sym(handle, "clang_getCursorLocation")?,
                clang_getCursorExtent: load_sym(handle, "clang_getCursorExtent")?,
                clang_getRangeStart: load_sym(handle, "clang_getRangeStart")?,
                clang_getRangeEnd: load_sym(handle, "clang_getRangeEnd")?,
                clang_getSpellingLocation: load_sym(handle, "clang_getSpellingLocation")?,
                clang_getExpansionLocation: load_sym(handle, "clang_getExpansionLocation")?,
                clang_Location_isInSystemHeader: load_sym(
                    handle,
                    "clang_Location_isInSystemHeader",
                )?,
                clang_getFileName: load_sym(handle, "clang_getFileName")?,
                clang_getFile: load_sym(handle, "clang_getFile")?,
                clang_getFileContents: load_sym(handle, "clang_getFileContents")?,
                clang_getInclusions: load_sym(handle, "clang_getInclusions")?,
                clang_getNumDiagnostics: load_sym(handle, "clang_getNumDiagnostics")?,
                clang_getDiagnostic: load_sym(handle, "clang_getDiagnostic")?,
                clang_getDiagnosticSeverity: load_sym(handle, "clang_getDiagnosticSeverity")?,
                clang_getDiagnosticSpelling: load_sym(handle, "clang_getDiagnosticSpelling")?,
                clang_getDiagnosticLocation: load_sym(handle, "clang_getDiagnosticLocation")?,
                clang_disposeDiagnostic: load_sym(handle, "clang_disposeDiagnostic")?,
                clang_getCursorPrintingPolicy: load_sym(handle, "clang_getCursorPrintingPolicy")?,
                clang_PrintingPolicy_setProperty: load_sym(
                    handle,
                    "clang_PrintingPolicy_setProperty",
                )?,
                clang_PrintingPolicy_dispose: load_sym(handle, "clang_PrintingPolicy_dispose")?,
                clang_getCursorPrettyPrinted: load_sym(handle, "clang_getCursorPrettyPrinted")?,
            })
        };

        let vt = match vt_res {
            Ok(vt) => vt,
            Err(e) => {
                unsafe {
                    libc::dlclose(handle);
                }
                return Err(e);
            }
        };

        let clang_version = unsafe {
            let s = (vt.clang_getClangVersion)();
            cx_string_to_rust(&vt, s)
        };

        // Resolve actual DSO path via dladdr and hash canonical regular file.
        let mut resolved_path = None;
        let mut sha256 = None;
        unsafe {
            let mut info: libc::Dl_info = std::mem::zeroed();
            let sym_ptr = vt.clang_getClangVersion as *const c_void;
            if libc::dladdr(sym_ptr, &mut info) != 0 && !info.dli_fname.is_null() {
                let raw_path = CStr::from_ptr(info.dli_fname)
                    .to_string_lossy()
                    .into_owned();
                let canonical = std::fs::canonicalize(&raw_path)
                    .unwrap_or_else(|_| PathBuf::from(&raw_path));
                if let Ok(digest) = sha256_file(&canonical) {
                    sha256 = Some(digest);
                }
                resolved_path = Some(canonical.to_string_lossy().into_owned());
            }
        }

        let resource_dir = detect_clang_resource_dir();

        Ok(Self {
            handle,
            vt,
            identity: LibClangIdentity {
                requested_path: requested_str,
                resolved_path,
                sha256,
                clang_version,
                resource_dir,
            },
        })
    }

    /// Return the resolved `libclang` identity receipt (version, path, SHA-256, resource dir).
    pub fn identity(&self) -> &LibClangIdentity {
        &self.identity
    }

    /// Parse a single translation unit and collect diagnostics without building
    /// a declaration/record inventory, macro map, or hashing included file buffers.
    /// Enforces fail-closed symlink/containment checks on in-scope included files.
    pub fn check_translation_unit_diagnostics(
        &self,
        entry: &CompileCommandEntry,
        profile: &ProfileSpec,
        scope: &ScopeFilter,
    ) -> Result<TuDiagnosticsResult, CppFrontendError> {
        let rel_display = entry
            .rel_path
            .clone()
            .unwrap_or_else(|| entry.file.to_string_lossy().into_owned());

        if entry.exclusion_reason.is_some() {
            return Ok(TuDiagnosticsResult {
                file: rel_display,
                diagnostics: Vec::new(),
            });
        }

        let args = entry.arguments_for_profile(profile, self.identity.resource_dir.as_deref());
        let c_file = CString::new(entry.file.to_string_lossy().as_bytes()).map_err(|_| {
            CppFrontendError::Extraction("source path contains NUL byte".to_string())
        })?;
        let c_args: Vec<CString> = args
            .iter()
            .map(|a| {
                CString::new(a.as_bytes()).map_err(|_| {
                    CppFrontendError::Extraction("compiler argument contains NUL byte".to_string())
                })
            })
            .collect::<Result<_, _>>()?;
        let c_arg_ptrs: Vec<*const c_char> = c_args.iter().map(|s| s.as_ptr()).collect();

        let index = unsafe { (self.vt.clang_createIndex)(0, 0) };
        if index.is_null() {
            return Err(CppFrontendError::Extraction(
                "libclang clang_createIndex returned NULL".to_string(),
            ));
        }

        let mut tu: CXTranslationUnit = ptr::null_mut();
        let err_code = unsafe {
            (self.vt.clang_parseTranslationUnit2)(
                index,
                c_file.as_ptr(),
                c_arg_ptrs.as_ptr(),
                c_arg_ptrs.len() as c_int,
                ptr::null_mut(),
                0,
                0,
                &mut tu,
            )
        };

        struct TuGuard<'a> {
            vt: &'a ClangVtable,
            index: CXIndex,
            tu: CXTranslationUnit,
        }
        impl Drop for TuGuard<'_> {
            fn drop(&mut self) {
                unsafe {
                    if !self.tu.is_null() {
                        (self.vt.clang_disposeTranslationUnit)(self.tu);
                    }
                    if !self.index.is_null() {
                        (self.vt.clang_disposeIndex)(self.index);
                    }
                }
            }
        }
        let _guard = TuGuard {
            vt: &self.vt,
            index,
            tu,
        };

        if err_code != 0 || tu.is_null() {
            return Err(CppFrontendError::LibClangParse {
                file: entry.file.clone(),
                code: err_code,
                message: "clang_parseTranslationUnit2 failed".to_string(),
            });
        }

        let mut file_cache = TuFileCache::default();
        let diagnostics = self.collect_diagnostics(tu, scope, &mut file_cache);
        self.verify_in_scope_inclusions(tu, &entry.file, scope, &mut file_cache)?;

        Ok(TuDiagnosticsResult {
            file: rel_display,
            diagnostics,
        })
    }

    /// Parse and extract a single translation unit in isolation (allocating and disposing
    /// its own `CXIndex` and `CXTranslationUnit`).
    pub fn extract_translation_unit(
        &self,
        entry: &CompileCommandEntry,
        profile: &ProfileSpec,
        scope: &ScopeFilter,
    ) -> Result<TuExtractionResult, CppFrontendError> {
        self.extract_with_selected_headers(entry, profile, scope, &BTreeSet::new())
    }

    /// Clang propagates system status to a project header included from a
    /// system header. A second lookup can request the exact file that owns
    /// an already selected declaration. Normal inventory scope is unchanged.
    pub(crate) fn extract_with_selected_headers(
        &self,
        entry: &CompileCommandEntry,
        profile: &ProfileSpec,
        scope: &ScopeFilter,
        selected: &BTreeSet<&str>,
    ) -> Result<TuExtractionResult, CppFrontendError> {
        let (result, _) = self.extract_with_selected_headers_and_exchange(
            entry,
            profile,
            scope,
            selected,
            &BTreeSet::new(),
        )?;
        Ok(result)
    }

    /// Like `extract_with_selected_headers`, additionally verifying whether
    /// `exchange` call sites inside `exchange_targets` resolve to system-header
    /// `::std::exchange` (rejecting shadowed/user-defined `exchange` templates).
    #[allow(clippy::type_complexity)]
    pub(crate) fn extract_with_selected_headers_and_exchange(
        &self,
        entry: &CompileCommandEntry,
        profile: &ProfileSpec,
        scope: &ScopeFilter,
        selected: &BTreeSet<&str>,
        exchange_targets: &BTreeSet<String>,
    ) -> Result<(TuExtractionResult, BTreeMap<String, BTreeSet<(String, u64)>>), CppFrontendError>
    {
        let rel_display = entry
            .rel_path
            .clone()
            .unwrap_or_else(|| entry.file.to_string_lossy().into_owned());

        if let Some(ref reason) = entry.exclusion_reason {
            return Ok((
                TuExtractionResult {
                    context_id: entry.context_id.clone(),
                    file: rel_display,
                    status: "excluded".to_string(),
                    exclusion_reason: Some(reason.clone()),
                    arguments: Vec::new(),
                    diagnostics: Vec::new(),
                    dependencies: Vec::new(),
                    functions: Vec::new(),
                    records: Vec::new(),
                },
                BTreeMap::new(),
            ));
        }

        let args = entry.arguments_for_profile(profile, self.identity.resource_dir.as_deref());
        let c_file = CString::new(entry.file.to_string_lossy().as_bytes()).map_err(|_| {
            CppFrontendError::Extraction("source path contains NUL byte".to_string())
        })?;
        let c_args: Vec<CString> = args
            .iter()
            .map(|a| {
                CString::new(a.as_bytes()).map_err(|_| {
                    CppFrontendError::Extraction("compiler argument contains NUL byte".to_string())
                })
            })
            .collect::<Result<_, _>>()?;
        let c_arg_ptrs: Vec<*const c_char> = c_args.iter().map(|s| s.as_ptr()).collect();

        let index = unsafe { (self.vt.clang_createIndex)(0, 0) };
        if index.is_null() {
            return Err(CppFrontendError::Extraction(
                "libclang clang_createIndex returned NULL".to_string(),
            ));
        }

        let mut tu: CXTranslationUnit = ptr::null_mut();
        let err_code = unsafe {
            (self.vt.clang_parseTranslationUnit2)(
                index,
                c_file.as_ptr(),
                c_arg_ptrs.as_ptr(),
                c_arg_ptrs.len() as c_int,
                ptr::null_mut(),
                0,
                CX_TU_DETAILED_PREPROCESSING_RECORD,
                &mut tu,
            )
        };

        struct TuGuard<'a> {
            vt: &'a ClangVtable,
            index: CXIndex,
            tu: CXTranslationUnit,
        }
        impl Drop for TuGuard<'_> {
            fn drop(&mut self) {
                unsafe {
                    if !self.tu.is_null() {
                        (self.vt.clang_disposeTranslationUnit)(self.tu);
                    }
                    if !self.index.is_null() {
                        (self.vt.clang_disposeIndex)(self.index);
                    }
                }
            }
        }
        let _guard = TuGuard {
            vt: &self.vt,
            index,
            tu,
        };

        if err_code != 0 || tu.is_null() {
            return Err(CppFrontendError::LibClangParse {
                file: entry.file.clone(),
                code: err_code,
                message: "clang_parseTranslationUnit2 failed".to_string(),
            });
        }

        let mut file_cache = TuFileCache::default();

        // 1. Collect diagnostics.
        let diagnostics = self.collect_diagnostics(tu, scope, &mut file_cache);
        let has_errors = diagnostics.iter().any(|d| d.severity >= 3);

        // 2. Collect included files + parsed buffer SHA-256 digests (fail closed on symlinked/unreadable in-scope deps).
        let dependencies = self.collect_dependencies(tu, &entry.file, scope, &mut file_cache)?;
        let dep_hashes: BTreeMap<String, String> = dependencies
            .iter()
            .map(|d| (d.path.clone(), d.sha256.clone()))
            .collect();
        let dep_fingerprint = canonical_json_sha256(&dependencies)?;

        if has_errors {
            return Ok((
                TuExtractionResult {
                    context_id: entry.context_id.clone(),
                    file: rel_display,
                    status: "error".to_string(),
                    exclusion_reason: None,
                    arguments: args,
                    diagnostics,
                    dependencies,
                    functions: Vec::new(),
                    records: Vec::new(),
                },
                BTreeMap::new(),
            ));
        }

        // 3. Collect macro expansions per file for macro-owner provenance.
        let root_cursor = unsafe { (self.vt.clang_getTranslationUnitCursor)(tu) };
        let top_children = self.cursor_children(root_cursor);
        let mut macros_by_file: BTreeMap<String, MacroExpansions> = BTreeMap::new();
        for &child in &top_children {
            if self.cursor_kind_spelling(child) == "macro expansion" {
                let extent = unsafe { (self.vt.clang_getCursorExtent)(child) };
                let Some((start_file, start_line, start_col, start_offset)) = self.cx_location(
                    unsafe { (self.vt.clang_getRangeStart)(extent) },
                    false,
                ) else {
                    continue;
                };
                let Some((end_file, _, _, end_offset)) = self.cx_location(
                    unsafe { (self.vt.clang_getRangeEnd)(extent) },
                    false,
                ) else {
                    continue;
                };
                let Some(start_norm) = file_cache
                    .resolve_cx_file(&self.vt, start_file, scope)
                    .map(|c| c.display_path.clone())
                else {
                    continue;
                };
                let same_file = start_file == end_file
                    || file_cache
                        .resolve_cx_file(&self.vt, end_file, scope)
                        .is_some_and(|c| c.display_path == start_norm);
                if same_file {
                    macros_by_file
                        .entry(start_norm.clone())
                        .or_default()
                        .ranges
                        .push(MacroOwner {
                            name: self.cursor_spelling(child),
                            file: start_norm,
                            line: start_line,
                            column: start_col,
                            begin_offset: start_offset,
                            end_offset,
                        });
                }
            }
        }

        // 4. Walk AST cleanly, extracting in-scope functions, lambdas, and records.
        let mut functions_map: BTreeMap<String, ExtractedFunction> = BTreeMap::new();
        let mut records_map: BTreeMap<String, ExtractedRecord> = BTreeMap::new();
        let mut canonical_identities: BTreeMap<String, CXCursor> = BTreeMap::new();
        let mut verified_exchange: BTreeMap<String, BTreeSet<(String, u64)>> = BTreeMap::new();
        let mut walk = WalkState {
            file_cache,
            ..WalkState::default()
        };

        for &child in &top_children {
            let kind = self.cursor_kind_spelling(child);
            if is_preprocessing(&kind) {
                continue;
            }
            self.walk_cursor(
                child,
                &kind,
                scope,
                selected,
                &entry.context_id,
                &macros_by_file,
                &dep_hashes,
                &dep_fingerprint,
                &mut walk,
                &mut canonical_identities,
                exchange_targets,
                &mut verified_exchange,
                &mut functions_map,
                &mut records_map,
                false,
            )?;
        }

        Ok((
            TuExtractionResult {
                context_id: entry.context_id.clone(),
                file: rel_display,
                status: "parsed".to_string(),
                exclusion_reason: None,
                arguments: args,
                diagnostics,
                dependencies,
                functions: functions_map.into_values().collect(),
                records: records_map.into_values().collect(),
            },
            verified_exchange,
        ))
    }

    /// Extract all translation units for a single profile in parallel via `rayon`,
    /// merge deterministically in sorted ID order, fail closed on Clang errors or
    /// identity conflicts, and compute `unobserved_source_files`.
    pub fn extract_profile_parallel(
        &self,
        db: &CompileDatabase,
        profile: &ProfileSpec,
        scope: &ScopeFilter,
        jobs: usize,
        include_header_probes: bool,
    ) -> Result<ProfileInventory, CppFrontendError> {
        let selected: Vec<&CompileCommandEntry> = db
            .entries
            .iter()
            .filter(|e| include_header_probes || !e.is_header_probe)
            .collect();

        let run_parallel = || -> Vec<Result<TuExtractionResult, CppFrontendError>> {
            selected
                .par_iter()
                .map(|entry| self.extract_translation_unit(entry, profile, scope))
                .collect()
        };

        let tu_results: Vec<TuExtractionResult> = if jobs > 0 {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(jobs)
                .build()
                .map_err(|e| {
                    CppFrontendError::Extraction(format!("failed to create rayon pool: {e}"))
                })?;
            pool.install(run_parallel)
                .into_iter()
                .collect::<Result<Vec<_>, _>>()?
        } else {
            run_parallel().into_iter().collect::<Result<Vec<_>, _>>()?
        };

        let mut error_diagnostic_count = 0usize;
        let mut parsed_count = 0usize;
        let mut observed_paths: BTreeSet<String> = BTreeSet::new();
        let mut merged_functions: BTreeMap<String, ExtractedFunction> = BTreeMap::new();
        let mut merged_records: BTreeMap<String, ExtractedRecord> = BTreeMap::new();

        for tu in &tu_results {
            let errs = tu.diagnostics.iter().filter(|d| d.severity >= 3).count();
            error_diagnostic_count += errs;
            if tu.status == "parsed" {
                parsed_count += 1;
                if scope.is_rel_in_scope(&tu.file) {
                    observed_paths.insert(tu.file.clone());
                }
                for dep in &tu.dependencies {
                    if scope.is_rel_in_scope(&dep.path) {
                        observed_paths.insert(dep.path.clone());
                    }
                }
            }
        }

        let unobserved_source_files = compute_unobserved_source_files(scope, &observed_paths)?;

        if error_diagnostic_count > 0 {
            let input_fingerprint = canonical_json_sha256(&(
                &profile.id,
                &self.identity,
                &db.sha256,
                &tu_results.len(),
            ))?;
            return Ok(ProfileInventory {
                id: profile.id.clone(),
                dialect: profile.dialect.clone(),
                mode: profile.mode.clone(),
                status: "unsupported".to_string(),
                reason: Some(format!(
                    "Clang reported {error_diagnostic_count} error/fatal diagnostic(s); exposing zero partial functions"
                )),
                translation_units: tu_results,
                functions: Vec::new(),
                records: Vec::new(),
                unobserved_source_files,
                error_diagnostic_count,
                input_fingerprint,
            });
        }

        if parsed_count == 0 {
            let input_fingerprint = canonical_json_sha256(&(
                &profile.id,
                &self.identity,
                &db.sha256,
                &tu_results.len(),
            ))?;
            return Ok(ProfileInventory {
                id: profile.id.clone(),
                dialect: profile.dialect.clone(),
                mode: profile.mode.clone(),
                status: "unexamined".to_string(),
                reason: Some("no in-scope translation units parsed".to_string()),
                translation_units: tu_results,
                functions: Vec::new(),
                records: Vec::new(),
                unobserved_source_files,
                error_diagnostic_count: 0,
                input_fingerprint,
            });
        }

        for tu in &tu_results {
            if tu.status != "parsed" {
                continue;
            }
            for func in &tu.functions {
                merge_function(&mut merged_functions, func, ContextMerge::Sorted)?;
            }
            for rec in &tu.records {
                merged_records
                    .entry(rec.id.clone())
                    .or_insert_with(|| rec.clone());
            }
        }

        let functions: Vec<ExtractedFunction> = merged_functions.into_values().collect();
        let records: Vec<ExtractedRecord> = merged_records.into_values().collect();
        let input_fingerprint = canonical_json_sha256(&(
            &profile,
            &self.identity,
            &db.sha256,
            &tu_results
                .iter()
                .map(|t| (&t.context_id, &t.status, &t.dependencies))
                .collect::<Vec<_>>(),
        ))?;

        Ok(ProfileInventory {
            id: profile.id.clone(),
            dialect: profile.dialect.clone(),
            mode: profile.mode.clone(),
            status: "inventoried".to_string(),
            reason: None,
            translation_units: tu_results,
            functions,
            records,
            unobserved_source_files,
            error_diagnostic_count: 0,
            input_fingerprint,
        })
    }

    // --- Internal libclang Helpers ---

    fn cursor_spelling(&self, cursor: CXCursor) -> String {
        unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getCursorSpelling)(cursor)) }
    }

    fn cursor_display_name(&self, cursor: CXCursor) -> String {
        unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getCursorDisplayName)(cursor)) }
    }

    fn cursor_usr(&self, cursor: CXCursor) -> String {
        unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getCursorUSR)(cursor)) }
    }

    fn cursor_kind_spelling(&self, cursor: CXCursor) -> String {
        unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getCursorKindSpelling)(cursor.kind)) }
    }

    fn type_spelling(&self, ty: CXType) -> String {
        unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getTypeSpelling)(ty)) }
    }

    fn cursor_pretty_printed(&self, cursor: CXCursor) -> String {
        unsafe {
            let policy = (self.vt.clang_getCursorPrintingPolicy)(cursor);
            if policy.is_null() {
                return String::new();
            }
            (self.vt.clang_PrintingPolicy_setProperty)(policy, 6, 1); // SuppressInitializers
            (self.vt.clang_PrintingPolicy_setProperty)(policy, 17, 1); // TerseOutput
            let s = cx_string_to_rust(
                &self.vt,
                (self.vt.clang_getCursorPrettyPrinted)(cursor, policy),
            );
            (self.vt.clang_PrintingPolicy_dispose)(policy);
            s.trim().to_string()
        }
    }

    fn cursor_children(&self, cursor: CXCursor) -> Vec<CXCursor> {
        extern "C" fn visitor(
            child: CXCursor,
            _parent: CXCursor,
            client_data: *mut c_void,
        ) -> c_uint {
            let out = unsafe { &mut *(client_data as *mut Vec<CXCursor>) };
            out.push(child);
            CX_CHILD_VISIT_CONTINUE
        }
        let mut children = Vec::new();
        unsafe {
            (self.vt.clang_visitChildren)(
                cursor,
                visitor,
                (&mut children as *mut Vec<CXCursor>).cast(),
            );
        }
        children
    }

    fn cx_location(
        &self,
        loc: CXSourceLocation,
        spelling: bool,
    ) -> Option<(CXFile, u32, u32, u32)> {
        let mut file: CXFile = ptr::null_mut();
        let mut line: c_uint = 0;
        let mut column: c_uint = 0;
        let mut offset: c_uint = 0;
        unsafe {
            if spelling {
                (self.vt.clang_getSpellingLocation)(loc, &mut file, &mut line, &mut column, &mut offset);
            } else {
                (self.vt.clang_getExpansionLocation)(loc, &mut file, &mut line, &mut column, &mut offset);
            }
        }
        if file.is_null() {
            return None;
        }
        Some((file, line, column, offset))
    }

    fn location_info_with_scope(
        &self,
        loc: CXSourceLocation,
        spelling: bool,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
    ) -> Option<(SourceLoc, bool)> {
        let (file, line, column, offset) = self.cx_location(loc, spelling)?;
        let cached = file_cache.resolve_cx_file(&self.vt, file, scope)?;
        Some((
            SourceLoc {
                file: cached.display_path.clone(),
                line,
                column,
                offset,
            },
            cached.in_scope,
        ))
    }

    fn location_info(
        &self,
        loc: CXSourceLocation,
        spelling: bool,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
    ) -> Option<SourceLoc> {
        self.location_info_with_scope(loc, spelling, scope, file_cache)
            .map(|(l, _)| l)
    }

    fn collect_diagnostics(
        &self,
        tu: CXTranslationUnit,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
    ) -> Vec<ExtractedDiagnostic> {
        let count = unsafe { (self.vt.clang_getNumDiagnostics)(tu) };
        let mut out = Vec::with_capacity(count as usize);
        for i in 0..count {
            let diag = unsafe { (self.vt.clang_getDiagnostic)(tu, i) };
            if diag.is_null() {
                continue;
            }
            let severity = unsafe { (self.vt.clang_getDiagnosticSeverity)(diag) };
            let message =
                unsafe { cx_string_to_rust(&self.vt, (self.vt.clang_getDiagnosticSpelling)(diag)) };
            let loc = unsafe { (self.vt.clang_getDiagnosticLocation)(diag) };
            let location = self.location_info(loc, false, scope, file_cache);
            unsafe {
                (self.vt.clang_disposeDiagnostic)(diag);
            }
            out.push(ExtractedDiagnostic {
                severity,
                message,
                location,
            });
        }
        out
    }

    fn collect_included_raw_paths(&self, tu: CXTranslationUnit, tu_file: &Path) -> BTreeSet<String> {
        struct IncCtx<'a> {
            vt: &'a ClangVtable,
            files: BTreeSet<String>,
        }
        extern "C" fn inc_visitor(
            included_file: CXFile,
            _stack: *const CXSourceLocation,
            _len: c_uint,
            client_data: *mut c_void,
        ) {
            let ctx = unsafe { &mut *(client_data as *mut IncCtx<'_>) };
            if !included_file.is_null() {
                let name =
                    unsafe { cx_string_to_rust(ctx.vt, (ctx.vt.clang_getFileName)(included_file)) };
                if !name.is_empty() {
                    ctx.files.insert(name);
                }
            }
        }

        let mut ctx = IncCtx {
            vt: &self.vt,
            files: BTreeSet::new(),
        };
        ctx.files.insert(tu_file.to_string_lossy().into_owned());
        unsafe {
            (self.vt.clang_getInclusions)(tu, inc_visitor, (&mut ctx as *mut IncCtx<'_>).cast());
        }
        ctx.files
    }

    fn lexical_rel_in_scope(raw_p: &Path, scope: &ScopeFilter) -> Option<String> {
        let abs = if raw_p.is_absolute() {
            raw_p.to_path_buf()
        } else {
            scope.source_root.join(raw_p)
        };
        let mut norm = PathBuf::new();
        for comp in abs.components() {
            match comp {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => {
                    norm.pop();
                }
                other => norm.push(other.as_os_str()),
            }
        }
        let rel = norm.strip_prefix(&scope.source_root).ok()?;
        let posix = rel
            .components()
            .filter_map(|c| match c {
                std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
                _ => None,
            })
            .collect::<Vec<_>>()
            .join("/");
        if !posix.is_empty() && scope.is_rel_in_scope(&posix) {
            Some(posix)
        } else {
            None
        }
    }

    fn verify_in_scope_inclusions(
        &self,
        tu: CXTranslationUnit,
        tu_file: &Path,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
    ) -> Result<(), CppFrontendError> {
        for raw_path in self.collect_included_raw_paths(tu, tu_file) {
            let raw_p = Path::new(&raw_path);
            if let Some(lex_rel) = Self::lexical_rel_in_scope(raw_p, scope) {
                let _ = strict_contained_path(&scope.source_root, &lex_rel)?;
            }
            let cached = file_cache.resolve_raw_path(&raw_path, scope);
            if let Some(ref rel) = cached.rel_posix {
                if cached.in_scope {
                    let _ = strict_contained_path(&scope.source_root, rel)?;
                }
            }
        }
        Ok(())
    }

    fn collect_dependencies(
        &self,
        tu: CXTranslationUnit,
        tu_file: &Path,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
    ) -> Result<Vec<IncludedFile>, CppFrontendError> {
        let raw_files = self.collect_included_raw_paths(tu, tu_file);

        let mut out = BTreeMap::new();
        for raw_path in raw_files {
            let raw_p = Path::new(&raw_path);
            // Fail closed on symlinked in-scope dependencies even when the symlink points
            // outside `source_root` (where canonicalization would yield `rel_in_repo == None`).
            if let Some(lex_rel) = Self::lexical_rel_in_scope(raw_p, scope) {
                let _ = strict_contained_path(&scope.source_root, &lex_rel)?;
            }
            let cached = file_cache.resolve_raw_path(&raw_path, scope).clone();
            let rel_in_repo = cached.rel_posix;
            let is_in_scope = rel_in_repo.is_some() && cached.in_scope;

            // Fail closed on symlinked in-scope dependencies!
            if let Some(ref rel) = rel_in_repo {
                if is_in_scope {
                    let _ = strict_contained_path(&scope.source_root, rel)?;
                }
            }

            let c_name = CString::new(raw_path.as_str()).map_err(|_| {
                CppFrontendError::Extraction(format!(
                    "dependency path `{raw_path}` contains NUL byte"
                ))
            })?;
            let cx_file = unsafe { (self.vt.clang_getFile)(tu, c_name.as_ptr()) };
            let digest = if !cx_file.is_null() {
                let mut size: libc::size_t = 0;
                let buf = unsafe { (self.vt.clang_getFileContents)(tu, cx_file, &mut size) };
                if !buf.is_null() {
                    let slice = unsafe { std::slice::from_raw_parts(buf as *const u8, size) };
                    sha256_bytes(slice)
                } else if is_in_scope {
                    let contained = strict_contained_path(
                        &scope.source_root,
                        rel_in_repo.as_deref().unwrap(),
                    )?;
                    sha256_file(&contained)?
                } else if let Ok(h) = sha256_file(raw_p) {
                    h
                } else {
                    continue;
                }
            } else if is_in_scope {
                let contained =
                    strict_contained_path(&scope.source_root, rel_in_repo.as_deref().unwrap())?;
                sha256_file(&contained)?
            } else if let Ok(h) = sha256_file(raw_p) {
                h
            } else {
                continue;
            };
            let norm = rel_in_repo.unwrap_or(raw_path);
            out.insert(norm, digest);
        }

        Ok(out
            .into_iter()
            .map(|(path, sha256)| IncludedFile { path, sha256 })
            .collect())
    }

    fn semantic_contexts(
        &self,
        cursor: CXCursor,
        scope: &ScopeFilter,
        parent_constraints: &mut HashMap<CXCursor, Vec<Constraint>>,
        file_cache: &mut TuFileCache,
    ) -> Result<Vec<ContextEntry>, CppFrontendError> {
        let mut contexts = Vec::new();
        let mut parent = unsafe { (self.vt.clang_getCursorSemanticParent)(cursor) };
        const CX_CURSOR_LINKAGE_SPEC: c_uint = 23;
        while parent.kind != 0 {
            if parent.kind == CX_CURSOR_LINKAGE_SPEC {
                let next = unsafe { (self.vt.clang_getCursorSemanticParent)(parent) };
                if next == parent {
                    break;
                }
                parent = next;
                continue;
            }
            let kind = self.cursor_kind_spelling(parent);
            if matches!(
                kind.as_str(),
                "TranslationUnit" | "InvalidFile" | "NoDeclFound" | ""
            ) {
                break;
            }
            let raw_name = self.cursor_spelling(parent);
            let name = normalize_anonymous_locations(&raw_name, scope, file_cache);
            let usr = normalize_anonymous_locations(&self.cursor_usr(parent), scope, file_cache);
            let constraints = if is_template_kind(&kind) {
                let canon_parent = unsafe { (self.vt.clang_getCanonicalCursor)(parent) };
                // Siblings may revisit a whole chain of enclosing templates.
                // Cache only successes, keyed by full cursor identity in this TU.
                match parent_constraints.entry(canon_parent) {
                    Entry::Occupied(entry) => entry.get().clone(),
                    Entry::Vacant(entry) => {
                        let constraints = self.extract_constraint_tokens(canon_parent)?;
                        entry.insert(constraints.clone());
                        constraints
                    }
                }
            } else {
                Vec::new()
            };
            let is_anon = raw_name.is_empty()
                || raw_name.contains("(lambda at ")
                || raw_name.contains("(unnamed ")
                || raw_name.contains("(anonymous ");
            let (anonymous_anchor, spelling_anchor) = if is_anon {
                let ploc = unsafe { (self.vt.clang_getCursorLocation)(parent) };
                let exp = self.location_info(ploc, false, scope, file_cache);
                let sp = self.location_info(ploc, true, scope, file_cache);
                let sp_diff = if sp != exp { sp } else { None };
                (exp, sp_diff)
            } else {
                (None, None)
            };
            contexts.push(ContextEntry {
                kind,
                name,
                usr,
                constraints,
                anonymous_anchor,
                spelling_anchor,
            });
            let next = unsafe { (self.vt.clang_getCursorSemanticParent)(parent) };
            if next == parent {
                break;
            }
            parent = next;
        }
        contexts.reverse();
        Ok(contexts)
    }

    fn extract_constraint_tokens(&self, cursor: CXCursor) -> Result<Vec<Constraint>, CppFrontendError> {
        let printed = self.cursor_pretty_printed(cursor);
        let mut param_map: BTreeMap<String, String> = BTreeMap::new();
        let mut idx = 0usize;
        for child in self.cursor_children(cursor) {
            let ck = self.cursor_kind_spelling(child);
            if matches!(
                ck.as_str(),
                "TemplateTypeParameter"
                    | "NonTypeTemplateParameter"
                    | "TemplateTemplateParameter"
                    | "ParmDecl"
            ) {
                let pname = self.cursor_spelling(child);
                if !pname.is_empty() {
                    param_map.insert(pname, format!("$B{idx}"));
                }
                idx += 1;
            }
        }
        let mut out = Vec::new();
        let tokens = tokenize_cpp_printed(&printed);
        let mut i = 0usize;
        while i < tokens.len() {
            if tokens[i] == "requires" {
                let start = i;
                i += 1;
                if i < tokens.len() && tokens[i] == "(" {
                    let mut depth = 1usize;
                    i += 1;
                    while i < tokens.len() && depth > 0 {
                        if tokens[i] == "(" {
                            depth += 1;
                        } else if tokens[i] == ")" {
                            depth -= 1;
                        }
                        i += 1;
                    }
                    if i < tokens.len() && tokens[i] == "{" {
                        let mut bdepth = 1usize;
                        i += 1;
                        while i < tokens.len() && bdepth > 0 {
                            if tokens[i] == "{" {
                                bdepth += 1;
                            } else if tokens[i] == "}" {
                                bdepth -= 1;
                            }
                            i += 1;
                        }
                    }
                } else if i < tokens.len() && tokens[i] == "{" {
                    let mut bdepth = 1usize;
                    i += 1;
                    while i < tokens.len() && bdepth > 0 {
                        if tokens[i] == "{" {
                            bdepth += 1;
                        } else if tokens[i] == "}" {
                            bdepth -= 1;
                        }
                        i += 1;
                    }
                } else {
                    while i < tokens.len()
                        && !matches!(tokens[i].as_str(), "{" | ";" | "noexcept" | "->")
                    {
                        i += 1;
                    }
                }
                let normalized: Vec<String> = tokens[start..i]
                    .iter()
                    .enumerate()
                    .map(|(pos, t)| {
                        let prev = if pos > 0 {
                            Some(tokens[start + pos - 1].as_str())
                        } else {
                            None
                        };
                        if matches!(prev, Some("." | "->" | "::")) {
                            t.clone()
                        } else {
                            param_map.get(t).cloned().unwrap_or_else(|| t.clone())
                        }
                    })
                    .collect();
                out.push(Constraint::RequiresClause { tokens: normalized });
                continue;
            }
            i += 1;
        }
        out.extend(self.type_constraints(cursor)?);
        Ok(out)
    }

    fn extract_body_references(&self, cursor: CXCursor) -> (Vec<String>, bool) {
        let mut refs = BTreeSet::new();
        let mut needs_body_walk = false;
        let mut stack: Vec<CXCursor> = self
            .cursor_children(cursor)
            .into_iter()
            .filter(|c| is_body_root(&self.cursor_kind_spelling(*c)))
            .collect();
        let mut visited = 0usize;
        while let Some(node) = stack.pop() {
            let ck = self.cursor_kind_spelling(node);
            if is_preprocessing(&ck) {
                continue;
            }
            visited += 1;
            if visited > 50_000 {
                // An unexamined suffix may still contain declarations.
                needs_body_walk = true;
                break;
            }
            needs_body_walk = needs_body_walk || inventory_kind(&ck).is_some();
            if matches!(ck.as_str(), "CallExpr" | "DeclRefExpr" | "MemberRefExpr") {
                let target = unsafe { (self.vt.clang_getCursorReferenced)(node) };
                if target.kind != 0 && is_function_kind(&self.cursor_kind_spelling(target)) {
                    let canon = unsafe { (self.vt.clang_getCanonicalCursor)(target) };
                    let usr = self.cursor_usr(canon);
                    if !usr.is_empty() {
                        refs.insert(usr);
                    }
                }
            }
            stack.extend(self.cursor_children(node));
        }
        (refs.into_iter().collect(), needs_body_walk)
    }

    fn extract_template_args(&self, cursor: CXCursor) -> Vec<TemplateArgInfo> {
        let num = unsafe { (self.vt.clang_Cursor_getNumTemplateArguments)(cursor) };
        if num <= 0 {
            return Vec::new();
        }
        let mut args = Vec::with_capacity(num as usize);
        for i in 0..(num as u32) {
            let kind_code = unsafe { (self.vt.clang_Cursor_getTemplateArgumentKind)(cursor, i) };
            let kind = match kind_code {
                0 => "null",
                1 => "type",
                2 => "declaration",
                3 => "nullptr",
                4 => "integral",
                5 => "template",
                6 => "template-expansion",
                7 => "expression",
                8 => "pack",
                _ => "invalid",
            }
            .to_string();
            let cpp_type = if kind_code == 1 {
                let ty = unsafe { (self.vt.clang_Cursor_getTemplateArgumentType)(cursor, i) };
                let canon = unsafe { (self.vt.clang_getCanonicalType)(ty) };
                Some(self.type_spelling(canon))
            } else {
                None
            };
            let integral_value = if kind_code == 4 {
                Some(unsafe { (self.vt.clang_Cursor_getTemplateArgumentValue)(cursor, i) })
            } else {
                None
            };
            args.push(TemplateArgInfo {
                index: i,
                kind,
                cpp_type,
                integral_value,
            });
        }
        args
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_cursor(
        &self,
        cursor: CXCursor,
        kind: &str,
        scope: &ScopeFilter,
        selected: &BTreeSet<&str>,
        context_id: &str,
        macros_by_file: &BTreeMap<String, MacroExpansions>,
        dep_hashes: &BTreeMap<String, String>,
        dep_fingerprint: &str,
        walk: &mut WalkState,
        canonical_identities: &mut BTreeMap<String, CXCursor>,
        exchange_targets: &BTreeSet<String>,
        verified_exchange: &mut BTreeMap<String, BTreeSet<(String, u64)>>,
        functions_map: &mut BTreeMap<String, ExtractedFunction>,
        records_map: &mut BTreeMap<String, ExtractedRecord>,
        is_lambda: bool,
    ) -> Result<(), CppFrontendError> {
        let loc = unsafe { (self.vt.clang_getCursorLocation)(cursor) };
        let system = unsafe { (self.vt.clang_Location_isInSystemHeader)(loc) } != 0;
        if system && selected.is_empty() {
            return Ok(());
        }
        // Ordinary statements need no owner, but system-header filtering
        // applies to every kind before descending into its children.
        let candidate = inventory_kind(kind);
        let owner = if system || candidate.is_some() {
            self.location_info_with_scope(loc, false, scope, &mut walk.file_cache)
                .and_then(|(l, in_scope)| in_scope.then_some(l))
        } else {
            None
        };
        if system && !owner.as_ref().is_some_and(|l| {
            selected.contains(l.file.as_str()) && dep_hashes.contains_key(&l.file)
        }) {
            return Ok(());
        }
        let mut needs_body_walk = true;
        if candidate == Some(InventoryKind::Function) {
            if let (true, Some(owner)) = (walk.visited_functions.insert(cursor), owner) {
                if let Some((func, canon_cursor, walk_body)) = self.extract_function(
                    cursor,
                    loc,
                    owner,
                    kind,
                    is_lambda,
                    scope,
                    &mut walk.parent_constraints,
                    &mut walk.file_cache,
                    context_id,
                    macros_by_file,
                    dep_hashes,
                    dep_fingerprint,
                )? {
                    if let Some(&prev) = canonical_identities.get(&func.id) {
                        if prev != canon_cursor {
                            return Err(CppFrontendError::Extraction(format!(
                                "distinct canonical Clang declarations share an inventory identity: {}",
                                func.usr
                            )));
                        }
                    } else {
                        canonical_identities.insert(func.id.clone(), canon_cursor);
                    }
                    if !exchange_targets.is_empty()
                        && exchange_targets.contains(&func.id)
                        && unsafe { (self.vt.clang_isCursorDefinition)(cursor) != 0 }
                    {
                        self.collect_std_exchange_sites(
                            cursor,
                            scope,
                            &mut walk.file_cache,
                            verified_exchange.entry(func.id.clone()).or_default(),
                        );
                    }
                    if let Some(existing) = functions_map.get_mut(&func.id) {
                        merge_observations(existing, &func, ContextMerge::Eager)?;
                    } else {
                        functions_map.insert(func.id.clone(), func);
                    }
                    needs_body_walk = walk_body;
                }
            }
        } else if candidate == Some(InventoryKind::Record) {
            if let (true, Some(owner)) = (walk.visited_records.insert(cursor), owner) {
                if let Some(rec) = self.extract_record(
                    cursor,
                    owner,
                    kind,
                    scope,
                    &mut walk.parent_constraints,
                    &mut walk.file_cache,
                )? {
                    records_map.entry(rec.id.clone()).or_insert(rec);
                }
            }
        } else if candidate == Some(InventoryKind::Lambda)
            && owner.is_some()
            && walk.visited_lambdas.insert(cursor)
        {
            let closure_ty = unsafe { (self.vt.clang_getCursorType)(cursor) };
            let closure_decl = unsafe { (self.vt.clang_getTypeDeclaration)(closure_ty) };
            for child in self.cursor_children(closure_decl) {
                let ck = self.cursor_kind_spelling(child);
                if is_function_kind(&ck) && self.cursor_spelling(child) == "operator()" {
                    self.walk_cursor(
                        child,
                        &ck,
                        scope,
                        selected,
                        context_id,
                        macros_by_file,
                        dep_hashes,
                        dep_fingerprint,
                        walk,
                        canonical_identities,
                        exchange_targets,
                        verified_exchange,
                        functions_map,
                        records_map,
                        true,
                    )?;
                }
            }
        }

        for child in self.cursor_children(cursor) {
            let ck = self.cursor_kind_spelling(child);
            if is_preprocessing(&ck) || (!needs_body_walk && is_body_root(&ck)) {
                continue;
            }
            self.walk_cursor(
                child,
                &ck,
                scope,
                selected,
                context_id,
                macros_by_file,
                dep_hashes,
                dep_fingerprint,
                walk,
                canonical_identities,
                exchange_targets,
                verified_exchange,
                functions_map,
                records_map,
                false,
            )?;
        }
        Ok(())
    }

    fn is_system_std_decl(&self, mut decl: CXCursor, expected_name: &str) -> bool {
        const CX_CURSOR_UNEXPOSED_DECL: c_uint = 1;
        const CX_CURSOR_FUNCTION_DECL: c_uint = 8;
        const CX_CURSOR_NAMESPACE: c_uint = 22;
        const CX_CURSOR_LINKAGE_SPEC: c_uint = 23;
        const CX_CURSOR_FUNCTION_TEMPLATE: c_uint = 30;
        const CX_CURSOR_TRANSLATION_UNIT: c_uint = 350;

        let tpl = unsafe { (self.vt.clang_getSpecializedCursorTemplate)(decl) };
        if tpl.kind != 0 && tpl.kind < 70 {
            decl = tpl;
        }
        if decl.kind != CX_CURSOR_FUNCTION_TEMPLATE
            && decl.kind != CX_CURSOR_FUNCTION_DECL
            && decl.kind != CX_CURSOR_UNEXPOSED_DECL
        {
            return false;
        }
        if self.cursor_spelling(decl) != expected_name {
            return false;
        }
        let decl_loc = unsafe { (self.vt.clang_getCursorLocation)(decl) };
        if unsafe { (self.vt.clang_Location_isInSystemHeader)(decl_loc) } == 0 {
            return false;
        }
        let mut parents = Vec::new();
        let mut parent = unsafe { (self.vt.clang_getCursorSemanticParent)(decl) };
        while parent.kind != 0 && parent.kind != CX_CURSOR_TRANSLATION_UNIT {
            if parent.kind == CX_CURSOR_LINKAGE_SPEC {
                parent = unsafe { (self.vt.clang_getCursorSemanticParent)(parent) };
                continue;
            }
            if parent.kind != CX_CURSOR_NAMESPACE {
                return false;
            }
            parents.push(self.cursor_spelling(parent));
            parent = unsafe { (self.vt.clang_getCursorSemanticParent)(parent) };
        }
        if parent.kind != CX_CURSOR_TRANSLATION_UNIT {
            return false;
        }
        parents.last().map(String::as_str) == Some("std")
    }

    fn is_system_std_exchange(&self, cursor: CXCursor) -> bool {
        const CX_CURSOR_OVERLOADED_DECL_REF: c_uint = 49;
        const CX_CURSOR_DECL_REF_EXPR: c_uint = 101;

        if cursor.kind != CX_CURSOR_DECL_REF_EXPR && cursor.kind != CX_CURSOR_OVERLOADED_DECL_REF {
            return false;
        }
        let spell = self.cursor_spelling(cursor);
        if !matches!(spell.as_str(), "exchange" | "swap") {
            return false;
        }
        if cursor.kind == CX_CURSOR_OVERLOADED_DECL_REF {
            let count = unsafe { (self.vt.clang_getNumOverloadedDecls)(cursor) };
            if count == 0 {
                return false;
            }
            for i in 0..count {
                let decl = unsafe { (self.vt.clang_getOverloadedDecl)(cursor, i) };
                if !self.is_system_std_decl(decl, &spell) {
                    return false;
                }
            }
            true
        } else {
            let decl = unsafe { (self.vt.clang_getCursorReferenced)(cursor) };
            self.is_system_std_decl(decl, &spell)
        }
    }

    fn collect_std_exchange_sites(
        &self,
        func_cursor: CXCursor,
        scope: &ScopeFilter,
        file_cache: &mut TuFileCache,
        out: &mut BTreeSet<(String, u64)>,
    ) {
        struct Ctx<'a> {
            lib: &'a LibClang,
            scope: &'a ScopeFilter,
            file_cache: &'a mut TuFileCache,
            out: &'a mut BTreeSet<(String, u64)>,
        }
        extern "C" fn visitor(
            cur: CXCursor,
            _parent: CXCursor,
            client_data: *mut c_void,
        ) -> c_uint {
            const CX_CHILD_VISIT_RECURSE: c_uint = 2;
            let ctx = unsafe { &mut *(client_data as *mut Ctx<'_>) };
            if ctx.lib.is_system_std_exchange(cur) {
                let loc = unsafe { (ctx.lib.vt.clang_getCursorLocation)(cur) };
                if let (Some(spell), Some(exp)) = (
                    ctx.lib.location_info(loc, true, ctx.scope, ctx.file_cache),
                    ctx.lib.location_info(loc, false, ctx.scope, ctx.file_cache),
                ) {
                    if spell.file == exp.file && spell.offset == exp.offset {
                        ctx.out.insert((spell.file, spell.offset as u64));
                    }
                }
            }
            CX_CHILD_VISIT_RECURSE
        }
        let mut ctx = Ctx {
            lib: self,
            scope,
            file_cache,
            out,
        };
        unsafe {
            (self.vt.clang_visitChildren)(func_cursor, visitor, (&mut ctx as *mut Ctx<'_>).cast());
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_function(
        &self,
        cursor: CXCursor,
        loc: CXSourceLocation,
        owner: SourceLoc,
        raw_kind: &str,
        is_lambda: bool,
        scope: &ScopeFilter,
        parent_constraints: &mut HashMap<CXCursor, Vec<Constraint>>,
        file_cache: &mut TuFileCache,
        context_id: &str,
        macros_by_file: &BTreeMap<String, MacroExpansions>,
        dep_hashes: &BTreeMap<String, String>,
        dep_fingerprint: &str,
    ) -> Result<Option<(ExtractedFunction, CXCursor, bool)>, CppFrontendError> {
        let canonical = unsafe { (self.vt.clang_getCanonicalCursor)(cursor) };
        let usr = normalize_anonymous_locations(&self.cursor_usr(canonical), scope, file_cache);
        if usr.is_empty() {
            return Ok(None);
        }

        let spelling_location = self
            .location_info(loc, true, scope, file_cache)
            .unwrap_or_else(|| owner.clone());

        let contexts = self.semantic_contexts(canonical, scope, parent_constraints, file_cache)?;
        let template_context: Vec<ContextEntry> = contexts
            .iter()
            .filter(|c| is_template_kind(&c.kind))
            .cloned()
            .collect();

        let name = self.cursor_spelling(cursor);
        let display_name =
            normalize_anonymous_locations(&self.cursor_display_name(cursor), scope, file_cache);
        let mut qparts: Vec<String> = contexts
            .iter()
            .map(|c| {
                if c.name.is_empty() {
                    "(anonymous)".to_string()
                } else {
                    c.name.clone()
                }
            })
            .collect();
        qparts.push(name);
        let qualified_name = normalize_anonymous_locations(&qparts.join("::"), scope, file_cache);

        let cx_type = unsafe { (self.vt.clang_getCursorType)(cursor) };
        let canon_type = unsafe { (self.vt.clang_getCanonicalType)(cx_type) };
        let signature = normalize_anonymous_locations(&self.type_spelling(cx_type), scope, file_cache);
        let canonical_signature =
            normalize_anonymous_locations(&self.type_spelling(canon_type), scope, file_cache);

        let res_ty = unsafe { (self.vt.clang_getCursorResultType)(cursor) };
        let canon_res_ty = unsafe { (self.vt.clang_getCanonicalType)(res_ty) };
        let result_type = normalize_anonymous_locations(&self.type_spelling(res_ty), scope, file_cache);
        let canonical_result_type =
            normalize_anonymous_locations(&self.type_spelling(canon_res_ty), scope, file_cache);

        let mut parameters = Vec::new();
        let mut template_parameters = Vec::new();
        for child in self.cursor_children(cursor) {
            let ck = self.cursor_kind_spelling(child);
            if ck == "ParmDecl" {
                let pty = unsafe { (self.vt.clang_getCursorType)(child) };
                let pcanon = unsafe { (self.vt.clang_getCanonicalType)(pty) };
                parameters.push(FunctionParam {
                    name: self.cursor_spelling(child),
                    cpp_type: normalize_anonymous_locations(
                        &self.type_spelling(pty),
                        scope,
                        file_cache,
                    ),
                    canonical_type: normalize_anonymous_locations(
                        &self.type_spelling(pcanon),
                        scope,
                        file_cache,
                    ),
                });
            } else if matches!(
                ck.as_str(),
                "TemplateTypeParameter" | "NonTypeTemplateParameter" | "TemplateTemplateParameter"
            ) {
                template_parameters.push(TemplateParam {
                    kind: ck,
                    name: self.cursor_spelling(child),
                });
            }
        }

        let is_const = unsafe { (self.vt.clang_CXXMethod_isConst)(cursor) } != 0;
        let is_static = unsafe { (self.vt.clang_CXXMethod_isStatic)(cursor) } != 0;
        let is_virtual = unsafe { (self.vt.clang_CXXMethod_isVirtual)(cursor) } != 0;
        let is_pure_virtual = unsafe { (self.vt.clang_CXXMethod_isPureVirtual)(cursor) } != 0;
        let ref_qualifier = match unsafe { (self.vt.clang_Type_getCXXRefQualifier)(cx_type) } {
            1 => "&",
            2 => "&&",
            _ => "none",
        }
        .to_string();
        let exception_specification =
            unsafe { (self.vt.clang_getCursorExceptionSpecificationType)(cursor) };

        let access = match unsafe { (self.vt.clang_getCXXAccessSpecifier)(cursor) } {
            1 => "public",
            2 => "protected",
            3 => "private",
            _ => "none",
        }
        .to_string();

        let printed = self.cursor_pretty_printed(cursor);
        let is_deleted = unsafe { (self.vt.clang_CXXMethod_isDeleted)(cursor) } != 0
            || printed.ends_with("= delete");
        let is_defaulted = unsafe { (self.vt.clang_CXXMethod_isDefaulted)(cursor) } != 0
            || printed.ends_with("= default");
        let is_def = unsafe { (self.vt.clang_isCursorDefinition)(cursor) } != 0;

        let classification = if is_deleted {
            "deleted"
        } else if is_defaulted {
            "defaulted"
        } else if is_def {
            "definition"
        } else {
            "declaration-only"
        }
        .to_string();
        let ownership = if is_def || is_defaulted || is_deleted {
            "definition"
        } else {
            "declaration"
        }
        .to_string();

        let kind = if is_lambda {
            "LambdaCallOperator".to_string()
        } else {
            raw_kind.to_string()
        };

        let constraints = self.extract_constraint_tokens(canonical)?;
        // Empty constraint lists still identify enclosing template levels.
        let template_constraints: Vec<_> = template_context
            .iter()
            .map(|c| &c.constraints)
            .collect();
        let anonymous_contexts: Vec<_> = contexts
            .iter()
            .filter_map(|c| {
                let expansion = c.anonymous_anchor.as_ref()?;
                Some(match &c.spelling_anchor {
                    Some(spelling) => serde_json::json!({"expansion":expansion,"spelling":spelling}),
                    None => serde_json::json!(expansion),
                })
            })
            .collect();
        let linkage = unsafe { (self.vt.clang_getCursorLinkage)(canonical) };
        let internal_source = if linkage == 1 || linkage == 2 {
            let canon_loc = unsafe { (self.vt.clang_getCursorLocation)(canonical) };
            self.location_info(canon_loc, false, scope, file_cache)
                .map(|l| l.file)
                .or_else(|| Some(owner.file.clone()))
        } else {
            None
        };

        // Sidecar IDs are hashes of the named inventory key. Cursor kind
        // remains metadata and cannot split one canonical declaration.
        let mut key = serde_json::json!({
            "usr": usr,
            "canonical_type": canonical_signature,
            "constraints": constraints,
            "template_constraints": template_constraints,
            "anonymous_contexts": anonymous_contexts,
        });
        if let Some(file) = internal_source {
            key["internal_source"] = serde_json::Value::String(file);
        }
        let id_hash = canonical_json_sha256(&key)?;
        let id = format!("clang:{id_hash}");

        let macro_owners: Vec<MacroOwner> = macros_by_file
            .get(&owner.file)
            .map(|macros| macros.owners_at(owner.offset))
            .unwrap_or_default();

        let source_fingerprint = dep_hashes.get(&owner.file).cloned().ok_or_else(|| {
            CppFrontendError::Extraction(format!(
                "missing parsed buffer SHA-256 digest for in-scope source file `{}` (owner of `{qualified_name}`)",
                owner.file
            ))
        })?;

        let template_args = self.extract_template_args(cursor);
        let spec_tpl = unsafe { (self.vt.clang_getSpecializedCursorTemplate)(cursor) };
        let primary_template_usr = if spec_tpl.kind != 0 {
            let u = self.cursor_usr(spec_tpl);
            if u.is_empty() { None } else { Some(u) }
        } else {
            None
        };

        let (references, needs_body_walk) = if is_def {
            self.extract_body_references(cursor)
        } else {
            (Vec::new(), true)
        };

        Ok(Some((
            ExtractedFunction {
                id,
                usr,
                kind,
                qualified_name,
                display_name,
                signature,
                canonical_signature,
                result_type,
                canonical_result_type,
                parameters,
                template_parameters,
                template_context,
                qualifiers: FunctionQualifiers {
                    is_const,
                    is_static,
                    is_virtual,
                    is_pure_virtual,
                    ref_qualifier,
                    exception_specification,
                },
                access,
                classification,
                owner,
                spelling_location,
                ownership,
                macro_owners,
                translation_units: vec![context_id.to_string()],
                source_fingerprint,
                dependency_fingerprint: dep_fingerprint.to_string(),
                template_args,
                primary_template_usr,
                constraints,
                references,
            },
            canonical,
            needs_body_walk,
        )))
    }

    fn extract_record(
        &self,
        cursor: CXCursor,
        owner: SourceLoc,
        kind: &str,
        scope: &ScopeFilter,
        parent_constraints: &mut HashMap<CXCursor, Vec<Constraint>>,
        file_cache: &mut TuFileCache,
    ) -> Result<Option<ExtractedRecord>, CppFrontendError> {
        let canonical = unsafe { (self.vt.clang_getCanonicalCursor)(cursor) };
        let usr = self.cursor_usr(canonical);
        if usr.is_empty() {
            return Ok(None);
        }

        let contexts = self.semantic_contexts(cursor, scope, parent_constraints, file_cache)?;
        let name = self.cursor_spelling(cursor);
        let mut qparts: Vec<String> = contexts
            .iter()
            .map(|c| {
                if c.name.is_empty() {
                    "(anonymous)".to_string()
                } else {
                    c.name.clone()
                }
            })
            .collect();
        if !name.is_empty() {
            qparts.push(name);
        }
        let qualified_name = qparts.join("::");

        let cx_type = unsafe { (self.vt.clang_getCursorType)(cursor) };
        let canon_type = unsafe { (self.vt.clang_getCanonicalType)(cx_type) };
        let cpp = {
            let s = self.type_spelling(canon_type);
            if s.is_empty() {
                qualified_name.clone()
            } else {
                s
            }
        };
        let size_bytes = unsafe { (self.vt.clang_Type_getSizeOf)(canon_type) };
        let align_bytes = unsafe { (self.vt.clang_Type_getAlignOf)(canon_type) };

        let mut bases = Vec::new();
        let mut fields = Vec::new();
        for child in self.cursor_children(cursor) {
            let ck = self.cursor_kind_spelling(child);
            if child.kind == 44 || ck == "C++ base class specifier" || ck == "CXXBaseSpecifier" {
                let bty = unsafe { (self.vt.clang_getCursorType)(child) };
                let bcanon = unsafe { (self.vt.clang_getCanonicalType)(bty) };
                let bdecl = unsafe { (self.vt.clang_getTypeDeclaration)(bcanon) };
                bases.push(ExtractedBase {
                    cpp_type: self.type_spelling(bty),
                    canonical_type: self.type_spelling(bcanon),
                    usr: self.cursor_usr(bdecl),
                });
            } else if ck == "FieldDecl" {
                let fty = unsafe { (self.vt.clang_getCursorType)(child) };
                let fcanon = unsafe { (self.vt.clang_getCanonicalType)(fty) };
                let offset_bits = unsafe { (self.vt.clang_Cursor_getOffsetOfField)(child) };
                let fsize = unsafe { (self.vt.clang_Type_getSizeOf)(fcanon) };
                let falign = unsafe { (self.vt.clang_Type_getAlignOf)(fcanon) };
                let fchildren = self.cursor_children(child);
                let has_default_initializer = fchildren.iter().any(|fc| {
                    let k = self.cursor_kind_spelling(*fc);
                    k.ends_with("Literal")
                        || k.ends_with("Expr")
                        || k == "InitListExpr"
                        || k == "CallExpr"
                        || k == "UnexposedExpr"
                });
                fields.push(ExtractedField {
                    name: self.cursor_spelling(child),
                    cpp_type: self.type_spelling(fty),
                    canonical_type: self.type_spelling(fcanon),
                    offset_bits,
                    size_bytes: fsize,
                    align_bytes: falign,
                    has_default_initializer,
                });
            }
        }

        let spec_tpl = unsafe { (self.vt.clang_getSpecializedCursorTemplate)(cursor) };
        let primary_template_usr = if spec_tpl.kind != 0 {
            let u = self.cursor_usr(spec_tpl);
            if u.is_empty() { None } else { Some(u) }
        } else {
            None
        };
        let template_args = self.extract_template_args(cursor);
        let is_template_specialization = primary_template_usr.is_some() || !template_args.is_empty();

        let id_hash = canonical_json_sha256(&(&usr, &kind, &cpp))?;
        let id = format!("clang-record:{id_hash}");

        Ok(Some(ExtractedRecord {
            id,
            usr,
            kind: kind.to_string(),
            cpp,
            qualified_name,
            size_bytes,
            align_bytes,
            bases,
            fields,
            owner,
            is_template_specialization,
            primary_template_usr,
            template_args,
        }))
    }
}

unsafe fn cx_string_to_rust(vt: &ClangVtable, s: CXString) -> String {
    let ptr = (vt.clang_getCString)(s);
    let out = if ptr.is_null() {
        String::new()
    } else {
        CStr::from_ptr(ptr).to_string_lossy().into_owned()
    };
    (vt.clang_disposeString)(s);
    out
}

/// All cursor and file identities here expire with the current translation unit.
#[derive(Default)]
struct WalkState {
    visited_functions: HashSet<CXCursor>,
    visited_records: HashSet<CXCursor>,
    visited_lambdas: HashSet<CXCursor>,
    parent_constraints: HashMap<CXCursor, Vec<Constraint>>,
    file_cache: TuFileCache,
}

#[derive(PartialEq, Eq)]
enum InventoryKind {
    Function,
    Record,
    Lambda,
}

// Keep body-scan pruning and declaration dispatch in lockstep.
fn inventory_kind(kind: &str) -> Option<InventoryKind> {
    if is_function_kind(kind) {
        Some(InventoryKind::Function)
    } else if is_record_kind(kind) {
        Some(InventoryKind::Record)
    } else if kind == "LambdaExpr" {
        Some(InventoryKind::Lambda)
    } else {
        None
    }
}

fn is_body_root(kind: &str) -> bool {
    matches!(kind, "CompoundStmt" | "CXXTryStmt")
}

fn is_preprocessing(kind: &str) -> bool {
    matches!(
        kind,
        "macro definition" | "macro expansion" | "inclusion directive"
    )
}

fn is_function_kind(kind: &str) -> bool {
    matches!(
        kind,
        "FunctionDecl"
            | "CXXMethod"
            | "CXXConstructor"
            | "CXXDestructor"
            | "CXXConversion"
            | "FunctionTemplate"
    )
}

fn is_template_kind(kind: &str) -> bool {
    matches!(
        kind,
        "ClassTemplate" | "ClassTemplatePartialSpecialization" | "FunctionTemplate"
    )
}

fn is_record_kind(kind: &str) -> bool {
    matches!(
        kind,
        "ClassDecl"
            | "StructDecl"
            | "UnionDecl"
            | "ClassTemplate"
            | "ClassTemplatePartialSpecialization"
    )
}

/// Normalize Clang's `(lambda at /abs/repo/path:line:col)` and `(unnamed ... at ...)`
/// decorations to repository-relative POSIX paths.
fn normalize_anonymous_locations(
    raw: &str,
    scope: &ScopeFilter,
    file_cache: &mut TuFileCache,
) -> String {
    const PREFIXES: &[&str] = &[
        "(lambda at ",
        "(unnamed struct at ",
        "(unnamed class at ",
        "(unnamed union at ",
        "(anonymous struct at ",
        "(anonymous class at ",
        "(anonymous union at ",
    ];
    let mut out = raw.to_string();
    for prefix in PREFIXES {
        let mut search_from = 0usize;
        while let Some(rel_idx) = out[search_from..].find(prefix) {
            let start = search_from + rel_idx;
            let path_start = start + prefix.len();
            let Some(rel_end) = out[path_start..].find(')') else {
                break;
            };
            let end = path_start + rel_end;
            let inner = &out[path_start..end];
            // Parse `<filename>:<line>:<col>` from right.
            let mut rsplit = inner.rsplitn(3, ':');
            if let (Some(col), Some(line), Some(file_str)) =
                (rsplit.next(), rsplit.next(), rsplit.next())
            {
                if !file_str.is_empty()
                    && line.bytes().all(|b| b.is_ascii_digit())
                    && col.bytes().all(|b| b.is_ascii_digit())
                {
                    if let Some(rel_posix) = file_cache
                        .resolve_raw_path(file_str, scope)
                        .rel_posix
                        .as_deref()
                    {
                        let replacement = format!("{prefix}{rel_posix}:{line}:{col})");
                        out.replace_range(start..=end, &replacement);
                        search_from = start + replacement.len();
                        continue;
                    }
                }
            }
            search_from = end + 1;
        }
    }
    out
}

/// Tokenize Clang's pretty-printed C++ declaration text for constraint normalization.
fn tokenize_cpp_printed(printed: &str) -> Vec<String> {
    let bytes = printed.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();
    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            break;
        }
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let start = i;
            let q = b;
            i += 1;
            while i < len && bytes[i] != q {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < len {
                i += 1;
            }
            tokens.push(printed[start..i].to_string());
        } else if b.is_ascii_alphanumeric() || b == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(printed[start..i].to_string());
        } else if i + 2 < len && &bytes[i..i + 3] == b"..." {
            tokens.push("...".to_string());
            i += 3;
        } else if i + 1 < len
            && matches!(&bytes[i..i + 2], b"::" | b"->" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||")
        {
            tokens.push(printed[i..i + 2].to_string());
            i += 2;
        } else {
            tokens.push((b as char).to_string());
            i += 1;
        }
    }
    tokens
}

/// Merge a newly observed `ExtractedFunction` into a profile's function table,
/// preferring definition ownership and rejecting conflicting canonical identities.
pub fn merge_extracted_function(
    table: &mut BTreeMap<String, ExtractedFunction>,
    incoming: &ExtractedFunction,
) -> Result<(), CppFrontendError> {
    merge_function(table, incoming, ContextMerge::Eager)
}

enum ContextMerge {
    Eager,
    Sorted,
}

fn merge_function(
    table: &mut BTreeMap<String, ExtractedFunction>,
    incoming: &ExtractedFunction,
    contexts: ContextMerge,
) -> Result<(), CppFrontendError> {
    if let Some(existing) = table.get_mut(&incoming.id) {
        merge_observations(existing, incoming, contexts)
    } else {
        table.insert(incoming.id.clone(), incoming.clone());
        Ok(())
    }
}

fn merge_observations(
    existing: &mut ExtractedFunction,
    incoming: &ExtractedFunction,
    contexts: ContextMerge,
) -> Result<(), CppFrontendError> {
    if existing.qualified_name != incoming.qualified_name
        || existing.canonical_signature != incoming.canonical_signature
        || existing.kind != incoming.kind
    {
        return Err(CppFrontendError::Extraction(format!(
            "conflicting canonical identity for `{}` (USR `{}`)",
            incoming.id, incoming.usr
        )));
    }
    // Switch the complete cursor record before combining observations.
    // Copying just the owner can bind a .cc definition to the header hash.
    let declaration;
    let incoming = if existing.ownership != "definition" && incoming.ownership == "definition" {
        declaration = std::mem::replace(existing, incoming.clone());
        &declaration
    } else {
        incoming
    };
    match contexts {
        ContextMerge::Eager => {
            for tu in &incoming.translation_units {
                if !existing.translation_units.contains(tu) {
                    existing.translation_units.push(tu.clone());
                }
            }
            existing.translation_units.sort();
        }
        // Fresh TU records start with a singleton. After a promotion the
        // displaced declaration can instead contribute a sorted union.
        ContextMerge::Sorted => {
            for tu in &incoming.translation_units {
                if let Err(index) = existing.translation_units.binary_search(tu) {
                    existing.translation_units.insert(index, tu.clone());
                }
            }
        }
    }
    for m in &incoming.macro_owners {
        if !existing.macro_owners.contains(m) {
            existing.macro_owners.push(m.clone());
        }
    }
    existing.macro_owners.sort();
    if existing.references != incoming.references {
        for r in &incoming.references {
            if !existing.references.contains(r) {
                existing.references.push(r.clone());
            }
        }
    }
    existing.references.sort();
    if existing.constraints.is_empty() && !incoming.constraints.is_empty() {
        existing.constraints = incoming.constraints.clone();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn macro_ranges_preserve_offsets_and_accept_equivalent_paths() {
        let root = tempfile::tempdir().unwrap();
        let scope = ScopeFilter::new(root.path(), vec![".".into()], vec![]).unwrap();
        let at = |file: &str, offset| SourceLoc {
            file: file.into(),
            line: 1,
            column: offset + 1,
            offset,
        };
        let file = root.path().join("input.cc");
        let path = file.to_str().unwrap();
        let mut cache = TuFileCache::default();
        for end in [path, "input.cc", "./input.cc"] {
            assert_eq!(
                macro_range(at(path, 7), at(end, 29), &scope, &mut cache),
                Some((at("input.cc", 7), 29))
            );
        }
        assert_eq!(
            macro_range(at(path, 7), at("other.cc", 29), &scope, &mut cache),
            None
        );
        // 4 distinct raw path spellings (`path`, `"input.cc"`, `"./input.cc"`, `"other.cc"`),
        // even though `path` was queried 4 times.
        assert_eq!(cache.canonicalize_calls, 4);
    }

    #[test]
    fn tu_file_cache_canonicalizes_each_distinct_path_once_and_caches_in_scope() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(root.path().join("include/demo")).unwrap();
        std::fs::create_dir_all(root.path().join("tests")).unwrap();
        let hdr = root.path().join("include/demo/a.hh");
        let test_src = root.path().join("tests/t.cc");
        std::fs::write(&hdr, "int a();\n").unwrap();
        std::fs::write(&test_src, "int main() {}\n").unwrap();

        let scope =
            ScopeFilter::new(root.path(), vec!["include".into()], vec![]).unwrap();
        let mut cache = TuFileCache::default();

        let hdr_s = hdr.to_str().unwrap();
        let test_s = test_src.to_str().unwrap();
        for _ in 0..50 {
            let entry = cache.resolve_raw_path(hdr_s, &scope);
            assert_eq!(entry.display_path, "include/demo/a.hh");
            assert_eq!(entry.rel_posix.as_deref(), Some("include/demo/a.hh"));
            assert!(entry.in_scope);

            let out = cache.resolve_raw_path(test_s, &scope);
            assert_eq!(out.display_path, "tests/t.cc");
            assert!(!out.in_scope);

            let anon = normalize_anonymous_locations(
                &format!("(lambda at {hdr_s}:10:4)"),
                &scope,
                &mut cache,
            );
            assert_eq!(anon, "(lambda at include/demo/a.hh:10:4)");
        }
        // Only 2 distinct raw paths ever hit `scope.relative_posix` / `fs::canonicalize`.
        assert_eq!(cache.canonicalize_calls, 2);
    }

    #[test]
    fn check_translation_unit_diagnostics_reports_errors_and_rejects_symlink_deps() {
        let Some(lib_path) = LibClang::find_library_path(None) else {
            return;
        };
        let clang = LibClang::load(Some(&lib_path)).unwrap();

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        std::fs::create_dir_all(root.join("include/demo")).unwrap();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(
            root.join("include/demo/ok.hh"),
            "#pragma once\nnamespace demo { inline int id(int x) noexcept { return x; } }\n",
        )
        .unwrap();
        std::fs::write(
            root.join("src/clean.cc"),
            "#include \"demo/ok.hh\"\nint f() noexcept { return demo::id(1); }\n",
        )
        .unwrap();
        std::fs::write(
            root.join("src/broken.cc"),
            "int broken() { return undeclared_symbol; }\n",
        )
        .unwrap();

        let scope = ScopeFilter::new(
            root,
            vec!["include".into(), "src".into()],
            vec![],
        )
        .unwrap();
        let cc_path = root.join("compile_commands.json");
        std::fs::write(
            &cc_path,
            serde_json::to_string(&serde_json::json!([
                {
                    "directory": root.to_str().unwrap(),
                    "file": "src/clean.cc",
                    "arguments": ["/usr/local/bin/clang++", "-Iinclude", "-std=c++23", "-c", "src/clean.cc"]
                },
                {
                    "directory": root.to_str().unwrap(),
                    "file": "src/broken.cc",
                    "arguments": ["/usr/local/bin/clang++", "-Iinclude", "-std=c++23", "-c", "src/broken.cc"]
                }
            ]))
            .unwrap(),
        )
        .unwrap();
        let db = crate::compile_commands::load_compile_commands(&cc_path, &scope).unwrap();
        let profile = ProfileSpec::new(
            "c++23-dev",
            "c++23",
            "dev",
            ProfileSpec::default_mode_flags("dev"),
        );

        let clean = clang
            .check_translation_unit_diagnostics(&db.entries[0], &profile, &scope)
            .unwrap();
        assert_eq!(clean.file, "src/clean.cc");
        assert!(clean.diagnostics.iter().all(|d| d.severity < 3));

        let broken = clang
            .check_translation_unit_diagnostics(&db.entries[1], &profile, &scope)
            .unwrap();
        assert_eq!(broken.file, "src/broken.cc");
        assert!(broken.diagnostics.iter().any(|d| d.severity >= 3));

        #[cfg(unix)]
        {
            let outside = tempfile::tempdir().unwrap();
            let secret = outside.path().join("secret.hh");
            std::fs::write(&secret, "inline int secret() { return 0; }\n").unwrap();
            std::os::unix::fs::symlink(&secret, root.join("include/demo/sym.hh")).unwrap();
            std::fs::write(
                root.join("src/sym_user.cc"),
                "#include \"demo/sym.hh\"\nint g() { return secret(); }\n",
            )
            .unwrap();
            let sym_cc = root.join("sym_cc.json");
            std::fs::write(
                &sym_cc,
                serde_json::to_string(&serde_json::json!([{
                    "directory": root.to_str().unwrap(),
                    "file": "src/sym_user.cc",
                    "arguments": ["/usr/local/bin/clang++", "-Iinclude", "-std=c++23", "-c", "src/sym_user.cc"]
                }]))
                .unwrap(),
            )
            .unwrap();
            let sym_db = crate::compile_commands::load_compile_commands(&sym_cc, &scope).unwrap();
            let err = clang
                .check_translation_unit_diagnostics(&sym_db.entries[0], &profile, &scope)
                .unwrap_err();
            assert!(
                err.to_string().to_lowercase().contains("symlink"),
                "expected fail-closed symlink error, got: {err}"
            );
        }
    }

    #[test]
    fn macro_lookup_matches_inclusive_scan_in_encounter_order() {
        for endpoints in [
            [(1, 2), (2, 2), (2, 2), (2, 6)],
            [(1, 8), (2, 4), (3, 5), (8, 9)],
            [(4, 5), (1, 5), (2, 6), (7, 8)],
            [(1, 2), (4, 3), (6, 7), (8, u32::MAX)],
        ] {
            let mut macros = MacroExpansions::default();
            for (i, (begin_offset, end_offset)) in endpoints.into_iter().enumerate() {
                macros.ranges.push(MacroOwner {
                    name: i.to_string(),
                    file: "test.cc".into(),
                    line: 1,
                    column: 1,
                    begin_offset,
                    end_offset,
                });
            }
            for offset in (0..=10).chain([u32::MAX]) {
                let expected: Vec<_> = macros
                    .ranges
                    .iter()
                    .filter(|m| (m.begin_offset..=m.end_offset).contains(&offset))
                    .cloned()
                    .collect();
                assert_eq!(macros.owners_at(offset), expected);
            }
        }
    }
}
