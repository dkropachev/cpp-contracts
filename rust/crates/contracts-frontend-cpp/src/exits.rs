//! Streaming Clang JSON AST extractor for C++ layered exit, cleanup, coroutine,
//! and external-boundary safety summaries.
//!
//! Streams `-Xclang -ast-dump=json` output one top-level declaration at a time
//! (using `ast_json::declaration` bounded parsing), preserves Clang's preorder
//! delta-encoded `(file, line)` location cursor, descends into `LambdaExpr`
//! `operator()` definitions (skipping Clang's duplicate `LambdaExpr -> CompoundStmt`
//! mirror), and matches bound targets by exact `(file, line, column, offset)`
//! plus normalized declaration name.
//!
//! Fail-closed guarantees:
//! - Out-of-line declarations with no body (`!has_body && !is_defaulted`) are
//!   never falsely reported as having verified implementation bodies.
//! - Conflicting declarations at the same source offset poison the target ID.
//! - Multiple template instantiations at the exact same source location are
//!   merged conservatively (union of effects/callees, `AND` of `is_noexcept`
//!   and `has_body`), never weakening an observed effect.

use crate::CppFrontendError;
use contracts_schema::canonical_json_sha256;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Cursor};
use std::path::{Path, PathBuf};

/// Compiler-extracted C++ AST exit, RAII cleanup, coroutine, and boundary summary.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CppExitSummary {
    pub kind: String,
    pub name: String,
    pub signature: String,
    pub owner_file: String,
    pub line: u64,
    pub column: u64,
    pub offset: u64,
    pub has_body: bool,
    pub is_defaulted: bool,
    pub is_deleted: bool,
    pub is_pure_virtual: bool,
    pub is_noexcept: bool,
    pub stmt_count: usize,
    pub branch_count: usize,
    pub raii_local_count: usize,
    pub has_loops: bool,
    pub has_goto: bool,
    pub has_throw_expr: bool,
    pub has_uncaught_throw: bool,
    pub has_try_catch: bool,
    pub has_inline_asm: bool,
    pub has_raw_cast: bool,
    pub has_new_delete: bool,
    pub has_coroutine: bool,
    pub suspension_points: usize,
    pub first_party_callees: BTreeSet<String>,
    pub std_callees: BTreeSet<String>,
    pub external_callees: BTreeSet<String>,
    pub ast_body_sha256: String,
}

impl CppExitSummary {
    /// Merge another instantiation at the exact same source location conservatively.
    fn merge_instantiation(&mut self, other: &Self) -> Result<bool, CppFrontendError> {
        if self.kind != other.kind
            || normalize_decl_name(&self.name) != normalize_decl_name(&other.name)
        {
            return Ok(false);
        }
        self.has_body = self.has_body && other.has_body;
        self.is_defaulted = self.is_defaulted && other.is_defaulted;
        self.is_deleted = self.is_deleted || other.is_deleted;
        self.is_pure_virtual = self.is_pure_virtual || other.is_pure_virtual;
        self.is_noexcept = self.is_noexcept && other.is_noexcept;
        self.stmt_count = self.stmt_count.max(other.stmt_count);
        self.branch_count = self.branch_count.max(other.branch_count);
        self.raii_local_count = self.raii_local_count.max(other.raii_local_count);
        self.has_loops |= other.has_loops;
        self.has_goto |= other.has_goto;
        self.has_throw_expr |= other.has_throw_expr;
        self.has_uncaught_throw |= other.has_uncaught_throw;
        self.has_try_catch |= other.has_try_catch;
        self.has_inline_asm |= other.has_inline_asm;
        self.has_raw_cast |= other.has_raw_cast;
        self.has_new_delete |= other.has_new_delete;
        self.has_coroutine |= other.has_coroutine;
        self.suspension_points = self.suspension_points.max(other.suspension_points);
        self.first_party_callees
            .extend(other.first_party_callees.iter().cloned());
        self.std_callees.extend(other.std_callees.iter().cloned());
        self.external_callees
            .extend(other.external_callees.iter().cloned());
        self.ast_body_sha256 = compute_summary_digest(self)?;
        Ok(true)
    }
}

fn compute_summary_digest(s: &CppExitSummary) -> Result<String, CppFrontendError> {
    let payload = serde_json::json!({
        "kind": s.kind,
        "name": s.name,
        "signature": s.signature,
        "has_body": s.has_body,
        "is_defaulted": s.is_defaulted,
        "is_deleted": s.is_deleted,
        "is_pure_virtual": s.is_pure_virtual,
        "is_noexcept": s.is_noexcept,
        "stmt_count": s.stmt_count,
        "branch_count": s.branch_count,
        "raii_local_count": s.raii_local_count,
        "has_loops": s.has_loops,
        "has_goto": s.has_goto,
        "has_throw_expr": s.has_throw_expr,
        "has_uncaught_throw": s.has_uncaught_throw,
        "has_try_catch": s.has_try_catch,
        "has_inline_asm": s.has_inline_asm,
        "has_raw_cast": s.has_raw_cast,
        "has_new_delete": s.has_new_delete,
        "has_coroutine": s.has_coroutine,
        "suspension_points": s.suspension_points,
        "first_party_callees": s.first_party_callees,
        "std_callees": s.std_callees,
        "external_callees": s.external_callees,
    });
    canonical_json_sha256(&payload)
        .map_err(|e| CppFrontendError::NativeReplay(format!("digest failed: {e}")))
}

fn normalize_decl_name(raw: &str) -> &str {
    let trimmed = raw.trim();
    if trimmed.starts_with("operator") {
        trimmed
    } else {
        trimmed.split('<').next().unwrap_or(trimmed)
    }
}

fn decl_name_matches(block: &TargetBlock, kind: &str, node_name: &str) -> bool {
    let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(&block.qualified_name);
    let expected = normalize_decl_name(&tail);
    let actual = normalize_decl_name(node_name);
    if !expected.is_empty() && actual == expected {
        return true;
    }
    if actual == "operator()" && block.qualified_name.ends_with("::operator()") {
        return true;
    }
    // Conversion operators (`CXXConversionDecl`) can spell the target type differently
    // between libclang (`std::basic_string_view<type-parameter-0-0, ...>`) and
    // Clang AST JSON (`basic_string_view<CharT, ...>`).
    kind == "CXXConversionDecl"
        && node_name.starts_with("operator ")
        && block.qualified_name.contains("::operator ")
}

fn is_supported_decl_kind(kind: &str) -> bool {
    matches!(
        kind,
        "CXXConstructorDecl"
            | "CXXMethodDecl"
            | "CXXDestructorDecl"
            | "CXXConversionDecl"
            | "FunctionDecl"
    )
}

fn is_body_node_kind(kind: &str) -> bool {
    matches!(kind, "CompoundStmt" | "CXXTryStmt" | "CoroutineBodyStmt")
}

fn is_noexcept_signature(sig: &str, node: &Value) -> bool {
    if sig.contains("noexcept(false)") {
        return false;
    }
    if sig.contains("noexcept") || sig.contains("throw()") {
        return true;
    }
    node.get("isNoexcept")
        .and_then(Value::as_bool)
        .unwrap_or(false)
}

fn is_catch_all_try_stmt(try_node: &Value) -> bool {
    let Some(inner) = try_node.get("inner").and_then(Value::as_array) else {
        return false;
    };
    inner.iter().any(|child| {
        if child["kind"].as_str() != Some("CXXCatchStmt") {
            return false;
        }
        // In Clang AST JSON, `catch (...)` has no VarDecl child inside CXXCatchStmt.
        child
            .get("inner")
            .and_then(Value::as_array)
            .is_some_and(|c| !c.iter().any(|n| n["kind"].as_str() == Some("VarDecl")))
    })
}

/// Known C/POSIX/third-party FFI symbol prefixes or exact syscall/library names
/// that represent genuine external calls outside first-party/stdlib C++.
fn is_external_c_ffi_symbol(name: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "gnutls_",
        "SSL_",
        "TLS_",
        "EVP_",
        "BIO_",
        "X509_",
        "ERR_",
        "OPENSSL_",
        "CRYPTO_",
        "ares_",
        "LZ4_",
        "hwloc_",
        "io_uring_",
        "numa_",
        "pthread_",
        "epoll_",
        "timerfd_",
        "eventfd",
        "signalfd",
        "inotify_",
        "madvise",
        "mprotect",
        "membarrier",
        "syscall",
        "ioctl",
        "fcntl",
        "setsockopt",
        "getsockopt",
        "getsockname",
        "getpeername",
        "socketpair",
        "sendmsg",
        "recvmsg",
        "sendto",
        "recvfrom",
        "accept4",
        "fallocate",
        "ftruncate",
        "fdatasync",
        "fsync",
        "pread",
        "pwrite",
        "statfs",
        "fstat",
        "lstat",
        "unlink",
        "rename",
        "mkdir",
        "rmdir",
        "dlopen",
        "dlsym",
        "dladdr",
        "dl_iterate_phdr",
        "sigaction",
        "sigprocmask",
        "sigaltstack",
        "clock_gettime",
        "getrusage",
        "getrlimit",
        "setrlimit",
        "prctl",
        "sched_",
        "uname",
        "sysconf",
        "getpagesize",
        "mlock",
        "munlock",
        "mmap",
        "munmap",
        "posix_memalign",
        "aligned_alloc",
        "lttng_",
        "tracepoint",
    ];
    const EXACT: &[&str] = &[
        "open", "openat", "close", "read", "write", "readv", "writev", "socket", "bind",
        "listen", "connect", "accept", "shutdown", "poll", "ppoll", "select", "pipe", "pipe2",
        "dup", "dup2", "dup3", "fork", "execve", "waitpid", "kill", "raise", "malloc", "calloc",
        "realloc", "free", "abort", "_exit",
    ];
    PREFIXES.iter().any(|p| name.starts_with(p)) || EXACT.contains(&name)
}

fn classify_call_node(
    call_node: &Value,
    first_party: &mut BTreeSet<String>,
    std_callees: &mut BTreeSet<String>,
    external: &mut BTreeSet<String>,
) {
    let call_kind = call_node["kind"].as_str().unwrap_or_default();
    let Some(inner) = call_node.get("inner").and_then(Value::as_array) else {
        return;
    };
    let Some(first) = inner.first() else {
        return;
    };

    // Unwrap implicit casts / parens on the callee expression.
    let mut cur = first;
    while matches!(
        cur["kind"].as_str().unwrap_or_default(),
        "ImplicitCastExpr" | "ParenExpr" | "MaterializeTemporaryExpr"
    ) {
        let Some(next) = cur
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        else {
            break;
        };
        cur = next;
    }

    let ck = cur["kind"].as_str().unwrap_or_default();
    match ck {
        "MemberExpr" | "UnresolvedMemberExpr" | "CXXDependentScopeMemberExpr" => {
            let Some(name) = cur["name"].as_str().filter(|s| !s.is_empty()) else {
                return;
            };
            // Inspect receiver object type if available to distinguish std/fmt/boost vs first-party.
            let recv_ty = cur
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(|r| {
                    r["type"]["desugaredQualType"]
                        .as_str()
                        .or_else(|| r["type"]["qualType"].as_str())
                })
                .unwrap_or_default();
            if recv_ty.contains("std::")
                || recv_ty.contains("fmt::")
                || recv_ty.contains("boost::")
                || recv_ty.contains("__gnu_cxx::")
            {
                std_callees.insert(name.to_string());
            } else {
                first_party.insert(name.to_string());
            }
        }
        "DeclRefExpr" => {
            let Some(rd) = cur.get("referencedDecl") else {
                return;
            };
            let Some(name) = rd["name"].as_str().filter(|s| !s.is_empty()) else {
                return;
            };
            let rd_ty = rd["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| rd["type"]["qualType"].as_str())
                .unwrap_or_default();
            if call_kind == "CXXOperatorCallExpr" {
                if rd_ty.contains("std::") || rd_ty.contains("fmt::") || rd_ty.contains("boost::") {
                    std_callees.insert(name.to_string());
                } else {
                    first_party.insert(name.to_string());
                }
                return;
            }
            if is_external_c_ffi_symbol(name) {
                external.insert(name.to_string());
            } else if name.starts_with("std::")
                || name.starts_with("fmt::")
                || name.starts_with("boost::")
                || name.starts_with("__builtin_")
                || rd_ty.contains("std::")
                || rd_ty.contains("fmt::")
            {
                std_callees.insert(name.to_string());
            } else {
                first_party.insert(name.to_string());
            }
        }
        "UnresolvedLookupExpr" => {
            if let Some(name) = cur["name"].as_str().filter(|s| !s.is_empty()) {
                if is_external_c_ffi_symbol(name) {
                    external.insert(name.to_string());
                } else {
                    first_party.insert(name.to_string());
                }
            }
        }
        _ => {}
    }
}

fn is_pointer_c_style_cast(node: &Value) -> bool {
    let qt = node["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| node["type"]["qualType"].as_str())
        .unwrap_or_default();
    qt.contains('*')
}

#[derive(Default)]
struct BodyAudit {
    stmt_count: usize,
    branch_count: usize,
    raii_local_count: usize,
    has_loops: bool,
    has_goto: bool,
    has_throw_expr: bool,
    has_uncaught_throw: bool,
    has_try_catch: bool,
    has_inline_asm: bool,
    has_raw_cast: bool,
    has_new_delete: bool,
    has_coroutine: bool,
    suspension_points: usize,
    first_party_callees: BTreeSet<String>,
    std_callees: BTreeSet<String>,
    external_callees: BTreeSet<String>,
}

fn walk_body(node: &Value, inside_catch_all: bool, audit: &mut BodyAudit) {
    let kind = node["kind"].as_str().unwrap_or_default();
    if kind.ends_with("Stmt") || kind.ends_with("Expr") || kind == "CXXCtorInitializer" {
        audit.stmt_count += 1;
    }

    match kind {
        "IfStmt" | "SwitchStmt" | "ConditionalOperator" | "CXXCatchStmt" => {
            audit.branch_count += 1;
        }
        "ForStmt" | "WhileStmt" | "DoStmt" | "CXXForRangeStmt" => {
            audit.has_loops = true;
            audit.branch_count += 1;
        }
        "GotoStmt" => {
            audit.has_goto = true;
            audit.has_loops = true;
        }
        "CXXThrowExpr" => {
            audit.has_throw_expr = true;
            if !inside_catch_all {
                audit.has_uncaught_throw = true;
            }
        }
        "CXXTryStmt" => {
            audit.has_try_catch = true;
            if is_catch_all_try_stmt(node) {
                if let Some(children) = node.get("inner").and_then(Value::as_array) {
                    if let Some((try_body, handlers)) = children.split_first() {
                        walk_body(try_body, true, audit);
                        for h in handlers {
                            walk_body(h, inside_catch_all, audit);
                        }
                    }
                }
                return;
            }
        }
        "GCCAsmStmt" | "MSAsmStmt" => {
            audit.has_inline_asm = true;
        }
        "CXXReinterpretCastExpr" | "CXXConstCastExpr" => {
            audit.has_raw_cast = true;
        }
        "CStyleCastExpr" if is_pointer_c_style_cast(node) => {
            audit.has_raw_cast = true;
        }
        "CXXNewExpr" | "CXXDeleteExpr" => {
            audit.has_new_delete = true;
        }
        "CoroutineBodyStmt" => {
            // Per C++20 [dcl.fct.def.coroutine], the compiler wraps the coroutine body
            // in `try { ... } catch (...) { promise.unhandled_exception(); }`, so a
            // `throw` inside the coroutine body is captured into the coroutine promise
            // rather than escaping synchronously. Still record `has_throw_expr = true`.
            audit.has_coroutine = true;
            if let Some(children) = node.get("inner").and_then(Value::as_array) {
                for child in children {
                    if matches!(
                        child["kind"].as_str().unwrap_or_default(),
                        "CXXRecordDecl" | "FunctionDecl" | "CXXMethodDecl"
                    ) {
                        continue;
                    }
                    walk_body(child, true, audit);
                }
            }
            return;
        }
        "CoreturnStmt" => {
            audit.has_coroutine = true;
        }
        "CoawaitExpr" | "CoyieldExpr" => {
            audit.has_coroutine = true;
            audit.suspension_points += 1;
        }
        "VarDecl" => {
            if node["storageClass"].as_str() != Some("static") {
                audit.raii_local_count += 1;
            }
        }
        "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" => {
            classify_call_node(
                node,
                &mut audit.first_party_callees,
                &mut audit.std_callees,
                &mut audit.external_callees,
            );
        }
        "LambdaExpr" => {
            // Do not merge a nested lambda's body throws/loops directly into the
            // enclosing function's immediate exit graph; constructing a lambda
            // does not immediately execute its operator().
            return;
        }
        _ => {}
    }

    if let Some(children) = node.get("inner").and_then(Value::as_array) {
        for child in children {
            if matches!(
                child["kind"].as_str().unwrap_or_default(),
                "CXXRecordDecl" | "FunctionDecl" | "CXXMethodDecl"
            ) {
                continue;
            }
            walk_body(child, inside_catch_all, audit);
        }
    }
}

fn build_summary(
    block: &TargetBlock,
    node: &Value,
    line: u64,
    col: u64,
    offset: u64,
) -> Result<CppExitSummary, CppFrontendError> {
    let kind = node["kind"].as_str().unwrap_or_default().to_string();
    let name = node["name"].as_str().unwrap_or_default().to_string();
    let signature = node["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| node["type"]["qualType"].as_str())
        .unwrap_or_default()
        .to_string();
    let is_deleted = node["explicitlyDeleted"] == true;
    let is_defaulted = node["explicitlyDefaulted"] == true
        || node["explicitlyDefaulted"].as_str().is_some()
        || node["isImplicit"] == true;
    let is_pure_virtual = node["pure"] == true;
    let is_noexcept = is_noexcept_signature(&signature, node);

    let mut has_body = false;
    let mut audit = BodyAudit::default();
    if let Some(children) = node.get("inner").and_then(Value::as_array) {
        for child in children {
            let ck = child["kind"].as_str().unwrap_or_default();
            if is_body_node_kind(ck) || ck == "CXXCtorInitializer" {
                has_body = true;
                walk_body(child, false, &mut audit);
            }
        }
    }
    if is_defaulted && !is_deleted && !is_pure_virtual {
        audit.stmt_count = audit.stmt_count.max(1);
    }

    let mut summary = CppExitSummary {
        kind,
        name,
        signature,
        owner_file: block.bind.owner.file.clone(),
        line,
        column: col,
        offset,
        has_body,
        is_defaulted,
        is_deleted,
        is_pure_virtual,
        is_noexcept,
        stmt_count: audit.stmt_count,
        branch_count: audit.branch_count,
        raii_local_count: audit.raii_local_count,
        has_loops: audit.has_loops,
        has_goto: audit.has_goto,
        has_throw_expr: audit.has_throw_expr,
        has_uncaught_throw: audit.has_uncaught_throw,
        has_try_catch: audit.has_try_catch,
        has_inline_asm: audit.has_inline_asm,
        has_raw_cast: audit.has_raw_cast,
        has_new_delete: audit.has_new_delete,
        has_coroutine: audit.has_coroutine,
        suspension_points: audit.suspension_points,
        first_party_callees: audit.first_party_callees,
        std_callees: audit.std_callees,
        external_callees: audit.external_callees,
        ast_body_sha256: String::new(),
    };
    summary.ast_body_sha256 = compute_summary_digest(&summary)?;
    Ok(summary)
}

fn find_lambda_call_operator(lambda_node: &Value) -> Option<&Value> {
    let inner = lambda_node.get("inner").and_then(Value::as_array)?;
    for child in inner {
        if child["kind"].as_str() == Some("CXXRecordDecl") {
            let rec_inner = child.get("inner").and_then(Value::as_array)?;
            for member in rec_inner {
                match member["kind"].as_str().unwrap_or_default() {
                    "CXXMethodDecl" if member["name"].as_str() == Some("operator()") => {
                        return Some(member);
                    }
                    "FunctionTemplateDecl" if member["name"].as_str() == Some("operator()") => {
                        if let Some(ft_inner) = member.get("inner").and_then(Value::as_array) {
                            if let Some(m) = ft_inner.iter().find(|n| {
                                n["kind"].as_str() == Some("CXXMethodDecl")
                                    && n["name"].as_str() == Some("operator()")
                            }) {
                                return Some(m);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

fn update_loc_obj(loc: &Value, cur_file: &mut String, cur_line: &mut Option<u64>) {
    if let Some(f) = loc["file"].as_str() {
        cur_file.clear();
        cur_file.push_str(f);
    }
    if let Some(l) = loc["line"].as_u64() {
        *cur_line = Some(l);
    }
    if let Some(sp) = loc.get("spellingLoc") {
        update_loc_obj(sp, cur_file, cur_line);
    }
    if let Some(ex) = loc.get("expansionLoc") {
        update_loc_obj(ex, cur_file, cur_line);
    }
}

fn resolve_loc_coords(
    loc: &Value,
    cur_file: &str,
    cur_line: Option<u64>,
) -> Option<(PathBuf, u64, u64, u64)> {
    let candidates = [loc, &loc["spellingLoc"], &loc["expansionLoc"]];
    for c in candidates {
        if let (Some(col), Some(offset)) = (c["col"].as_u64(), c["offset"].as_u64()) {
            let file = c["file"].as_str().unwrap_or(cur_file);
            let line = c["line"].as_u64().or(cur_line);
            if !file.is_empty() {
                if let Some(l) = line {
                    return Some((PathBuf::from(file), l, col, offset));
                }
            }
        }
    }
    None
}

fn record_matched_node(
    block: &TargetBlock,
    node: &Value,
    line: u64,
    col: u64,
    offset: u64,
    found: &mut BTreeMap<String, CppExitSummary>,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let id = &block.bind.id;
    if poisoned.contains(id) {
        return Ok(());
    }
    let node_name = node["name"].as_str().unwrap_or_default();
    let node_kind = node["kind"].as_str().unwrap_or_default();
    if !decl_name_matches(block, node_kind, node_name) {
        found.remove(id);
        poisoned.insert(id.clone());
        return Ok(());
    }
    let summary = build_summary(block, node, line, col, offset)?;
    if let Some(existing) = found.get_mut(id) {
        if !existing.has_body && summary.has_body {
            *existing = summary;
        } else if existing.has_body && !summary.has_body {
            // Keep the definition body.
        } else if !existing.merge_instantiation(&summary)? {
            found.remove(id);
            poisoned.insert(id.clone());
        }
    } else {
        found.insert(id.clone(), summary);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn walk_decl(
    node: &Value,
    root: &Path,
    skip_decls: bool,
    cur_file: &mut String,
    cur_line: &mut Option<u64>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>>,
    found: &mut BTreeMap<String, CppExitSummary>,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let kind = node["kind"].as_str().unwrap_or_default();

    // Follow Clang's exact JSON serialization order: `loc`, then `range.begin`,
    // then `range.end`, so the delta-encoded `(cur_file, cur_line)` cursor stays
    // synchronized without `range.end` clobbering `loc` or `range.begin`.
    if let Some(loc) = node.get("loc") {
        update_loc_obj(loc, cur_file, cur_line);
        if !skip_decls && node["isImplicit"] != true && is_supported_decl_kind(kind) {
            if let Some((path, line, col, offset)) =
                resolve_loc_coords(loc, cur_file.as_str(), *cur_line)
            {
                if path.starts_with(root) {
                    if let Some(blocks) = wanted.get(&(path, line, col, offset)) {
                        for &block in blocks {
                            record_matched_node(block, node, line, col, offset, found, poisoned)?;
                        }
                    }
                }
            }
        }
    }

    if let Some(range) = node.get("range") {
        if let Some(begin) = range.get("begin") {
            update_loc_obj(begin, cur_file, cur_line);
            if !skip_decls && kind == "LambdaExpr" {
                if let Some((path, line, col, offset)) =
                    resolve_loc_coords(begin, cur_file.as_str(), *cur_line)
                {
                    if path.starts_with(root) {
                        if let Some(blocks) = wanted.get(&(path, line, col, offset)) {
                            if let Some(op_node) = find_lambda_call_operator(node) {
                                for &block in blocks {
                                    record_matched_node(
                                        block, op_node, line, col, offset, found, poisoned,
                                    )?;
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(end) = range.get("end") {
            update_loc_obj(end, cur_file, cur_line);
        }
    }

    let is_lambda_expr = kind == "LambdaExpr";
    if let Some(inner) = node.get("inner").and_then(Value::as_array) {
        for child in inner {
            let child_skip = skip_decls || (is_lambda_expr && child["kind"] == "CompoundStmt");
            walk_decl(
                child,
                root,
                child_skip,
                cur_file,
                cur_line,
                wanted,
                found,
                poisoned,
            )?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn inspect_chunk(
    root: &Path,
    root_marker: &str,
    part: &str,
    initial_file: &str,
    initial_line: Option<u64>,
    files: &BTreeMap<PathBuf, Vec<String>>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>>,
    found: &mut BTreeMap<String, CppExitSummary>,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let matches_any = if !initial_file.is_empty() {
        files
            .get(Path::new(initial_file))
            .is_some_and(|offsets| offsets.iter().any(|m| part.contains(m)))
            || (part.contains(root_marker)
                && part
                    .split_once("\"file\": \"")
                    .and_then(|(_, r)| r.split_once('"'))
                    .and_then(|(f, _)| files.get(Path::new(f)))
                    .is_some_and(|offsets| offsets.iter().any(|m| part.contains(m))))
    } else {
        part.split_once("\"file\": \"")
            .and_then(|(_, r)| r.split_once('"'))
            .and_then(|(f, _)| files.get(Path::new(f)))
            .is_some_and(|offsets| offsets.iter().any(|m| part.contains(m)))
    };
    if !matches_any {
        return Ok(());
    }

    let trimmed = part.trim().trim_end_matches(',');
    let decl: Value = crate::ast_json::declaration(trimmed).map_err(|e| {
        CppFrontendError::NativeReplay(format!("invalid Clang JSON AST chunk: {e}"))
    })?;

    let mut cur_file = initial_file.to_string();
    let mut cur_line = initial_line;
    walk_decl(
        &decl,
        root,
        false,
        &mut cur_file,
        &mut cur_line,
        wanted,
        found,
        poisoned,
    )
}

fn scan_chunk_last_loc(part: &str, cur_file: &mut String, cur_line: &mut Option<u64>) {
    // Fast linear scan over raw JSON lines to keep Clang's delta-encoded
    // file/line cursor accurate across skipped top-level declarations.
    for l in part.lines() {
        let t = l.trim_start();
        if let Some(rest) = t.strip_prefix("\"file\": \"") {
            if let Some((f, _)) = rest.split_once('"') {
                cur_file.clear();
                cur_file.push_str(f);
            }
        } else if let Some(rest) = t.strip_prefix("\"line\": ") {
            let digits = rest.trim_end_matches(',');
            if let Ok(n) = digits.parse::<u64>() {
                *cur_line = Some(n);
            }
        }
    }
}

/// Stream Clang `-ast-dump=json` output one top-level declaration at a time and
/// extract `CppExitSummary` records for all matched `targets`.
///
/// Supports both `-ast-dump-filter` streams (top-level `{` objects) and
/// unfiltered `TranslationUnitDecl` streams (4-space indented child objects
/// inside `"inner": [ ... ]`) in constant memory.
pub fn extract_from_reader<R: BufRead>(
    root: &Path,
    mut reader: R,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, CppExitSummary>, CppFrontendError> {
    let mut wanted: BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>> = BTreeMap::new();
    let mut files: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
    for &t in targets {
        let (Some(col), Some(offset)) = (t.bind.owner.column, t.bind.owner.offset) else {
            continue;
        };
        let path = root.join(&t.bind.owner.file);
        let key = (path.clone(), t.bind.owner.line as u64, col, offset);
        wanted.entry(key).or_default().push(t);
        files
            .entry(path)
            .or_default()
            .push(format!("\"offset\": {offset}"));
    }

    let root_marker = root.to_string_lossy().into_owned();
    let mut found = BTreeMap::new();
    let mut poisoned = BTreeSet::new();
    let mut chunk = String::new();
    let mut line = String::new();
    let mut started = false;
    let mut tu_mode = false;
    let mut in_tu_inner = false;
    let mut tu_cur_file = String::new();
    let mut tu_cur_line: Option<u64> = None;

    loop {
        line.clear();
        let n = reader.read_line(&mut line).map_err(|e| {
            CppFrontendError::NativeReplay(format!("failed reading Clang AST stream: {e}"))
        })?;
        if n == 0 {
            if !chunk.trim().is_empty() {
                inspect_chunk(
                    root,
                    &root_marker,
                    &chunk,
                    if tu_mode { &tu_cur_file } else { "" },
                    if tu_mode { tu_cur_line } else { None },
                    &files,
                    &wanted,
                    &mut found,
                    &mut poisoned,
                )?;
            }
            break;
        }
        if !tu_mode && started && chunk.len() < 512 && line.contains("\"kind\": \"TranslationUnitDecl\"") {
            tu_mode = true;
            chunk.clear();
            continue;
        }
        if tu_mode {
            if !in_tu_inner {
                if line.trim_start().starts_with("\"inner\": [") {
                    in_tu_inner = true;
                }
                continue;
            }
            if line == "    {\n" || line == "    {\r\n" {
                if !chunk.trim().is_empty() {
                    inspect_chunk(
                        root,
                        &root_marker,
                        &chunk,
                        &tu_cur_file,
                        tu_cur_line,
                        &files,
                        &wanted,
                        &mut found,
                        &mut poisoned,
                    )?;
                    scan_chunk_last_loc(&chunk, &mut tu_cur_file, &mut tu_cur_line);
                    chunk.clear();
                }
                chunk.push_str(&line);
                continue;
            }
            if line == "  ]\n" || line == "  ]\r\n" || line == "}\n" || line == "}\r\n" {
                if !chunk.trim().is_empty() {
                    inspect_chunk(
                        root,
                        &root_marker,
                        &chunk,
                        &tu_cur_file,
                        tu_cur_line,
                        &files,
                        &wanted,
                        &mut found,
                        &mut poisoned,
                    )?;
                    scan_chunk_last_loc(&chunk, &mut tu_cur_file, &mut tu_cur_line);
                    chunk.clear();
                }
                continue;
            }
            if !chunk.is_empty() {
                chunk.push_str(&line);
            }
            continue;
        }
        if line == "{\n" || line == "{\r\n" {
            if started && !chunk.trim().is_empty() {
                inspect_chunk(
                    root,
                    &root_marker,
                    &chunk,
                    "",
                    None,
                    &files,
                    &wanted,
                    &mut found,
                    &mut poisoned,
                )?;
                chunk.clear();
            }
            started = true;
        }
        if started {
            chunk.push_str(&line);
        }
    }
    Ok(found)
}

/// Extract exit summaries from an in-memory Clang `-ast-dump=json` string.
pub fn extract(
    root: &Path,
    ast_json: &str,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, CppExitSummary>, CppFrontendError> {
    extract_from_reader(root, Cursor::new(ast_json.as_bytes()), targets)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target_block(
        name: &str,
        id: &str,
        file: &str,
        line: usize,
        col: usize,
        offset: usize,
    ) -> TargetBlock {
        let src = format!(
            "//@ target {name}\n\
             //@ bind {{\"canonical_signature\":\"void () noexcept\",\"id\":\"{id}\",\"owner\":{{\"column\":{col},\"file\":\"{file}\",\"line\":{line},\"offset\":{offset}}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":4,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
             //@ status ready\n\
             //@ requires true\n\
             //@ ensures true\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             void c_fn() noexcept;\n"
        );
        contracts_sidecar::parse_sidecar_str(&format!("{file}.contracts.hpp"), &src, Some(file))
            .unwrap()
            .target_blocks
            .remove(0)
    }

    #[test]
    fn extracts_noexcept_raii_throw_coroutine_lambda_delta_loc_and_asm_effects() {
        let root = Path::new("/repo");
        let t_ok = target_block("seastar::safe_fn()", "clang:safe", "src/a.cc", 10, 6, 100);
        let t_throw = target_block("seastar::bad_throw()", "clang:throw", "src/a.cc", 20, 6, 200);
        let t_caught =
            target_block("seastar::caught_throw()", "clang:caught", "src/a.cc", 30, 6, 300);
        let t_coro = target_block("seastar::coro_fn()", "clang:coro", "src/a.cc", 40, 6, 400);
        let t_decl = target_block("seastar::decl_only()", "clang:decl", "src/a.cc", 50, 6, 500);
        let t_lambda = target_block(
            "seastar::safe_fn::(lambda at src/a.cc:12:10)::operator()()",
            "clang:lam",
            "src/a.cc",
            12,
            10,
            125,
        );
        let t_def = target_block("seastar::def_ctor()", "clang:def", "src/a.cc", 50, 20, 520);

        let ast = serde_json::json!({
            "kind": "NamespaceDecl",
            "name": "seastar",
            "loc": { "file": "/repo/src/a.cc", "line": 1, "col": 1, "offset": 1 },
            "inner": [
                {
                    "kind": "FunctionDecl",
                    "name": "safe_fn",
                    "loc": { "line": 10, "col": 6, "offset": 100 },
                    "type": { "qualType": "void () noexcept" },
                    "inner": [
                        {
                            "kind": "CompoundStmt",
                            "inner": [
                                { "kind": "VarDecl", "name": "g1" },
                                { "kind": "VarDecl", "name": "g2" },
                                { "kind": "IfStmt", "inner": [] },
                                {
                                    "kind": "LambdaExpr",
                                    "range": {
                                        "begin": { "line": 12, "col": 10, "offset": 125 },
                                        "end": { "line": 12, "col": 22, "offset": 137 }
                                    },
                                    "inner": [
                                        {
                                            "kind": "CXXRecordDecl",
                                            "inner": [
                                                {
                                                    "kind": "CXXMethodDecl",
                                                    "name": "operator()",
                                                    "loc": { "col": 16, "offset": 131 },
                                                    "type": { "qualType": "void () const noexcept" },
                                                    "inner": [
                                                        { "kind": "CompoundStmt", "inner": [] }
                                                    ]
                                                },
                                                {
                                                    "kind": "CXXMethodDecl",
                                                    "name": "__invoke",
                                                    "isImplicit": true,
                                                    "loc": { "line": 12, "col": 10, "offset": 125 },
                                                    "type": { "qualType": "void () noexcept" }
                                                },
                                                {
                                                    "kind": "CXXDestructorDecl",
                                                    "name": "~(lambda)",
                                                    "isImplicit": true,
                                                    "loc": { "line": 12, "col": 10, "offset": 125 },
                                                    "type": { "qualType": "void () noexcept" }
                                                }
                                            ]
                                        },
                                        { "kind": "CompoundStmt", "inner": [] }
                                    ]
                                }
                            ]
                        }
                    ]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "bad_throw",
                    "loc": { "line": 20, "col": 6, "offset": 200 },
                    "type": { "qualType": "void ()" },
                    "inner": [
                        {
                            "kind": "CompoundStmt",
                            "inner": [
                                { "kind": "CXXThrowExpr", "inner": [] },
                                { "kind": "GCCAsmStmt", "inner": [] }
                            ]
                        }
                    ]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "caught_throw",
                    "loc": { "line": 30, "col": 6, "offset": 300 },
                    "type": { "qualType": "void () noexcept" },
                    "inner": [
                        {
                            "kind": "CXXTryStmt",
                            "inner": [
                                {
                                    "kind": "CompoundStmt",
                                    "inner": [
                                        { "kind": "CXXThrowExpr", "inner": [] }
                                    ]
                                },
                                {
                                    "kind": "CXXCatchStmt",
                                    "inner": [
                                        { "kind": "CompoundStmt", "inner": [] }
                                    ]
                                }
                            ]
                        }
                    ]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "coro_fn",
                    "loc": { "line": 40, "col": 6, "offset": 400 },
                    "type": { "qualType": "future<void> ()" },
                    "inner": [
                        {
                            "kind": "CoroutineBodyStmt",
                            "inner": [
                                { "kind": "CoawaitExpr", "inner": [] },
                                { "kind": "CXXThrowExpr", "inner": [] },
                                { "kind": "CoreturnStmt", "inner": [] }
                            ]
                        }
                    ]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "decl_only",
                    "loc": { "line": 50, "col": 6, "offset": 500 },
                    "type": { "qualType": "void () noexcept" }
                },
                {
                    "kind": "CXXConstructorDecl",
                    "name": "def_ctor",
                    "loc": { "col": 20, "offset": 520 },
                    "explicitlyDefaulted": "default",
                    "type": { "qualType": "void () noexcept" }
                }
            ]
        });
        let dump = format!("{}\n", serde_json::to_string_pretty(&ast).unwrap());
        let out = extract(
            root,
            &dump,
            &[&t_ok, &t_throw, &t_caught, &t_coro, &t_decl, &t_lambda, &t_def],
        )
        .unwrap();

        let s_ok = &out["clang:safe"];
        assert!(s_ok.has_body);
        assert!(s_ok.is_noexcept);
        assert_eq!(s_ok.raii_local_count, 2);
        assert_eq!(s_ok.branch_count, 1);
        assert!(!s_ok.has_uncaught_throw);
        assert_eq!(s_ok.ast_body_sha256.len(), 64);

        // Delta-encoded nested lambda extracted cleanly!
        let s_lam = &out["clang:lam"];
        assert!(s_lam.has_body);
        assert!(s_lam.is_noexcept);

        // Delta-encoded `explicitlyDefaulted: "default"` ctor on same line as decl_only!
        let s_def = &out["clang:def"];
        assert!(s_def.is_defaulted);
        assert!(s_def.is_noexcept);

        let s_throw = &out["clang:throw"];
        assert!(s_throw.has_throw_expr);
        assert!(s_throw.has_uncaught_throw);
        assert!(s_throw.has_inline_asm);
        assert!(!s_throw.is_noexcept);

        let s_caught = &out["clang:caught"];
        assert!(s_caught.has_throw_expr);
        assert!(!s_caught.has_uncaught_throw);
        assert!(s_caught.has_try_catch);

        let s_coro = &out["clang:coro"];
        assert!(s_coro.has_coroutine);
        assert_eq!(s_coro.suspension_points, 1);
        assert!(s_coro.has_throw_expr);
        assert!(!s_coro.has_uncaught_throw);

        let s_decl = &out["clang:decl"];
        assert!(!s_decl.has_body);
        assert!(!s_decl.is_defaulted);
    }

    #[test]
    fn poisons_mismatched_declaration_name_at_same_offset() {
        let root = Path::new("/repo");
        let t = target_block("seastar::expected_fn()", "clang:id1", "src/a.cc", 10, 6, 100);
        let ast = serde_json::json!({
            "kind": "FunctionDecl",
            "name": "different_fn",
            "loc": { "file": "/repo/src/a.cc", "line": 10, "col": 6, "offset": 100 },
            "type": { "qualType": "void () noexcept" },
            "inner": [{ "kind": "CompoundStmt", "inner": [] }]
        });
        let dump = format!("{}\n", serde_json::to_string_pretty(&ast).unwrap());
        let out = extract(root, &dump, &[&t]).unwrap();
        assert!(!out.contains_key("clang:id1"));
    }

    #[test]
    fn streams_unfiltered_translation_unit_decl_with_delta_file_cursor() {
        let root = Path::new("/repo");
        let t1 = target_block("fmt::formatter::format()", "clang:fmt1", "src/log.cc", 15, 8, 210);
        let t2 = target_block("(anonymous)::helper()", "clang:anon1", "src/log.cc", 15, 30, 240);
        // Clang emits `kind` before `inner` with 4-space indented child objects.
        let dump = r#"{
  "id": "0x1",
  "kind": "TranslationUnitDecl",
  "inner": [
    {
      "kind": "FunctionDecl",
      "name": "unrelated_sys",
      "loc": {
        "file": "/usr/include/stdio.h",
        "line": 1,
        "col": 1,
        "offset": 1
      }
    },
    {
      "kind": "FunctionDecl",
      "name": "format",
      "loc": {
        "file": "/repo/src/log.cc",
        "line": 15,
        "col": 8,
        "offset": 210
      },
      "type": { "qualType": "void () noexcept" },
      "inner": [{ "kind": "CompoundStmt", "inner": [] }]
    },
    {
      "kind": "FunctionDecl",
      "name": "helper",
      "loc": {
        "col": 30,
        "offset": 240
      },
      "type": { "qualType": "void () noexcept" },
      "inner": [{ "kind": "CompoundStmt", "inner": [] }]
    }
  ]
}
"#;
        let out = extract(root, dump, &[&t1, &t2]).unwrap();
        assert!(out["clang:fmt1"].has_body);
        assert!(out["clang:anon1"].has_body);
        assert_eq!(out["clang:anon1"].line, 15);
    }
}
