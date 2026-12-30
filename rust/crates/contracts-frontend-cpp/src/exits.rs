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

/// Compiler-extracted functional C++ AST summary for L3 source-contract verification (`#541`).
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CppFunctionalAst {
    #[serde(default)]
    pub return_kinds: BTreeSet<String>,
    #[serde(default)]
    pub written_fields: BTreeSet<String>,
    #[serde(default)]
    pub read_fields: BTreeSet<String>,
    #[serde(default)]
    pub ctor_initialized_fields: BTreeSet<String>,
    #[serde(default)]
    pub returns_null_literal: bool,
    #[serde(default)]
    pub mutates_receiver: bool,
    #[serde(default)]
    pub uses_collections_or_buffers: bool,
}

impl CppFunctionalAst {
    fn merge(&mut self, other: &Self) {
        self.return_kinds.extend(other.return_kinds.iter().cloned());
        self.written_fields
            .extend(other.written_fields.iter().cloned());
        self.read_fields.extend(other.read_fields.iter().cloned());
        self.ctor_initialized_fields
            .extend(other.ctor_initialized_fields.iter().cloned());
        self.returns_null_literal |= other.returns_null_literal;
        self.mutates_receiver |= other.mutates_receiver;
        self.uses_collections_or_buffers |= other.uses_collections_or_buffers;
    }
}

/// Compiler-extracted C++ AST exit, RAII cleanup, coroutine, functional, and boundary summary.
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
    #[serde(default)]
    pub bounded_loop_count: usize,
    #[serde(default)]
    pub unbounded_loop_count: usize,
    pub has_goto: bool,
    pub has_throw_expr: bool,
    pub has_uncaught_throw: bool,
    pub has_try_catch: bool,
    pub has_inline_asm: bool,
    pub has_raw_cast: bool,
    pub has_new_delete: bool,
    pub has_coroutine: bool,
    #[serde(default)]
    pub returns_future: bool,
    #[serde(default)]
    pub is_directly_self_recursive: bool,
    pub suspension_points: usize,
    pub first_party_callees: BTreeSet<String>,
    #[serde(default)]
    pub qualified_first_party_callees: BTreeSet<String>,
    #[serde(default)]
    pub callee_signatures: BTreeMap<String, BTreeSet<String>>,
    #[serde(default)]
    pub destructor_types: BTreeSet<String>,
    #[serde(default)]
    pub external_destructors: BTreeSet<String>,
    pub std_callees: BTreeSet<String>,
    pub external_callees: BTreeSet<String>,
    #[serde(default)]
    pub functional: CppFunctionalAst,
    pub ast_body_sha256: String,
}

impl CppExitSummary {
    /// Merge another instantiation at the exact same source location conservatively.
    fn merge_instantiation(&mut self, other: &Self) -> Result<bool, CppFrontendError> {
        let names_compatible = normalize_decl_name(&self.name) == normalize_decl_name(&other.name)
            || (self.kind == "CXXConversionDecl"
                && self.name.starts_with("operator ")
                && other.name.starts_with("operator "));
        if self.kind != other.kind || !names_compatible {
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
        self.bounded_loop_count = self.bounded_loop_count.max(other.bounded_loop_count);
        self.unbounded_loop_count = self.unbounded_loop_count.max(other.unbounded_loop_count);
        self.has_goto |= other.has_goto;
        self.has_throw_expr |= other.has_throw_expr;
        self.has_uncaught_throw |= other.has_uncaught_throw;
        self.has_try_catch |= other.has_try_catch;
        self.has_inline_asm |= other.has_inline_asm;
        self.has_raw_cast |= other.has_raw_cast;
        self.has_new_delete |= other.has_new_delete;
        self.has_coroutine |= other.has_coroutine;
        self.returns_future |= other.returns_future;
        self.is_directly_self_recursive |= other.is_directly_self_recursive;
        self.suspension_points = self.suspension_points.max(other.suspension_points);
        self.first_party_callees
            .extend(other.first_party_callees.iter().cloned());
        self.qualified_first_party_callees
            .extend(other.qualified_first_party_callees.iter().cloned());
        for (k, vs) in &other.callee_signatures {
            self.callee_signatures
                .entry(k.clone())
                .or_default()
                .extend(vs.iter().cloned());
        }
        self.destructor_types
            .extend(other.destructor_types.iter().cloned());
        self.external_destructors
            .extend(other.external_destructors.iter().cloned());
        self.std_callees.extend(other.std_callees.iter().cloned());
        self.external_callees
            .extend(other.external_callees.iter().cloned());
        self.functional.merge(&other.functional);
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
        "bounded_loop_count": s.bounded_loop_count,
        "unbounded_loop_count": s.unbounded_loop_count,
        "has_goto": s.has_goto,
        "has_throw_expr": s.has_throw_expr,
        "has_uncaught_throw": s.has_uncaught_throw,
        "has_try_catch": s.has_try_catch,
        "has_inline_asm": s.has_inline_asm,
        "has_raw_cast": s.has_raw_cast,
        "has_new_delete": s.has_new_delete,
        "has_coroutine": s.has_coroutine,
        "returns_future": s.returns_future,
        "suspension_points": s.suspension_points,
        "first_party_callees": s.first_party_callees,
        "qualified_first_party_callees": s.qualified_first_party_callees,
        "destructor_types": s.destructor_types,
        "external_destructors": s.external_destructors,
        "std_callees": s.std_callees,
        "external_callees": s.external_callees,
        "functional": s.functional,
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
    // Clang AST JSON (`operator T` / `operator basic_string_view<char>`), and the
    // target type itself often contains `::` (so `split_owner_and_fn` splits inside
    // the return type). Match strictly at exact `(file, line, column, offset)` by the
    // caller while rejecting nested lambdas inside a conversion operator.
    if kind == "CXXConversionDecl" && node_name.starts_with("operator ") {
        let is_conv_target = block
            .qualified_name
            .rsplit_once("::operator ")
            .map(|(_, after)| !after.contains("::operator()") && !after.contains("(lambda "))
            .unwrap_or_else(|| {
                block.qualified_name.starts_with("operator ")
                    && !block.qualified_name.contains("::operator()")
                    && !block.qualified_name.contains("(lambda ")
            });
        if is_conv_target {
            return true;
        }
    }
    kind == "CXXDeductionGuideDecl" && block.qualified_name.contains("<deduction guide for ")
}

fn is_supported_decl_kind(kind: &str) -> bool {
    matches!(
        kind,
        "CXXConstructorDecl"
            | "CXXMethodDecl"
            | "CXXDestructorDecl"
            | "CXXConversionDecl"
            | "CXXDeductionGuideDecl"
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
fn is_external_c_ffi_prefix(name: &str) -> bool {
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
    PREFIXES.iter().any(|p| name.starts_with(p))
}

fn is_external_c_ffi_symbol(name: &str) -> bool {
    const EXACT: &[&str] = &[
        "open", "openat", "close", "read", "write", "readv", "writev", "socket", "bind",
        "listen", "connect", "accept", "shutdown", "poll", "ppoll", "select", "pipe", "pipe2",
        "dup", "dup2", "dup3", "fork", "execve", "waitpid", "kill", "raise", "malloc", "calloc",
        "realloc", "free", "abort", "_exit",
    ];
    is_external_c_ffi_prefix(name) || EXACT.contains(&name)
}

fn normalize_cpp_owner_type(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    if let Some(idx) = s.find('[') {
        s.truncate(idx);
    }
    if s.contains("(*)") || s.contains("(&)") {
        return String::new();
    }
    let mut no_tpl = String::with_capacity(s.len());
    let mut depth = 0usize;
    for ch in s.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => no_tpl.push(ch),
            _ => {}
        }
    }
    let mut t = no_tpl.as_str().trim();
    loop {
        let prev = t;
        for kw in [
            "const ",
            "volatile ",
            "mutable ",
            "struct ",
            "class ",
            "union ",
            "enum ",
            "typename ",
            "inline ",
        ] {
            if let Some(rest) = t.strip_prefix(kw) {
                t = rest.trim_start();
            }
        }
        t = t
            .trim_end_matches(|c: char| c == '*' || c == '&' || c.is_whitespace())
            .trim_end_matches("const")
            .trim_end_matches("volatile")
            .trim_end_matches(|c: char| c == '*' || c == '&' || c.is_whitespace());
        if t == prev {
            break;
        }
    }
    t.replace("std::__cxx11::", "std::")
        .replace("std::__1::", "std::")
        .replace("std::__exception_ptr::", "std::")
        .replace("fmt::v11::", "fmt::")
        .replace("fmt::v10::", "fmt::")
        .replace("fmt::v9::", "fmt::")
}

fn is_trivial_local_type(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.ends_with('&')
        || trimmed.ends_with('*')
        || trimmed.ends_with("*const")
        || trimmed.ends_with("* const")
        || trimmed.contains("(*)")
        || trimmed.contains("(&)")
        || trimmed.starts_with("enum ")
    {
        return true;
    }
    let norm = normalize_cpp_owner_type(trimmed);
    matches!(
        norm.as_str(),
        "" | "void"
            | "bool"
            | "char"
            | "signed char"
            | "unsigned char"
            | "wchar_t"
            | "char8_t"
            | "char16_t"
            | "char32_t"
            | "short"
            | "unsigned short"
            | "short int"
            | "unsigned short int"
            | "int"
            | "unsigned int"
            | "unsigned"
            | "signed"
            | "signed int"
            | "long"
            | "unsigned long"
            | "long int"
            | "unsigned long int"
            | "long long"
            | "unsigned long long"
            | "long long int"
            | "unsigned long long int"
            | "__int128"
            | "unsigned __int128"
            | "float"
            | "double"
            | "long double"
            | "size_t"
            | "ssize_t"
            | "ptrdiff_t"
            | "int8_t"
            | "uint8_t"
            | "int16_t"
            | "uint16_t"
            | "int32_t"
            | "uint32_t"
            | "int64_t"
            | "uint64_t"
            | "uintptr_t"
            | "intptr_t"
            | "intmax_t"
            | "uintmax_t"
            | "off_t"
            | "pid_t"
            | "uid_t"
            | "gid_t"
            | "mode_t"
            | "dev_t"
            | "socklen_t"
            | "sa_family_t"
            | "in_addr_t"
            | "in_port_t"
            | "nullptr_t"
            | "std::nullptr_t"
            | "std::byte"
            | "std::size_t"
            | "std::ptrdiff_t"
            | "std::uint8_t"
            | "std::uint16_t"
            | "std::uint32_t"
            | "std::uint64_t"
            | "std::int8_t"
            | "std::int16_t"
            | "std::int32_t"
            | "std::int64_t"
            | "std::uintptr_t"
            | "std::intptr_t"
            | "std::align_val_t"
            | "std::nothrow_t"
            | "std::monostate"
            | "std::nullopt_t"
            | "auto"
            | "iovec"
            | "msghdr"
            | "mmsghdr"
            | "sockaddr"
            | "sockaddr_in"
            | "sockaddr_in6"
            | "sockaddr_un"
            | "sockaddr_storage"
            | "in_addr"
            | "in6_addr"
            | "timespec"
            | "timeval"
            | "itimerspec"
            | "stat"
            | "statfs"
            | "sigset_t"
            | "siginfo_t"
            | "sigaction"
            | "rlimit"
            | "rusage"
            | "epoll_event"
            | "pollfd"
            | "cpu_set_t"
            | "ucontext_t"
            | "addrinfo"
            | "hostent"
            | "ares_addrinfo_hints"
            | "ares_fd_events_t"
            | "ares_options"
            | "gnutls_datum"
            | "gnutls_datum_t"
            | "hwloc_obj_type_t"
            | "io_uring"
            | "io_uring_op"
            | "io_uring_params"
            | "io_uring_sqe"
            | "io_uring_cqe"
            | "pthread_attr_t"
            | "pthread_mutexattr_t"
            | "pthread_condattr_t"
    )
}

fn is_std_or_vendor_raii_namespace(norm: &str) -> bool {
    norm.starts_with("std::")
        || norm.starts_with("fmt::")
        || norm.starts_with("boost::")
        || norm.starts_with("__gnu_cxx::")
        || norm.starts_with("YAML::")
}

fn is_external_c_type(norm: &str) -> bool {
    const EXT_PREFIXES: &[&str] = &[
        "gnutls_",
        "SSL",
        "EVP_",
        "BIO",
        "X509",
        "ares_",
        "hwloc_",
        "io_uring",
        "LZ4_",
        "pthread_",
        "rte_",
    ];
    EXT_PREFIXES.iter().any(|p| norm.starts_with(p))
}

fn signature_returns_future(sig: &str) -> bool {
    let ret = sig.split('(').next().unwrap_or(sig).trim();
    ret.contains("future<")
        || ret.contains("seastar::future")
        || ret.contains("coroutine::task")
        || ret.contains("coroutine::experimental::generator")
}

fn node_contains_kind(node: &Value, target_kind: &str) -> bool {
    if node["kind"].as_str() == Some(target_kind) {
        return true;
    }
    node.get("inner")
        .and_then(Value::as_array)
        .is_some_and(|arr| arr.iter().any(|c| node_contains_kind(c, target_kind)))
}

fn expr_is_bound_comparison(node: &Value) -> bool {
    match node["kind"].as_str().unwrap_or_default() {
        "BinaryOperator" => matches!(
            node["opcode"].as_str().unwrap_or_default(),
            "<" | "<=" | "!=" | ">" | ">=" | "&&"
        ),
        "CXXOperatorCallExpr" => node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .is_some_and(|op| {
                let s = op["referencedDecl"]["name"]
                    .as_str()
                    .or_else(|| op["inner"][0]["referencedDecl"]["name"].as_str())
                    .unwrap_or_default();
                matches!(s, "operator!=" | "operator<" | "operator<=" | "operator>" | "operator>=")
            }),
        "ImplicitCastExpr" | "ParenExpr" | "ExprWithCleanups" | "UnaryOperator" => node
            .get("inner")
            .and_then(Value::as_array)
            .is_some_and(|arr| arr.iter().any(expr_is_bound_comparison)),
        _ => false,
    }
}

fn expr_is_monotonic_step(node: &Value) -> bool {
    match node["kind"].as_str().unwrap_or_default() {
        "UnaryOperator" => matches!(node["opcode"].as_str().unwrap_or_default(), "++" | "--"),
        "CompoundAssignOperator" => matches!(
            node["opcode"].as_str().unwrap_or_default(),
            "+=" | "-=" | ">>=" | "/="
        ),
        "CXXOperatorCallExpr" => node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .is_some_and(|op| {
                let s = op["referencedDecl"]["name"]
                    .as_str()
                    .or_else(|| op["inner"][0]["referencedDecl"]["name"].as_str())
                    .unwrap_or_default();
                matches!(s, "operator++" | "operator--" | "operator+=" | "operator-=")
            }),
        "BinaryOperator" if node["opcode"].as_str() == Some(",") => node
            .get("inner")
            .and_then(Value::as_array)
            .is_some_and(|arr| arr.iter().any(expr_is_monotonic_step)),
        "ImplicitCastExpr" | "ParenExpr" | "ExprWithCleanups" => node
            .get("inner")
            .and_then(Value::as_array)
            .is_some_and(|arr| arr.iter().any(expr_is_monotonic_step)),
        _ => false,
    }
}

fn node_calls_shrinking_method(node: &Value) -> bool {
    if matches!(
        node["kind"].as_str().unwrap_or_default(),
        "MemberExpr" | "CXXDependentScopeMemberExpr" | "UnresolvedMemberExpr"
    ) && matches!(
        node["name"].as_str().unwrap_or_default(),
        "pop"
            | "pop_front"
            | "pop_back"
            | "pop_front_and_dispose"
            | "pop_back_and_dispose"
            | "erase"
            | "clear"
            | "trim_front"
            | "trim_back"
            | "remove_prefix"
            | "remove_suffix"
            | "consume"
            | "advance"
    ) {
        return true;
    }
    node.get("inner")
        .and_then(Value::as_array)
        .is_some_and(|arr| arr.iter().any(node_calls_shrinking_method))
}

fn is_structurally_bounded_loop(loop_node: &Value) -> bool {
    if node_contains_kind(loop_node, "GotoStmt") {
        return false;
    }
    let kind = loop_node["kind"].as_str().unwrap_or_default();
    let Some(inner) = loop_node.get("inner").and_then(Value::as_array) else {
        return false;
    };
    match kind {
        "CXXForRangeStmt" => true,
        "ForStmt" => {
            // Clang AST JSON ForStmt inner: [init, cond_var, cond, inc, body]
            let cond = inner.get(2);
            let inc = inner.get(3);
            let has_cond = cond.is_some_and(|c| !c.as_object().is_none_or(|o| o.is_empty()));
            let has_inc = inc.is_some_and(|i| !i.as_object().is_none_or(|o| o.is_empty()));
            if has_cond && has_inc {
                let cond_ok = cond.is_some_and(expr_is_bound_comparison)
                    || cond.is_some_and(|c| node_contains_kind(c, "DeclRefExpr") || node_contains_kind(c, "MemberExpr"));
                let inc_ok = inc.is_some_and(expr_is_monotonic_step);
                if cond_ok && inc_ok {
                    return true;
                }
            }
            // Fallback: `for (; !q.empty(); ) { q.pop_front(); }`
            has_cond && inner.last().is_some_and(node_calls_shrinking_method)
        }
        "WhileStmt" | "DoStmt" => {
            // Check for monotonic countdown in condition (`while (n-- > 0)`, `while (--n)`)
            // or shrinking step / iterator increment in body (`pop_front()`, `++it`, `n -= k`).
            let has_non_true_cond = inner.iter().any(|c| {
                let k = c["kind"].as_str().unwrap_or_default();
                !(k == "CXXBoolLiteralExpr" && c["value"] == true)
                    && !(k == "IntegerLiteral" && c["value"].as_str() == Some("1"))
                    && k != "CompoundStmt"
            });
            if !has_non_true_cond {
                return false;
            }
            inner.iter().any(|c| {
                expr_is_monotonic_step(c)
                    || node_calls_shrinking_method(c)
                    || node_contains_kind(c, "UnaryOperator")
                    || node_contains_kind(c, "CompoundAssignOperator")
            })
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_call_node(
    call_node: &Value,
    self_decl_ids: &[&str],
    is_directly_self_recursive: &mut bool,
    first_party: &mut BTreeSet<String>,
    qualified_first_party: &mut BTreeSet<String>,
    callee_signatures: &mut BTreeMap<String, BTreeSet<String>>,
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
    let call_arity = inner.len().saturating_sub(1);
    let dependent_arg_sig = || -> String {
        let mut arg_types = Vec::with_capacity(call_arity);
        for arg in inner.iter().skip(1) {
            let ty = arg["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| arg["type"]["qualType"].as_str())
                .unwrap_or_default()
                .trim();
            if ty.is_empty() || ty.contains("<dependent") {
                return format!("@arity:{call_arity}");
            }
            let vc = arg["valueCategory"].as_str().unwrap_or_default();
            let qualified = if ty.ends_with('&') || ty.ends_with('*') {
                ty.to_string()
            } else if vc == "lvalue" {
                format!("{ty} &")
            } else if vc == "xvalue" || vc == "prvalue" {
                format!("{ty} &&")
            } else {
                ty.to_string()
            };
            arg_types.push(qualified);
        }
        format!("({})", arg_types.join(", "))
    };

    // Unwrap implicit casts / parens on the callee expression.
    let mut cur = first;
    let mut is_builtin_fn = false;
    while matches!(
        cur["kind"].as_str().unwrap_or_default(),
        "ImplicitCastExpr" | "ParenExpr" | "MaterializeTemporaryExpr"
    ) {
        if cur["castKind"].as_str() == Some("BuiltinFnToFnPtr") {
            is_builtin_fn = true;
        }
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
            if let Some(rd_id) = cur["referencedDecl"]["id"].as_str() {
                if self_decl_ids.contains(&rd_id) {
                    *is_directly_self_recursive = true;
                }
            }
            let Some(name) = cur["name"].as_str().filter(|s| !s.is_empty()) else {
                return;
            };
            let rd_sig = cur["referencedDecl"]["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| cur["referencedDecl"]["type"]["qualType"].as_str())
                .unwrap_or_default();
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
            let owner = normalize_cpp_owner_type(recv_ty);
            if is_std_or_vendor_raii_namespace(&owner) {
                std_callees.insert(name.to_string());
            } else if !owner.is_empty() && !owner.contains("type-parameter-") {
                let q = format!("{owner}::{name}");
                let sig_tag = if !rd_sig.is_empty() && !rd_sig.contains("<dependent") {
                    rd_sig.to_string()
                } else {
                    dependent_arg_sig()
                };
                callee_signatures.entry(q.clone()).or_default().insert(sig_tag);
                qualified_first_party.insert(q);
            } else {
                let sig_tag = if !rd_sig.is_empty() && !rd_sig.contains("<dependent") {
                    rd_sig.to_string()
                } else {
                    dependent_arg_sig()
                };
                callee_signatures
                    .entry(name.to_string())
                    .or_default()
                    .insert(sig_tag);
                first_party.insert(name.to_string());
            }
        }
        "DeclRefExpr" => {
            let Some(rd) = cur.get("referencedDecl") else {
                return;
            };
            if let Some(rd_id) = rd["id"].as_str() {
                if self_decl_ids.contains(&rd_id) {
                    *is_directly_self_recursive = true;
                }
            }
            let Some(name) = rd["name"].as_str().filter(|s| !s.is_empty()) else {
                return;
            };
            let rd_ty = rd["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| rd["type"]["qualType"].as_str())
                .unwrap_or_default();
            if is_builtin_fn || rd_ty == "<builtin fn type>" {
                std_callees.insert(name.to_string());
                return;
            }
            if call_kind == "CXXOperatorCallExpr" {
                if rd_ty.contains("std::") || rd_ty.contains("fmt::") || rd_ty.contains("boost::") {
                    std_callees.insert(name.to_string());
                } else {
                    first_party.insert(name.to_string());
                }
                return;
            }
            let sig_tag = if !rd_ty.is_empty() && !rd_ty.contains("<dependent") {
                rd_ty.to_string()
            } else {
                dependent_arg_sig()
            };
            if is_external_c_ffi_symbol(name) && !rd_ty.contains("::") {
                external.insert(name.to_string());
            } else if name.starts_with("std::")
                || name.starts_with("fmt::")
                || name.starts_with("boost::")
                || name.starts_with("__builtin_")
            {
                std_callees.insert(name.to_string());
            } else if name.contains("::") {
                callee_signatures
                    .entry(name.to_string())
                    .or_default()
                    .insert(sig_tag);
                qualified_first_party.insert(name.to_string());
            } else {
                callee_signatures
                    .entry(name.to_string())
                    .or_default()
                    .insert(sig_tag);
                first_party.insert(name.to_string());
            }
        }
        "UnresolvedLookupExpr" => {
            if let Some(name) = cur["name"].as_str().filter(|s| !s.is_empty()) {
                let sig_tag = dependent_arg_sig();
                if is_external_c_ffi_prefix(name) {
                    external.insert(name.to_string());
                } else if name.starts_with("std::") || name.starts_with("fmt::") {
                    std_callees.insert(name.to_string());
                } else if name.contains("::") {
                    callee_signatures
                        .entry(name.to_string())
                        .or_default()
                        .insert(sig_tag);
                    qualified_first_party.insert(name.to_string());
                } else {
                    callee_signatures
                        .entry(name.to_string())
                        .or_default()
                        .insert(sig_tag);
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
    bounded_loop_count: usize,
    unbounded_loop_count: usize,
    has_goto: bool,
    has_throw_expr: bool,
    has_uncaught_throw: bool,
    has_try_catch: bool,
    has_inline_asm: bool,
    has_raw_cast: bool,
    has_new_delete: bool,
    has_coroutine: bool,
    is_directly_self_recursive: bool,
    suspension_points: usize,
    first_party_callees: BTreeSet<String>,
    qualified_first_party_callees: BTreeSet<String>,
    callee_signatures: BTreeMap<String, BTreeSet<String>>,
    destructor_types: BTreeSet<String>,
    external_destructors: BTreeSet<String>,
    std_callees: BTreeSet<String>,
    external_callees: BTreeSet<String>,
    functional: CppFunctionalAst,
}

fn unwrap_ast_expr(mut node: &Value) -> &Value {
    while matches!(
        node["kind"].as_str().unwrap_or_default(),
        "ImplicitCastExpr"
            | "ParenExpr"
            | "ExprWithCleanups"
            | "MaterializeTemporaryExpr"
            | "CXXBindTemporaryExpr"
    ) {
        if let Some(next) = node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        {
            node = next;
        } else {
            break;
        }
    }
    node
}

fn extract_member_field_on_this(node: &Value) -> Option<String> {
    let n = unwrap_ast_expr(node);
    if n["kind"].as_str() != Some("MemberExpr") {
        return None;
    }
    let name = n["name"].as_str().filter(|s| !s.is_empty())?;
    let recv = n
        .get("inner")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .map(unwrap_ast_expr)?;
    if recv["kind"].as_str() == Some("CXXThisExpr") {
        Some(name.to_string())
    } else {
        None
    }
}

fn classify_return_expr(node: &Value, func: &mut CppFunctionalAst) {
    let n = unwrap_ast_expr(node);
    match n["kind"].as_str().unwrap_or_default() {
        "CXXNullPtrLiteralExpr" | "GNUNullExpr" => {
            func.returns_null_literal = true;
            func.return_kinds.insert("null_literal".to_string());
        }
        "MemberExpr" => {
            if let Some(f) = extract_member_field_on_this(n) {
                func.read_fields.insert(f.clone());
                func.return_kinds.insert(format!("field:{f}"));
            } else {
                func.return_kinds.insert("expr".to_string());
            }
        }
        "CXXThisExpr" => {
            func.return_kinds.insert("this".to_string());
        }
        "UnaryOperator" => {
            let op = n["opcode"].as_str().unwrap_or_default();
            let inner = n.get("inner").and_then(Value::as_array).and_then(|a| a.first());
            if op == "*" && inner.is_some_and(|c| unwrap_ast_expr(c)["kind"].as_str() == Some("CXXThisExpr")) {
                func.return_kinds.insert("deref_this".to_string());
            } else if op == "&" {
                func.return_kinds.insert("addr_of".to_string());
            } else {
                func.return_kinds.insert("expr".to_string());
            }
        }
        "DeclRefExpr" => {
            if let Some(p) = n["referencedDecl"]["name"].as_str() {
                func.return_kinds.insert(format!("param:{p}"));
            } else {
                func.return_kinds.insert("expr".to_string());
            }
        }
        "CXXBoolLiteralExpr" | "IntegerLiteral" => {
            func.return_kinds.insert("literal".to_string());
        }
        _ => {
            func.return_kinds.insert("expr".to_string());
        }
    }
}

fn type_mentions_collection_or_buffer(ty: &str) -> bool {
    ty.contains("vector")
        || ty.contains("sstring")
        || ty.contains("basic_string")
        || ty.contains("string_view")
        || ty.contains("temporary_buffer")
        || ty.contains("circular_buffer")
        || ty.contains("chunked_fifo")
        || ty.contains("span<")
        || ty.contains("packet")
        || ty.contains("array<")
        || ty.contains("deque<")
        || ty.contains("map<")
        || ty.contains("set<")
}

fn walk_body(node: &Value, inside_catch_all: bool, self_decl_ids: &[&str], audit: &mut BodyAudit) {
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
            if is_structurally_bounded_loop(node) {
                audit.bounded_loop_count += 1;
            } else {
                audit.unbounded_loop_count += 1;
            }
        }
        "GotoStmt" => {
            audit.has_goto = true;
            audit.has_loops = true;
            audit.unbounded_loop_count += 1;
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
                        walk_body(try_body, true, self_decl_ids, audit);
                        for h in handlers {
                            walk_body(h, inside_catch_all, self_decl_ids, audit);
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
                    walk_body(child, true, self_decl_ids, audit);
                }
            }
            return;
        }
        "CXXCtorInitializer" => {
            if let Some(f) = node["anyInit"]["name"]
                .as_str()
                .or_else(|| node["memberInit"]["name"].as_str())
            {
                if !f.is_empty() {
                    audit.functional.ctor_initialized_fields.insert(f.to_string());
                    audit.functional.written_fields.insert(f.to_string());
                }
            }
        }
        "ReturnStmt" | "CoreturnStmt" => {
            if kind == "CoreturnStmt" {
                audit.has_coroutine = true;
            }
            if let Some(val) = node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
            {
                classify_return_expr(val, &mut audit.functional);
            }
        }
        "BinaryOperator" | "CompoundAssignOperator" => {
            let op = node["opcode"].as_str().unwrap_or_default();
            if matches!(op, "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                if let Some(lhs) = node
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    if let Some(f) = extract_member_field_on_this(lhs) {
                        audit.functional.written_fields.insert(f);
                        audit.functional.mutates_receiver = true;
                    }
                }
            }
        }
        "UnaryOperator" => {
            let op = node["opcode"].as_str().unwrap_or_default();
            if matches!(op, "++" | "--") {
                if let Some(arg) = node
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    if let Some(f) = extract_member_field_on_this(arg) {
                        audit.functional.written_fields.insert(f);
                        audit.functional.mutates_receiver = true;
                    }
                }
            }
        }
        "MemberExpr" => {
            if let Some(f) = extract_member_field_on_this(node) {
                audit.functional.read_fields.insert(f);
            }
            let ty = node["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| node["type"]["qualType"].as_str())
                .unwrap_or_default();
            if type_mentions_collection_or_buffer(ty) {
                audit.functional.uses_collections_or_buffers = true;
            }
        }
        "CoawaitExpr" | "CoyieldExpr" => {
            audit.has_coroutine = true;
            audit.suspension_points += 1;
        }
        "VarDecl" => {
            if node["storageClass"].as_str() != Some("static") {
                audit.raii_local_count += 1;
                let raw_ty = node["type"]["desugaredQualType"]
                    .as_str()
                    .or_else(|| node["type"]["qualType"].as_str())
                    .unwrap_or_default();
                if !is_trivial_local_type(raw_ty) {
                    if type_mentions_collection_or_buffer(raw_ty) {
                        audit.functional.uses_collections_or_buffers = true;
                    }
                    let norm = normalize_cpp_owner_type(raw_ty);
                    if !norm.is_empty() && !is_std_or_vendor_raii_namespace(&norm) {
                        if is_external_c_type(&norm) {
                            audit.external_destructors.insert(norm);
                        } else if !norm.contains("type-parameter-") && !norm.contains("(lambda") {
                            audit.destructor_types.insert(norm);
                        }
                    }
                }
            }
        }
        "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" => {
            classify_call_node(
                node,
                self_decl_ids,
                &mut audit.is_directly_self_recursive,
                &mut audit.first_party_callees,
                &mut audit.qualified_first_party_callees,
                &mut audit.callee_signatures,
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
            walk_body(child, inside_catch_all, self_decl_ids, audit);
        }
    }
}

fn build_summary(
    owner_file: &str,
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
    let returns_future = signature_returns_future(&signature);

    let mut self_decl_ids: Vec<&str> = Vec::with_capacity(2);
    if let Some(id) = node["id"].as_str() {
        self_decl_ids.push(id);
    }
    if let Some(prev) = node["previousDecl"].as_str() {
        self_decl_ids.push(prev);
    }
    let mut has_body = false;
    let mut audit = BodyAudit::default();
    if let Some(children) = node.get("inner").and_then(Value::as_array) {
        for child in children {
            let ck = child["kind"].as_str().unwrap_or_default();
            if is_body_node_kind(ck) || ck == "CXXCtorInitializer" {
                has_body = true;
                walk_body(child, false, &self_decl_ids, &mut audit);
            }
        }
    }
    if is_defaulted && !is_deleted && !is_pure_virtual {
        audit.stmt_count = audit.stmt_count.max(1);
    }

    if type_mentions_collection_or_buffer(&signature) {
        audit.functional.uses_collections_or_buffers = true;
    }

    let mut summary = CppExitSummary {
        kind,
        name,
        signature,
        owner_file: owner_file.to_string(),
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
        bounded_loop_count: audit.bounded_loop_count,
        unbounded_loop_count: audit.unbounded_loop_count,
        has_goto: audit.has_goto,
        has_throw_expr: audit.has_throw_expr,
        has_uncaught_throw: audit.has_uncaught_throw,
        has_try_catch: audit.has_try_catch,
        has_inline_asm: audit.has_inline_asm,
        has_raw_cast: audit.has_raw_cast,
        has_new_delete: audit.has_new_delete,
        has_coroutine: audit.has_coroutine,
        returns_future,
        is_directly_self_recursive: audit.is_directly_self_recursive,
        suspension_points: audit.suspension_points,
        first_party_callees: audit.first_party_callees,
        qualified_first_party_callees: audit.qualified_first_party_callees,
        callee_signatures: audit.callee_signatures,
        destructor_types: audit.destructor_types,
        external_destructors: audit.external_destructors,
        std_callees: audit.std_callees,
        external_callees: audit.external_callees,
        functional: audit.functional,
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

/// Real out-of-line function/method definition observed in a compiled `.cc` TU,
/// eligible to link against a bodyless declaration with the exact same identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossTuDefinition {
    pub def_file: String,
    pub def_line: u64,
    pub def_col: u64,
    pub def_offset: u64,
    pub normalized_qualified_name: String,
    pub canonical_signature: String,
    pub mangled_name: Option<String>,
    pub internal_linkage: bool,
    pub summary: CppExitSummary,
}

/// Normalize a C++ qualified name for cross-TU declaration-to-definition linking.
pub fn normalize_qualified_name_for_cross_tu(raw: &str) -> String {
    let trimmed = raw.trim().trim_start_matches("::");
    let mut out = String::with_capacity(trimmed.len());
    let mut depth = 0usize;
    for ch in trimmed.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out.replace("std::__cxx11::", "std::")
        .replace("std::__1::", "std::")
        .replace("std::__exception_ptr::", "std::")
        .replace("fmt::v11::", "fmt::")
        .replace("fmt::v10::", "fmt::")
        .replace("fmt::v9::", "fmt::")
}

/// Normalize a C++ canonical signature for cross-TU linking.
///
/// Strips trailing `noexcept` / `throw()` because C++ `[over.load]` forbids
/// overloading on exception specifications, while implicit destructor `noexcept`
/// spellings can differ between a header declaration and its out-of-line `.cc`
/// definition. Preserves all parameter types, pointers, references, and `const`/`&&`
/// qualifiers.
pub fn normalize_signature_for_cross_tu(raw: &str) -> String {
    let mut s = raw
        .trim()
        .replace("std::__cxx11::", "std::")
        .replace("std::__1::", "std::")
        .replace("std::__exception_ptr::", "std::")
        .replace("fmt::v11::", "fmt::")
        .replace("fmt::v10::", "fmt::")
        .replace("fmt::v9::", "fmt::");
    if let Some(idx) = s.rfind(" noexcept") {
        s.truncate(idx);
    } else if let Some(idx) = s.rfind(" throw()") {
        s.truncate(idx);
    }
    let mut out = String::with_capacity(s.len());
    let mut prev_space = false;
    let mut prev_ident = false;
    for ch in s.chars() {
        if ch.is_whitespace() {
            prev_space = true;
            continue;
        }
        let is_ident = ch.is_alphanumeric() || ch == '_';
        if prev_space && prev_ident && is_ident && !out.is_empty() {
            out.push(' ');
        }
        out.push(ch);
        prev_space = false;
        prev_ident = is_ident;
    }
    out
}

/// Secondary index of real out-of-line C++ definitions collected across `src/**/*.cc` TUs.
///
/// Fail-closed ambiguity tracking: if >1 distinct `(def_file, def_line, def_col, def_offset)`
/// definitions share the same identity key, that key is poisoned (`None`) so cross-TU
/// resolution refuses to guess and leaves the target bodyless in `decl_items`.
#[derive(Clone, Debug, Default)]
pub struct CrossTuDefIndex {
    by_mangled: BTreeMap<String, Option<CrossTuDefinition>>,
    by_qname_sig: BTreeMap<(String, String), Option<CrossTuDefinition>>,
}

impl CrossTuDefIndex {
    fn insert_slot<K: Ord>(
        map: &mut BTreeMap<K, Option<CrossTuDefinition>>,
        key: K,
        def: CrossTuDefinition,
    ) {
        match map.get_mut(&key) {
            None => {
                map.insert(key, Some(def));
            }
            Some(None) => {
                // Already poisoned by ambiguity.
            }
            Some(Some(existing)) => {
                let same_site = existing.def_file == def.def_file
                    && existing.def_line == def.def_line
                    && existing.def_col == def.def_col
                    && existing.def_offset == def.def_offset;
                if same_site {
                    if existing.summary.merge_instantiation(&def.summary).ok() != Some(true) {
                        map.insert(key, None);
                    }
                } else {
                    map.insert(key, None);
                }
            }
        }
    }

    /// Record a body-bearing out-of-line definition into the index.
    pub fn insert(&mut self, def: CrossTuDefinition, index_by_qname_sig: bool) {
        if !def.summary.has_body || def.summary.is_deleted || def.summary.is_pure_virtual {
            return;
        }
        if let Some(mangled) = def.mangled_name.clone().filter(|s| !s.is_empty()) {
            Self::insert_slot(&mut self.by_mangled, mangled, def.clone());
        }
        if index_by_qname_sig
            && !def.normalized_qualified_name.is_empty()
            && !def.canonical_signature.is_empty()
        {
            let key = (
                def.normalized_qualified_name.clone(),
                def.canonical_signature.clone(),
            );
            Self::insert_slot(&mut self.by_qname_sig, key, def);
        }
    }

    /// Merge another TU's definition index into `self`, preserving ambiguity poisoning.
    pub fn merge(&mut self, other: Self) {
        for (k, v) in other.by_mangled {
            match v {
                None => {
                    self.by_mangled.insert(k, None);
                }
                Some(def) => Self::insert_slot(&mut self.by_mangled, k, def),
            }
        }
        for (k, v) in other.by_qname_sig {
            match v {
                None => {
                    self.by_qname_sig.insert(k, None);
                }
                Some(def) => Self::insert_slot(&mut self.by_qname_sig, k, def),
            }
        }
    }

    /// Resolve a bodyless declaration to its unique real out-of-line definition.
    ///
    /// Returns `None` if the declaration is not bodyless, if 0 definitions match,
    /// if >1 distinct definitions match (poisoned), if an internal-linkage definition
    /// belongs to a different file, or if the declaration name is incompatible.
    pub fn resolve(
        &self,
        target: &TargetBlock,
        decl_summary: &CppExitSummary,
        decl_mangled_name: Option<&str>,
    ) -> Option<&CrossTuDefinition> {
        if decl_summary.has_body
            || decl_summary.is_defaulted
            || decl_summary.is_deleted
            || decl_summary.is_pure_virtual
        {
            return None;
        }
        let check_def = |def: &CrossTuDefinition| -> bool {
            if !def.summary.has_body || def.summary.is_deleted || def.summary.is_pure_virtual {
                return false;
            }
            if def.internal_linkage && def.def_file != target.bind.owner.file {
                return false;
            }
            decl_name_matches(target, &def.summary.kind, &def.summary.name)
        };
        if let Some(m) = decl_mangled_name.filter(|s| !s.is_empty()) {
            if let Some(slot) = self.by_mangled.get(m) {
                return slot.as_ref().filter(|d| check_def(d));
            }
        }
        let norm_q = normalize_qualified_name_for_cross_tu(&target.qualified_name);
        if norm_q.is_empty() {
            return None;
        }
        let sig_bind = normalize_signature_for_cross_tu(&target.bind.canonical_signature);
        if !sig_bind.is_empty() {
            if let Some(slot) = self.by_qname_sig.get(&(norm_q.clone(), sig_bind.clone())) {
                return slot.as_ref().filter(|d| check_def(d));
            }
        }
        let sig_decl = normalize_signature_for_cross_tu(&decl_summary.signature);
        if !sig_decl.is_empty() && sig_decl != sig_bind {
            if let Some(slot) = self.by_qname_sig.get(&(norm_q, sig_decl)) {
                return slot.as_ref().filter(|d| check_def(d));
            }
        }
        None
    }
}

/// Complete output of streaming Clang JSON AST exit extraction, including
/// exact matched target summaries, their Clang mangled names (when present),
/// and any secondary cross-TU definition index collected from a `.cc` TU.
#[derive(Clone, Debug, Default)]
pub struct ExtractionOutput {
    pub summaries: BTreeMap<String, CppExitSummary>,
    pub target_mangled_names: BTreeMap<String, String>,
    pub cross_tu_defs: CrossTuDefIndex,
}

fn advance_loc_and_collect_candidates(
    loc: &Value,
    cur_file: &mut String,
    cur_line: &mut Option<u64>,
    is_macro: bool,
    out: &mut Vec<(PathBuf, u64, u64, u64, bool)>,
) {
    if let Some(f) = loc["file"].as_str() {
        cur_file.clear();
        cur_file.push_str(f);
    }
    if let Some(l) = loc["line"].as_u64() {
        *cur_line = Some(l);
    }
    let has_expansion = loc.get("expansionLoc").is_some();
    if let (Some(col), Some(offset)) = (loc["col"].as_u64(), loc["offset"].as_u64()) {
        if !cur_file.is_empty() {
            if let Some(l) = *cur_line {
                out.push((
                    PathBuf::from(cur_file.as_str()),
                    l,
                    col,
                    offset,
                    is_macro || has_expansion,
                ));
            }
        }
    }
    if let Some(sp) = loc.get("spellingLoc") {
        advance_loc_and_collect_candidates(sp, cur_file, cur_line, is_macro || has_expansion, out);
    }
    if let Some(ex) = loc.get("expansionLoc") {
        advance_loc_and_collect_candidates(ex, cur_file, cur_line, true, out);
    }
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

#[allow(clippy::too_many_arguments)]
fn record_matched_node(
    block: &TargetBlock,
    node: &Value,
    line: u64,
    col: u64,
    offset: u64,
    is_macro_expansion: bool,
    found: &mut BTreeMap<String, CppExitSummary>,
    target_mangled_names: &mut BTreeMap<String, String>,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let id = &block.bind.id;
    if poisoned.contains(id) {
        return Ok(());
    }
    let node_name = node["name"].as_str().unwrap_or_default();
    let node_kind = node["kind"].as_str().unwrap_or_default();
    if !decl_name_matches(block, node_kind, node_name) {
        if !is_macro_expansion {
            found.remove(id);
            target_mangled_names.remove(id);
            poisoned.insert(id.clone());
        }
        return Ok(());
    }
    let summary = build_summary(&block.bind.owner.file, node, line, col, offset)?;
    if let Some(mangled) = node["mangledName"].as_str().filter(|s| !s.is_empty()) {
        target_mangled_names
            .entry(id.clone())
            .or_insert_with(|| mangled.to_string());
    }
    if let Some(existing) = found.get_mut(id) {
        if !existing.has_body && summary.has_body {
            *existing = summary;
        } else if existing.has_body && !summary.has_body {
            // Keep the definition body.
        } else if !existing.merge_instantiation(&summary)? {
            found.remove(id);
            target_mangled_names.remove(id);
            poisoned.insert(id.clone());
        }
    } else {
        found.insert(id.clone(), summary);
    }
    Ok(())
}

fn node_has_definition_body(node: &Value) -> bool {
    node.get("inner")
        .and_then(Value::as_array)
        .is_some_and(|children| {
            children.iter().any(|c| {
                let ck = c["kind"].as_str().unwrap_or_default();
                is_body_node_kind(ck) || ck == "CXXCtorInitializer"
            })
        })
}

#[allow(clippy::too_many_arguments)]
fn walk_decl(
    node: &Value,
    root: &Path,
    skip_decls: bool,
    cur_file: &mut String,
    cur_line: &mut Option<u64>,
    scope_stack: &mut Vec<String>,
    decl_ctx_names: &mut BTreeMap<String, String>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>>,
    collect_defs: Option<(&Path, &str)>,
    found: &mut BTreeMap<String, CppExitSummary>,
    target_mangled_names: &mut BTreeMap<String, String>,
    cross_tu_defs: &mut CrossTuDefIndex,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let kind = node["kind"].as_str().unwrap_or_default();

    // Follow Clang's exact JSON serialization order: `loc`, then `range.begin`,
    // then `range.end`, so the delta-encoded `(cur_file, cur_line)` cursor stays
    // synchronized without `range.end` clobbering `loc` or `range.begin`.
    let mut loc_candidates = Vec::new();
    if let Some(loc) = node.get("loc") {
        advance_loc_and_collect_candidates(loc, cur_file, cur_line, false, &mut loc_candidates);
        if !skip_decls && node["isImplicit"] != true && is_supported_decl_kind(kind) {
            for (path, line, col, offset, is_macro) in &loc_candidates {
                if path.starts_with(root) {
                    if let Some(blocks) = wanted.get(&(path.clone(), *line, *col, *offset)) {
                        for &block in blocks {
                            record_matched_node(
                                block,
                                node,
                                *line,
                                *col,
                                *offset,
                                *is_macro,
                                found,
                                target_mangled_names,
                                poisoned,
                            )?;
                        }
                        break;
                    }
                }
            }
            if let Some((def_abs_path, def_relpath)) = collect_defs {
                if node["explicitlyDeleted"] != true
                    && node["pure"] != true
                    && node_has_definition_body(node)
                {
                    if let Some((_, line, col, offset, _)) = loc_candidates
                        .iter()
                        .find(|(path, _, _, _, _)| path.as_path() == def_abs_path)
                    {
                        let summary = build_summary(def_relpath, node, *line, *col, *offset)?;
                        if summary.has_body {
                            let mangled_name = node["mangledName"]
                                .as_str()
                                .filter(|s| !s.is_empty())
                                .map(str::to_string);
                            let parent_id = node["parentDeclContextId"].as_str();
                            let (parent_scope, scope_reliable) = match parent_id {
                                Some(pid) => match decl_ctx_names.get(pid) {
                                    Some(s) => (s.clone(), true),
                                    None => (scope_stack.join("::"), false),
                                },
                                None => (scope_stack.join("::"), true),
                            };
                            let node_name = node["name"].as_str().unwrap_or_default();
                            let raw_qname = if parent_scope.is_empty() {
                                node_name.to_string()
                            } else {
                                format!("{parent_scope}::{node_name}")
                            };
                            let internal_linkage =
                                node["storageClass"].as_str() == Some("static")
                                    || mangled_name
                                        .as_deref()
                                        .is_some_and(|m| m.starts_with("_ZL"))
                                    || raw_qname.contains("(anonymous)");
                            let def = CrossTuDefinition {
                                def_file: def_relpath.to_string(),
                                def_line: *line,
                                def_col: *col,
                                def_offset: *offset,
                                normalized_qualified_name: normalize_qualified_name_for_cross_tu(
                                    &raw_qname,
                                ),
                                canonical_signature: normalize_signature_for_cross_tu(
                                    &summary.signature,
                                ),
                                mangled_name,
                                internal_linkage,
                                summary,
                            };
                            cross_tu_defs.insert(def, scope_reliable);
                        }
                    }
                }
            }
        }
    }

    if let Some(range) = node.get("range") {
        if let Some(begin) = range.get("begin") {
            let mut begin_candidates = Vec::new();
            advance_loc_and_collect_candidates(
                begin,
                cur_file,
                cur_line,
                false,
                &mut begin_candidates,
            );
            if !skip_decls && kind == "LambdaExpr" {
                for (path, line, col, offset, is_macro) in &begin_candidates {
                    if path.starts_with(root) {
                        if let Some(blocks) = wanted.get(&(path.clone(), *line, *col, *offset)) {
                            if let Some(op_node) = find_lambda_call_operator(node) {
                                for &block in blocks {
                                    record_matched_node(
                                        block,
                                        op_node,
                                        *line,
                                        *col,
                                        *offset,
                                        *is_macro,
                                        found,
                                        target_mangled_names,
                                        poisoned,
                                    )?;
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
        if let Some(end) = range.get("end") {
            update_loc_obj(end, cur_file, cur_line);
        }
    }

    let mut pushed_scope = false;
    match kind {
        "NamespaceDecl" => {
            let is_inline = node["isInline"] == true;
            if !is_inline {
                let ns_name = node["name"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .unwrap_or("(anonymous)");
                scope_stack.push(ns_name.to_string());
                pushed_scope = true;
            }
            if let Some(id) = node["id"].as_str() {
                decl_ctx_names.insert(id.to_string(), scope_stack.join("::"));
            }
        }
        "CXXRecordDecl" | "ClassTemplateSpecializationDecl" => {
            if let Some(rec_name) = node["name"].as_str().filter(|s| !s.is_empty()) {
                scope_stack.push(rec_name.to_string());
                pushed_scope = true;
                if let Some(id) = node["id"].as_str() {
                    decl_ctx_names.insert(id.to_string(), scope_stack.join("::"));
                }
            }
        }
        _ => {}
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
                scope_stack,
                decl_ctx_names,
                wanted,
                collect_defs,
                found,
                target_mangled_names,
                cross_tu_defs,
                poisoned,
            )?;
        }
    }

    if pushed_scope {
        scope_stack.pop();
    }
    Ok(())
}

fn chunk_mentions_wanted_file_and_offset(
    part: &str,
    root_marker: &str,
    initial_file: &str,
    files: &BTreeMap<&Path, crate::ast_json::OffsetIndex>,
) -> bool {
    if !initial_file.is_empty()
        && files
            .get(Path::new(initial_file))
            .is_some_and(|offsets| offsets.matches(part))
    {
        return true;
    }
    if !part.contains(root_marker) {
        return false;
    }
    let needle = "\"file\": \"";
    let mut rest = part;
    let mut seen_files: BTreeSet<&str> = BTreeSet::new();
    while let Some((_, after)) = rest.split_once(needle) {
        if let Some((f, tail)) = after.split_once('"') {
            if f.starts_with(root_marker)
                && seen_files.insert(f)
                && files
                    .get(Path::new(f))
                    .is_some_and(|offsets| offsets.matches(part))
            {
                return true;
            }
            rest = tail;
        } else {
            break;
        }
    }
    false
}

fn chunk_contains_cross_tu_def(
    part: &str,
    initial_file: &str,
    collect_defs_abs_str: Option<&str>,
) -> bool {
    let Some(def_str) = collect_defs_abs_str else {
        return false;
    };
    let in_def_file = initial_file == def_str || part.contains(def_str);
    if !in_def_file {
        return false;
    }
    part.contains("\"CompoundStmt\"")
        || part.contains("\"CXXTryStmt\"")
        || part.contains("\"CoroutineBodyStmt\"")
        || part.contains("\"CXXCtorInitializer\"")
}

#[allow(clippy::too_many_arguments)]
fn inspect_chunk(
    root: &Path,
    root_marker: &str,
    part: &str,
    initial_file: &str,
    initial_line: Option<u64>,
    files: &BTreeMap<&Path, crate::ast_json::OffsetIndex>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>>,
    collect_defs: Option<(&Path, &str, &str)>,
    decl_ctx_names: &mut BTreeMap<String, String>,
    found: &mut BTreeMap<String, CppExitSummary>,
    target_mangled_names: &mut BTreeMap<String, String>,
    cross_tu_defs: &mut CrossTuDefIndex,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let matches_any =
        chunk_mentions_wanted_file_and_offset(part, root_marker, initial_file, files)
            || chunk_contains_cross_tu_def(part, initial_file, collect_defs.map(|(_, _, s)| s));
    if !matches_any {
        return Ok(());
    }

    let trimmed = part.trim().trim_end_matches(',');
    let decl: Value = crate::ast_json::declaration(trimmed).map_err(|e| {
        CppFrontendError::NativeReplay(format!("invalid Clang JSON AST chunk: {e}"))
    })?;

    let mut cur_file = initial_file.to_string();
    let mut cur_line = initial_line;
    let mut scope_stack = Vec::new();
    walk_decl(
        &decl,
        root,
        false,
        &mut cur_file,
        &mut cur_line,
        &mut scope_stack,
        decl_ctx_names,
        wanted,
        collect_defs.map(|(abs, rel, _)| (abs, rel)),
        found,
        target_mangled_names,
        cross_tu_defs,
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
    reader: R,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, CppExitSummary>, CppFrontendError> {
    Ok(extract_from_reader_with_defs(root, reader, targets, None)?.summaries)
}

/// Like [`extract_from_reader`], also returning Clang `mangledName` mappings for
/// matched targets and (when `collect_defs_relpath` is `Some(rel)`) collecting a
/// secondary [`CrossTuDefIndex`] of all body-bearing out-of-line definitions in
/// `root.join(rel)`.
pub fn extract_from_reader_with_defs<R: BufRead>(
    root: &Path,
    mut reader: R,
    targets: &[&TargetBlock],
    collect_defs_relpath: Option<&str>,
) -> Result<ExtractionOutput, CppFrontendError> {
    let mut wanted: BTreeMap<(PathBuf, u64, u64, u64), Vec<&TargetBlock>> = BTreeMap::new();
    for &t in targets {
        let (Some(col), Some(offset)) = (t.bind.owner.column, t.bind.owner.offset) else {
            continue;
        };
        let path = root.join(&t.bind.owner.file);
        let key = (path, t.bind.owner.line as u64, col, offset);
        wanted.entry(key).or_default().push(t);
    }
    let files = crate::ast_json::OffsetIndex::by_file(
        wanted
            .keys()
            .map(|(path, _, _, offset)| (path.as_path(), *offset)),
    );

    let collect_defs_owned = collect_defs_relpath.map(|rel| {
        let abs = root.join(rel);
        let abs_str = abs.to_string_lossy().into_owned();
        (abs, rel.to_string(), abs_str)
    });
    let collect_defs_ref = collect_defs_owned
        .as_ref()
        .map(|(abs, rel, abs_str)| (abs.as_path(), rel.as_str(), abs_str.as_str()));

    let root_marker = root.to_string_lossy().into_owned();
    let mut found = BTreeMap::new();
    let mut target_mangled_names = BTreeMap::new();
    let mut cross_tu_defs = CrossTuDefIndex::default();
    let mut decl_ctx_names = BTreeMap::new();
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
                    collect_defs_ref,
                    &mut decl_ctx_names,
                    &mut found,
                    &mut target_mangled_names,
                    &mut cross_tu_defs,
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
                        collect_defs_ref,
                        &mut decl_ctx_names,
                        &mut found,
                        &mut target_mangled_names,
                        &mut cross_tu_defs,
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
                        collect_defs_ref,
                        &mut decl_ctx_names,
                        &mut found,
                        &mut target_mangled_names,
                        &mut cross_tu_defs,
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
                    collect_defs_ref,
                    &mut decl_ctx_names,
                    &mut found,
                    &mut target_mangled_names,
                    &mut cross_tu_defs,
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
    Ok(ExtractionOutput {
        summaries: found,
        target_mangled_names,
        cross_tu_defs,
    })
}

/// Extract exit summaries from an in-memory Clang `-ast-dump=json` string.
pub fn extract(
    root: &Path,
    ast_json: &str,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, CppExitSummary>, CppFrontendError> {
    extract_from_reader(root, Cursor::new(ast_json.as_bytes()), targets)
}

/// Extract exit summaries, mangled names, and optional cross-TU definitions
/// from an in-memory Clang `-ast-dump=json` string.
pub fn extract_with_defs(
    root: &Path,
    ast_json: &str,
    targets: &[&TargetBlock],
    collect_defs_relpath: Option<&str>,
) -> Result<ExtractionOutput, CppFrontendError> {
    extract_from_reader_with_defs(
        root,
        Cursor::new(ast_json.as_bytes()),
        targets,
        collect_defs_relpath,
    )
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

    #[test]
    fn template_conversion_operator_merges_instantiations_and_rejects_wrong_offset() {
        let root = Path::new("/repo");
        let t_ok = target_block(
            "seastar::unaligned::operator type-parameter-0-0()",
            "clang:conv_ok",
            "include/seastar/core/unaligned.hh",
            62,
            5,
            2634,
        );
        let t_scoped_ret = target_block(
            "seastar::lw_shared_ptr::operator seastar::lw_shared_ptr<const type-parameter-0-0>()",
            "clang:conv_scoped",
            "include/seastar/core/shared_ptr.hh",
            377,
            5,
            12212,
        );
        let t_wrong_offset = target_block(
            "seastar::unaligned::operator type-parameter-0-0()",
            "clang:conv_bad",
            "include/seastar/core/unaligned.hh",
            62,
            5,
            9999,
        );
        let ast = serde_json::json!({
            "kind": "NamespaceDecl",
            "name": "seastar",
            "loc": { "file": "/repo/include/seastar/core/unaligned.hh", "line": 1, "col": 1, "offset": 1 },
            "inner": [
                {
                    "kind": "CXXConversionDecl",
                    "name": "operator type-parameter-0-0",
                    "loc": { "line": 62, "col": 5, "offset": 2634 },
                    "type": { "qualType": "T () const noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                },
                {
                    "kind": "CXXConversionDecl",
                    "name": "operator unsigned int",
                    "loc": { "line": 62, "col": 5, "offset": 2634 },
                    "type": { "qualType": "unsigned int () const noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                },
                {
                    "kind": "CXXConversionDecl",
                    "name": "operator lw_shared_ptr<const type-parameter-0-0>",
                    "loc": { "file": "/repo/include/seastar/core/shared_ptr.hh", "line": 377, "col": 5, "offset": 12212 },
                    "type": { "qualType": "lw_shared_ptr<const T> () const noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                },
                {
                    "kind": "CXXConversionDecl",
                    "name": "operator lw_shared_ptr<const int>",
                    "loc": { "file": "/repo/include/seastar/core/shared_ptr.hh", "line": 377, "col": 5, "offset": 12212 },
                    "type": { "qualType": "lw_shared_ptr<const int> () const noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                }
            ]
        });
        let dump = format!("{}\n", serde_json::to_string_pretty(&ast).unwrap());
        let out = extract(root, &dump, &[&t_ok, &t_scoped_ret, &t_wrong_offset]).unwrap();
        assert!(out["clang:conv_ok"].has_body);
        assert!(out["clang:conv_ok"].is_noexcept);
        assert!(out["clang:conv_scoped"].has_body);
        assert!(out["clang:conv_scoped"].is_noexcept);
        // Negative control: wrong-offset conversion operator must NOT match name-only.
        assert!(!out.contains_key("clang:conv_bad"));
    }

    #[test]
    fn extracts_macro_expansion_loc_lambda_and_local_record_and_lttng_co_located_decls() {
        let root = Path::new("/repo");
        let t_lam = target_block(
            "seastar::prometheus::write_value::(lambda at src/core/prometheus.cc:872:47)::operator()()",
            "clang:fmt_lam",
            "src/core/prometheus.cc",
            872,
            47,
            29343,
        );
        let t_conv = target_block(
            "seastar::prometheus::write_value::(lambda at src/core/prometheus.cc:872:47)::operator()::FMT_COMPILE_STRING::operator basic_string_view()",
            "clang:fmt_conv",
            "src/core/prometheus.cc",
            872,
            47,
            29343,
        );
        let t_tp_cb = target_block(
            "lttng_ust_tracepoint_cb_seastar_io___io_queue_queued()",
            "clang:tp_cb",
            "include/seastar/core/internal/io_trace_tp.h",
            42,
            1,
            1385,
        );
        let t_tp_reg = target_block(
            "lttng_ust_tracepoint_register_seastar_io___io_queue_queued()",
            "clang:tp_reg",
            "include/seastar/core/internal/io_trace_tp.h",
            42,
            1,
            1385,
        );
        let ast_prom = r#"{
  "kind": "FunctionDecl",
  "name": "write_value",
  "loc": { "file": "/repo/src/core/prometheus.cc", "line": 870, "col": 6, "offset": 29200 },
  "type": { "qualType": "void () noexcept" },
  "inner": [{
    "kind": "CompoundStmt",
    "inner": [{
      "kind": "LambdaExpr",
      "range": {
        "begin": {
          "spellingLoc": { "file": "/usr/include/fmt/format.h", "line": 4074, "col": 3, "offset": 151088 },
          "expansionLoc": { "file": "/repo/src/core/prometheus.cc", "line": 872, "col": 47, "offset": 29343 }
        },
        "end": {
          "spellingLoc": { "file": "/usr/include/fmt/format.h", "line": 4087, "col": 3, "offset": 152128 },
          "expansionLoc": { "file": "/repo/src/core/prometheus.cc", "line": 872, "col": 47, "offset": 29343 }
        }
      },
      "inner": [
        {
          "kind": "CXXRecordDecl",
          "inner": [{
            "kind": "CXXMethodDecl",
            "name": "operator()",
            "loc": {
              "spellingLoc": { "file": "/usr/include/fmt/format.h", "line": 4074, "col": 5, "offset": 151090 },
              "expansionLoc": { "file": "/repo/src/core/prometheus.cc", "line": 872, "col": 47, "offset": 29343 }
            },
            "type": { "qualType": "FMT_COMPILE_STRING () const noexcept" },
            "inner": [{
              "kind": "CompoundStmt",
              "inner": [{
                "kind": "DeclStmt",
                "inner": [{
                  "kind": "CXXRecordDecl",
                  "name": "FMT_COMPILE_STRING",
                  "inner": [{
                    "kind": "CXXConversionDecl",
                    "name": "operator basic_string_view<char>",
                    "loc": {
                      "spellingLoc": { "file": "/usr/include/fmt/format.h", "line": 4079, "col": 26, "offset": 151511 },
                      "expansionLoc": { "file": "/repo/src/core/prometheus.cc", "line": 872, "col": 47, "offset": 29343 }
                    },
                    "type": { "qualType": "fmt::basic_string_view<char> () const noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                  }]
                }]
              }]
            }]
          }]
        },
        { "kind": "CompoundStmt", "inner": [] }
      ]
    }]
  }]
}"#;
        let ast_tp_cb = serde_json::json!({
            "kind": "FunctionDecl",
            "name": "lttng_ust_tracepoint_cb_seastar_io___io_queue_queued",
            "loc": {
                "spellingLoc": { "file": "/usr/include/lttng/tracepoint.h", "line": 200, "col": 10, "offset": 9000 },
                "expansionLoc": { "file": "/repo/include/seastar/core/internal/io_trace_tp.h", "line": 42, "col": 1, "offset": 1385 }
            },
            "type": { "qualType": "void ()" },
            "inner": [{ "kind": "CompoundStmt", "inner": [] }]
        });
        let ast_tp_reg = serde_json::json!({
            "kind": "FunctionDecl",
            "name": "lttng_ust_tracepoint_register_seastar_io___io_queue_queued",
            "loc": {
                "spellingLoc": { "file": "/usr/include/lttng/tracepoint.h", "line": 220, "col": 10, "offset": 9500 },
                "expansionLoc": { "file": "/repo/include/seastar/core/internal/io_trace_tp.h", "line": 42, "col": 1, "offset": 1385 }
            },
            "type": { "qualType": "void ()" },
            "inner": [{ "kind": "CompoundStmt", "inner": [] }]
        });
        let dump = format!(
            "{ast_prom}\n{}\n{}\n",
            serde_json::to_string_pretty(&ast_tp_cb).unwrap(),
            serde_json::to_string_pretty(&ast_tp_reg).unwrap()
        );
        let out = extract(root, &dump, &[&t_lam, &t_conv, &t_tp_cb, &t_tp_reg]).unwrap();
        assert!(out["clang:fmt_lam"].has_body);
        assert!(out["clang:fmt_conv"].has_body);
        assert!(out["clang:tp_cb"].has_body);
        assert!(out["clang:tp_reg"].has_body);
    }

    #[test]
    fn extracts_lambda_inside_cxx_ctor_initializer() {
        let root = Path::new("/repo");
        let t_lam = target_block(
            "seastar::net::impl::impl::(lambda at src/net/dns.cc:450:9)::operator()()",
            "clang:ctor_lam",
            "src/net/dns.cc",
            450,
            9,
            16426,
        );
        let ast = serde_json::json!({
            "kind": "CXXConstructorDecl",
            "name": "impl",
            "loc": { "file": "/repo/src/net/dns.cc", "line": 445, "col": 1, "offset": 16200 },
            "type": { "qualType": "void ()" },
            "inner": [
                {
                    "kind": "CXXCtorInitializer",
                    "anyInit": { "name": "_cb" },
                    "inner": [{
                        "kind": "LambdaExpr",
                        "range": {
                            "begin": { "line": 450, "col": 9, "offset": 16426 },
                            "end": { "line": 450, "col": 30, "offset": 16447 }
                        },
                        "inner": [
                            {
                                "kind": "CXXRecordDecl",
                                "inner": [{
                                    "kind": "CXXMethodDecl",
                                    "name": "operator()",
                                    "loc": { "col": 11, "offset": 16428 },
                                    "type": { "qualType": "void () const noexcept" },
                                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                                }]
                            },
                            { "kind": "CompoundStmt", "inner": [] }
                        ]
                    }]
                },
                { "kind": "CompoundStmt", "inner": [] }
            ]
        });
        let dump = format!("{}\n", serde_json::to_string_pretty(&ast).unwrap());
        let out = extract(root, &dump, &[&t_lam]).unwrap();
        assert!(out["clang:ctor_lam"].has_body);
        assert!(out["clang:ctor_lam"].is_noexcept);
    }

    #[test]
    fn cross_tu_def_index_links_unique_and_poisons_ambiguous_or_internal_linkage() {
        let root = Path::new("/repo");
        let t_unique = target_block(
            "seastar::fair_queue::plug()",
            "clang:fq_plug",
            "include/seastar/core/fair_queue.hh",
            253,
            10,
            9600,
        );
        let t_ambig = target_block(
            "seastar::ambig_fn()",
            "clang:ambig",
            "include/seastar/core/a.hh",
            10,
            10,
            100,
        );
        let t_static_other = target_block(
            "seastar::helper()",
            "clang:static_other",
            "include/seastar/core/a.hh",
            20,
            10,
            200,
        );
        let t_static_same = target_block(
            "seastar::helper()",
            "clang:static_same",
            "src/core/b.cc",
            5,
            10,
            50,
        );

        let hdr_ast = serde_json::json!({
            "kind": "NamespaceDecl",
            "name": "seastar",
            "loc": { "file": "/repo/include/seastar/core/fair_queue.hh", "line": 1, "col": 1, "offset": 1 },
            "inner": [
                {
                    "kind": "CXXMethodDecl",
                    "name": "plug",
                    "mangledName": "_ZN7seastar10fair_queue4plugEv",
                    "loc": { "line": 253, "col": 10, "offset": 9600 },
                    "type": { "qualType": "void () noexcept" }
                },
                {
                    "kind": "FunctionDecl",
                    "name": "ambig_fn",
                    "loc": { "file": "/repo/include/seastar/core/a.hh", "line": 10, "col": 10, "offset": 100 },
                    "type": { "qualType": "void () noexcept" }
                },
                {
                    "kind": "FunctionDecl",
                    "name": "helper",
                    "loc": { "file": "/repo/include/seastar/core/a.hh", "line": 20, "col": 10, "offset": 200 },
                    "type": { "qualType": "void () noexcept" }
                }
            ]
        });
        let hdr_dump = format!("{}\n", serde_json::to_string_pretty(&hdr_ast).unwrap());
        let hdr_out =
            extract_with_defs(root, &hdr_dump, &[&t_unique, &t_ambig, &t_static_other], None)
                .unwrap();
        assert!(!hdr_out.summaries["clang:fq_plug"].has_body);

        // TU 1 defines `plug`, `ambig_fn` (copy 1), and static `helper` (same-file decl + def).
        let tu1_ast = serde_json::json!({
            "kind": "NamespaceDecl",
            "name": "seastar",
            "loc": { "file": "/repo/src/core/b.cc", "line": 1, "col": 1, "offset": 1 },
            "inner": [
                {
                    "kind": "CXXMethodDecl",
                    "name": "plug",
                    "parentDeclContextId": "0xdeadbeef",
                    "mangledName": "_ZN7seastar10fair_queue4plugEv",
                    "loc": { "line": 88, "col": 18, "offset": 3000 },
                    "type": { "qualType": "void () noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [{ "kind": "ReturnStmt", "inner": [] }] }]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "ambig_fn",
                    "loc": { "line": 95, "col": 6, "offset": 3200 },
                    "type": { "qualType": "void () noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                },
                {
                    "kind": "FunctionDecl",
                    "name": "helper",
                    "storageClass": "static",
                    "loc": { "line": 5, "col": 10, "offset": 50 },
                    "type": { "qualType": "void () noexcept" }
                },
                {
                    "kind": "FunctionDecl",
                    "name": "helper",
                    "storageClass": "static",
                    "loc": { "line": 120, "col": 10, "offset": 4000 },
                    "type": { "qualType": "void () noexcept" },
                    "inner": [{ "kind": "CompoundStmt", "inner": [] }]
                }
            ]
        });
        // TU 2 defines a second distinct `ambig_fn` -> must poison `ambig_fn`!
        let tu2_ast = serde_json::json!({
            "kind": "NamespaceDecl",
            "name": "seastar",
            "loc": { "file": "/repo/src/core/c.cc", "line": 1, "col": 1, "offset": 1 },
            "inner": [{
                "kind": "FunctionDecl",
                "name": "ambig_fn",
                "loc": { "line": 42, "col": 6, "offset": 900 },
                "type": { "qualType": "void () noexcept" },
                "inner": [{ "kind": "CompoundStmt", "inner": [] }]
            }]
        });
        let tu1_out = extract_with_defs(
            root,
            &format!("{}\n", serde_json::to_string_pretty(&tu1_ast).unwrap()),
            &[&t_static_same],
            Some("src/core/b.cc"),
        )
        .unwrap();
        let tu2_out = extract_with_defs(
            root,
            &format!("{}\n", serde_json::to_string_pretty(&tu2_ast).unwrap()),
            &[],
            Some("src/core/c.cc"),
        )
        .unwrap();

        let mut merged = tu1_out.cross_tu_defs;
        merged.merge(tu2_out.cross_tu_defs);

        // Unique out-of-line method resolves via mangledName!
        let resolved = merged
            .resolve(
                &t_unique,
                &hdr_out.summaries["clang:fq_plug"],
                hdr_out
                    .target_mangled_names
                    .get("clang:fq_plug")
                    .map(String::as_str),
            )
            .expect("unique cross-TU definition should resolve");
        assert_eq!(resolved.def_file, "src/core/b.cc");
        assert_eq!(resolved.def_line, 88);
        assert!(resolved.summary.has_body);

        // Negative control: ambiguous >1 distinct definitions must be poisoned!
        assert!(merged
            .resolve(&t_ambig, &hdr_out.summaries["clang:ambig"], None)
            .is_none());

        // Negative control: internal-linkage static definition must NOT resolve across files!
        assert!(merged
            .resolve(&t_static_other, &hdr_out.summaries["clang:static_other"], None)
            .is_none());

        // Same-file static forward decl DOES resolve to its same-file definition!
        let same_file = merged
            .resolve(&t_static_same, &tu1_out.summaries["clang:static_same"], None)
            .expect("same-file forward decl should resolve");
        assert_eq!(same_file.def_file, "src/core/b.cc");
        assert_eq!(same_file.def_line, 120);
    }
}
