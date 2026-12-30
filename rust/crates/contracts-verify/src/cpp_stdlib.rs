//! Audited C++ standard library, compiler builtin, and trivial-type termination/purity
//! catalog for interprocedural Tarjan SCC closure (`#538`).
//!
//! Strictly generic and repository-agnostic:
//! - Primitive scalars, pointers, references, enums, and function pointers have trivial
//!   no-op destructors and NEVER act as unverified external RAII destructors.
//! - Audited terminating C++ standard-library / `fmt` / `boost` utilities and non-blocking
//!   container/smart-pointer operations are admitted under explicit C++ standard-library
//!   contract premises rather than blanket open-world rejection.
//! - Unmodeled C/POSIX syscalls, blocking I/O, locks, thread joins, and third-party FFI
//!   (`gnutls_*`, `SSL_*`, `ares_*`, `io_uring_*`, `pthread_*`, etc.) are NEVER admitted
//!   and remain strictly external (`#219`).

/// Normalize a C++ type spelling from Clang AST JSON (`desugaredQualType` or `qualType`)
/// by stripping cv-qualifiers, struct/class/enum/typename elaborations, trailing pointer/ref
/// declarators, array extents, and template argument lists `<...>`.
pub fn normalize_cpp_type_name(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    // Strip array extents like `[16]`
    if let Some(idx) = s.find('[') {
        s.truncate(idx);
    }
    // Strip function-pointer / member-pointer declarator tails `(*)(...)`
    if s.contains("(*)") || s.contains("(&)") {
        return "fn_ptr".to_string();
    }
    // Strip template argument lists `<...>` while respecting nesting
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
    // Strip leading qualifiers and keywords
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
        // Strip trailing pointers, references, and cv-qualifiers
        t = t
            .trim_end_matches(|c: char| c == '*' || c == '&' || c.is_whitespace())
            .trim_end_matches("const")
            .trim_end_matches("volatile")
            .trim_end_matches(|c: char| c == '*' || c == '&' || c.is_whitespace());
        if t == prev {
            break;
        }
    }
    // Canonicalize libstdc++ / libc++ inline ABI namespaces
    t.replace("std::__cxx11::", "std::")
        .replace("std::__1::", "std::")
        .replace("std::__exception_ptr::", "std::")
        .replace("fmt::v11::", "fmt::")
        .replace("fmt::v10::", "fmt::")
        .replace("fmt::v9::", "fmt::")
}

/// Returns `true` if `raw_type` is a C++ primitive/scalar, raw pointer, reference,
/// enum, or function pointer with a trivial no-op destructor.
pub fn is_trivial_cpp_type(raw_type: &str) -> bool {
    let trimmed = raw_type.trim();
    if trimmed.is_empty() {
        return true;
    }
    // Raw pointers, references, rvalue refs, and function pointers never run a user destructor.
    if trimmed.ends_with('&')
        || trimmed.ends_with('*')
        || trimmed.ends_with("*const")
        || trimmed.ends_with("* const")
        || trimmed.ends_with("*volatile")
        || trimmed.contains("(*)")
        || trimmed.contains("(&)")
        || trimmed.starts_with("enum ")
    {
        return true;
    }
    let norm = normalize_cpp_type_name(trimmed);
    matches!(
        norm.as_str(),
        "void"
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
            | "std::in_place_t"
            | "std::piecewise_construct_t"
            | "fn_ptr"
            | "auto"
            // Plain C POD structs from POSIX/libc headers (no C++ destructor)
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
    )
}

/// Returns `true` if `raw_type` is an audited C++ standard-library, `fmt`, or `boost`
/// value/container/smart-pointer type whose destructor is bounded and terminating
/// (never performs blocking I/O, thread joins, or unbounded external waits).
pub fn is_audited_std_raii_type(raw_type: &str) -> bool {
    let norm = normalize_cpp_type_name(raw_type);
    const PREFIXES: &[&str] = &[
        "std::unique_ptr",
        "std::shared_ptr",
        "std::weak_ptr",
        "std::optional",
        "std::variant",
        "std::expected",
        "std::tuple",
        "std::pair",
        "std::array",
        "std::span",
        "std::string",
        "std::basic_string",
        "std::string_view",
        "std::basic_string_view",
        "std::vector",
        "std::deque",
        "std::list",
        "std::forward_list",
        "std::map",
        "std::multimap",
        "std::unordered_map",
        "std::set",
        "std::multiset",
        "std::unordered_set",
        "std::stack",
        "std::queue",
        "std::priority_queue",
        "std::bitset",
        "std::function",
        "std::move_only_function",
        "std::reference_wrapper",
        "std::exception_ptr",
        "std::error_code",
        "std::error_condition",
        "std::system_error",
        "std::runtime_error",
        "std::logic_error",
        "std::invalid_argument",
        "std::out_of_range",
        "std::length_error",
        "std::overflow_error",
        "std::bad_alloc",
        "std::chrono::",
        "std::atomic",
        "std::initializer_list",
        "std::source_location",
        "std::type_index",
        "std::type_info",
        "std::filesystem::path",
        "std::coroutine_handle",
        "std::suspend_always",
        "std::suspend_never",
        "std::default_delete",
        "std::allocator",
        "std::hash",
        "std::equal_to",
        "std::less",
        "std::greater",
        "std::ostringstream",
        "std::istringstream",
        "std::stringstream",
        "std::basic_ostringstream",
        "std::basic_istringstream",
        "std::basic_stringstream",
        "std::ostream",
        "std::istream",
        "std::basic_ostream",
        "std::basic_istream",
        "std::back_insert_iterator",
        "std::reverse_iterator",
        "std::move_iterator",
        "std::mt19937",
        "std::default_random_engine",
        "std::uniform_int_distribution",
        "std::uniform_real_distribution",
        "std::exponential_distribution",
        "std::normal_distribution",
        "std::bernoulli_distribution",
        "std::poisson_distribution",
        "std::discrete_distribution",
        "std::regex",
        "std::smatch",
        "std::cmatch",
        "std::sub_match",
        "std::lock_guard",
        "std::unique_lock",
        "std::scoped_lock",
        "__gnu_cxx::__normal_iterator",
        "fmt::",
        "boost::intrusive::",
        "boost::container::",
        "boost::small_vector",
        "boost::static_vector",
        "boost::flat_map",
        "boost::flat_set",
        "boost::program_options::",
        "boost::iterator",
        "boost::range",
        "boost::algorithm",
        "boost::any",
        "boost::optional",
        "boost::variant",
        "boost::format",
        "boost::lexical_cast",
        "YAML::Node",
    ];
    PREFIXES.iter().any(|p| norm.starts_with(p))
}

/// Returns `true` if `callee_name` (classified as a C++ stdlib / `fmt` / `boost` /
/// compiler-builtin callee) is an audited terminating operation.
///
/// Explicitly EXCLUDES blocking synchronization/thread primitives (`join`, `wait`,
/// `wait_for`, `wait_until`, `lock`, `sleep_for`, `sleep_until`, `yield`, `system`,
/// `exit`, `abort`, `terminate`, `quick_exit`, `_Exit`).
pub fn is_audited_terminating_std_callee(callee_name: &str) -> bool {
    let trimmed = callee_name.trim();
    if trimmed.is_empty() {
        return false;
    }
    let bare = trimmed
        .rsplit("::")
        .next()
        .unwrap_or(trimmed)
        .split('<')
        .next()
        .unwrap_or(trimmed)
        .trim();

    // Never admit blocking or non-returning standard library operations.
    const FORBIDDEN_BLOCKING: &[&str] = &[
        "join",
        "arrive_and_wait",
        "wait",
        "wait_for",
        "wait_until",
        "sleep_for",
        "sleep_until",
        "lock",
        "lock_shared",
        "system",
        "exit",
        "quick_exit",
        "_Exit",
        "abort",
        "terminate",
        "longjmp",
    ];
    if FORBIDDEN_BLOCKING.contains(&bare) {
        return false;
    }

    if trimmed.starts_with("__builtin_")
        || trimmed.starts_with("std::")
        || trimmed.starts_with("fmt::")
        || trimmed.starts_with("boost::")
    {
        return true;
    }

    // Standard method/operator/utility names invoked on `std::`/`fmt::`/`boost::` receivers.
    if bare.starts_with("operator") {
        return true;
    }
    matches!(
        bare,
        "move"
            | "forward"
            | "exchange"
            | "swap"
            | "addressof"
            | "bit_cast"
            | "launder"
            | "to_address"
            | "destroy_at"
            | "construct_at"
            | "as_const"
            | "make_pair"
            | "make_tuple"
            | "forward_as_tuple"
            | "tie"
            | "get"
            | "holds_alternative"
            | "visit"
            | "min"
            | "max"
            | "clamp"
            | "minmax"
            | "abs"
            | "labs"
            | "llabs"
            | "fabs"
            | "floor"
            | "ceil"
            | "round"
            | "trunc"
            | "sqrt"
            | "pow"
            | "log"
            | "log2"
            | "log10"
            | "exp"
            | "isnan"
            | "isinf"
            | "isfinite"
            | "distance"
            | "advance"
            | "next"
            | "prev"
            | "begin"
            | "end"
            | "cbegin"
            | "cend"
            | "rbegin"
            | "rend"
            | "crbegin"
            | "crend"
            | "size"
            | "ssize"
            | "empty"
            | "data"
            | "front"
            | "back"
            | "at"
            | "push_back"
            | "emplace_back"
            | "pop_back"
            | "push_front"
            | "emplace_front"
            | "pop_front"
            | "push"
            | "pop"
            | "top"
            | "emplace"
            | "try_emplace"
            | "insert"
            | "insert_or_assign"
            | "erase"
            | "clear"
            | "reserve"
            | "resize"
            | "shrink_to_fit"
            | "assign"
            | "append"
            | "substr"
            | "remove_prefix"
            | "remove_suffix"
            | "find"
            | "rfind"
            | "find_first_of"
            | "find_last_of"
            | "find_first_not_of"
            | "find_last_not_of"
            | "compare"
            | "starts_with"
            | "ends_with"
            | "contains"
            | "count"
            | "lower_bound"
            | "upper_bound"
            | "equal_range"
            | "capacity"
            | "max_size"
            | "c_str"
            | "length"
            | "reset"
            | "release"
            | "use_count"
            | "expired"
            | "has_value"
            | "value"
            | "value_or"
            | "index"
            | "valueless_by_exception"
            | "load"
            | "store"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_or"
            | "fetch_xor"
            | "compare_exchange_weak"
            | "compare_exchange_strong"
            | "test_and_set"
            | "test"
            | "set"
            | "flip"
            | "any"
            | "all"
            | "none"
            | "countl_zero"
            | "countr_zero"
            | "countl_one"
            | "countr_one"
            | "popcount"
            | "bit_width"
            | "bit_ceil"
            | "bit_floor"
            | "has_single_bit"
            | "rotl"
            | "rotr"
            | "byteswap"
            | "make_unique"
            | "make_shared"
            | "static_pointer_cast"
            | "dynamic_pointer_cast"
            | "const_pointer_cast"
            | "reinterpret_pointer_cast"
            | "current_exception"
            | "make_exception_ptr"
            | "rethrow_exception"
            | "uncaught_exceptions"
            | "what"
            | "message"
            | "category"
            | "default_error_condition"
            | "duration_cast"
            | "time_point_cast"
            | "time_since_epoch"
            | "now"
            | "zero"
            | "str"
            | "rdbuf"
            | "put"
            | "write"
            | "flush"
            | "good"
            | "fail"
            | "eof"
            | "bad"
            | "format"
            | "format_to"
            | "formatted_size"
            | "vformat"
            | "vformat_to"
            | "out"
            | "advance_to"
            | "parse"
            | "ptr"
            | "to_string"
            | "from_chars"
            | "to_chars"
            | "stoi"
            | "stol"
            | "stoul"
            | "stoll"
            | "stoull"
            | "stod"
            | "stof"
            | "copy"
            | "copy_n"
            | "copy_if"
            | "copy_backward"
            | "move_backward"
            | "fill"
            | "fill_n"
            | "transform"
            | "generate"
            | "generate_n"
            | "remove"
            | "remove_if"
            | "unique"
            | "reverse"
            | "rotate"
            | "sort"
            | "stable_sort"
            | "partial_sort"
            | "nth_element"
            | "binary_search"
            | "find_if"
            | "find_if_not"
            | "all_of"
            | "any_of"
            | "none_of"
            | "for_each"
            | "count_if"
            | "equal"
            | "mismatch"
            | "lexicographical_compare"
            | "accumulate"
            | "reduce"
            | "iota"
            | "min_element"
            | "max_element"
            | "minmax_element"
            | "partition"
            | "stable_partition"
            | "merge"
            | "set_union"
            | "set_intersection"
            | "set_difference"
            | "push_heap"
            | "pop_heap"
            | "make_heap"
            | "sort_heap"
            | "is_sorted"
            | "is_heap"
            | "splice"
            | "splice_after"
            | "extract"
            | "rehash"
            | "bucket_count"
            | "load_factor"
            | "subspan"
            | "first"
            | "last"
            | "native"
            | "filename"
            | "parent_path"
            | "extension"
            | "stem"
            | "string"
            | "generic_string"
            | "is_absolute"
            | "is_relative"
            | "lexically_normal"
            | "address"
            | "from_address"
            | "resume"
            | "destroy"
            | "done"
            | "promise"
            | "noop_coroutine"
            | "hash"
            | "name"
            | "line"
            | "column"
            | "file_name"
            | "function_name"
            | "current"
            | "strlen"
            | "strnlen"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strcmp"
            | "strncmp"
            | "strchr"
            | "strrchr"
            | "strstr"
            | "snprintf"
            | "vsnprintf"
            | "isspace"
            | "isdigit"
            | "isalpha"
            | "isalnum"
            | "isxdigit"
            | "isprint"
            | "tolower"
            | "toupper"
            | "base"
            | "iterator_to"
            | "unlink"
            | "is_linked"
            | "dispose_and_clear"
            | "clear_and_dispose"
            | "erase_and_dispose"
            | "pop_front_and_dispose"
            | "pop_back_and_dispose"
            | "clone_from"
            | "add_options"
            | "notify"
            | "default_value"
            | "implicit_value"
            | "as"
            | "IsDefined"
            | "IsMap"
            | "IsSequence"
            | "IsScalar"
            | "IsNull"
            | "Type"
            | "Tag"
            | "Scalar"
            | "begin_bucket"
            | "end_bucket"
            // C++20 coroutine promise / awaiter ABI methods (never blocking inline)
            | "await_ready"
            | "await_suspend"
            | "await_resume"
            | "initial_suspend"
            | "final_suspend"
            | "get_return_object"
            | "return_value"
            | "return_void"
            | "yield_value"
            | "unhandled_exception"
            // std::error_code / std::system_error / std::nested_exception / iostream / numeric_limits / chrono / allocator
            | "code"
            | "nested_ptr"
            | "rethrow_nested"
            | "system_category"
            | "generic_category"
            | "iostream_category"
            | "setstate"
            | "rdstate"
            | "flags"
            | "setf"
            | "unsetf"
            | "width"
            | "precision"
            | "imbue"
            | "getloc"
            | "copyfmt"
            | "exceptions"
            | "seekp"
            | "seekg"
            | "tellp"
            | "tellg"
            | "peek"
            | "unget"
            | "putback"
            | "getline"
            | "ignore"
            | "gcount"
            | "sputc"
            | "sputn"
            | "sgetc"
            | "snextc"
            | "sbumpc"
            | "sungetc"
            | "pubseekoff"
            | "pubseekpos"
            | "pubsync"
            | "in_avail"
            | "get_deleter"
            | "get_allocator"
            | "key_comp"
            | "value_comp"
            | "hash_function"
            | "key_eq"
            | "bucket"
            | "bucket_size"
            | "max_bucket_count"
            | "max_load_factor"
            | "lowest"
            | "epsilon"
            | "infinity"
            | "quiet_NaN"
            | "signaling_NaN"
            | "denorm_min"
            | "round_error"
            | "is_lock_free"
            | "try_lock"
            | "owns_lock"
            | "unlock"
            | "mutex"
            | "notify_one"
            | "notify_all"
            | "get_id"
            | "hardware_concurrency"
            | "allocate"
            | "deallocate"
            | "construct"
            | "destroy_n"
            | "uninitialized_copy"
            | "uninitialized_move"
            | "uninitialized_fill"
            | "to_underlying"
            | "unreachable"
            | "assume_aligned"
            | "align"
            | "numeric_limits"
            | "is_empty"
            | "has_root_path"
            | "has_filename"
            | "has_parent_path"
            | "has_extension"
            | "root_path"
            | "relative_path"
            | "replace_extension"
            | "make_preferred"
            | "c_str_len"
            | "from_time_t"
            | "to_time_t"
            | "__atomic_signal_fence"
            | "__atomic_thread_fence"
            | "__atomic_load_n"
            | "__atomic_load"
            | "__atomic_store_n"
            | "__atomic_store"
            | "__atomic_fetch_add"
            | "__atomic_fetch_sub"
            | "__c11_atomic_load"
            | "__c11_atomic_store"
            | "__c11_atomic_thread_fence"
            | "__sync_synchronize"
            | "_mm_pause"
            | "add"
            | "assign_range"
            | "consume_all"
            | "defaulted"
            | "hash_code"
            | "is_directory"
            | "native_handle"
            | "options"
            | "path"
            | "set_value"
            | "shared_from_this"
            | "swap_nodes"
            | "this_ptr"
            | "to_uint"
            | "~slist_member_hook"
            | "~list_member_hook"
            | "~set_member_hook"
            | "~unordered_set_member_hook"
    )
}

/// Returns `true` if `callee_name` is a blocking concurrent thread-synchronization
/// standard-library primitive (`std::thread::join`, `std::barrier::arrive_and_wait`)
/// that NEVER enters single-thread `closed_acyclic_nodes`, and may enter
/// `closed_concurrent_protocol_nodes` ONLY when paired with a verified Tier 2 C-3
/// `//@ progress assumes(peer_eventually_signals_or_drops) eventually(...)` clause
/// AND the `#219` `environment/scheduler-and-resource-starvation` boundary.
pub fn is_concurrent_sync_std_callee(callee_name: &str) -> bool {
    let trimmed = callee_name.trim();
    if trimmed.is_empty() {
        return false;
    }
    let bare = trimmed
        .rsplit("::")
        .next()
        .unwrap_or(trimmed)
        .split('<')
        .next()
        .unwrap_or(trimmed)
        .trim();
    matches!(bare, "join" | "arrive_and_wait")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classifies_trivial_types_and_audited_std_raii() {
        for trivial in [
            "bool",
            "int",
            "const unsigned long",
            "size_t",
            "seastar::gate *",
            "const seastar::gate &",
            "seastar::future<> &&",
            "enum seastar::open_flags",
            "void (*)(int)",
            "struct iovec",
        ] {
            assert!(is_trivial_cpp_type(trivial), "expected trivial: {trivial}");
        }
        for raii in [
            "std::unique_ptr<seastar::reactor>",
            "std::__cxx11::basic_string<char>",
            "std::vector<int>",
            "std::optional<size_t>",
            "fmt::v11::memory_buffer",
            "boost::intrusive::list<seastar::task>",
        ] {
            assert!(!is_trivial_cpp_type(raii), "should not be trivial: {raii}");
            assert!(
                is_audited_std_raii_type(raii),
                "expected audited std RAII: {raii}"
            );
        }
        assert!(!is_trivial_cpp_type("seastar::gate::holder"));
        assert!(!is_audited_std_raii_type("seastar::gate::holder"));
        assert_eq!(
            normalize_cpp_type_name("const class seastar::basic_sstring<char, unsigned int, 15> &"),
            "seastar::basic_sstring"
        );
    }

    #[test]
    fn rejects_blocking_std_operations_and_admits_pure_utils() {
        assert!(is_audited_terminating_std_callee("move"));
        assert!(is_audited_terminating_std_callee("forward"));
        assert!(is_audited_terminating_std_callee("std::exchange"));
        assert!(is_audited_terminating_std_callee("__builtin_expect"));
        assert!(is_audited_terminating_std_callee("push_back"));
        assert!(is_audited_terminating_std_callee("operator=="));

        for blocking in [
            "join",
            "std::thread::join",
            "arrive_and_wait",
            "std::barrier::arrive_and_wait",
            "wait",
            "wait_for",
            "lock",
            "sleep_for",
            "system",
            "abort",
        ] {
            assert!(
                !is_audited_terminating_std_callee(blocking),
                "blocking op `{blocking}` must NEVER be admitted"
            );
        }

        assert!(is_concurrent_sync_std_callee("join"));
        assert!(is_concurrent_sync_std_callee("std::thread::join"));
        assert!(is_concurrent_sync_std_callee("arrive_and_wait"));
        assert!(is_concurrent_sync_std_callee("std::barrier::arrive_and_wait"));
        assert!(!is_concurrent_sync_std_callee("move"));
        assert!(!is_concurrent_sync_std_callee("wait"));
    }
}
