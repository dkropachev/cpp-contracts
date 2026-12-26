#include "core_suite_common.hh"

namespace core_suite {

// Pending library backlog helper (unannotated / not yet ready for proof discharge).
int pending_library_backlog_helper(int x) {
    return x + 1;
}

// Unsupported runtime/scheduling dependency placeholder (e.g. external reactor epoll hook).
int unsupported_reactor_epoll_wait(int timeout_ms) {
    return timeout_ms;
}

// Caller that transitively depends on an unsupported runtime hook.
int caller_of_unsupported_runtime(int timeout_ms) {
    return unsupported_reactor_epoll_wait(timeout_ms);
}

}  // namespace core_suite
