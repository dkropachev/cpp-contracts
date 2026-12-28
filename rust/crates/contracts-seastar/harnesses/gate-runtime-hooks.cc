// Explicit Seastar runtime-boundary hooks for executable-pilot linking.
// Classified as trusted external runtime declarations in Stage 4 (never proved internal).
#include <seastar/core/gate.hh>
#include <cstdlib>

namespace seastar {

void schedule(task* t) noexcept {
    if (t) {
        t->run_and_dispose();
    }
}

namespace internal {

[[noreturn]] void assert_fail(const char*, const char*, int, const char*) {
    std::abort();
}

void report_failed_future(future_state_base::any&&) noexcept {
    std::abort();
}

void future_base::do_wait() noexcept {
    std::abort();
}

promise_base::promise_base(promise_base&& x) noexcept
    : _future(x._future), _state(x._state), _task(x._task) {
    x._future = nullptr;
    x._state = nullptr;
    x._task = nullptr;
    if (_future) {
        _future->_promise = this;
    }
}

promise_base& promise_base::operator=(promise_base&& x) noexcept {
    if (this != &x) {
        _future = x._future;
        _state = x._state;
        _task = x._task;
        x._future = nullptr;
        x._state = nullptr;
        x._task = nullptr;
        if (_future) {
            _future->_promise = this;
        }
    }
    return *this;
}

void promise_base::clear_on_broken() noexcept {}

}  // namespace internal
}  // namespace seastar
