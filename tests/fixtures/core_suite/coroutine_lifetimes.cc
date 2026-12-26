#include "coroutine_lifetimes.hh"

#include <coroutine>
#include <utility>
#include <vector>

namespace core_suite {
namespace {

struct FrameLocalGuard {
    ResourceLedger* ledger;
    std::vector<TraceEvent>* events;

    FrameLocalGuard(ResourceLedger& l, std::vector<TraceEvent>& ev) : ledger(&l), events(&ev) {
        ledger->acquire();
        events->push_back({"coro_frame_local_constructed", 0, "live"});
    }

    ~FrameLocalGuard() {
        ledger->release();
        events->push_back({"coro_frame_local_destroyed", 0, "released"});
    }
};

struct ReadyAwaiter {
    int value;
    std::vector<TraceEvent>* events;

    bool await_ready() const noexcept {
        events->push_back({"coro_ready_await_no_suspend", 0, "fast_path"});
        return true;
    }
    void await_suspend(std::coroutine_handle<>) const noexcept {}
    int await_resume() const noexcept { return value; }
};

struct SuspendingAwaiter {
    int value;
    std::vector<TraceEvent>* events;
    ResourceLedger* ledger;

    SuspendingAwaiter(int v, std::vector<TraceEvent>& ev, ResourceLedger& l)
        : value(v), events(&ev), ledger(&l) {
        ledger->acquire();
    }

    ~SuspendingAwaiter() {
        ledger->release();
        events->push_back({"coro_awaiter_destroyed", 0, "released"});
    }

    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<>) const noexcept {
        events->push_back({"coro_suspended", 0, "await_point"});
    }
    int await_resume() const noexcept {
        events->push_back({"coro_resumed", 0, "await_resume"});
        return value;
    }
};

struct CoreTask {
    struct promise_type {
        int result = 0;
        bool completed = false;
        ResourceLedger* ledger = nullptr;
        std::vector<TraceEvent>* events = nullptr;

        CoreTask get_return_object() {
            return CoreTask{std::coroutine_handle<promise_type>::from_promise(*this)};
        }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_value(int v) noexcept {
            result = v;
            completed = true;
        }
        void unhandled_exception() noexcept { completed = false; }
    };

    std::coroutine_handle<promise_type> handle;

    explicit CoreTask(std::coroutine_handle<promise_type> h) : handle(h) {}
    CoreTask(const CoreTask&) = delete;
    CoreTask& operator=(const CoreTask&) = delete;
    CoreTask(CoreTask&& other) noexcept : handle(std::exchange(other.handle, nullptr)) {}

    ~CoreTask() { destroy(); }

    void destroy() noexcept {
        if (handle) {
            auto* ev = handle.promise().events;
            handle.destroy();
            handle = nullptr;
            if (ev) {
                ev->push_back({"coro_frame_destroyed", 0, "clean"});
            }
        }
    }
};

CoreTask ready_coroutine(int input, ResourceLedger& ledger, std::vector<TraceEvent>& events) {
    FrameLocalGuard guard(ledger, events);
    int v = co_await ReadyAwaiter{input + 7, &events};
    co_return v;
}

CoreTask suspending_coroutine(int input, ResourceLedger& ledger, std::vector<TraceEvent>& events) {
    FrameLocalGuard guard(ledger, events);
    int v = co_await SuspendingAwaiter{input * 3 + 1, events, ledger};
    co_return v;
}

}  // namespace

ScenarioResult coro_ready_await_no_suspend(int input) {
    ScenarioResult res;
    res.scenario = "coro_ready_await_no_suspend";
    res.qualified_name = "core_suite::coro_ready_await_no_suspend(int)";
    res.arguments = {static_cast<long long>(input)};

    ResourceLedger ledger;
    int value = -1;
    {
        CoreTask task = ready_coroutine(input, ledger, res.events);
        task.handle.promise().events = &res.events;
        task.handle.resume();
        if (task.handle.done() && task.handle.promise().completed) {
            value = task.handle.promise().result;
        }
    }

    res.threw = false;
    res.value = (ledger.live == 0) ? value : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult coro_suspending_await_and_resume(int input) {
    ScenarioResult res;
    res.scenario = "coro_suspending_await_and_resume";
    res.qualified_name = "core_suite::coro_suspending_await_and_resume(int)";
    res.arguments = {static_cast<long long>(input)};

    ResourceLedger ledger;
    int value = -1;
    {
        CoreTask task = suspending_coroutine(input, ledger, res.events);
        task.handle.promise().events = &res.events;
        // Initial resume runs up to co_await SuspendingAwaiter.
        task.handle.resume();
        // Second resume completes coroutine.
        if (!task.handle.done()) {
            task.handle.resume();
        }
        if (task.handle.done() && task.handle.promise().completed) {
            value = task.handle.promise().result;
        }
    }

    res.threw = false;
    res.value = (ledger.live == 0) ? value : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult coro_suspended_frame_destruction_cleanup() {
    ScenarioResult res;
    res.scenario = "coro_suspended_frame_destruction_cleanup";
    res.qualified_name = "core_suite::coro_suspended_frame_destruction_cleanup()";

    ResourceLedger ledger;
    bool was_suspended = false;
    {
        CoreTask task = suspending_coroutine(4, ledger, res.events);
        task.handle.promise().events = &res.events;
        task.handle.resume();
        was_suspended = !task.handle.done() && ledger.live == 2;
        // Destroy suspended coroutine without resuming; both FrameLocalGuard and SuspendingAwaiter must unwind.
        task.destroy();
    }

    res.threw = false;
    res.value = (was_suspended && ledger.live == 0) ? 1 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult coro_negative_resume_after_destroy() {
    ScenarioResult res;
    res.scenario = "coro_negative_resume_after_destroy";
    res.qualified_name = "core_suite::coro_negative_resume_after_destroy()";

    ResourceLedger ledger;
    CoreTask task = suspending_coroutine(2, ledger, res.events);
    task.handle.promise().events = &res.events;
    task.handle.resume();
    task.destroy();
    // Deliberate negative fixture: buggy caller attempts to resume a destroyed coroutine handle.
    const bool attempted_resume_on_destroyed = (task.handle == nullptr);
    if (attempted_resume_on_destroyed) {
        res.events.push_back({"coro_resume_after_destroy_violation", 0, "handle_destroyed"});
        res.threw = true;
        res.value = 601;
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult coro_negative_leaked_suspended_frame() {
    ScenarioResult res;
    res.scenario = "coro_negative_leaked_suspended_frame";
    res.qualified_name = "core_suite::coro_negative_leaked_suspended_frame()";

    ResourceLedger ledger;
    std::coroutine_handle<CoreTask::promise_type> raw_leaked = nullptr;
    {
        CoreTask task = suspending_coroutine(3, ledger, res.events);
        task.handle.promise().events = &res.events;
        task.handle.resume();
        // Deliberate negative fixture: owner detaches raw handle without destroying suspended frame.
        raw_leaked = std::exchange(task.handle, nullptr);
    }
    if (raw_leaked != nullptr && ledger.live > 0) {
        res.events.push_back({"coro_suspended_frame_leak_violation", 0, "unreleased_frame"});
        res.threw = true;
        res.value = 602;
        // Reclaim handle after recording leak violation so ASan remains clean.
        raw_leaked.destroy();
        res.events.push_back({"coro_frame_reclaimed_in_harness", 0, "asan_clean"});
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

}  // namespace core_suite
