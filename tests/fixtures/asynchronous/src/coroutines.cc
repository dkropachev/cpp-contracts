#include <coroutine>
#include <utility>

// Actual C++ coroutine/frame semantics, not a hand-written suspension machine.
namespace coroutine_fixture {
struct Task {
    struct promise_type;
    using handle = std::coroutine_handle<promise_type>;
    handle frame;
    explicit Task(handle value) : frame(value) {}
    Task(Task&& other) : frame(std::exchange(other.frame, {})) {}
    ~Task() { if (frame) frame.destroy(); }
    void resume() { frame.resume(); }
    bool done() const { return frame.done(); }
    struct promise_type {
        Task get_return_object() { return Task{handle::from_promise(*this)}; }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_void() noexcept {}
        void unhandled_exception() { throw; }
    };
};
struct Guard {
    unsigned* cleanups;
    explicit Guard(unsigned* count) : cleanups(count) {}
    ~Guard() { *cleanups = *cleanups + 1u; }
};
Task suspend_with_owner(unsigned* count) {
    Guard owner(count);
    co_await std::suspend_always{};
    co_return;
}
unsigned resume_and_cleanup() {
    unsigned count = 0;
    {
        Task task = suspend_with_owner(&count);
        task.resume(); // Constructs owner and reaches co_await.
        task.resume(); // Destroys owner and reaches final_suspend.
        if (!task.done()) return 100u;
    }
    return count;
}
unsigned cancel_suspended() {
    unsigned count = 0;
    {
        Task task = suspend_with_owner(&count);
        task.resume();
    } // destroy() must clean up a live suspended-frame Guard exactly once.
    return count;
}
unsigned destroy_before_start() {
    unsigned count = 0;
    { Task task = suspend_with_owner(&count); }
    return count;
}
}
