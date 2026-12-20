#include <coroutine>

struct CaptureTask {
    struct promise_type {
        CaptureTask get_return_object() { return {}; }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_void() noexcept {}
        void unhandled_exception() noexcept {}
    };
};

CaptureTask capture_coroutine(int value) {
    co_await std::suspend_always{};
    if (value) co_return;
    co_return;
}

int overloaded(int value) { return value; }
unsigned overloaded(unsigned value) { return value; }
#define CAPTURE_FUNCTIONS int macro_first(int x) { return x; } int macro_second(int x) { return x + 1; }
CAPTURE_FUNCTIONS
