// Calls the original Seastar guard; this callback only records its invocation.
#include <seastar/util/defer.hh>

namespace core_suite {
struct CountAction {
    unsigned* count;
    explicit CountAction(unsigned* value) noexcept : count(value) {}
    CountAction(CountAction&& other) noexcept : count(other.count) {}
    ~CountAction() noexcept {}
    void operator()() noexcept { *count = *count + 1u; }
};

unsigned cleanup_normal() {
    unsigned count = 0;
    { seastar::deferred_action<CountAction> guard{CountAction(&count)}; }
    return count;
}

unsigned cleanup_cancel() {
    unsigned count = 0;
    {
        seastar::deferred_action<CountAction> guard{CountAction(&count)};
        guard.cancel();
    }
    return count;
}

unsigned cleanup_move() {
    unsigned count = 0;
    {
        seastar::deferred_action<CountAction> first{CountAction(&count)};
        seastar::deferred_action<CountAction> second{static_cast<decltype(first)&&>(first)};
    }
    return count;
}

unsigned cleanup_exception() {
    unsigned count = 0;
    try {
        seastar::deferred_action<CountAction> guard{CountAction(&count)};
        throw 7u;
    } catch (unsigned) {}
    return count;
}
}
