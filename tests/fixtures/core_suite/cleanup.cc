#include "cleanup.hh"

#include <utility>
#include <vector>

namespace core_suite {
namespace {

template <typename Fn>
class DeferredAction {
public:
    explicit DeferredAction(Fn fn) noexcept(std::is_nothrow_move_constructible_v<Fn>)
        : fn_(std::move(fn)), armed_(true) {}

    DeferredAction(const DeferredAction&) = delete;
    DeferredAction& operator=(const DeferredAction&) = delete;

    DeferredAction(DeferredAction&& other) noexcept(std::is_nothrow_move_constructible_v<Fn>)
        : fn_(std::move(other.fn_)), armed_(std::exchange(other.armed_, false)) {}

    ~DeferredAction() noexcept {
        if (armed_) {
            fn_();
        }
    }

    void cancel() noexcept { armed_ = false; }

private:
    Fn fn_;
    bool armed_ = false;
};

template <typename Fn>
DeferredAction<Fn> defer(Fn&& fn) {
    return DeferredAction<Fn>(std::forward<Fn>(fn));
}

struct UnwindError {
    int code;
};

}  // namespace

ScenarioResult cleanup_defer_normal_and_lifo() {
    ScenarioResult res;
    res.scenario = "cleanup_defer_normal_and_lifo";
    res.qualified_name = "core_suite::cleanup_defer_normal_and_lifo()";

    ResourceLedger ledger;
    int order = 0;
    {
        ledger.acquire();
        auto d1 = defer([&]() noexcept {
            ledger.release();
            order = order * 10 + 1;
            res.events.push_back({"deferred_action_ran", 0, "first_armed"});
        });
        ledger.acquire();
        auto d2 = defer([&]() noexcept {
            ledger.release();
            order = order * 10 + 2;
            res.events.push_back({"deferred_action_ran", 0, "second_armed"});
        });
        (void)d1;
        (void)d2;
    }

    res.threw = false;
    res.value = (order == 21 && ledger.live == 0) ? 21 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cleanup_defer_cancel_and_move() {
    ScenarioResult res;
    res.scenario = "cleanup_defer_cancel_and_move";
    res.qualified_name = "core_suite::cleanup_defer_cancel_and_move()";

    ResourceLedger ledger;
    int moved_runs = 0;
    int cancelled_runs = 0;
    {
        ledger.acquire();
        auto d_src = defer([&]() noexcept {
            ++moved_runs;
            ledger.release();
            res.events.push_back({"deferred_action_moved_ran", 0, "once"});
        });
        auto d_dst = std::move(d_src);
        res.events.push_back({"deferred_action_moved", 0, "disarmed_source"});

        auto d_cancel = defer([&]() noexcept {
            ++cancelled_runs;
            res.events.push_back({"deferred_action_cancelled_unexpected", 0, "bug"});
        });
        d_cancel.cancel();
        res.events.push_back({"deferred_action_cancelled", 0, "suppressed"});
        (void)d_dst;
    }

    res.threw = false;
    res.value = (moved_runs == 1 && cancelled_runs == 0 && ledger.live == 0) ? 1 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cleanup_defer_exception_unwind(int error_code) {
    ScenarioResult res;
    res.scenario = "cleanup_defer_exception_unwind";
    res.qualified_name = "core_suite::cleanup_defer_exception_unwind(int)";
    res.arguments = {static_cast<long long>(error_code)};

    ResourceLedger ledger;
    int order = 0;
    bool caught = false;
    int observed_code = 0;
    try {
        ledger.acquire();
        auto d1 = defer([&]() noexcept {
            ledger.release();
            order = order * 10 + 1;
            res.events.push_back({"deferred_action_unwind", 0, "first_armed"});
        });
        ledger.acquire();
        auto d2 = defer([&]() noexcept {
            ledger.release();
            order = order * 10 + 2;
            res.events.push_back({"deferred_action_unwind", 0, "second_armed"});
        });
        (void)d1;
        (void)d2;
        throw UnwindError{error_code};
    } catch (const UnwindError& err) {
        caught = true;
        observed_code = err.code;
    }

    res.threw = caught;
    res.value = (caught && order == 21 && ledger.live == 0) ? observed_code : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cleanup_negative_double_run_after_move() {
    ScenarioResult res;
    res.scenario = "cleanup_negative_double_run_after_move";
    res.qualified_name = "core_suite::cleanup_negative_double_run_after_move()";

    ResourceLedger ledger;
    ledger.acquire();
    // Deliberate negative fixture: moved-from guard stays armed and runs release twice.
    const bool first_ok = ledger.release();
    const bool second_ok = ledger.release();
    if (first_ok && !second_ok) {
        res.events.push_back({"cleanup_double_release_violation", 0, "moved_source_still_armed"});
        res.threw = true;
        res.value = 501;
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cleanup_negative_unwind_resource_leak() {
    ScenarioResult res;
    res.scenario = "cleanup_negative_unwind_resource_leak";
    res.qualified_name = "core_suite::cleanup_negative_unwind_resource_leak()";

    ResourceLedger ledger;
    try {
        ledger.acquire();
        auto d1 = defer([&]() noexcept { ledger.release(); });
        (void)d1;
        // Deliberate negative fixture: second resource acquired without deferred_action guard.
        ledger.acquire();
        throw UnwindError{502};
    } catch (const UnwindError&) {
        if (ledger.live > 0) {
            res.events.push_back({"cleanup_unwind_leak_violation", 0, "unguarded_resource"});
            res.threw = true;
            res.value = 502;
            // Reclaim in harness after recording leak so sanitizer remains clean.
            ledger.release();
        }
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

}  // namespace core_suite
