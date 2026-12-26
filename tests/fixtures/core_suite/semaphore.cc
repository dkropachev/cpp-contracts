#include "semaphore.hh"

#include <cstddef>
#include <deque>
#include <vector>

namespace core_suite {
namespace {

struct SemaphoreWaiter {
    int id = 0;
    std::ptrdiff_t units = 0;
    bool woken = false;
    bool failed_broken = false;
};

class BasicSemaphore {
public:
    explicit BasicSemaphore(std::ptrdiff_t initial) : count_(initial) {}

    bool try_wait(std::ptrdiff_t units, std::vector<TraceEvent>& events) noexcept {
        if (broken_ || !waiters_.empty() || count_ < units) {
            events.push_back({"semaphore_try_wait_rejected", 0, broken_ ? "broken" : "insufficient"});
            return false;
        }
        count_ -= units;
        events.push_back({"semaphore_try_wait_acquired", 0, "ok"});
        return true;
    }

    bool enqueue_wait(int id, std::ptrdiff_t units, std::vector<TraceEvent>& events) {
        if (broken_) {
            events.push_back({"semaphore_wait_rejected_broken", 0, "broken"});
            return false;
        }
        if (waiters_.empty() && count_ >= units) {
            count_ -= units;
            events.push_back({"semaphore_wait_immediate", 0, "ok"});
            return true;
        }
        waiters_.push_back(SemaphoreWaiter{id, units, false, false});
        events.push_back({"semaphore_waiter_queued", 0, "fifo"});
        return true;
    }

    void consume(std::ptrdiff_t units, std::vector<TraceEvent>& events) noexcept {
        count_ -= units;
        events.push_back({"semaphore_consumed", 0, count_ < 0 ? "negative_counter" : "nonnegative"});
    }

    std::vector<int> signal(std::ptrdiff_t units, std::vector<TraceEvent>& events) {
        std::vector<int> woken_ids;
        if (broken_) {
            events.push_back({"semaphore_signal_ignored_broken", 0, "broken"});
            return woken_ids;
        }
        count_ += units;
        events.push_back({"semaphore_signaled", 0, "ok"});
        while (!waiters_.empty() && count_ >= waiters_.front().units) {
            auto w = waiters_.front();
            waiters_.pop_front();
            count_ -= w.units;
            woken_ids.push_back(w.id);
            events.push_back({"semaphore_waiter_woken_fifo", 0, "woken"});
        }
        return woken_ids;
    }

    int broken(std::vector<TraceEvent>& events) {
        broken_ = true;
        int failed = 0;
        while (!waiters_.empty()) {
            waiters_.pop_front();
            ++failed;
            events.push_back({"semaphore_waiter_failed_broken", 0, "broken_semaphore"});
        }
        events.push_back({"semaphore_marked_broken", 0, "broken"});
        return failed;
    }

    std::ptrdiff_t current() const noexcept { return count_; }
    bool is_broken() const noexcept { return broken_; }

private:
    std::ptrdiff_t count_ = 0;
    bool broken_ = false;
    std::deque<SemaphoreWaiter> waiters_;
};

}  // namespace

ScenarioResult semaphore_signal_consume_fifo_balanced(unsigned initial_units) {
    ScenarioResult res;
    res.scenario = "semaphore_signal_consume_fifo_balanced";
    res.qualified_name = "core_suite::semaphore_signal_consume_fifo_balanced(unsigned int)";
    res.arguments = {static_cast<long long>(initial_units)};

    BasicSemaphore sem(static_cast<std::ptrdiff_t>(initial_units));
    ResourceLedger ledger;
    if (sem.try_wait(static_cast<std::ptrdiff_t>(initial_units), res.events)) {
        ledger.acquire();
    }
    sem.enqueue_wait(1, 1, res.events);
    sem.enqueue_wait(2, 1, res.events);
    auto woken1 = sem.signal(1, res.events);
    auto woken2 = sem.signal(1, res.events);
    ledger.release();

    const bool fifo_ok = (woken1.size() == 1 && woken1[0] == 1 && woken2.size() == 1 && woken2[0] == 2 && sem.current() == 0);
    res.threw = false;
    res.value = fifo_ok ? 12 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult semaphore_broken_rejects_waiters() {
    ScenarioResult res;
    res.scenario = "semaphore_broken_rejects_waiters";
    res.qualified_name = "core_suite::semaphore_broken_rejects_waiters()";

    BasicSemaphore sem(0);
    sem.enqueue_wait(1, 1, res.events);
    sem.enqueue_wait(2, 1, res.events);
    const int failed = sem.broken(res.events);
    const bool after_broken = sem.try_wait(1, res.events);
    res.threw = false;
    res.value = (failed == 2 && !after_broken && sem.is_broken()) ? 2 : -1;
    res.cleanups = failed;
    res.live_resources = 0;
    return res;
}

ScenarioResult semaphore_consume_negative_counter_tracked(unsigned consume_units) {
    ScenarioResult res;
    res.scenario = "semaphore_consume_negative_counter_tracked";
    res.qualified_name = "core_suite::semaphore_consume_negative_counter_tracked(unsigned int)";
    res.arguments = {static_cast<long long>(consume_units)};

    BasicSemaphore sem(1);
    sem.consume(static_cast<std::ptrdiff_t>(consume_units), res.events);
    const bool went_negative = sem.current() == 1 - static_cast<std::ptrdiff_t>(consume_units);
    const bool rejected_while_negative = !sem.try_wait(1, res.events);
    sem.signal(static_cast<std::ptrdiff_t>(consume_units), res.events);
    const bool acquired_after_restore = sem.try_wait(1, res.events);
    res.threw = false;
    res.value = (went_negative && rejected_while_negative && acquired_after_restore && sem.current() == 0) ? 1 : -1;
    res.cleanups = 1;
    res.live_resources = 0;
    return res;
}

ScenarioResult semaphore_negative_over_release_corrupts_fifo() {
    ScenarioResult res;
    res.scenario = "semaphore_negative_over_release_corrupts_fifo";
    res.qualified_name = "core_suite::semaphore_negative_over_release_corrupts_fifo()";

    std::deque<int> waiters = {1, 2};
    // Deliberate negative fixture: pops from back (LIFO) instead of FIFO front.
    const int woken = waiters.back();
    waiters.pop_back();
    if (woken != 1) {
        res.events.push_back({"semaphore_fifo_violation", 0, "lifo_wakeup"});
        res.threw = true;
        res.value = 201;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

ScenarioResult semaphore_negative_wait_on_broken_succeeds() {
    ScenarioResult res;
    res.scenario = "semaphore_negative_wait_on_broken_succeeds";
    res.qualified_name = "core_suite::semaphore_negative_wait_on_broken_succeeds()";

    const bool broken = true;
    // Deliberate negative fixture: grants unit without checking broken_ flag.
    const bool granted = true;
    if (broken && granted) {
        res.events.push_back({"semaphore_broken_monotonicity_violation", 0, "granted_while_broken"});
        res.threw = true;
        res.value = 202;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

}  // namespace core_suite
