#include "gate.hh"

#include <cstddef>
#include <limits>
#include <vector>

namespace core_suite {
namespace {

class Gate {
public:
    explicit Gate(std::size_t initial_count = 0) : open_count_(initial_count) {}

    bool try_enter(std::vector<TraceEvent>& events) noexcept {
        if (closed_) {
            events.push_back({"gate_enter_rejected_closed", 0, "closed"});
            return false;
        }
        if (open_count_ == std::numeric_limits<std::size_t>::max()) {
            events.push_back({"gate_enter_rejected_capacity", 0, "size_max"});
            return false;
        }
        ++open_count_;
        events.push_back({"gate_entered", 0, "ok"});
        return true;
    }

    bool leave(std::vector<TraceEvent>& events) noexcept {
        if (open_count_ == 0) {
            events.push_back({"gate_underflow_violation", 0, "leave_at_zero"});
            return false;
        }
        --open_count_;
        events.push_back({"gate_left", 0, "ok"});
        if (closed_ && open_count_ == 0 && !close_notified_) {
            close_notified_ = true;
            events.push_back({"gate_close_completed", 0, "drained"});
        }
        return true;
    }

    void close(std::vector<TraceEvent>& events) noexcept {
        closed_ = true;
        events.push_back({"gate_close_requested", 0, "closing"});
        if (open_count_ == 0 && !close_notified_) {
            close_notified_ = true;
            events.push_back({"gate_close_completed", 0, "immediate"});
        }
    }

    bool is_closed() const noexcept { return closed_; }
    bool close_notified() const noexcept { return close_notified_; }
    std::size_t open_count() const noexcept { return open_count_; }

private:
    std::size_t open_count_ = 0;
    bool closed_ = false;
    bool close_notified_ = false;
};

}  // namespace

ScenarioResult gate_enter_leave_close_balanced(unsigned count) {
    ScenarioResult res;
    res.scenario = "gate_enter_leave_close_balanced";
    res.qualified_name = "core_suite::gate_enter_leave_close_balanced(unsigned int)";
    res.arguments = {static_cast<long long>(count)};

    Gate gate;
    ResourceLedger ledger;
    unsigned entered = 0;
    for (unsigned i = 0; i < count; ++i) {
        if (gate.try_enter(res.events)) {
            ledger.acquire();
            ++entered;
        }
    }
    gate.close(res.events);
    for (unsigned i = 0; i < entered; ++i) {
        gate.leave(res.events);
        ledger.release();
    }

    res.threw = false;
    res.value = (gate.is_closed() && gate.close_notified() && gate.open_count() == 0)
                    ? static_cast<long long>(entered)
                    : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult gate_try_enter_after_close_rejected() {
    ScenarioResult res;
    res.scenario = "gate_try_enter_after_close_rejected";
    res.qualified_name = "core_suite::gate_try_enter_after_close_rejected()";

    Gate gate;
    gate.close(res.events);
    const bool accepted = gate.try_enter(res.events);
    res.threw = false;
    res.value = (!accepted && gate.open_count() == 0) ? 0 : -1;
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

ScenarioResult gate_capacity_boundary_checked() {
    ScenarioResult res;
    res.scenario = "gate_capacity_boundary_checked";
    res.qualified_name = "core_suite::gate_capacity_boundary_checked()";

    Gate gate(std::numeric_limits<std::size_t>::max());
    const bool accepted = gate.try_enter(res.events);
    const bool stayed_max = gate.open_count() == std::numeric_limits<std::size_t>::max();
    const bool left_ok = gate.leave(res.events);
    const bool decremented = gate.open_count() == std::numeric_limits<std::size_t>::max() - 1;
    res.threw = false;
    res.value = (!accepted && stayed_max && left_ok && decremented) ? 1 : -1;
    res.cleanups = 1;
    res.live_resources = 0;
    return res;
}

ScenarioResult gate_negative_leave_underflow() {
    ScenarioResult res;
    res.scenario = "gate_negative_leave_underflow";
    res.qualified_name = "core_suite::gate_negative_leave_underflow()";

    Gate gate;
    const bool ok = gate.leave(res.events);
    res.threw = !ok;
    res.value = !ok ? 101 : 0;
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

ScenarioResult gate_negative_enter_after_close_unchecked() {
    ScenarioResult res;
    res.scenario = "gate_negative_enter_after_close_unchecked";
    res.qualified_name = "core_suite::gate_negative_enter_after_close_unchecked()";

    bool closed = true;
    std::size_t open_count = 0;
    res.events.push_back({"gate_close_requested", 0, "closed"});
    // Deliberate negative fixture: bypasses closed check before incrementing count.
    ++open_count;
    if (closed && open_count > 0) {
        res.events.push_back({"gate_closed_entry_violation", 0, "entered_while_closed"});
        res.threw = true;
        res.value = 102;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

ScenarioResult gate_negative_capacity_overflow() {
    ScenarioResult res;
    res.scenario = "gate_negative_capacity_overflow";
    res.qualified_name = "core_suite::gate_negative_capacity_overflow()";

    std::size_t open_count = std::numeric_limits<std::size_t>::max();
    // Deliberate negative fixture: unsigned wraparound at SIZE_MAX without capacity guard.
    std::size_t wrapped = open_count + 1;
    if (wrapped == 0) {
        res.events.push_back({"gate_capacity_overflow_violation", 0, "wrapped_to_zero"});
        res.threw = true;
        res.value = 103;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

}  // namespace core_suite
