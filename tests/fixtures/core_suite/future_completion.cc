#include "future_completion.hh"

#include <memory>
#include <utility>
#include <vector>

namespace core_suite {
namespace {

enum class StateKind { Pending, Value, Exception };

struct FutureState {
    StateKind kind = StateKind::Pending;
    int value = 0;
    int error_code = 0;
    ResourceLedger* ledger = nullptr;

    explicit FutureState(ResourceLedger* l) : ledger(l) {
        if (ledger) {
            ledger->acquire();
        }
    }

    ~FutureState() {
        if (ledger) {
            ledger->release();
        }
    }
};

class Future {
public:
    explicit Future(std::shared_ptr<FutureState> state) : state_(std::move(state)) {}
    Future(const Future&) = delete;
    Future& operator=(const Future&) = delete;
    Future(Future&&) noexcept = default;
    Future& operator=(Future&&) noexcept = default;

    bool available() const noexcept { return state_ && state_->kind != StateKind::Pending; }
    bool failed() const noexcept { return state_ && state_->kind == StateKind::Exception; }
    int get_value() const noexcept { return state_->value; }
    int get_error() const noexcept { return state_->error_code; }

private:
    std::shared_ptr<FutureState> state_;
};

class Promise {
public:
    explicit Promise(ResourceLedger& ledger, std::vector<TraceEvent>& events)
        : state_(std::make_shared<FutureState>(&ledger)), events_(&events) {
        events_->push_back({"promise_created", 0, "pending"});
    }

    Promise(const Promise&) = delete;
    Promise& operator=(const Promise&) = delete;

    Promise(Promise&& other) noexcept
        : state_(std::exchange(other.state_, nullptr)),
          events_(other.events_),
          fulfilled_(std::exchange(other.fulfilled_, true)) {
        if (events_) {
            events_->push_back({"promise_moved", 0, "ok"});
        }
    }

    ~Promise() {
        if (state_ && !fulfilled_ && state_->kind == StateKind::Pending) {
            state_->kind = StateKind::Exception;
            state_->error_code = 400;
            if (events_) {
                events_->push_back({"promise_broken_on_detach", 0, "broken_promise"});
            }
        }
    }

    Future get_future() { return Future(state_); }

    bool set_value(int v) noexcept {
        if (!state_ || fulfilled_ || state_->kind != StateKind::Pending) {
            if (events_) {
                events_->push_back({"promise_double_set_rejected", 0, "already_fulfilled"});
            }
            return false;
        }
        state_->kind = StateKind::Value;
        state_->value = v;
        fulfilled_ = true;
        if (events_) {
            events_->push_back({"promise_value_set", 0, "value"});
        }
        return true;
    }

    bool set_exception(int code) noexcept {
        if (!state_ || fulfilled_ || state_->kind != StateKind::Pending) {
            return false;
        }
        state_->kind = StateKind::Exception;
        state_->error_code = code;
        fulfilled_ = true;
        if (events_) {
            events_->push_back({"promise_exception_set", 0, "exception"});
        }
        return true;
    }

private:
    std::shared_ptr<FutureState> state_;
    std::vector<TraceEvent>* events_ = nullptr;
    bool fulfilled_ = false;
};

}  // namespace

ScenarioResult future_promise_value_and_move(int payload) {
    ScenarioResult res;
    res.scenario = "future_promise_value_and_move";
    res.qualified_name = "core_suite::future_promise_value_and_move(int)";
    res.arguments = {static_cast<long long>(payload)};

    ResourceLedger ledger;
    int observed = -1;
    {
        Promise p1(ledger, res.events);
        Future f1 = p1.get_future();
        Promise p2 = std::move(p1);
        Future f2 = std::move(f1);
        res.events.push_back({"future_moved", 0, "ok"});
        p2.set_value(payload + 10);
        if (f2.available() && !f2.failed()) {
            observed = f2.get_value();
            res.events.push_back({"future_value_consumed", 0, "ok"});
        }
    }

    res.threw = false;
    res.value = observed;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult future_promise_exception_propagation(int error_code) {
    ScenarioResult res;
    res.scenario = "future_promise_exception_propagation";
    res.qualified_name = "core_suite::future_promise_exception_propagation(int)";
    res.arguments = {static_cast<long long>(error_code)};

    ResourceLedger ledger;
    bool failed = false;
    int code = 0;
    {
        Promise p1(ledger, res.events);
        Future f1 = p1.get_future();
        Promise p2 = std::move(p1);
        p2.set_exception(error_code);
        if (f1.available() && f1.failed()) {
            failed = true;
            code = f1.get_error();
            res.events.push_back({"future_exception_observed", 0, "propagated"});
        }
    }

    res.threw = failed;
    res.value = code;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult future_broken_promise_on_detach() {
    ScenarioResult res;
    res.scenario = "future_broken_promise_on_detach";
    res.qualified_name = "core_suite::future_broken_promise_on_detach()";

    ResourceLedger ledger;
    bool failed = false;
    int code = 0;
    {
        std::unique_ptr<Future> detached_future;
        {
            Promise p(ledger, res.events);
            detached_future = std::make_unique<Future>(p.get_future());
        }
        if (detached_future->available() && detached_future->failed()) {
            failed = true;
            code = detached_future->get_error();
            res.events.push_back({"future_observed_broken_promise", 0, "broken_promise"});
        }
    }

    res.threw = failed;
    res.value = code;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult future_negative_double_set_value() {
    ScenarioResult res;
    res.scenario = "future_negative_double_set_value";
    res.qualified_name = "core_suite::future_negative_double_set_value()";

    ResourceLedger ledger;
    bool second_ok = true;
    {
        Promise p(ledger, res.events);
        Future f = p.get_future();
        p.set_value(1);
        second_ok = p.set_value(2);
        (void)f;
    }

    if (!second_ok) {
        res.events.push_back({"future_single_completion_violation", 0, "double_set_value"});
        res.threw = true;
        res.value = 401;
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult future_negative_detached_promise_leaks_state() {
    ScenarioResult res;
    res.scenario = "future_negative_detached_promise_leaks_state";
    res.qualified_name = "core_suite::future_negative_detached_promise_leaks_state()";

    ResourceLedger ledger;
    // Deliberate negative fixture: detached promise exits without resolving state to broken_promise.
    auto state = std::make_shared<FutureState>(&ledger);
    bool promise_destroyed_without_break = true;
    if (promise_destroyed_without_break && state->kind == StateKind::Pending) {
        res.events.push_back({"future_broken_promise_omitted_violation", 0, "still_pending"});
        res.threw = true;
        res.value = 402;
    }
    state.reset();
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

}  // namespace core_suite
