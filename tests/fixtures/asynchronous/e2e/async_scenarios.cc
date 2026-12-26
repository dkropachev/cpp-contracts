#include "async_scenarios.hh"

#include <coroutine>
#include <functional>
#include <memory>
#include <utility>

namespace async_e2e {

namespace {

struct TraceRecorder {
    std::vector<TraceEvent> events;
    void emit(std::string kind, unsigned shard, std::string detail) {
        events.push_back(TraceEvent{std::move(kind), shard, std::move(detail)});
    }
};

struct AbortSource {
    bool requested = false;
    std::function<void()> subscription;
    TraceRecorder* trace = nullptr;
    unsigned owner_shard = 0u;

    void subscribe(std::function<void()> callback) {
        if (trace) trace->emit("abort_subscribed", owner_shard, "subscription-registered");
        if (requested) {
            callback();
            return;
        }
        subscription = std::move(callback);
    }

    void request_abort() {
        if (requested) return;
        requested = true;
        if (trace) trace->emit("abort_triggered", owner_shard, "abort-requested");
        if (subscription) {
            auto cb = std::exchange(subscription, nullptr);
            cb();
        }
    }
};

struct ShardedSlot {
    unsigned outcome = 0u; // 0 pending, 1 value, 2 cancelled, 3 exception
    unsigned value = 0u;
    unsigned continuation = 0u; // 0 none, 1 attached, 2 dispatched, 3 cancelled
    unsigned continuation_value = 0u;
    unsigned current_shard = 0u;
    unsigned owner_shard = 0u;
    unsigned destination_shard = 0u;
    bool queued = false;
    unsigned resource_owner = 0u;
    bool resource_live = true;
    std::unique_ptr<unsigned> resource;
    unsigned cleanups = 0u;
    TraceRecorder* trace = nullptr;

    ShardedSlot(unsigned owner, TraceRecorder* recorder)
        : current_shard(owner),
          owner_shard(owner),
          destination_shard(owner),
          resource_owner(owner),
          resource_live(true),
          resource(std::make_unique<unsigned>(73u)),
          trace(recorder) {
        if (trace) trace->emit("resource_allocated", owner, "slot-resource");
    }

    ~ShardedSlot() {
        release_if_live();
    }

    void release_if_live() {
        if (resource_live) {
            resource.reset();
            resource_live = false;
            cleanups += 1u;
            if (trace) trace->emit("resource_released", current_shard, "slot-resource");
        }
    }
};

void require_owner(const ShardedSlot& slot) {
    if (slot.current_shard != slot.owner_shard) {
        if (slot.trace) slot.trace->emit("shard_violation", slot.current_shard, "wrong-shard-access");
        throw 41u;
    }
}

void dispatch_continuation(ShardedSlot& slot) {
    require_owner(slot);
    if (slot.continuation == 1u && slot.outcome == 1u) {
        slot.continuation_value = slot.value + 10u;
        slot.continuation = 2u;
        if (slot.trace) slot.trace->emit("continuation_invoked", slot.current_shard, "value+10");
    }
}

void promise_set_value(ShardedSlot& slot, unsigned payload) {
    require_owner(slot);
    if (slot.outcome != 0u) {
        if (slot.trace) slot.trace->emit("protocol_violation", slot.current_shard, "duplicate-or-cancelled-set");
        throw 42u;
    }
    slot.value = payload;
    slot.outcome = 1u;
    if (slot.trace) slot.trace->emit("promise_resolved", slot.current_shard, "value");
    dispatch_continuation(slot);
}

void promise_set_exception(ShardedSlot& slot, unsigned error_code) {
    require_owner(slot);
    if (slot.outcome != 0u) {
        throw 42u;
    }
    slot.value = error_code;
    slot.outcome = 3u;
    if (slot.trace) slot.trace->emit("promise_rejected", slot.current_shard, "exception");
}

void future_attach_continuation(ShardedSlot& slot) {
    require_owner(slot);
    if (slot.continuation != 0u) {
        throw 43u;
    }
    slot.continuation = 1u;
    if (slot.trace) slot.trace->emit("continuation_attached", slot.current_shard, "pending-or-ready");
    dispatch_continuation(slot);
}

unsigned future_consume(ShardedSlot& slot) {
    require_owner(slot);
    if (slot.outcome == 3u) throw slot.value;
    if (slot.outcome != 1u) throw 44u;
    return slot.value;
}

void cancel_slot(ShardedSlot& slot) {
    require_owner(slot);
    if (slot.outcome != 0u) return;
    slot.outcome = 2u;
    slot.continuation = 3u;
    if (slot.trace) slot.trace->emit("slot_cancelled", slot.current_shard, "cancelled");
    slot.release_if_live();
}

void send_to_shard(ShardedSlot& slot, unsigned destination, bool transfer) {
    require_owner(slot);
    if (slot.queued) throw 46u;
    if (slot.resource_live && slot.resource_owner != destination && !transfer) {
        if (slot.trace) slot.trace->emit("shard_violation", slot.current_shard, "missing-ownership-transfer");
        throw 47u;
    }
    slot.destination_shard = destination;
    slot.queued = true;
    if (transfer) {
        slot.resource_owner = destination;
        if (slot.trace) slot.trace->emit("resource_transferred", destination, "ownership-transferred");
    }
}

void broken_send_without_transfer(ShardedSlot& slot, unsigned destination) {
    // Deliberately omits ownership update to test negative cross-shard detection.
    slot.destination_shard = destination;
    slot.queued = true;
    if (slot.trace) slot.trace->emit("broken_send", slot.current_shard, "omitted-ownership-update");
}

void receive_on_shard(ShardedSlot& slot, unsigned active_shard) {
    if (!slot.queued || active_shard != slot.destination_shard) {
        if (slot.trace) slot.trace->emit("shard_violation", active_shard, "wrong-destination-receive");
        throw 48u;
    }
    if (slot.resource_live && slot.resource_owner != active_shard) {
        if (slot.trace) slot.trace->emit("shard_violation", active_shard, "broken-transfer");
        throw 49u;
    }
    slot.current_shard = active_shard;
    slot.owner_shard = active_shard;
    slot.queued = false;
    if (slot.trace) slot.trace->emit("message_received", active_shard, "owner-updated");
}

unsigned read_slot_resource(const ShardedSlot& slot) {
    require_owner(slot);
    if (!slot.resource_live) {
        if (slot.trace) slot.trace->emit("shard_violation", slot.current_shard, "use-after-release");
        throw 50u;
    }
    if (slot.resource_owner != slot.current_shard) {
        if (slot.trace) slot.trace->emit("shard_violation", slot.current_shard, "wrong-resource-shard");
        throw 51u;
    }
    return *slot.resource;
}

// Standard C++23 Coroutine fixture types (zero external runtime headers).
struct CoroTask {
    struct promise_type {
        CoroTask get_return_object() {
            return CoroTask{std::coroutine_handle<promise_type>::from_promise(*this)};
        }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_void() noexcept {}
        void unhandled_exception() { throw; }
    };

    using handle_type = std::coroutine_handle<promise_type>;
    handle_type frame;

    explicit CoroTask(handle_type h) : frame(h) {}
    CoroTask(CoroTask&& other) noexcept : frame(std::exchange(other.frame, {})) {}
    CoroTask(const CoroTask&) = delete;
    ~CoroTask() {
        destroy();
    }

    void resume() {
        if (frame && !frame.done()) frame.resume();
    }
    bool done() const {
        return !frame || frame.done();
    }
    void destroy() {
        if (frame) {
            auto h = std::exchange(frame, {});
            h.destroy();
        }
    }
};

struct FrameGuard {
    unsigned* counter;
    TraceRecorder* trace;
    FrameGuard(unsigned* count, TraceRecorder* recorder) : counter(count), trace(recorder) {
        if (trace) trace->emit("frame_local_constructed", 0u, "FrameGuard");
    }
    ~FrameGuard() {
        *counter += 1u;
        if (trace) trace->emit("frame_local_destroyed", 0u, "FrameGuard");
    }
};

struct SuspendAwaiter {
    unsigned* counter;
    TraceRecorder* trace;
    SuspendAwaiter(unsigned* count, TraceRecorder* recorder) : counter(count), trace(recorder) {}
    ~SuspendAwaiter() {
        *counter += 100u;
        if (trace) trace->emit("awaiter_destroyed", 0u, "SuspendAwaiter");
    }
    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<>) const noexcept {
        if (trace) trace->emit("coro_suspended", 0u, "SuspendAwaiter");
    }
    void await_resume() {
        *counter += 10u;
        if (trace) trace->emit("coro_resumed", 0u, "SuspendAwaiter");
    }
};

CoroTask suspend_with_guard_and_awaiter(unsigned* counter, TraceRecorder* trace) {
    FrameGuard guard(counter, trace);
    co_await SuspendAwaiter(counter, trace);
    co_return;
}

template <typename Fn>
ScenarioResult run_slot_scenario(
    const char* scenario,
    const char* qualified_name,
    std::vector<unsigned> args,
    Fn&& body
) {
    TraceRecorder trace;
    unsigned cleanups = 0u;
    unsigned live = 0u;
    bool threw = false;
    unsigned value = 0u;
    try {
        ShardedSlot slot(0u, &trace);
        try {
            value = body(slot, trace);
        } catch (unsigned code) {
            threw = true;
            value = code;
        }
        slot.release_if_live();
        cleanups = slot.cleanups;
        live = slot.resource_live ? 1u : 0u;
    } catch (unsigned code) {
        threw = true;
        value = code;
    }
    return ScenarioResult{
        scenario,
        qualified_name,
        std::move(args),
        threw,
        value,
        cleanups,
        live,
        std::move(trace.events),
    };
}

} // namespace

ScenarioResult future_completion_continuation_before(unsigned input) {
    return run_slot_scenario(
        "future_completion_continuation_before",
        "async_e2e::future_completion_continuation_before",
        {input},
        [input](ShardedSlot& slot, TraceRecorder&) {
            future_attach_continuation(slot);
            promise_set_value(slot, input);
            return slot.continuation_value;
        }
    );
}

ScenarioResult future_completion_continuation_after(unsigned input) {
    return run_slot_scenario(
        "future_completion_continuation_after",
        "async_e2e::future_completion_continuation_after",
        {input},
        [input](ShardedSlot& slot, TraceRecorder&) {
            promise_set_value(slot, input);
            future_attach_continuation(slot);
            return slot.continuation_value;
        }
    );
}

ScenarioResult future_exceptional_propagation(unsigned error_code) {
    return run_slot_scenario(
        "future_exceptional_propagation",
        "async_e2e::future_exceptional_propagation",
        {error_code},
        [error_code](ShardedSlot& slot, TraceRecorder&) {
            promise_set_exception(slot, error_code);
            return future_consume(slot);
        }
    );
}

ScenarioResult abort_subscription_cancels_pending() {
    return run_slot_scenario(
        "abort_subscription_cancels_pending",
        "async_e2e::abort_subscription_cancels_pending",
        {},
        [](ShardedSlot& slot, TraceRecorder& trace) {
            AbortSource abort_source;
            abort_source.trace = &trace;
            abort_source.owner_shard = slot.owner_shard;
            unsigned notified = 0u;
            future_attach_continuation(slot);
            abort_source.subscribe([&slot, &notified]() {
                notified = 1u;
                cancel_slot(slot);
            });
            abort_source.request_abort();
            return slot.outcome * 100u + notified * 10u + slot.cleanups;
        }
    );
}

ScenarioResult abort_subscription_after_completion_noop(unsigned input) {
    return run_slot_scenario(
        "abort_subscription_after_completion_noop",
        "async_e2e::abort_subscription_after_completion_noop",
        {input},
        [input](ShardedSlot& slot, TraceRecorder& trace) {
            AbortSource abort_source;
            abort_source.trace = &trace;
            abort_source.owner_shard = slot.owner_shard;
            abort_source.subscribe([&slot]() { cancel_slot(slot); });
            promise_set_value(slot, input);
            abort_source.request_abort();
            return future_consume(slot);
        }
    );
}

ScenarioResult cancel_then_complete_rejected() {
    return run_slot_scenario(
        "cancel_then_complete_rejected",
        "async_e2e::cancel_then_complete_rejected",
        {},
        [](ShardedSlot& slot, TraceRecorder& trace) {
            AbortSource abort_source;
            abort_source.trace = &trace;
            abort_source.subscribe([&slot]() { cancel_slot(slot); });
            abort_source.request_abort();
            promise_set_value(slot, 19u);
            return future_consume(slot);
        }
    );
}

ScenarioResult coro_resume_and_cleanup(unsigned input) {
    TraceRecorder trace;
    unsigned effects = 0u;
    {
        CoroTask task = suspend_with_guard_and_awaiter(&effects, &trace);
        task.resume();
        task.resume();
    }
    trace.emit("coro_frame_destroyed", 0u, "completed");
    return ScenarioResult{
        "coro_resume_and_cleanup",
        "async_e2e::coro_resume_and_cleanup",
        {input},
        false,
        input + effects,
        1u,
        0u,
        std::move(trace.events),
    };
}

ScenarioResult coro_cancel_while_suspended() {
    TraceRecorder trace;
    unsigned effects = 0u;
    {
        CoroTask task = suspend_with_guard_and_awaiter(&effects, &trace);
        task.resume(); // reaches co_await suspension point
    } // destructor destroys suspended frame and cleans live locals + awaiter
    trace.emit("coro_frame_destroyed", 0u, "destroyed-while-suspended");
    return ScenarioResult{
        "coro_cancel_while_suspended",
        "async_e2e::coro_cancel_while_suspended",
        {},
        false,
        effects,
        1u,
        0u,
        std::move(trace.events),
    };
}

ScenarioResult coro_destroy_before_initial_resume() {
    TraceRecorder trace;
    unsigned effects = 0u;
    {
        CoroTask task = suspend_with_guard_and_awaiter(&effects, &trace);
        (void)task;
    }
    trace.emit("coro_frame_destroyed", 0u, "destroyed-before-start");
    return ScenarioResult{
        "coro_destroy_before_initial_resume",
        "async_e2e::coro_destroy_before_initial_resume",
        {},
        false,
        effects,
        0u,
        0u,
        std::move(trace.events),
    };
}

ScenarioResult coro_abort_subscription_destroys_frame() {
    TraceRecorder trace;
    unsigned effects = 0u;
    AbortSource abort_source;
    abort_source.trace = &trace;
    {
        CoroTask task = suspend_with_guard_and_awaiter(&effects, &trace);
        task.resume();
        abort_source.subscribe([&task, &trace]() {
            task.destroy();
            trace.emit("coro_frame_destroyed", 0u, "abort-subscription");
        });
        abort_source.request_abort();
    }
    return ScenarioResult{
        "coro_abort_subscription_destroys_frame",
        "async_e2e::coro_abort_subscription_destroys_frame",
        {},
        false,
        effects,
        1u,
        0u,
        std::move(trace.events),
    };
}

ScenarioResult shard_transfer_valid(unsigned destination_shard) {
    return run_slot_scenario(
        "shard_transfer_valid",
        "async_e2e::shard_transfer_valid",
        {destination_shard},
        [destination_shard](ShardedSlot& slot, TraceRecorder&) {
            send_to_shard(slot, destination_shard, true);
            receive_on_shard(slot, destination_shard);
            promise_set_value(slot, 19u);
            unsigned val = future_consume(slot);
            unsigned res = read_slot_resource(slot);
            return val + res;
        }
    );
}

ScenarioResult shard_wrong_owner_access() {
    return run_slot_scenario(
        "shard_wrong_owner_access",
        "async_e2e::shard_wrong_owner_access",
        {},
        [](ShardedSlot& slot, TraceRecorder&) {
            slot.current_shard = 1u; // wrong shard accesses shard-0 state
            promise_set_value(slot, 19u);
            return future_consume(slot);
        }
    );
}

ScenarioResult shard_missing_transfer_leak() {
    return run_slot_scenario(
        "shard_missing_transfer_leak",
        "async_e2e::shard_missing_transfer_leak",
        {},
        [](ShardedSlot& slot, TraceRecorder&) {
            send_to_shard(slot, 1u, false);
            return 0u;
        }
    );
}

ScenarioResult shard_broken_transfer_cross_shard() {
    return run_slot_scenario(
        "shard_broken_transfer_cross_shard",
        "async_e2e::shard_broken_transfer_cross_shard",
        {},
        [](ShardedSlot& slot, TraceRecorder&) {
            broken_send_without_transfer(slot, 1u);
            receive_on_shard(slot, 1u);
            return 0u;
        }
    );
}

ScenarioResult shard_use_after_release() {
    return run_slot_scenario(
        "shard_use_after_release",
        "async_e2e::shard_use_after_release",
        {},
        [](ShardedSlot& slot, TraceRecorder&) {
            slot.release_if_live();
            return read_slot_resource(slot);
        }
    );
}

ScenarioResult undispatched_continuation_safe() {
    return run_slot_scenario(
        "undispatched_continuation_safe",
        "async_e2e::undispatched_continuation_safe",
        {},
        [](ShardedSlot& slot, TraceRecorder& trace) {
            future_attach_continuation(slot);
            send_to_shard(slot, 0u, true);
            trace.emit("progress_pending", 0u, "continuation-never-dispatched");
            // Memory-safe cleanup occurs on exit, yet continuation never ran.
            return slot.outcome;
        }
    );
}

} // namespace async_e2e
