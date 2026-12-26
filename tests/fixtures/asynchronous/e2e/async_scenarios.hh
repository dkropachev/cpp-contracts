#pragma once

#include <string>
#include <vector>

namespace async_e2e {

struct TraceEvent {
    std::string kind;
    unsigned shard;
    std::string detail;
};

struct ScenarioResult {
    std::string scenario;
    std::string qualified_name;
    std::vector<unsigned> arguments;
    bool threw;
    unsigned value;
    unsigned cleanups;
    unsigned live_resources;
    std::vector<TraceEvent> events;
};

// 1. Future/promise completion & continuation attachment
ScenarioResult future_completion_continuation_before(unsigned input);
ScenarioResult future_completion_continuation_after(unsigned input);
ScenarioResult future_exceptional_propagation(unsigned error_code);

// 2. Cancellation & abort subscription handling
ScenarioResult abort_subscription_cancels_pending();
ScenarioResult abort_subscription_after_completion_noop(unsigned input);
ScenarioResult cancel_then_complete_rejected();

// 3. Coroutine suspension/resumption & suspended-frame lifetime cleanup
ScenarioResult coro_resume_and_cleanup(unsigned input);
ScenarioResult coro_cancel_while_suspended();
ScenarioResult coro_destroy_before_initial_resume();
ScenarioResult coro_abort_subscription_destroys_frame();

// 4. Shard ownership & cross-shard transfer (positive and negative)
ScenarioResult shard_transfer_valid(unsigned destination_shard);
ScenarioResult shard_wrong_owner_access();
ScenarioResult shard_missing_transfer_leak();
ScenarioResult shard_broken_transfer_cross_shard();
ScenarioResult shard_use_after_release();

// 5. Progress vs safety separation (safe memory/cleanup, never dispatched)
ScenarioResult undispatched_continuation_safe();

} // namespace async_e2e
