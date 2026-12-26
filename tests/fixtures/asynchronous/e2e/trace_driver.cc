#include "async_scenarios.hh"

#include <cstdlib>
#include <iostream>
#include <string>

namespace {

void emit_json(const async_e2e::ScenarioResult& result) {
    std::cout << "{\"scenario\":\"" << result.scenario
              << "\",\"qualified_name\":\"" << result.qualified_name
              << "\",\"arguments\":[";
    for (std::size_t i = 0; i < result.arguments.size(); ++i) {
        if (i > 0) std::cout << ",";
        std::cout << result.arguments[i];
    }
    std::cout << "],\"outcome\":{\"kind\":\""
              << (result.threw ? "exception" : "normal")
              << "\",\"value\":" << result.value
              << "},\"cleanups\":" << result.cleanups
              << ",\"live_resources\":" << result.live_resources
              << ",\"events\":[";
    for (std::size_t i = 0; i < result.events.size(); ++i) {
        if (i > 0) std::cout << ",";
        const auto& ev = result.events[i];
        std::cout << "{\"kind\":\"" << ev.kind
                  << "\",\"shard\":" << ev.shard
                  << ",\"detail\":\"" << ev.detail << "\"}";
    }
    std::cout << "]}\n";
}

bool dispatch_one(const std::string& name, unsigned arg) {
    using namespace async_e2e;
    if (name == "future_completion_continuation_before") emit_json(future_completion_continuation_before(arg));
    else if (name == "future_completion_continuation_after") emit_json(future_completion_continuation_after(arg));
    else if (name == "future_exceptional_propagation") emit_json(future_exceptional_propagation(arg));
    else if (name == "abort_subscription_cancels_pending") emit_json(abort_subscription_cancels_pending());
    else if (name == "abort_subscription_after_completion_noop") emit_json(abort_subscription_after_completion_noop(arg));
    else if (name == "cancel_then_complete_rejected") emit_json(cancel_then_complete_rejected());
    else if (name == "coro_resume_and_cleanup") emit_json(coro_resume_and_cleanup(arg));
    else if (name == "coro_cancel_while_suspended") emit_json(coro_cancel_while_suspended());
    else if (name == "coro_destroy_before_initial_resume") emit_json(coro_destroy_before_initial_resume());
    else if (name == "coro_abort_subscription_destroys_frame") emit_json(coro_abort_subscription_destroys_frame());
    else if (name == "shard_transfer_valid") emit_json(shard_transfer_valid(arg));
    else if (name == "shard_wrong_owner_access") emit_json(shard_wrong_owner_access());
    else if (name == "shard_missing_transfer_leak") emit_json(shard_missing_transfer_leak());
    else if (name == "shard_broken_transfer_cross_shard") emit_json(shard_broken_transfer_cross_shard());
    else if (name == "shard_use_after_release") emit_json(shard_use_after_release());
    else if (name == "undispatched_continuation_safe") emit_json(undispatched_continuation_safe());
    else return false;
    return true;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::string mode(argv[1]);
    if (mode == "--all") {
        emit_json(async_e2e::future_completion_continuation_before(19u));
        emit_json(async_e2e::future_completion_continuation_after(19u));
        emit_json(async_e2e::future_exceptional_propagation(77u));
        emit_json(async_e2e::abort_subscription_cancels_pending());
        emit_json(async_e2e::abort_subscription_after_completion_noop(19u));
        emit_json(async_e2e::cancel_then_complete_rejected());
        emit_json(async_e2e::coro_resume_and_cleanup(5u));
        emit_json(async_e2e::coro_cancel_while_suspended());
        emit_json(async_e2e::coro_destroy_before_initial_resume());
        emit_json(async_e2e::coro_abort_subscription_destroys_frame());
        emit_json(async_e2e::shard_transfer_valid(1u));
        emit_json(async_e2e::shard_wrong_owner_access());
        emit_json(async_e2e::shard_missing_transfer_leak());
        emit_json(async_e2e::shard_broken_transfer_cross_shard());
        emit_json(async_e2e::shard_use_after_release());
        emit_json(async_e2e::undispatched_continuation_safe());
        return 0;
    }
    unsigned arg = argc > 2 ? static_cast<unsigned>(std::strtoull(argv[2], nullptr, 10)) : 0u;
    return dispatch_one(mode, arg) ? 0 : 2;
}
