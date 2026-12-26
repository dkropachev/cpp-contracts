#include "cancellation.hh"
#include "cleanup.hh"
#include "core_suite_common.hh"
#include "coroutine_lifetimes.hh"
#include "future_completion.hh"
#include "gate.hh"
#include "semaphore.hh"
#include "shard_ownership.hh"

#include <cstdlib>
#include <iostream>
#include <string>

namespace {

void emit_json(const core_suite::ScenarioResult& result) {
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

bool dispatch_one(const std::string& name, long long arg) {
    using namespace core_suite;
    // 1. Gate closure & open-entry capacity accounting
    if (name == "gate_enter_leave_close_balanced")
        emit_json(gate_enter_leave_close_balanced(static_cast<unsigned>(arg)));
    else if (name == "gate_try_enter_after_close_rejected")
        emit_json(gate_try_enter_after_close_rejected());
    else if (name == "gate_capacity_boundary_checked")
        emit_json(gate_capacity_boundary_checked());
    else if (name == "gate_negative_leave_underflow")
        emit_json(gate_negative_leave_underflow());
    else if (name == "gate_negative_enter_after_close_unchecked")
        emit_json(gate_negative_enter_after_close_unchecked());
    else if (name == "gate_negative_capacity_overflow")
        emit_json(gate_negative_capacity_overflow());
    // 2. Semaphore accounting
    else if (name == "semaphore_signal_consume_fifo_balanced")
        emit_json(semaphore_signal_consume_fifo_balanced(static_cast<unsigned>(arg)));
    else if (name == "semaphore_broken_rejects_waiters")
        emit_json(semaphore_broken_rejects_waiters());
    else if (name == "semaphore_consume_negative_counter_tracked")
        emit_json(semaphore_consume_negative_counter_tracked(static_cast<unsigned>(arg)));
    else if (name == "semaphore_negative_over_release_corrupts_fifo")
        emit_json(semaphore_negative_over_release_corrupts_fifo());
    else if (name == "semaphore_negative_wait_on_broken_succeeds")
        emit_json(semaphore_negative_wait_on_broken_succeeds());
    // 3. Cancellation
    else if (name == "cancellation_subscribe_and_idempotent_abort")
        emit_json(cancellation_subscribe_and_idempotent_abort());
    else if (name == "cancellation_move_and_unlink_safe")
        emit_json(cancellation_move_and_unlink_safe());
    else if (name == "cancellation_reentrant_callback_safe")
        emit_json(cancellation_reentrant_callback_safe());
    else if (name == "cancellation_negative_double_fire_on_repeated_abort")
        emit_json(cancellation_negative_double_fire_on_repeated_abort());
    else if (name == "cancellation_negative_dangling_subscription_not_unlinked")
        emit_json(cancellation_negative_dangling_subscription_not_unlinked());
    // 4. Future completion
    else if (name == "future_promise_value_and_move")
        emit_json(future_promise_value_and_move(static_cast<int>(arg)));
    else if (name == "future_promise_exception_propagation")
        emit_json(future_promise_exception_propagation(static_cast<int>(arg)));
    else if (name == "future_broken_promise_on_detach")
        emit_json(future_broken_promise_on_detach());
    else if (name == "future_negative_double_set_value")
        emit_json(future_negative_double_set_value());
    else if (name == "future_negative_detached_promise_leaks_state")
        emit_json(future_negative_detached_promise_leaks_state());
    // 5. Normal & exceptional cleanup
    else if (name == "cleanup_defer_normal_and_lifo")
        emit_json(cleanup_defer_normal_and_lifo());
    else if (name == "cleanup_defer_cancel_and_move")
        emit_json(cleanup_defer_cancel_and_move());
    else if (name == "cleanup_defer_exception_unwind")
        emit_json(cleanup_defer_exception_unwind(static_cast<int>(arg)));
    else if (name == "cleanup_negative_double_run_after_move")
        emit_json(cleanup_negative_double_run_after_move());
    else if (name == "cleanup_negative_unwind_resource_leak")
        emit_json(cleanup_negative_unwind_resource_leak());
    // 6. Coroutine lifetimes
    else if (name == "coro_ready_await_no_suspend")
        emit_json(coro_ready_await_no_suspend(static_cast<int>(arg)));
    else if (name == "coro_suspending_await_and_resume")
        emit_json(coro_suspending_await_and_resume(static_cast<int>(arg)));
    else if (name == "coro_suspended_frame_destruction_cleanup")
        emit_json(coro_suspended_frame_destruction_cleanup());
    else if (name == "coro_negative_resume_after_destroy")
        emit_json(coro_negative_resume_after_destroy());
    else if (name == "coro_negative_leaked_suspended_frame")
        emit_json(coro_negative_leaked_suspended_frame());
    // 7. Shard ownership
    else if (name == "shard_foreign_ptr_transfer_and_destroy_on")
        emit_json(shard_foreign_ptr_transfer_and_destroy_on(static_cast<unsigned>(arg)));
    else if (name == "shard_owner_access_valid")
        emit_json(shard_owner_access_valid());
    else if (name == "shard_negative_cross_shard_destroy_misuse")
        emit_json(shard_negative_cross_shard_destroy_misuse());
    else if (name == "shard_negative_cross_shard_deref_misuse")
        emit_json(shard_negative_cross_shard_deref_misuse());
    else
        return false;
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        return 2;
    }
    const std::string mode(argv[1]);
    if (mode == "--all") {
        emit_json(core_suite::gate_enter_leave_close_balanced(3u));
        emit_json(core_suite::gate_try_enter_after_close_rejected());
        emit_json(core_suite::gate_capacity_boundary_checked());
        emit_json(core_suite::gate_negative_leave_underflow());
        emit_json(core_suite::gate_negative_enter_after_close_unchecked());
        emit_json(core_suite::gate_negative_capacity_overflow());
        emit_json(core_suite::semaphore_signal_consume_fifo_balanced(2u));
        emit_json(core_suite::semaphore_broken_rejects_waiters());
        emit_json(core_suite::semaphore_consume_negative_counter_tracked(4u));
        emit_json(core_suite::semaphore_negative_over_release_corrupts_fifo());
        emit_json(core_suite::semaphore_negative_wait_on_broken_succeeds());
        emit_json(core_suite::cancellation_subscribe_and_idempotent_abort());
        emit_json(core_suite::cancellation_move_and_unlink_safe());
        emit_json(core_suite::cancellation_reentrant_callback_safe());
        emit_json(core_suite::cancellation_negative_double_fire_on_repeated_abort());
        emit_json(core_suite::cancellation_negative_dangling_subscription_not_unlinked());
        emit_json(core_suite::future_promise_value_and_move(15));
        emit_json(core_suite::future_promise_exception_propagation(77));
        emit_json(core_suite::future_broken_promise_on_detach());
        emit_json(core_suite::future_negative_double_set_value());
        emit_json(core_suite::future_negative_detached_promise_leaks_state());
        emit_json(core_suite::cleanup_defer_normal_and_lifo());
        emit_json(core_suite::cleanup_defer_cancel_and_move());
        emit_json(core_suite::cleanup_defer_exception_unwind(55));
        emit_json(core_suite::cleanup_negative_double_run_after_move());
        emit_json(core_suite::cleanup_negative_unwind_resource_leak());
        emit_json(core_suite::coro_ready_await_no_suspend(10));
        emit_json(core_suite::coro_suspending_await_and_resume(6));
        emit_json(core_suite::coro_suspended_frame_destruction_cleanup());
        emit_json(core_suite::coro_negative_resume_after_destroy());
        emit_json(core_suite::coro_negative_leaked_suspended_frame());
        emit_json(core_suite::shard_foreign_ptr_transfer_and_destroy_on(1u));
        emit_json(core_suite::shard_owner_access_valid());
        emit_json(core_suite::shard_negative_cross_shard_destroy_misuse());
        emit_json(core_suite::shard_negative_cross_shard_deref_misuse());
        return 0;
    }
    const long long arg = argc > 2 ? std::strtoll(argv[2], nullptr, 10) : 0LL;
    return dispatch_one(mode, arg) ? 0 : 2;
}
