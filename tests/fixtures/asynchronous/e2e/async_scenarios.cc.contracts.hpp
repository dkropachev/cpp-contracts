// Adjacent source contract declarations for async_scenarios.cc.
// Implementations remain in the original source; sidecars do not constitute proofs.
#pragma once
namespace cpp_contract_sidecars {
struct type_scenario_result;

//@ target async_e2e::future_completion_continuation_before(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_future_completion_continuation_before(unsigned int input);

//@ target async_e2e::future_completion_continuation_after(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_future_completion_continuation_after(unsigned int input);

//@ target async_e2e::future_exceptional_propagation(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_future_exceptional_propagation(unsigned int error_code);

//@ target async_e2e::abort_subscription_cancels_pending()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_abort_subscription_cancels_pending();

//@ target async_e2e::abort_subscription_after_completion_noop(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_abort_subscription_after_completion_noop(unsigned int input);

//@ target async_e2e::cancel_then_complete_rejected()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_cancel_then_complete_rejected();

//@ target async_e2e::coro_resume_and_cleanup(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_coro_resume_and_cleanup(unsigned int input);

//@ target async_e2e::coro_cancel_while_suspended()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_coro_cancel_while_suspended();

//@ target async_e2e::coro_destroy_before_initial_resume()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_coro_destroy_before_initial_resume();

//@ target async_e2e::coro_abort_subscription_destroys_frame()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_coro_abort_subscription_destroys_frame();

//@ target async_e2e::shard_transfer_valid(unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_shard_transfer_valid(unsigned int destination_shard);

//@ target async_e2e::shard_wrong_owner_access()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_shard_wrong_owner_access();

//@ target async_e2e::shard_missing_transfer_leak()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_shard_missing_transfer_leak();

//@ target async_e2e::shard_broken_transfer_cross_shard()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_shard_broken_transfer_cross_shard();

//@ target async_e2e::shard_use_after_release()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_shard_use_after_release();

//@ target async_e2e::undispatched_continuation_safe()
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
type_scenario_result contract_undispatched_continuation_safe();
}
