// Adjacent source contract declarations for cancellation.cc (core Seastar abort_source semantics).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::cancellation_subscribe_and_idempotent_abort()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 1 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_cancellation_subscribe_and_idempotent_abort();

//@ target core_suite::cancellation_move_and_unlink_safe()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 0 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_cancellation_move_and_unlink_safe();

//@ target core_suite::cancellation_reentrant_callback_safe()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 1 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_cancellation_reentrant_callback_safe();

//@ target core_suite::cancellation_negative_double_fire_on_repeated_abort()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_cancellation_negative_double_fire_on_repeated_abort();

//@ target core_suite::cancellation_negative_dangling_subscription_not_unlinked()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_cancellation_negative_dangling_subscription_not_unlinked();
}
