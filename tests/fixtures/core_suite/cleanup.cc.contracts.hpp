// Adjacent source contract declarations for cleanup.cc (core Seastar deferred_action semantics).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::cleanup_defer_normal_and_lifo()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 21 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_cleanup_defer_normal_and_lifo();

//@ target core_suite::cleanup_defer_cancel_and_move()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 1 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_cleanup_defer_cancel_and_move();

//@ target core_suite::cleanup_defer_exception_unwind(int)
//@ status ready
//@ requires error_code >= 1 && error_code <= 999
//@ ensures result.threw == true && result.value == error_code && result.live_resources == 0
//@ throws true
//@ modifies nothing
core_suite_result contract_cleanup_defer_exception_unwind(int error_code);

//@ target core_suite::cleanup_negative_double_run_after_move()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_cleanup_negative_double_run_after_move();

//@ target core_suite::cleanup_negative_unwind_resource_leak()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_cleanup_negative_unwind_resource_leak();
}
