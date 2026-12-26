// Adjacent source contract declarations for future_completion.cc (core Seastar promise/future).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::future_promise_value_and_move(int)
//@ status ready
//@ requires payload >= -1000 && payload <= 1000
//@ ensures result.threw == false && result.value == payload + 10 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_future_promise_value_and_move(int payload);

//@ target core_suite::future_promise_exception_propagation(int)
//@ status ready
//@ requires error_code >= 1 && error_code <= 999
//@ ensures result.threw == true && result.value == error_code && result.live_resources == 0
//@ throws true
//@ modifies nothing
core_suite_result contract_future_promise_exception_propagation(int error_code);

//@ target core_suite::future_broken_promise_on_detach()
//@ status ready
//@ requires true
//@ ensures result.threw == true && result.value == 400 && result.live_resources == 0
//@ throws true
//@ modifies nothing
core_suite_result contract_future_broken_promise_on_detach();

//@ target core_suite::future_negative_double_set_value()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_future_negative_double_set_value();

//@ target core_suite::future_negative_detached_promise_leaks_state()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_future_negative_detached_promise_leaks_state();
}
