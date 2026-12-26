// Adjacent source contract declarations for coroutine_lifetimes.cc (core Seastar coroutine lifetimes).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::coro_ready_await_no_suspend(int)
//@ status ready
//@ requires input >= -1000 && input <= 1000
//@ ensures result.threw == false && result.value == input + 7 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_coro_ready_await_no_suspend(int input);

//@ target core_suite::coro_suspending_await_and_resume(int)
//@ status ready
//@ requires input >= -1000 && input <= 1000
//@ ensures result.threw == false && result.value == input * 3 + 1 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_coro_suspending_await_and_resume(int input);

//@ target core_suite::coro_suspended_frame_destruction_cleanup()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 1 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_coro_suspended_frame_destruction_cleanup();

//@ target core_suite::coro_negative_resume_after_destroy()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_coro_negative_resume_after_destroy();

//@ target core_suite::coro_negative_leaked_suspended_frame()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_coro_negative_leaked_suspended_frame();
}
