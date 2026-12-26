// Adjacent source contract declarations for semaphore.cc (core Seastar semaphore accounting).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::semaphore_signal_consume_fifo_balanced(unsigned int)
//@ status ready
//@ requires initial_units >= 1 && initial_units <= 64
//@ ensures result.threw == false && result.value == 12 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_semaphore_signal_consume_fifo_balanced(unsigned int initial_units);

//@ target core_suite::semaphore_broken_rejects_waiters()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 2
//@ throws false
//@ modifies nothing
core_suite_result contract_semaphore_broken_rejects_waiters();

//@ target core_suite::semaphore_consume_negative_counter_tracked(unsigned int)
//@ status ready
//@ requires consume_units >= 2 && consume_units <= 64
//@ ensures result.threw == false && result.value == 1
//@ throws false
//@ modifies nothing
core_suite_result contract_semaphore_consume_negative_counter_tracked(unsigned int consume_units);

//@ target core_suite::semaphore_negative_over_release_corrupts_fifo()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_semaphore_negative_over_release_corrupts_fifo();

//@ target core_suite::semaphore_negative_wait_on_broken_succeeds()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_semaphore_negative_wait_on_broken_succeeds();
}
