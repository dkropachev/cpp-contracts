// Adjacent source contract declarations for gate.cc (core Seastar gate closure & accounting).
// Sidecar declarations bind obligations to original C++23 definitions; they never discharge proofs.
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::gate_enter_leave_close_balanced(unsigned int)
//@ status ready
//@ requires count <= 64
//@ ensures result.threw == false && result.live_resources == 0 && result.value == count
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_enter_leave_close_balanced(unsigned int count);

//@ target core_suite::gate_try_enter_after_close_rejected()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_try_enter_after_close_rejected();

//@ target core_suite::gate_capacity_boundary_checked()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 1
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_capacity_boundary_checked();

//@ target core_suite::gate_negative_leave_underflow()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_negative_leave_underflow();

//@ target core_suite::gate_negative_enter_after_close_unchecked()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_negative_enter_after_close_unchecked();

//@ target core_suite::gate_negative_capacity_overflow()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_gate_negative_capacity_overflow();
}
