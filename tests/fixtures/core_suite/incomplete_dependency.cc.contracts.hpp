// Adjacent source contract declarations for incomplete_dependency.cc (backlog & unsupported deps).
#pragma once
namespace cpp_contract_sidecars {

//@ target core_suite::pending_library_backlog_helper(int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
int contract_pending_library_backlog_helper(int x);

//@ target core_suite::unsupported_reactor_epoll_wait(int)
//@ status ready
//@ requires timeout_ms >= 0
//@ ensures result >= 0
//@ throws false
//@ modifies nothing
int contract_unsupported_reactor_epoll_wait(int timeout_ms);

//@ target core_suite::caller_of_unsupported_runtime(int)
//@ status ready
//@ requires timeout_ms >= 0
//@ ensures result >= 0
//@ throws false
//@ modifies nothing
int contract_caller_of_unsupported_runtime(int timeout_ms);
}
