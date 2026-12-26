// Adjacent source contract declarations for unsupported_scheduling.cc.
// Unsupported external scheduler calls propagate to transitive callers.
#pragma once
namespace cpp_contract_sidecars {

//@ target async_e2e_unsupported::middle_scheduler_relay(unsigned int, unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
unsigned int contract_middle_scheduler_relay(unsigned int destination_shard, unsigned int token);

//@ target async_e2e_unsupported::caller_submitting_across_shards(unsigned int, unsigned int)
//@ status pending
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
unsigned int contract_caller_submitting_across_shards(unsigned int destination_shard, unsigned int token);
}
