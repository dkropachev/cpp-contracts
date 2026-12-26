// Adjacent source contract declarations for shard_ownership.cc (core Seastar foreign_ptr & shard affinity).
#pragma once
namespace cpp_contract_sidecars {
struct core_suite_result;

//@ target core_suite::shard_foreign_ptr_transfer_and_destroy_on(unsigned int)
//@ status ready
//@ requires target_shard >= 1 && target_shard <= 16
//@ ensures result.threw == false && result.value == 42 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_shard_foreign_ptr_transfer_and_destroy_on(unsigned int target_shard);

//@ target core_suite::shard_owner_access_valid()
//@ status ready
//@ requires true
//@ ensures result.threw == false && result.value == 77 && result.live_resources == 0
//@ throws false
//@ modifies nothing
core_suite_result contract_shard_owner_access_valid();

//@ target core_suite::shard_negative_cross_shard_destroy_misuse()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_shard_negative_cross_shard_destroy_misuse();

//@ target core_suite::shard_negative_cross_shard_deref_misuse()
//@ status ready
//@ requires true
//@ ensures result.threw == false
//@ throws false
//@ modifies nothing
core_suite_result contract_shard_negative_cross_shard_deref_misuse();
}
