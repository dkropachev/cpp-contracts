#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult shard_foreign_ptr_transfer_and_destroy_on(unsigned target_shard);
ScenarioResult shard_owner_access_valid();
ScenarioResult shard_negative_cross_shard_destroy_misuse();
ScenarioResult shard_negative_cross_shard_deref_misuse();

}  // namespace core_suite
