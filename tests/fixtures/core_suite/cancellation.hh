#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult cancellation_subscribe_and_idempotent_abort();
ScenarioResult cancellation_move_and_unlink_safe();
ScenarioResult cancellation_reentrant_callback_safe();
ScenarioResult cancellation_negative_double_fire_on_repeated_abort();
ScenarioResult cancellation_negative_dangling_subscription_not_unlinked();

}  // namespace core_suite
