#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult future_promise_value_and_move(int payload);
ScenarioResult future_promise_exception_propagation(int error_code);
ScenarioResult future_broken_promise_on_detach();
ScenarioResult future_negative_double_set_value();
ScenarioResult future_negative_detached_promise_leaks_state();

}  // namespace core_suite
