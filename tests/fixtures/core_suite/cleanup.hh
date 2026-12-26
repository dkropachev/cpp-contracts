#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult cleanup_defer_normal_and_lifo();
ScenarioResult cleanup_defer_cancel_and_move();
ScenarioResult cleanup_defer_exception_unwind(int error_code);
ScenarioResult cleanup_negative_double_run_after_move();
ScenarioResult cleanup_negative_unwind_resource_leak();

}  // namespace core_suite
