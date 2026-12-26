#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult gate_enter_leave_close_balanced(unsigned count);
ScenarioResult gate_try_enter_after_close_rejected();
ScenarioResult gate_capacity_boundary_checked();
ScenarioResult gate_negative_leave_underflow();
ScenarioResult gate_negative_enter_after_close_unchecked();
ScenarioResult gate_negative_capacity_overflow();

}  // namespace core_suite
