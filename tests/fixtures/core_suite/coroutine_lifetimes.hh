#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult coro_ready_await_no_suspend(int input);
ScenarioResult coro_suspending_await_and_resume(int input);
ScenarioResult coro_suspended_frame_destruction_cleanup();
ScenarioResult coro_negative_resume_after_destroy();
ScenarioResult coro_negative_leaked_suspended_frame();

}  // namespace core_suite
