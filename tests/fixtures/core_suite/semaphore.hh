#pragma once

#include "core_suite_common.hh"

namespace core_suite {

ScenarioResult semaphore_signal_consume_fifo_balanced(unsigned initial_units);
ScenarioResult semaphore_broken_rejects_waiters();
ScenarioResult semaphore_consume_negative_counter_tracked(unsigned consume_units);
ScenarioResult semaphore_negative_over_release_corrupts_fifo();
ScenarioResult semaphore_negative_wait_on_broken_succeeds();

}  // namespace core_suite
