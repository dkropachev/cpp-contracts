// Parse only. Select the instantiated destructor on the exact state type
// used by the native void-future fixture. Never invoke this function.
#include "../core-suite/fixtures/gate-lifecycle.cc"

using drain_state = seastar::future_state<seastar::internal::monostate>;

[[maybe_unused]] static void select_drain_cleanup(drain_state& state) noexcept {
    state.~drain_state();
}
