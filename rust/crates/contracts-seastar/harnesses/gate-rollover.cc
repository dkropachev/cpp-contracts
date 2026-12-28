// Proof input only. Never execute this loop. Use the original observer and
// a single automatic object, with no suspension or escaping reference.
#include "gate-harness.cc"
#include <seastar/core/shard_id.hh>

namespace executable_pilot {

observation constructed_rollover() noexcept {
    const auto owner = seastar::this_shard_id();
    seastar::gate gate;
    while (gate.get_count() != SIZE_MAX) {
        SEASTAR_ASSERT(owner == seastar::this_shard_id());
        observe(gate);
    }
    SEASTAR_ASSERT(owner == seastar::this_shard_id());
    return observe(gate);
}

} // namespace executable_pilot
