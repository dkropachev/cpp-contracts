// Preparation only: compile against the original header; no executable proof.
#include <seastar/core/gate.hh>

namespace executable_pilot {

struct observation {
    bool result;
    bool closed_before;
    bool closed_after;
    size_t count_before;
    size_t count_after;
};

// This calls the original methods on the entire object. A universal theorem
// still needs their actual representation, closure and owner-shard invariant.
observation observe(seastar::gate& gate) noexcept {
    const bool closed_before = gate.is_closed();
    const size_t count_before = gate.get_count();
    const bool result = gate.try_enter();
    return {result, closed_before, gate.is_closed(), count_before, gate.get_count()};
}

bool constructed_open() noexcept {
    seastar::gate gate;
    const auto before = observe(gate);
    if (before.result) {
        gate.leave();
    }
    return before.result && !before.closed_before && !before.closed_after
        && before.count_before == 0 && before.count_after == 1
        && gate.get_count() == 0;
}

bool constructed_closed() noexcept {
    seastar::gate gate;
    auto drained = gate.close();
    const auto before = observe(gate);
    const bool ready = drained.available();
    if (ready) {
        drained.get();
    }
    return !before.result && before.closed_before && before.closed_after
        && before.count_before == 0 && before.count_after == 0 && ready;
}

} // namespace executable_pilot

int main() {
    const bool open = executable_pilot::constructed_open();
    const bool closed = executable_pilot::constructed_closed();
    return open && closed ? 0 : 1;
}
