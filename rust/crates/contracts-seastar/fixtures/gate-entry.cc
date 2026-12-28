// Exercise the original entry wrappers on one shard, including virtual
// exception selection and the lifetime of a moved holder during close.
#include <seastar/core/app-template.hh>
#include <seastar/core/gate.hh>
#include <seastar/core/shard_id.hh>
#include <cstdio>
#include <cstdlib>
#include <utility>

static void check(bool condition) {
    if (!condition) {
        std::abort();
    }
}

template<class Action>
static void rejected(seastar::gate& gate, bool named, Action action) {
    const auto count = gate.get_count();
    try {
        action();
        std::abort();
    } catch (const seastar::named_gate_closed_exception&) {
        check(named);
    } catch (const seastar::gate_closed_exception&) {
        check(!named);
    }
    check(gate.is_closed() && gate.get_count() == count);
}

static void exercise(seastar::gate& gate, bool named) {
    const auto owner = seastar::this_shard_id();
    check(!gate.is_closed() && gate.get_count() == 0);
    gate.enter();
    auto held = gate.hold();
    auto optional = gate.try_hold();
    check(optional.has_value() && gate.get_count() == 3);
    auto moved = std::move(held);
    held.release();
    check(gate.get_count() == 3);
    auto drained = gate.close();
    for (unsigned n = 3; ; --n) {
        check(owner == seastar::this_shard_id());
        check(gate.is_closed() && gate.get_count() == n);
        rejected(gate, named, [&] { gate.enter(); });
        rejected(gate, named, [&] { auto guard = gate.hold(); });
        check(!gate.try_hold().has_value());
        check(gate.get_count() == n && drained.available() == (n == 0));
        std::printf("wrapper %d %u ok\n", named, n);
        if (n == 3) {
            optional.reset();
        } else if (n == 2) {
            moved.release();
            moved.release();
        } else if (n == 1) {
            gate.leave();
        } else {
            break;
        }
    }
    drained.get();
}

int main(int argc, char** argv) {
    seastar::app_template app;
    return app.run(argc, argv, [] {
        seastar::gate plain;
        seastar::named_gate named("entry");
        exercise(plain, false);
        exercise(named, true);
        return seastar::make_ready_future<>();
    });
}
