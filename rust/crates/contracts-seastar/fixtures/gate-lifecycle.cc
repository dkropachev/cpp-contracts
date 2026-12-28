// Exercise the public methods on one reactor shard, including destruction.
#include <seastar/core/app-template.hh>
#include <seastar/core/gate.hh>
#include <seastar/core/shard_id.hh>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <utility>

static size_t fresh_count() noexcept {
    seastar::gate local;
    return local.get_count();
}

static void check(bool ok) {
    if (!ok) {
        std::abort();
    }
}

// Separate native coverage for virtual destruction through a base pointer.
// The component proof concerns a complete gate only.
struct tracked_gate final : seastar::gate {
    unsigned& destroyed;
    explicit tracked_gate(unsigned& count) noexcept : destroyed(count) {}
    ~tracked_gate() override {
        ::check(is_closed() && get_count() == 0);
        ++destroyed;
    }
};

static void exercise(unsigned initial, unsigned released, bool derived, bool destroy_first) {
    const auto owner = seastar::this_shard_id();
    unsigned destroyed = 0;
    std::unique_ptr<seastar::gate> gate;
    if (derived) {
        gate = std::make_unique<tracked_gate>(destroyed);
    } else {
        gate = std::make_unique<seastar::gate>();
    }
    auto observe = [&] (unsigned count, bool closed) {
        check(seastar::this_shard_id() == owner);
        check(gate->get_count() == count && gate->is_closed() == closed);
    };
    observe(0, false);
    for (unsigned i = 0; i < initial; ++i) {
        check(gate->try_enter());
        observe(i + 1, false);
    }
    unsigned n = initial;
    for (unsigned i = 0; i < released; ++i) {
        gate->leave();
        observe(--n, false);
    }
    auto pending = gate->close();
    auto drained = std::move(pending);
    for (;;) {
        observe(n, true);
        check(!gate->try_enter());
        observe(n, true);
        check(drained.available() == (n == 0));
        if (!n) {
            break;
        }
        gate->leave();
        --n;
    }
    check(!drained.failed());
    if (destroy_first) {
        gate.reset();
    }
    check(destroyed == unsigned(derived && destroy_first));
    check(drained.available() && !drained.failed());
    drained.get();
    gate.reset();
    check(destroyed == unsigned(derived));
    std::printf("gate %u %u %d %d ok\n", initial, released, derived, destroy_first);
}

int main(int argc, char** argv) {
    seastar::app_template app;
    return app.run(argc, argv, [] {
        check(fresh_count() == 0);
        for (unsigned n = 0; n <= 16; ++n) {
            for (unsigned released = 0; released <= n; ++released) {
                for (bool derived : {false, true}) {
                    for (bool destroy_first : {false, true}) {
                        exercise(n, released, derived, destroy_first);
                    }
                }
            }
        }
        return seastar::make_ready_future<>();
    });
}
