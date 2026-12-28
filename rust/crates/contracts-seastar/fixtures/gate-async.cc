// Exercise real continuations and pending handle destruction on a single shard.
#include <seastar/core/app-template.hh>
#include <seastar/core/coroutine.hh>
#include <seastar/core/gate.hh>
#include <seastar/core/shard_id.hh>
#include <cstdio>
#include <cstdlib>
#include <optional>
#include <utility>

using namespace seastar;

static void check(bool ok) {
    if (!ok) {
        std::abort();
    }
}

struct operation_failed {};

static future<> exercise(gate& g, bool named, bool attempt, bool fail, bool callback_first) {
    const auto shard = this_shard_id();
    promise<int> work;
    unsigned invoked = 0;
    auto action = [&] {
        check(++invoked == 1 && g.get_count() == 1);
        return work.get_future();
    };
    auto result = attempt ? try_with_gate(g, action) : with_gate(g, action);
    check(!result.available() && invoked == 1);
    auto guard = g.hold();
    unsigned signals = 0;
    auto done = g.close().then([&] {
        check(this_shard_id() == shard && g.is_closed() && g.get_count() == 0);
        check(++signals == 1);
    });
    check(!done.available() && g.get_count() == 2);
    // A live holder can still be copied after close. It delays the same drain.
    auto copy = guard;
    check(g.get_count() == 3);
    gate other;
    auto assigned = other.hold();
    auto other_done = other.close();
    assigned = copy;
    check(other_done.available() && other.get_count() == 0 && g.get_count() == 4);
    other_done.get();
    assigned = guard;
    check(g.get_count() == 4);
    assigned = std::move(copy);
    check(g.get_count() == 3);
    copy.release();
    guard.release();
    check(g.get_count() == 2 && !done.available());

    try {
        auto unexpected = with_gate(g, action);
        std::abort();
    } catch (const named_gate_closed_exception&) {
        check(named);
    } catch (const gate_closed_exception&) {
        check(!named);
    }
    auto refused = try_with_gate(g, action);
    check(refused.available() && refused.failed());
    try {
        refused.get();
        std::abort();
    } catch (const named_gate_closed_exception&) {
        check(named);
    } catch (const gate_closed_exception&) {
        check(!named);
    }
    check(invoked == 1 && g.get_count() == 2);
    if (!callback_first) {
        assigned.release();
        check(g.get_count() == 1 && !done.available());
    }
    if (fail) {
        work.set_exception(operation_failed{});
    } else {
        work.set_value(37);
    }
    try {
        auto value = co_await std::move(result);
        check(!fail && value == 37);
    } catch (const operation_failed&) {
        check(fail);
    }
    if (callback_first) {
        check(g.get_count() == 1 && !done.available() && signals == 0);
        assigned.release();
    }
    co_await std::move(done);
    check(signals == 1 && this_shard_id() == shard && g.get_count() == 0 && g.is_closed());
    std::printf("async %d %d %d %d ok\n", named, attempt, fail, callback_first);
}

// Keep the original handle through a prefix of the matching releases.
// The move may happen before, during or after the drain.
static void move_at(unsigned count, unsigned before_move, bool destroy_first) {
    std::optional<gate> g(std::in_place);
    for (unsigned i = 0; i < count; ++i) {
        check(g->try_enter());
    }
    auto original = g->close();
    auto observe = [&] (const future<>& handle) {
        check(g->is_closed() && g->get_count() == count);
        check(handle.available() == (count == 0));
    };
    observe(original);
    for (unsigned i = 0; i < before_move; ++i) {
        g->leave();
        --count;
        observe(original);
    }
    auto moved = std::move(original);
    observe(moved);
    while (count) {
        g->leave();
        --count;
        observe(moved);
    }
    if (destroy_first) {
        g.reset();
    }
    check(moved.available() && !moved.failed());
    moved.get();
    g.reset();
}

// Dropping a pending future detaches the promise. The final leave must
// still drain the gate without writing to either destroyed handle.
static void drop_at(unsigned count, unsigned before_drop, bool move_first) {
    gate g;
    for (unsigned i = 0; i < count; ++i) {
        check(g.try_enter());
    }
    {
        auto original = g.close();
        for (unsigned i = 0; i < before_drop; ++i) {
            check(!original.available());
            g.leave();
            --count;
        }
        check(count && !original.available());
        if (move_first) {
            auto moved = std::move(original);
            check(!moved.available());
        }
    }
    while (count) {
        check(g.is_closed() && g.get_count() == count);
        g.leave();
        --count;
    }
    check(g.is_closed() && !g.try_enter() && g.get_count() == 0);
}

static future<> run_cases() {
    for (unsigned n = 1; n <= 16; ++n) {
        for (unsigned before = 0; before < n; ++before) {
            for (bool moved : {false, true}) {
                drop_at(n, before, moved);
                std::printf("async drop %u %u %d ok\n", n, before, moved);
            }
        }
    }
    for (unsigned n = 0; n <= 16; ++n) {
        for (unsigned before = 0; before <= n; ++before) {
            for (bool first : {false, true}) {
                move_at(n, before, first);
                std::printf("async move %u %u %d ok\n", n, before, first);
            }
        }
    }
    for (bool named : {false, true}) {
        for (bool attempt : {false, true}) {
            for (bool fail : {false, true}) {
                for (bool callback_first : {false, true}) {
                    gate plain;
                    named_gate labeled("async");
                    co_await exercise(named ? static_cast<gate&>(labeled) : plain,
                                      named, attempt, fail, callback_first);
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    app_template app;
    return app.run(argc, argv, run_cases);
}
