// Observe scheduling after the promise and the gate storage are gone.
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

struct callback_failure {};

static future<> scheduled(unsigned n, unsigned before, bool move_first, bool fail) {
    auto shard = this_shard_id();
    std::optional<gate> owner(std::in_place);
    for (unsigned i = 0; i < n; ++i) {
        check(owner->try_enter());
    }
    auto result = owner->close();
    for (unsigned i = 0; i < before; ++i) {
        owner->leave();
    }
    check(!result.available() && owner->get_count() == n - before);
    unsigned calls = 0;
    auto callback = [&] {
        check(!owner && this_shard_id() == shard && ++calls == 1);
        if (fail) {
            throw callback_failure{};
        }
    };
    auto attach = [&] {
        if (move_first) {
            auto moved = std::move(result);
            return moved.then(std::move(callback));
        }
        return result.then(std::move(callback));
    };
    auto done = attach();
    for (unsigned i = before; i < n; ++i) {
        check(!done.available() && calls == 0);
        owner->leave();
        check(owner->get_count() == n - i - 1 && owner->is_closed());
    }
    check(!done.available() && calls == 0);
    owner.reset();
    try {
        co_await std::move(done);
        check(!fail);
    } catch (const callback_failure&) {
        check(fail);
    }
    check(calls == 1 && this_shard_id() == shard);
    std::printf("handoff %u %u %d %d ok\n", n, before, move_first, fail);
}

static future<> run_cases() {
    for (unsigned n = 1; n <= 16; ++n) {
        for (unsigned before = 0; before < n; ++before) {
            for (bool moved : {false, true}) {
                for (bool fail : {false, true}) {
                    co_await scheduled(n, before, moved, fail);
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    app_template app;
    return app.run(argc, argv, run_cases);
}
