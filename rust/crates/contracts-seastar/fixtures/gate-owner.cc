// Each invocation owns a complete gate for one synchronous scope.
#include <seastar/core/app-template.hh>
#include <seastar/core/coroutine.hh>
#include <seastar/core/gate.hh>
#include <seastar/core/shard_id.hh>
#include <seastar/core/smp.hh>
#include <cstdio>
#include <cstdlib>
#include <utility>

using namespace seastar;

unsigned gate_owner_trace() noexcept {
    const auto birth = this_shard_id();
    gate local;
    const auto start = local.get_count();
    const bool was_closed = local.is_closed();
    const bool accepted = local.try_enter();
    auto pending = local.close();
    const bool closed = local.is_closed();
    const bool repeated = local.try_enter();
    const auto held = local.get_count();
    local.leave();
    const auto end = local.get_count();
    auto done = std::move(pending);
    const bool ready = done.available();
    done.get();
    const auto current = this_shard_id();
    if (birth != current || start != 0 || was_closed || !accepted || !closed ||
        repeated || held != 1 || end != 0 || !ready) {
        std::abort();
    }
    return current;
}

static future<> run_cases() {
    if (this_smp_shard_count() != 2 || this_shard_id() != 0) {
        std::abort();
    }
    for (unsigned i = 0; i < 16; ++i) {
        const auto local = gate_owner_trace();
        const auto remote = co_await smp::submit_to(1, [] { return gate_owner_trace(); });
        if (local != 0 || remote != 1 || this_shard_id() != local) {
            std::abort();
        }
        std::printf("owner %u %u ok\n", i, local);
        std::printf("owner %u %u ok\n", i, remote);
    }
}

int main(int argc, char** argv) {
    app_template app;
    return app.run(argc, argv, run_cases);
}
