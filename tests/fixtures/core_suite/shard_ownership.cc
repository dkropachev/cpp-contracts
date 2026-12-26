#include "shard_ownership.hh"

#include <memory>
#include <utility>
#include <vector>

namespace core_suite {
namespace {

struct ShardRuntime {
    unsigned active_shard = 0;

    template <typename Fn>
    auto run_on(unsigned shard, Fn&& fn) {
        const unsigned previous = active_shard;
        active_shard = shard;
        struct Reset {
            unsigned& slot;
            unsigned prev;
            ~Reset() { slot = prev; }
        } reset{active_shard, previous};
        return fn();
    }
};

struct OwnedPayload {
    unsigned owner_shard = 0;
    int value = 0;
    ResourceLedger* ledger = nullptr;
    std::vector<TraceEvent>* events = nullptr;

    OwnedPayload(unsigned owner, int v, ResourceLedger& l, std::vector<TraceEvent>& ev)
        : owner_shard(owner), value(v), ledger(&l), events(&ev) {
        ledger->acquire();
        events->push_back({"shard_payload_allocated", owner, "owned"});
    }

    ~OwnedPayload() {
        if (ledger) {
            ledger->release();
        }
        if (events) {
            events->push_back({"shard_payload_destroyed", owner_shard, "owner_destroy"});
        }
    }
};

class ForeignPtr {
public:
    ForeignPtr(std::unique_ptr<OwnedPayload> payload, unsigned owner_shard)
        : payload_(std::move(payload)), owner_shard_(owner_shard) {}

    ForeignPtr(const ForeignPtr&) = delete;
    ForeignPtr& operator=(const ForeignPtr&) = delete;

    ForeignPtr(ForeignPtr&& other) noexcept
        : payload_(std::exchange(other.payload_, nullptr)),
          owner_shard_(other.owner_shard_) {}

    unsigned owner_shard() const noexcept { return owner_shard_; }
    bool engaged() const noexcept { return payload_ != nullptr; }

    bool read_checked(const ShardRuntime& rt, int& out, std::vector<TraceEvent>& events) const noexcept {
        if (!payload_) {
            return false;
        }
        if (rt.active_shard != owner_shard_) {
            events.push_back({"shard_cross_deref_violation", rt.active_shard, "wrong_owner_shard"});
            return false;
        }
        out = payload_->value;
        events.push_back({"shard_owner_deref_ok", rt.active_shard, "owner_match"});
        return true;
    }

    bool destroy_on(ShardRuntime& rt, unsigned target_shard, std::vector<TraceEvent>& events) {
        if (!payload_) {
            return true;
        }
        if (target_shard != owner_shard_) {
            events.push_back({"shard_destroy_on_wrong_target_violation", target_shard, "mismatch"});
            return false;
        }
        events.push_back({"foreign_ptr_destroy_on_dispatched", target_shard, "to_owner"});
        rt.run_on(owner_shard_, [&]() {
            payload_.reset();
        });
        return true;
    }

    bool destroy_direct_checked(const ShardRuntime& rt, std::vector<TraceEvent>& events) {
        if (!payload_) {
            return true;
        }
        if (rt.active_shard != owner_shard_) {
            events.push_back({"foreign_ptr_direct_cross_shard_destroy_violation", rt.active_shard, "wrong_shard"});
            return false;
        }
        payload_.reset();
        return true;
    }

    void reclaim_on_owner(ShardRuntime& rt) {
        if (payload_) {
            rt.run_on(owner_shard_, [&]() { payload_.reset(); });
        }
    }

private:
    std::unique_ptr<OwnedPayload> payload_;
    unsigned owner_shard_ = 0;
};

}  // namespace

ScenarioResult shard_foreign_ptr_transfer_and_destroy_on(unsigned target_shard) {
    ScenarioResult res;
    res.scenario = "shard_foreign_ptr_transfer_and_destroy_on";
    res.qualified_name = "core_suite::shard_foreign_ptr_transfer_and_destroy_on(unsigned int)";
    res.arguments = {static_cast<long long>(target_shard)};

    ShardRuntime rt{0};
    ResourceLedger ledger;
    int read_value = -1;
    bool destroyed_ok = false;
    {
        auto payload = std::make_unique<OwnedPayload>(0u, 42, ledger, res.events);
        ForeignPtr fp(std::move(payload), 0u);
        fp.read_checked(rt, read_value, res.events);
        // Transfer foreign_ptr handle to remote shard.
        ForeignPtr remote_fp = std::move(fp);
        res.events.push_back({"foreign_ptr_transferred", target_shard, "cross_shard_handle"});
        rt.run_on(target_shard, [&]() {
            destroyed_ok = remote_fp.destroy_on(rt, remote_fp.owner_shard(), res.events);
        });
    }

    res.threw = false;
    res.value = (destroyed_ok && read_value == 42 && ledger.live == 0) ? 42 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult shard_owner_access_valid() {
    ScenarioResult res;
    res.scenario = "shard_owner_access_valid";
    res.qualified_name = "core_suite::shard_owner_access_valid()";

    ShardRuntime rt{0};
    ResourceLedger ledger;
    int observed = -1;
    bool ok = false;
    {
        auto payload = std::make_unique<OwnedPayload>(0u, 77, ledger, res.events);
        ForeignPtr fp(std::move(payload), 0u);
        ok = fp.read_checked(rt, observed, res.events);
        ok = ok && fp.destroy_direct_checked(rt, res.events);
    }

    res.threw = false;
    res.value = (ok && observed == 77 && ledger.live == 0) ? 77 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult shard_negative_cross_shard_destroy_misuse() {
    ScenarioResult res;
    res.scenario = "shard_negative_cross_shard_destroy_misuse";
    res.qualified_name = "core_suite::shard_negative_cross_shard_destroy_misuse()";

    ShardRuntime rt{0};
    ResourceLedger ledger;
    auto payload = std::make_unique<OwnedPayload>(0u, 99, ledger, res.events);
    ForeignPtr fp(std::move(payload), 0u);
    ForeignPtr remote_fp = std::move(fp);
    bool destroyed_directly = true;
    rt.run_on(1u, [&]() {
        // Deliberate negative fixture: attempts direct destroy on shard 1 instead of destroy_on(0).
        destroyed_directly = remote_fp.destroy_direct_checked(rt, res.events);
    });
    if (!destroyed_directly) {
        res.threw = true;
        res.value = 701;
        // Reclaim cleanly on owner shard 0 so sanitizer remains clean.
        remote_fp.reclaim_on_owner(rt);
    }
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult shard_negative_cross_shard_deref_misuse() {
    ScenarioResult res;
    res.scenario = "shard_negative_cross_shard_deref_misuse";
    res.qualified_name = "core_suite::shard_negative_cross_shard_deref_misuse()";

    ShardRuntime rt{0};
    ResourceLedger ledger;
    auto payload = std::make_unique<OwnedPayload>(0u, 88, ledger, res.events);
    ForeignPtr fp(std::move(payload), 0u);
    int out = 0;
    bool deref_ok = true;
    rt.run_on(1u, [&]() {
        // Deliberate negative fixture: dereferences shard-0 owned payload from shard 1.
        deref_ok = fp.read_checked(rt, out, res.events);
    });
    if (!deref_ok) {
        res.threw = true;
        res.value = 702;
    }
    fp.reclaim_on_owner(rt);
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

}  // namespace core_suite
