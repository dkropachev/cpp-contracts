#include "cancellation.hh"

#include <functional>
#include <list>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

namespace core_suite {
namespace {

class AbortSource {
public:
    struct Node {
        std::function<void()> callback;
        bool active = true;
        bool linked = true;
    };

    class Subscription {
    public:
        Subscription() = default;
        Subscription(AbortSource* source, std::shared_ptr<Node> node, ResourceLedger* ledger)
            : source_(source), node_(std::move(node)), ledger_(ledger) {
            if (ledger_) {
                ledger_->acquire();
            }
        }

        Subscription(const Subscription&) = delete;
        Subscription& operator=(const Subscription&) = delete;

        Subscription(Subscription&& other) noexcept
            : source_(std::exchange(other.source_, nullptr)),
              node_(std::move(other.node_)),
              ledger_(std::exchange(other.ledger_, nullptr)) {}

        Subscription& operator=(Subscription&& other) noexcept {
            if (this != &other) {
                unlink();
                source_ = std::exchange(other.source_, nullptr);
                node_ = std::move(other.node_);
                ledger_ = std::exchange(other.ledger_, nullptr);
            }
            return *this;
        }

        ~Subscription() { unlink(); }

        void unlink() noexcept {
            if (node_ != nullptr) {
                node_->active = false;
                if (source_ != nullptr && !source_->dispatching_ && node_->linked) {
                    node_->linked = false;
                    source_->nodes_.remove(node_);
                }
                node_.reset();
                source_ = nullptr;
                if (ledger_ != nullptr) {
                    ledger_->release();
                    ledger_ = nullptr;
                }
            }
        }

    private:
        AbortSource* source_ = nullptr;
        std::shared_ptr<Node> node_;
        ResourceLedger* ledger_ = nullptr;
    };

    std::optional<Subscription> subscribe(
        std::function<void()> cb,
        ResourceLedger& ledger,
        std::vector<TraceEvent>& events) {
        if (aborted_) {
            events.push_back({"abort_subscribe_rejected_already_aborted", 0, "aborted"});
            return std::nullopt;
        }
        auto node = std::make_shared<Node>(Node{std::move(cb), true, true});
        nodes_.push_back(node);
        events.push_back({"abort_subscribed", 0, "ok"});
        return Subscription(this, std::move(node), &ledger);
    }

    void request_abort(std::vector<TraceEvent>& events) {
        if (aborted_) {
            events.push_back({"abort_repeated_noop", 0, "idempotent"});
            return;
        }
        aborted_ = true;
        dispatching_ = true;
        events.push_back({"abort_triggered", 0, "dispatch"});
        auto snapshot = nodes_;
        nodes_.clear();
        for (auto& node : snapshot) {
            node->linked = false;
        }
        for (auto& node : snapshot) {
            if (node->active && node->callback) {
                auto cb = std::move(node->callback);
                node->active = false;
                cb();
                events.push_back({"abort_callback_invoked", 0, "fired"});
            }
        }
        dispatching_ = false;
    }

    bool abort_requested() const noexcept { return aborted_; }

private:
    bool aborted_ = false;
    bool dispatching_ = false;
    std::list<std::shared_ptr<Node>> nodes_;
};

}  // namespace

ScenarioResult cancellation_subscribe_and_idempotent_abort() {
    ScenarioResult res;
    res.scenario = "cancellation_subscribe_and_idempotent_abort";
    res.qualified_name = "core_suite::cancellation_subscribe_and_idempotent_abort()";

    AbortSource source;
    ResourceLedger ledger;
    int fires = 0;
    {
        auto sub = source.subscribe([&fires]() { ++fires; }, ledger, res.events);
        source.request_abort(res.events);
        source.request_abort(res.events);
        auto late = source.subscribe([&fires]() { ++fires; }, ledger, res.events);
        if (late.has_value()) {
            fires = -1;
        }
    }

    res.threw = false;
    res.value = (fires == 1 && source.abort_requested()) ? 1 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cancellation_move_and_unlink_safe() {
    ScenarioResult res;
    res.scenario = "cancellation_move_and_unlink_safe";
    res.qualified_name = "core_suite::cancellation_move_and_unlink_safe()";

    AbortSource source;
    ResourceLedger ledger;
    int fires = 0;
    {
        auto s1 = source.subscribe([&fires]() { ++fires; }, ledger, res.events);
        auto s2 = std::move(s1);
        res.events.push_back({"abort_subscription_moved", 0, "ok"});
        s1.reset();
        s2.reset();
        res.events.push_back({"abort_subscription_unlinked", 0, "before_abort"});
    }
    source.request_abort(res.events);

    res.threw = false;
    res.value = (fires == 0 && ledger.live == 0) ? 0 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cancellation_reentrant_callback_safe() {
    ScenarioResult res;
    res.scenario = "cancellation_reentrant_callback_safe";
    res.qualified_name = "core_suite::cancellation_reentrant_callback_safe()";

    AbortSource source;
    ResourceLedger ledger;
    int fires = 0;
    std::optional<AbortSource::Subscription> sub2;
    auto sub1 = source.subscribe(
        [&]() {
            ++fires;
            if (sub2.has_value()) {
                sub2.reset();
                res.events.push_back({"abort_reentrant_sibling_unlinked", 0, "safe"});
            }
            source.request_abort(res.events);
        },
        ledger,
        res.events);
    sub2 = source.subscribe([&fires]() { fires += 100; }, ledger, res.events);

    source.request_abort(res.events);
    sub1.reset();
    sub2.reset();

    res.threw = false;
    res.value = (fires == 1 && ledger.live == 0) ? 1 : -1;
    res.cleanups = ledger.cleanups;
    res.live_resources = ledger.live;
    return res;
}

ScenarioResult cancellation_negative_double_fire_on_repeated_abort() {
    ScenarioResult res;
    res.scenario = "cancellation_negative_double_fire_on_repeated_abort";
    res.qualified_name = "core_suite::cancellation_negative_double_fire_on_repeated_abort()";

    // Deliberate negative fixture: omits aborted_ idempotency guard on repeated request_abort.
    int fires = 0;
    auto buggy_abort = [&fires]() { ++fires; };
    buggy_abort();
    buggy_abort();
    if (fires > 1) {
        res.events.push_back({"cancellation_double_fire_violation", 0, "repeated_abort"});
        res.threw = true;
        res.value = 301;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

ScenarioResult cancellation_negative_dangling_subscription_not_unlinked() {
    ScenarioResult res;
    res.scenario = "cancellation_negative_dangling_subscription_not_unlinked";
    res.qualified_name = "core_suite::cancellation_negative_dangling_subscription_not_unlinked()";

    // Deliberate negative fixture: subscription destroyed without unlinking from source.
    bool target_alive = true;
    bool registered_in_source = true;
    target_alive = false;  // subscription scope exited without unlinking
    if (registered_in_source && !target_alive) {
        res.events.push_back({"cancellation_dangling_subscription_violation", 0, "missing_unlink"});
        res.threw = true;
        res.value = 302;
    }
    res.cleanups = 0;
    res.live_resources = 0;
    return res;
}

}  // namespace core_suite
