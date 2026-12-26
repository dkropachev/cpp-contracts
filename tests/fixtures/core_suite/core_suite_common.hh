#pragma once

#include <cstdint>
#include <string>
#include <vector>

namespace core_suite {

struct TraceEvent {
    std::string kind;
    unsigned shard = 0;
    std::string detail;
};

struct ScenarioResult {
    std::string scenario;
    std::string qualified_name;
    std::vector<long long> arguments;
    bool threw = false;
    long long value = 0;
    int cleanups = 0;
    int live_resources = 0;
    std::vector<TraceEvent> events;
};

struct ResourceLedger {
    int live = 0;
    int cleanups = 0;

    void acquire() noexcept { ++live; }

    bool release() noexcept {
        if (live <= 0) {
            return false;
        }
        --live;
        ++cleanups;
        return true;
    }
};

}  // namespace core_suite
