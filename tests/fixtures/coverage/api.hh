#pragma once
struct Counter {
    int count;
    Counter() = default;
    Counter(const Counter&) = delete;
    int get() const { return count; }
};
int increment(int value);
