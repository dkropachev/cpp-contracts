#include "../support.hh"
struct Action {
    unsigned* count;
    explicit Action(unsigned* p) noexcept : count(p) {}
    Action(Action&& other) noexcept : count(other.count) {}
    ~Action() noexcept {}
    void operator()() noexcept { *count = *count + 1u; }
};
unsigned native_normal(unsigned input) {
    unsigned count = input;
    { Guard<Action> guard{Action(&count)}; }
    return count;
}
unsigned native_cancel(unsigned input) {
    unsigned count = input;
    { Guard<Action> guard{Action(&count)}; guard.cancel(); }
    return count;
}
unsigned native_move(unsigned input) {
    unsigned count = input;
    { Guard<Action> first{Action(&count)}; Guard<Action> second{static_cast<decltype(first)&&>(first)}; }
    return count;
}
unsigned native_exception(unsigned input) {
    unsigned count = input;
    try { Guard<Action> guard{Action(&count)}; throw 7u; }
    catch (unsigned) {}
    return count;
}
unsigned native_double_cleanup(unsigned input) {
    unsigned count = input;
    { Guard<Action> guard{Action(&count)}; guard.~Guard(); }
    return count;
}
unsigned native_observe(unsigned input) {
    unsigned observed = native_normal(input);
    return observed == input + 1u ? 1u : 0u;
}
unsigned native_observe_cancel(unsigned input) {
    unsigned observed = native_cancel(input);
    return observed == input ? 1u : 0u;
}
unsigned native_observe_move(unsigned input) {
    unsigned observed = native_move(input);
    return observed == input + 1u ? 1u : 0u;
}
unsigned native_observe_exception(unsigned input) {
    unsigned observed = native_exception(input);
    return observed == input + 1u ? 1u : 0u;
}
