#include <utility>
namespace builtin_fixture {
struct Ticket {
    unsigned value;
    explicit Ticket(unsigned input) noexcept : value(input) {}
    Ticket(Ticket&& other) noexcept : value(other.value) { other.value = 0u; }
    ~Ticket() noexcept {}
};
Ticket& changed(Ticket& source) noexcept {
    source.value = source.value + 1u;
    return source;
}
Ticket& throwing(Ticket& source) { throw 17u; }
unsigned ordinary(unsigned input) {
    Ticket first(input);
    Ticket second(std::move(first));
    return second.value == input && first.value == 0u ? 1u : 0u;
}
unsigned effects(unsigned input) {
    Ticket first(input);
    Ticket second(std::move(changed(first)));
    return second.value == input + 1u && first.value == 0u ? 1u : 0u;
}
unsigned exceptional(unsigned input) {
    Ticket first(input);
    try { Ticket second(std::move(throwing(first))); }
    catch(unsigned value) { return value == 17u && first.value == input ? 1u : 0u; }
    return 0u;
}
}
