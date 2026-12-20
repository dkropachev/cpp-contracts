#include <utility>
#include "../support.hh"
namespace reference_fixture {
struct Ticket {
    unsigned value;
    explicit Ticket(unsigned input) noexcept : value(input) {}
    Ticket(Ticket&& other) noexcept : value(other.value) { other.value = 0u; }
    ~Ticket() noexcept {}
    Ticket& self() noexcept { return *this; }
};
Ticket&& relay(Ticket& source) noexcept { return static_cast<Ticket&&>(source); }
Ticket&& changed(Ticket& source) noexcept {
    source.value = source.value + 1u;
    return static_cast<Ticket&&>(source);
}
Ticket&& throwing(Ticket& source) { throw 17u; }
struct Shell {
    Ticket inner;
    explicit Shell(Ticket& source) noexcept : inner(changed(source)) {}
    ~Shell() noexcept {}
};
Ticket&& dangling(Ticket& source) noexcept {
    Ticket local(source.value);
    return static_cast<Ticket&&>(local);
}
unsigned ordinary(unsigned input) {
    Ticket first(input);
    Ticket second(relay(first));
    return second.value == input && first.value == 0u ? 1u : 0u;
}
unsigned effects(unsigned input) {
    Ticket first(input);
    Ticket second(changed(first));
    return second.value == input + 1u && first.value == 0u ? 1u : 0u;
}
unsigned subobject_effects(unsigned input) {
    Ticket first(input);
    Shell owner(first);
    return owner.inner.value == input + 1u && first.value == 0u ? 1u : 0u;
}
unsigned exceptional(unsigned input) {
    Ticket first(input);
    try { Ticket second(throwing(first)); }
    catch(unsigned value) { return value == 17u && first.value == input ? 1u : 0u; }
    return 0u;
}
unsigned standard(unsigned input) {
    Ticket first(input);
    Ticket second(std::move(first));
    return second.value == input && first.value == 0u ? 1u : 0u;
}
unsigned selected_header(unsigned input) {
    Ticket first(input);
    Ticket second(header_relay(first));
    return second.value == input && first.value == 0u ? 1u : 0u;
}
unsigned unsupported_dangling(unsigned input) {
    Ticket first(input);
    Ticket second(dangling(first));
    return second.value;
}
}
