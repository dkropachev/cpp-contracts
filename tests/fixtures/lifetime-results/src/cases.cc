namespace record_results {
struct Ticket {
    unsigned* cleanups;
    unsigned value;
    Ticket(unsigned* count, unsigned input) : cleanups(count), value(input) {}
    Ticket(const Ticket&) = delete;
    Ticket(Ticket&&) = delete;
    ~Ticket() { *cleanups = *cleanups + 1; }
    unsigned get() { return value; }
};
Ticket make(unsigned* count, unsigned input) { return Ticket(count, input); }
Ticket relay(unsigned* count, unsigned input) { return make(count, input); }
unsigned returned(unsigned input) {
    unsigned count = 0;
    unsigned value = 0;
    { Ticket owner = relay(&count, input); value = owner.get(); }
    return value == input && count == 1 ? 1u : 0u;
}
unsigned temporary(unsigned input) {
    unsigned count = 0;
    unsigned value = make(&count, input).get();
    return value == input && count == 1 ? 1u : 0u;
}
struct ExitFailure {
    ExitFailure() {}
    ~ExitFailure() noexcept(false) { throw 37u; }
};
struct Earlier {
    unsigned* count;
    unsigned* seen;
    Earlier(unsigned* source, unsigned* observation) : count(source), seen(observation) {}
    ~Earlier() { *seen = *count; }
};
Ticket failing_return(unsigned* count, unsigned* seen, unsigned input) {
    Earlier earlier(count, seen);
    ExitFailure guard;
    return Ticket(count, input);
}
unsigned return_unwind(unsigned input) {
    unsigned count = 0;
    unsigned seen = 0;
    try { Ticket owner = failing_return(&count, &seen, input); }
    catch (unsigned error) { return error == 37 && count == 1 && seen == 1 ? 1u : 0u; }
    return 0;
}
unsigned double_cleanup(unsigned input) {
    unsigned count = 0;
    { Ticket owner = make(&count, input); owner.~Ticket(); }
    return count;
}
// NRVO is optional, unlike the direct same-type prvalues above. This remains
// unsupported rather than silently deleting a selected move or its cleanup.
struct Optional {
    unsigned value;
    Optional(unsigned input) : value(input) {}
    Optional(Optional&& other) : value(other.value) {}
    ~Optional() {}
};
Optional optional_nrvo(unsigned input) { Optional owner(input); return owner; }
struct Flat {
    unsigned value;
    void* token;
    Flat(unsigned input) : value(input), token(nullptr) {}
    Flat(const Flat&) = default;
    Flat(Flat&&) = default;
    ~Flat() = default;
};
unsigned defaulted_copy(unsigned input) {
    Flat original(input);
    Flat copied(original);
    return copied.value == input && copied.token == nullptr ? 1u : 0u;
}
unsigned defaulted_move(unsigned input) {
    Flat original(input);
    Flat moved(static_cast<Flat&&>(original));
    return moved.value == input && moved.token == nullptr ? 1u : 0u;
}
unsigned consume_flat(Flat value) { return value.value; }
unsigned by_value_copy(unsigned input) {
    Flat original(input);
    unsigned observed = consume_flat(original);
    return observed == input && original.value == input ? 1u : 0u;
}
unsigned consume_ticket(Ticket value) { return value.get(); }
unsigned by_value_prvalue(unsigned input) {
    unsigned count = 0;
    unsigned observed = consume_ticket(make(&count, input));
    return observed == input && count == 1 ? 1u : 0u;
}
}
#include "../../support.hpp"
namespace record_results {
unsigned selected_header(unsigned input) {
    unsigned count = 0;
    unsigned observed = 0;
    { Ticket owner = support_make(&count,input); observed = owner.get(); }
    return observed == input && count == 1 ? 1u : 0u;
}
struct Empty {};
Empty empty_make() { return {}; }
unsigned empty_result(unsigned input) {
    Empty value = empty_make();
    return input == input ? 1u : 0u;
}
unsigned empty_temporary(unsigned input) {
    Empty{};
    return input == input ? 1u : 0u;
}
unsigned empty_double_cleanup(unsigned input) {
    Empty value{};
    value.~Empty();
    return input == input ? 1u : 0u;
}
struct Trivial {
    unsigned value;
    void* token;
    explicit Trivial(unsigned input) : value(input), token(nullptr) {}
    unsigned get() const { return value; }
};
Trivial named_value(unsigned input) { Trivial local(input); return local; }
unsigned nrvo_value(unsigned input) {
    Trivial result = named_value(input);
    unsigned observed = result.get();
    return observed == input && result.token == nullptr ? 1u : 0u;
}
unsigned implicit_copy(unsigned input) {
    Trivial original(input);
    Trivial copied = original;
    unsigned first = copied.get();
    unsigned second = original.get();
    return first == input && second == input ? 1u : 0u;
}
struct TrivialMember {
    Trivial handle;
    explicit TrivialMember(Trivial value) : handle(value) {}
    ~TrivialMember() {}
};
unsigned implicit_member_copy(unsigned input) {
    Trivial original(input);
    TrivialMember object(original);
    return object.handle.value == input && object.handle.token == nullptr ? 1u : 0u;
}
struct FailingTrivial {
    unsigned value;
    explicit FailingTrivial(unsigned input) : value(input) { throw 27u; }
};
FailingTrivial named_failure(unsigned input) { FailingTrivial local(input); return local; }
unsigned nrvo_failure(unsigned input) {
    try { FailingTrivial result = named_failure(input); return 0; }
    catch (unsigned value) { return value == 27u ? 1u : 0u; }
}
Trivial early_unwind(unsigned input) {
    Trivial local(input);
    { ExitFailure guard; }
    return local;
}
unsigned nrvo_before_return(unsigned input) {
    try { Trivial result = early_unwind(input); return 0; }
    catch (unsigned value) { return value == 37u ? 1u : 0u; }
}
}
