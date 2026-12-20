// The verifier extracts these actual bodies, including every special member.
namespace lifetime_fixture {
struct Owner {
    unsigned* resource;
    unsigned* cleanups;
    unsigned state;
    Owner(unsigned value, unsigned* count) : resource(new unsigned(value)), cleanups(count), state(1) {}
    Owner(Owner&& other) : resource(other.resource), cleanups(other.cleanups), state(1) { other.resource = nullptr; other.state = 0; }
    ~Owner() {
        if (resource) {
            delete resource;
            *cleanups = *cleanups + 1u;
        }
    }
    unsigned get() const { return *resource; }
};
unsigned normal(unsigned value) {
    unsigned count = 0;
    { Owner owner(value, &count); }
    return count;
}
unsigned transfer(unsigned value) {
    unsigned count = 0;
    Owner first(value, &count);
    { Owner second(static_cast<Owner&&>(first)); return second.get(); }
}
unsigned nested(unsigned value) {
    unsigned count = 0;
    { Owner first(value, &count); { Owner second(value, &count); } }
    return count;
}
unsigned exceptional(unsigned value) {
    unsigned count = 0;
    try { Owner owner(value, &count); throw value; }
    catch (unsigned payload) { return count; }
}
unsigned exception_payload(unsigned value) {
    unsigned count = 0;
    try { Owner owner(value, &count); throw value; }
    catch (unsigned payload) { return payload; }
}
unsigned allocation_catch(unsigned value) {
    unsigned count = 0;
    try { Owner owner(value, &count); throw value; }
    catch (...) { return count; }
}
struct DoubleCleanup {
    unsigned* resource;
    DoubleCleanup() : resource(new unsigned(7)) {}
    ~DoubleCleanup() { delete resource; delete resource; }
};
unsigned double_cleanup() { DoubleCleanup owner; return 0; }
struct MissingCleanup {
    unsigned* resource;
    MissingCleanup() : resource(new unsigned(7)) {}
    ~MissingCleanup() {}
};
unsigned missing_cleanup() { MissingCleanup owner; return 0; }
struct BrokenMove {
    unsigned* resource;
    BrokenMove() : resource(new unsigned(7)) {}
    BrokenMove(BrokenMove&& other) : resource(other.resource) {}
    ~BrokenMove() { delete resource; }
};
unsigned broken_ownership() {
    BrokenMove first;
    BrokenMove second(static_cast<BrokenMove&&>(first));
    return 0;
}
unsigned use_after_lifetime() {
    unsigned count = 0;
    Owner owner(7, &count);
    owner.~Owner();
    return owner.get();
}
struct FailedConstruction {
    unsigned* resource;
    FailedConstruction() : resource(new unsigned(7)) { throw 3u; }
    ~FailedConstruction() { delete resource; }
};
unsigned constructor_failure() { try { FailedConstruction owner; } catch (...) { return 0; } return 1; }
unsigned* dangling_parameter(unsigned value) { return &value; }
unsigned parameter_uaf(unsigned value) { return *dangling_parameter(value); }
unsigned missing_return(bool return_value) { if (return_value) return 1u; }
unsigned nonvoid_fallthrough(bool return_value) { return missing_return(return_value); }
unsigned escaping_payload(unsigned value) { throw value; }
unsigned explode(unsigned value) { throw value; }
unsigned initializer_failure() {
    try { unsigned* resource = new unsigned(explode(5)); delete resource; }
    catch (unsigned payload) { return payload; }
    return 0;
}
struct ThrowingCleanup {
    unsigned* count;
    ThrowingCleanup(unsigned* value) : count(value) {}
    ~ThrowingCleanup() noexcept(false) { *count = *count + 1u; throw 7u; }
};
unsigned destructor_exception() {
    unsigned count = 0;
    try { ThrowingCleanup guard(&count); }
    catch (unsigned payload) { return count; }
    return 99;
}
unsigned double_exception() {
    unsigned count = 0;
    ThrowingCleanup guard(&count);
    throw 9u;
}
struct NestedRecord {
    Owner member;
    NestedRecord(unsigned* count) : member(7, count) {}
    ~NestedRecord() {}
};
unsigned partial_record() { unsigned count = 0; NestedRecord owner(&count); return count; }
unsigned default_value() { throw 41u; }
struct DefaultMembers {
    unsigned first = 0u;
    unsigned second = first + 1u;
    unsigned* cleanups;
    unsigned value = default_value();
    DefaultMembers(unsigned input, unsigned* count) : cleanups(count), value(input) {}
    DefaultMembers(unsigned* count) : cleanups(count) {}
    ~DefaultMembers() { *cleanups = *cleanups + 1u; }
};
unsigned default_observe(unsigned value) {
    unsigned count = 0;
    bool matches = false;
    { DefaultMembers owner(value, &count); matches = owner.first == 0u && owner.second == 1u && owner.value == value; }
    return matches && count == 1u ? 1u : 0u;
}
unsigned default_override(unsigned value) {
    unsigned count = 0;
    unsigned selected = 0;
    { DefaultMembers owner(value, &count); selected = owner.value; }
    return selected;
}
unsigned default_defaults(unsigned value) {
    unsigned count = 0;
    unsigned selected = 0;
    { DefaultMembers owner(value, &count); selected = owner.first + owner.second; }
    return selected + count;
}
unsigned default_catch(unsigned value) {
    unsigned count = 0;
    try { DefaultMembers owner(&count); }
    catch (unsigned payload) { return payload == 41u && count == 0u ? 41u : 0u; }
    return 0;
}
unsigned default_twice(unsigned value) {
    unsigned first = default_defaults(value);
    unsigned second = default_defaults(value);
    return first + second;
}
unsigned default_observe_twice(unsigned value) {
    unsigned first = default_observe(value);
    unsigned second = default_observe(value);
    return first + second;
}
struct BadDefault {
    unsigned first = second;
    unsigned second = 9u;
    BadDefault() {}
    ~BadDefault() {}
};
unsigned default_uninitialized() { BadDefault owner; return owner.first; }
struct BitFieldRecord {
    unsigned value : 3;
    BitFieldRecord() : value(0) {}
    ~BitFieldRecord() {}
};
unsigned bitfield_record() { BitFieldRecord owner; return owner.value; }
unsigned loop_cleanup(unsigned value) {
    unsigned count = 0;
    {
        Owner owner(value, &count);
        value = 0u;
        while (value < 2u) { value = value + 1u; }
    }
    return count;
}
unsigned zero_argument_cleanup() { return normal(7u); }
struct Inner {
    unsigned value;
    Inner(unsigned input) : value(input) {}
    ~Inner() {}
};
struct Outer {
    Inner inner;
    Outer(unsigned input) : inner(input) {}
    ~Outer() {}
};
unsigned nested_subobject(unsigned input) { Outer owner(input); return owner.inner.value; }
struct MovingOuter {
    Owner member;
    MovingOuter(unsigned input, unsigned* count) : member(input, count) {}
    MovingOuter(MovingOuter&& other) : member(static_cast<Owner&&>(other.member)) {}
    ~MovingOuter() {}
};
unsigned nested_move(unsigned input) {
    unsigned count = 0;
    bool correct = false;
    {
        MovingOuter first(input, &count);
        MovingOuter second(static_cast<MovingOuter&&>(first));
        unsigned observed = second.member.get();
        correct = first.member.state == 0u && first.member.resource == nullptr && observed == input;
    }
    return correct && count == 1u ? 1u : 0u;
}
struct FailingChild {
    unsigned* count;
    FailingChild(unsigned* cleanups) : count(cleanups) { throw 17u; }
    ~FailingChild() { *count = *count + 10u; }
};
struct LaterInitializationFailure {
    Owner completed;
    FailingChild later;
    unsigned* count;
    LaterInitializationFailure(unsigned input, unsigned* cleanups)
        : completed(input, cleanups), later(cleanups), count(cleanups) {}
    ~LaterInitializationFailure() { *count = *count + 100u; }
};
unsigned nested_initializer_failure(unsigned input) {
    unsigned count = 0;
    try { LaterInitializationFailure owner(input, &count); }
    catch (unsigned payload) { return payload == 17u && count == 1u ? 1u : 0u; }
    return 0;
}
struct ThrowingParent {
    Owner member;
    ThrowingParent(unsigned input, unsigned* count) : member(input, count) {}
    ~ThrowingParent() noexcept(false) { throw 17u; }
};
unsigned nested_destructor_exception(unsigned input) {
    unsigned count = 0;
    try { ThrowingParent owner(input, &count); }
    catch (unsigned payload) { return payload == 17u && count == 1u ? 1u : 0u; }
    return 0;
}
struct DoubleThrowingParent {
    ThrowingCleanup member;
    DoubleThrowingParent(unsigned* count) : member(count) {}
    ~DoubleThrowingParent() noexcept(false) { throw 17u; }
};
unsigned nested_double_exception() { unsigned count = 0; DoubleThrowingParent owner(&count); return 0; }
struct BrokenOuterMove {
    BrokenMove member;
    BrokenOuterMove() : member() {}
    BrokenOuterMove(BrokenOuterMove&& other) : member(static_cast<BrokenMove&&>(other.member)) {}
    ~BrokenOuterMove() {}
};
unsigned nested_broken_ownership() {
    BrokenOuterMove first;
    BrokenOuterMove second(static_cast<BrokenOuterMove&&>(first));
    return 0;
}
unsigned nested_double_cleanup(unsigned input) {
    unsigned count = 0;
    MovingOuter owner(input, &count);
    owner.member.~Owner();
    return 0;
}
struct ImplicitChild {
    Inner member = Inner(0u);
    ImplicitChild() {}
    ~ImplicitChild() {}
};
unsigned unresolved_child_constructor() { ImplicitChild owner; return 0; }
}
