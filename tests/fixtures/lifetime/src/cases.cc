// The verifier extracts these actual bodies, including every special member.
namespace lifetime_fixture {
struct Owner {
    unsigned* resource;
    unsigned* cleanups;
    Owner(unsigned value, unsigned* count) : resource(new unsigned(value)), cleanups(count) {}
    Owner(Owner&& other) : resource(other.resource), cleanups(other.cleanups) { other.resource = nullptr; }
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
struct NestedRecord {
    Owner member;
    NestedRecord(unsigned* count) : member(7, count) {}
    ~NestedRecord() {}
};
unsigned partial_record() { unsigned count = 0; NestedRecord owner(&count); return count; }
}
