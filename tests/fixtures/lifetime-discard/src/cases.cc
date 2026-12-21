namespace discard_fixture {
struct Record {
    unsigned field;
    unsigned visits;
    Record() : visits(0u) {}
    ~Record() {}
};

Record& touch(Record& value) {
    value.visits = value.visits + 1u;
    return value;
}

unsigned discarded() {
    Record value;
    (void)value.field;
    value.field;
    (value.field, 0u);
    (void)(true ? value.field : value.field);
    return 1u;
}

unsigned receiver_effects() {
    Record value;
    (void)touch(value).field;
    touch(value).field;
    (touch(value).field, 0u);
    (void)(true ? touch(value).field : touch(value).field);
    return value.visits;
}

unsigned actual_read() {
    Record value;
    return value.field;
}

unsigned lifetime_ended() {
    Record value;
    value.~Record();
    (void)value.field;
    return 1u;
}

struct VolatileRecord {
    volatile unsigned field;
    VolatileRecord() {}
    ~VolatileRecord() {}
};

unsigned volatile_discarded() {
    VolatileRecord value;
    (void)value.field;
    return 1u;
}

struct Argument {
    Argument() {}
    ~Argument() {}
};
struct Guard {
    Guard(Argument) {}
    ~Guard() noexcept(false) { throw 1u; }
};
struct AllocatingGuard {
    AllocatingGuard() {}
    ~AllocatingGuard() noexcept(false) {
        unsigned* value = new unsigned(1u);
        delete value;
    }
};
struct Result {
    Result() {}
    ~Result() {}
};
Result wrapped_cleanup() {
    Guard guard{Argument{}};
    return Result{};
}
Result allocating_cleanup() {
    AllocatingGuard guard;
    return Result{};
}
}
