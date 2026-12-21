namespace static_fixture {
struct Record {
    unsigned visits;
    Record() : visits(0u) {}
    ~Record() {}
    static unsigned tag() { return 0u; }
    static unsigned echo(unsigned value) { return value; }
};
Record& touch(Record& value) {
    value.visits = value.visits + 1u;
    return value;
}
unsigned read(Record& value) { return value.visits; }
Record& failing(Record& value) {
    value.visits = 1u;
    throw 7u;
    return value;
}
unsigned argument(Record& value) {
    value.visits = value.visits + 10u;
    return value.visits;
}
unsigned receiver_effects() {
    Record value;
    touch(value).tag();
    value.tag();
    return value.visits;
}
unsigned receiver_before_argument() {
    Record value;
    return touch(value).echo(read(value));
}
unsigned receiver_throws() {
    Record value;
    try {
        failing(value).echo(argument(value));
    } catch (unsigned payload) {
        return value.visits * 100u + payload;
    }
    return 0u;
}
struct Temporary {
    unsigned* count;
    explicit Temporary(unsigned* value) : count(value) { *count = *count + 1u; }
    ~Temporary() { *count = *count + 100u; }
    static unsigned observe(unsigned* value) { return *value; }
};
unsigned temporary_cleanup() {
    unsigned count = 0u;
    unsigned observed = Temporary{&count}.observe(&count);
    return count + observed;
}
unsigned qualified_static() { return Record::echo(9u); }
unsigned named_receiver() {
    Record value;
    return value.echo(7u);
}
}
