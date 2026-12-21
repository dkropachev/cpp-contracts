namespace retention_fixture {
struct Inner {
    unsigned* trace;
    explicit Inner(unsigned* output) : trace(output) { *trace = *trace + 1u; }
    ~Inner() { *trace = *trace * 10u + 2u; }
};
struct Outer {
    unsigned* trace;
    explicit Outer(const Inner& inner) : trace(inner.trace) { *trace = *trace * 10u + 3u; }
    ~Outer() { *trace = *trace * 10u + 4u; }
};
void consume(Outer value) {}
unsigned nested() {
    unsigned trace = 0u;
    consume(Outer(Inner(&trace)));
    return trace;
}
}
