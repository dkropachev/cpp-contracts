// Actual overload selection is observed through the native AST endpoint.
struct Selected {
    unsigned value;
    explicit Selected(unsigned x) : value(x) {}
    explicit Selected(bool x) : value(x ? 9u : 8u) {}
    Selected(unsigned, bool) = delete;
    Selected() = default;
    ~Selected() {}
};
unsigned choose_unsigned(unsigned x) { Selected a(x); return a.value; }
unsigned choose_bool(bool x) { Selected a(x); return a.value; }
unsigned choose_defaulted() { Selected a; a.value = 7u; return a.value; }
struct Implicit {
    unsigned value;
};
unsigned implicit_copy() { Implicit a{5u}; Implicit b(a); return b.value; }
