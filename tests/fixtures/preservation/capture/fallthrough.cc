unsigned direct_fallthrough(unsigned x) { x = x + 1u; }
unsigned conditional_fallthrough(unsigned x) { if (x) { return 1u; } }
unsigned handler_fallthrough(unsigned x) {
    try { if (x) { return 1u; } } catch (...) { return 2u; }
}
unsigned completed(unsigned x) { if (x) { return 1u; } else { return 2u; } }
unsigned thrown(unsigned x) { throw x; }
