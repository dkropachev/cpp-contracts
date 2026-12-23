namespace preservation_state {
unsigned parameter_assignment(unsigned x) { x = 1u; return 0u; }
unsigned local_assignment(unsigned x) { unsigned y = x; y = y + 1u; return y; }
unsigned heap_roundtrip(unsigned x) { unsigned* p = new unsigned(x); unsigned y = *p; delete p; return y; }
unsigned heap_branch(unsigned x) {
    unsigned* p = new unsigned(x);
    if (x == 0u) { delete p; return 7u; }
    else { unsigned y = *p; delete p; return y; }
}
unsigned escaping(unsigned x) { throw x; }
unsigned caught(unsigned x) { try { throw x; } catch (unsigned payload) { return payload; } }
unsigned nonthrowing(unsigned x) noexcept { throw x; }
unsigned heap_catch(unsigned x) {
    unsigned* p = new unsigned(x);
    try { throw x; } catch (unsigned payload) { delete p; return payload; }
}
unsigned long heap_wide(unsigned long x) {
    unsigned long* p = new unsigned long(x);
    unsigned long y = *p;
    delete p;
    return y;
}
unsigned catch_any(unsigned x) {
    try { unsigned* p = new unsigned(x); delete p; throw x; }
    catch (...) { return 9u; }
}
}
