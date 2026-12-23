namespace preservation_calls {
unsigned bump(unsigned value) { return value + 1u; }
unsigned invoke(unsigned value) { return bump(value); }
unsigned repeated(unsigned value) {
    unsigned first = bump(value);
    unsigned second = bump(value);
    return first + second;
}
void write_value(unsigned* destination, unsigned value) { *destination = value; }
unsigned pointer_call(unsigned value) {
    unsigned local = 0u;
    write_value(&local, value);
    return local;
}
unsigned throw_value(unsigned value) { throw value; }
unsigned catch_call(unsigned value) {
    try { return throw_value(value); }
    catch (unsigned payload) { return payload; }
}
unsigned difference(unsigned first, unsigned second) { return first - second; }
unsigned argument_order(unsigned value) { return difference(value, 1u); }
}
