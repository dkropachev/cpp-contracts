namespace downstream_cpp {

unsigned min_u32(unsigned a, unsigned b) noexcept {
    if (a <= b) {
        return a;
    } else {
        return b;
    }
}

unsigned wrap_add_u32(unsigned a, unsigned b) noexcept {
    return a + b;
}

unsigned checked_inc_u32(unsigned x) noexcept {
    return x + 1u;
}

}
