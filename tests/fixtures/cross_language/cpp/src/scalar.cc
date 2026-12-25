namespace cross_lang {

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

unsigned bad_min_u32(unsigned a, unsigned b) noexcept {
    if (a >= b) {
        return a;
    } else {
        return b;
    }
}

unsigned bad_wrap_add_u32(unsigned a, unsigned b) noexcept {
    return a + b + 1u;
}

}
