namespace checked {
unsigned identity(unsigned x) noexcept { return x; }
unsigned larger(unsigned x, unsigned y) noexcept {
    if (x < y) { return y; } else { return x; }
}
unsigned increment(unsigned x) noexcept { return x + 1u; }
unsigned wrap(unsigned x) noexcept { return x + 1u; }
unsigned product(unsigned x, unsigned y) noexcept { return x * y; }
unsigned conditional(unsigned x, unsigned y) noexcept { return x != 0u ? x : y; }
unsigned narrow(unsigned long x) noexcept { return static_cast<unsigned>(x); }
unsigned broken(unsigned x) noexcept { return x + 2u; }
unsigned caller(unsigned x) noexcept { return identity(x); }
unsigned missing(unsigned);
unsigned incomplete(unsigned x) { return missing(x); }
unsigned loop(unsigned x) { while (x != 0u) { x = x - 1u; } return x; }
}
