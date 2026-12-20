namespace preservation {
unsigned identity(unsigned x) { return x; }
unsigned wrap(unsigned x) { return x + 1u; }
unsigned subtract(unsigned x, unsigned y) { return x - y; }
unsigned product(unsigned x, unsigned y) { return x * y; }
unsigned larger(unsigned x, unsigned y) { if (x < y) { return y; } else { return x; } }
unsigned conditional(unsigned x, unsigned y) { return x != 0u ? x : y; }
unsigned narrow(unsigned long x) { return static_cast<unsigned>(x); }
unsigned caller(unsigned x) { return identity(x); }
unsigned local(unsigned x) { unsigned y = x; return y; }
}
