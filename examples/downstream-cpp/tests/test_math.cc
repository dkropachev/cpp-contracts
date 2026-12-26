#include <cassert>

namespace downstream_cpp {
unsigned min_u32(unsigned a, unsigned b) noexcept;
unsigned wrap_add_u32(unsigned a, unsigned b) noexcept;
unsigned checked_inc_u32(unsigned x) noexcept;
}

int main() {
    assert(downstream_cpp::min_u32(10u, 4u) == 4u);
    assert(downstream_cpp::wrap_add_u32(0xffffffffu, 5u) == 4u);
    assert(downstream_cpp::checked_inc_u32(41u) == 42u);
    return 0;
}
