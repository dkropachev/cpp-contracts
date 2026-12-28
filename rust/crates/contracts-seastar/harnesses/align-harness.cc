// Source-linked Seastar executable pilot harness for include/seastar/core/align.hh.
// Compiles directly against the real upstream header under -fno-exceptions.
#include <seastar/core/align.hh>
#include <cstdint>

extern "C" uint64_t pilot_align_up_u64(uint64_t v, uint64_t align) noexcept {
    return seastar::align_up(v, align);
}

extern "C" uint64_t pilot_align_down_u64(uint64_t v, uint64_t align) noexcept {
    return seastar::align_down(v, align);
}

int main() {
    const uint64_t up = pilot_align_up_u64(13, 8);
    const uint64_t down = pilot_align_down_u64(13, 8);
    return (up == 16 && down == 8) ? 0 : 1;
}
