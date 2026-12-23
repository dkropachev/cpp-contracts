// Source candidates for a later pinned frontend/kernel run. Not yet extracted.
namespace borrowed_entry {
struct Counter {
    unsigned value;
    unsigned untouched;
    ~Counter() noexcept {}
    unsigned get() const noexcept { return value; }
    unsigned set(unsigned input) noexcept { value = input; return value; }
    unsigned preserve(unsigned input) noexcept { return input; }
};
}
