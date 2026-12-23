// Source extraction and machine arithmetic fixtures. No proof verdict.
namespace borrowed_entry {
struct Counter {
    unsigned value;
    unsigned untouched;
    ~Counter() noexcept {}
    unsigned get() const noexcept { return value; }
    unsigned set(unsigned input) noexcept { value = input; return value; }
    unsigned preserve(unsigned input) noexcept { return input; }
    unsigned advance(bool allowed) noexcept { if (allowed) { ++value; } return value; }
};
}

struct Accounting {
    unsigned long count;
    unsigned untouched;
    ~Accounting() noexcept {}
    unsigned long increment(bool allowed) noexcept { if (allowed) { ++count; } return count; }
    unsigned long decrement() noexcept { count--; return count; }
    unsigned long consumed() noexcept { return count++; }
    unsigned long other(Accounting& x) noexcept { ++x.count; return count; }
};

struct Small {
    unsigned short count;
    ~Small() noexcept {}
    unsigned short increment() noexcept { ++count; return count; }
};
