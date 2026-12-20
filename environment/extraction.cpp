namespace extraction_smoke {

constexpr unsigned bounded_increment(unsigned value) noexcept {
    return value < 255 ? value + 1 : value;
}

struct counter {
    unsigned value = 0;
    void increment() noexcept { value = bounded_increment(value); }
};

template <typename T>
T choose(T left, T right) {
    return left < right ? right : left;
}

int invoke_lambda(int value) {
    auto identity = [](int input) { return input; };
    return identity(value);
}

}
