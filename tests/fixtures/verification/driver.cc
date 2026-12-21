#include <cstdlib>
#include <iostream>
#include <string>
namespace checked {
unsigned identity(unsigned) noexcept;
unsigned larger(unsigned, unsigned) noexcept;
unsigned increment(unsigned) noexcept;
unsigned wrap(unsigned) noexcept;
unsigned product(unsigned, unsigned) noexcept;
unsigned conditional(unsigned, unsigned) noexcept;
unsigned narrow(unsigned long) noexcept;
unsigned broken(unsigned) noexcept;
unsigned missing(unsigned x) { return x; }
}
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    auto x = std::strtoul(argv[2], nullptr, 10);
    auto y = std::strtoul(argv[3], nullptr, 10);
    std::string name = argv[1];
    unsigned result;
    if (name == "identity") result = checked::identity(x);
    else if (name == "larger") result = checked::larger(x, y);
    else if (name == "increment") result = checked::increment(x);
    else if (name == "wrap") result = checked::wrap(x);
    else if (name == "product") result = checked::product(x, y);
    else if (name == "conditional") result = checked::conditional(x, y);
    else if (name == "narrow") result = checked::narrow(x);
    else if (name == "broken") result = checked::broken(x);
    else return 2;
    std::cout << result;
}
