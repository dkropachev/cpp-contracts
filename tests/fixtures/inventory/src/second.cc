#include "api.hh"
namespace sample {
int other() {
    Box<int> box;
    ImplicitOnly implicit{};
    return first(1) + second(2) + empty() + generic(3) + box.get() + identity(4L) + implicit.value;
}
}
