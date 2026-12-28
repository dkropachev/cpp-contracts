#include <cstdio>
namespace core_suite {
unsigned cleanup_normal();
unsigned cleanup_cancel();
unsigned cleanup_move();
unsigned cleanup_exception();
}
int main() {
    const unsigned normal = core_suite::cleanup_normal();
    const unsigned cancel = core_suite::cleanup_cancel();
    const unsigned move = core_suite::cleanup_move();
    const unsigned exceptional = core_suite::cleanup_exception();
    std::printf("{\"normal\":%u,\"cancel\":%u,\"move\":%u,\"exceptional\":%u}\n",
                normal, cancel, move, exceptional);
    return normal == 1 && cancel == 0 && move == 1 && exceptional == 1 ? 0 : 1;
}
