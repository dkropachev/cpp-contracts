// coroutines.cc is copied verbatim from the original actual-coroutine fixture.
#include "coroutines.cc"

namespace coroutine_fixture {
unsigned awaiter_completed(unsigned input) {
    unsigned effects = 0;
    {
        Awaiter awaiter(&effects, true, false);
        if (!awaiter.await_ready()) throw 7u;
        awaiter.await_resume();
    }
    if (effects != 110u) throw 8u;
    return input;
}

unsigned awaiter_abandoned(unsigned input) {
    unsigned effects = 0;
    { Awaiter awaiter(&effects, false, true); }
    if (effects != 100u) throw 9u;
    return input;
}

unsigned awaiter_exception(unsigned input) {
    unsigned effects = 0;
    try {
        Awaiter awaiter(&effects, false, true);
        awaiter.await_resume();
        throw 64u;
    } catch (unsigned) {
        if (effects != 110u) throw 8u;
    }
    return input;
}
}
