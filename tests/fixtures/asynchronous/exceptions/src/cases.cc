#include "coroutines.cc"
namespace coroutine_fixture {
unsigned overwrite_result() { return 999u; }
unsigned rethrow_through_promise(unsigned input) {
    Task::promise_type promise;
    try {
        try { throw input; }
        catch (unsigned) { overwrite_result(); promise.unhandled_exception(); }
    } catch (unsigned value) { return value; }
    return 999u;
}
unsigned nested_exception_restore(unsigned input) {
    Task::promise_type promise;
    try { throw input; }
    catch (unsigned) {
        try { throw 63u; }
        catch (unsigned) { overwrite_result(); }
        try { overwrite_result(); promise.unhandled_exception(); }
        catch (unsigned value) { return value; }
    }
    return 999u;
}
unsigned no_active_exception(unsigned input) {
    Task::promise_type promise;
    promise.unhandled_exception();
    return input;
}
}
