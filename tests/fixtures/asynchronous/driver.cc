#include <cstdlib>
#include <iostream>
#include <string>
namespace async_fixture {
unsigned distinct_handles(unsigned); unsigned abandoned_promise(); unsigned cancelled_future(); unsigned consumed_future();
unsigned complete(unsigned); unsigned continuation_before(unsigned); unsigned continuation_after(unsigned);
unsigned observe_continuation_before(unsigned); unsigned observe_continuation_after(unsigned);
unsigned transferred_resource(unsigned);
unsigned cancellation(); unsigned exceptional_completion(unsigned); unsigned transfer(unsigned);
unsigned wrong_shard(); unsigned missing_transfer(); unsigned broken_transfer();
unsigned wrong_resource_shard();
unsigned duplicate_completion(); unsigned cancel_then_complete(); unsigned never_dispatched();
}
namespace coroutine_fixture {
unsigned resume_and_cleanup(); unsigned cancel_suspended(); unsigned destroy_before_start();
unsigned resume_temporary(); unsigned cancel_temporary(); unsigned ready_temporary(); unsigned decline_suspension();
}
int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::string name(argv[1]);
    unsigned value = argc > 2 ? static_cast<unsigned>(std::strtoull(argv[2], nullptr, 10)) : 0u;
    try {
        unsigned result = 0;
        using namespace async_fixture;
        if (name == "distinct_handles") result = distinct_handles(value);
        else if (name == "abandoned_promise") result = abandoned_promise();
        else if (name == "cancelled_future") result = cancelled_future();
        else if (name == "consumed_future") result = consumed_future();
        else if (name == "complete") result = complete(value);
        else if (name == "continuation_before") result = continuation_before(value);
        else if (name == "continuation_after") result = continuation_after(value);
        else if (name == "observe_continuation_before") result = observe_continuation_before(value);
        else if (name == "observe_continuation_after") result = observe_continuation_after(value);
        else if (name == "transferred_resource") result = transferred_resource(value);
        else if (name == "cancellation") result = cancellation();
        else if (name == "exceptional_completion") result = exceptional_completion(value);
        else if (name == "transfer") result = transfer(value);
        else if (name == "wrong_shard") result = wrong_shard();
        else if (name == "missing_transfer") result = missing_transfer();
        else if (name == "wrong_resource_shard") result = wrong_resource_shard();
        else if (name == "broken_transfer") result = broken_transfer();
        else if (name == "duplicate_completion") result = duplicate_completion();
        else if (name == "cancel_then_complete") result = cancel_then_complete();
        else if (name == "never_dispatched") result = never_dispatched();
        else if (name == "resume_and_cleanup") result = coroutine_fixture::resume_and_cleanup();
        else if (name == "cancel_suspended") result = coroutine_fixture::cancel_suspended();
        else if (name == "destroy_before_start") result = coroutine_fixture::destroy_before_start();
        else if (name == "resume_temporary") result = coroutine_fixture::resume_temporary();
        else if (name == "cancel_temporary") result = coroutine_fixture::cancel_temporary();
        else if (name == "ready_temporary") result = coroutine_fixture::ready_temporary();
        else if (name == "decline_suspension") result = coroutine_fixture::decline_suspension();
        else return 2;
        std::cout << "normal:" << result;
    } catch (unsigned value) { std::cout << "exception:" << value; }
}
