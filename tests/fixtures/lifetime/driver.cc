#include <cstdlib>
#include <iostream>
#include <string>
namespace lifetime_fixture {
unsigned normal(unsigned); unsigned transfer(unsigned); unsigned nested(unsigned); unsigned exceptional(unsigned);
unsigned exception_payload(unsigned); unsigned allocation_catch(unsigned); unsigned double_cleanup(); unsigned missing_cleanup(); unsigned broken_ownership();
unsigned use_after_lifetime(); unsigned constructor_failure();
unsigned initializer_failure(); unsigned destructor_exception(); unsigned double_exception();
unsigned default_override(unsigned); unsigned default_catch(unsigned); unsigned default_twice(unsigned);
unsigned nested_subobject(unsigned); unsigned nested_move(unsigned); unsigned nested_initializer_failure(unsigned);
unsigned nested_destructor_exception(unsigned); unsigned partial_record();
unsigned default_defaults(unsigned); unsigned default_observe(unsigned);
}
int main(int argc, char** argv) {
    using namespace lifetime_fixture;
    if (argc != 3) return 2;
    std::string name = argv[1]; unsigned value = std::stoul(argv[2]);
    try {
        unsigned result;
        if (name == "normal") result = normal(value);
        else if (name == "transfer") result = transfer(value);
        else if (name == "nested") result = nested(value);
        else if (name == "exceptional") result = exceptional(value);
        else if (name == "exception_payload") result = exception_payload(value);
        else if (name == "allocation_catch") result = allocation_catch(value);
        else if (name == "double_cleanup") result = double_cleanup();
        else if (name == "missing_cleanup") result = missing_cleanup();
        else if (name == "broken_ownership") result = broken_ownership();
        else if (name == "use_after_lifetime") result = use_after_lifetime();
        else if (name == "constructor_failure") result = constructor_failure();
        else if (name == "initializer_failure") result = initializer_failure();
        else if (name == "destructor_exception") result = destructor_exception();
        else if (name == "double_exception") result = double_exception();
        else if (name == "default_override") result = default_override(value);
        else if (name == "default_catch") result = default_catch(value);
        else if (name == "default_twice") result = default_twice(value);
        else if (name == "default_defaults") result = default_defaults(value);
        else if (name == "default_observe") result = default_observe(value);
        else if (name == "nested_subobject") result = nested_subobject(value);
        else if (name == "nested_move") result = nested_move(value);
        else if (name == "nested_initializer_failure") result = nested_initializer_failure(value);
        else if (name == "nested_destructor_exception") result = nested_destructor_exception(value);
        else if (name == "partial_record") result = partial_record();
        else return 2;
        std::cout << "normal " << result << '\n';
    } catch (unsigned payload) { std::cout << "exception " << payload << '\n'; }
    catch (...) { std::cout << "exception external\n"; }
}

// Optional supplemental compiler instrumentation. These callbacks are outside
// the extracted source TU and do not supply semantics to the verifier.
#ifdef LIFETIME_NATIVE_TRACE
#include <dlfcn.h>
#include <cstdio>
#include <cstring>
extern "C" __attribute__((no_instrument_function))
void __cyg_profile_func_enter(void* function, void*) {
    Dl_info info{};
    if (dladdr(function, &info) && info.dli_sname && std::strstr(info.dli_sname, "lifetime_fixture")
        && std::strstr(info.dli_sname, "OwnerD")) std::fprintf(stderr, "destructor-begin %s\n", info.dli_sname);
}
extern "C" __attribute__((no_instrument_function))
void __cyg_profile_func_exit(void* function, void*) {
    Dl_info info{};
    if (dladdr(function, &info) && info.dli_sname && std::strstr(info.dli_sname, "lifetime_fixture")
        && std::strstr(info.dli_sname, "OwnerD")) std::fprintf(stderr, "destructor-end %s\n", info.dli_sname);
}
#endif
