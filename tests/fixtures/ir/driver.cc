// Native observations of the actual extracted bodies, never IR counterparts.
#include <cstdlib>
#include <iostream>
#include <new>
#include <string>
namespace specimen {
int branch_loop(int); unsigned wrap(unsigned); unsigned long long wide(unsigned long long);
int narrow(unsigned); int quotient(int, int); int remainder(int, int); int shift(int, int);
int arithmetic_right(int, int); bool logical(bool, int); int conditional(bool, int);
int discarded_comma(); int discarded_statement(); int discarded_conditional(bool);
int discarded_nested(); int discarded_effects(); int discarded_deref();
int internal_call(int); int recursive(int); int throw_negative(int); int catch_negative(int);
int catch_all(int); int noexcept_escape(int) noexcept; int heap_roundtrip(int); int heap_zero();
int heap_throw_initializer(int); int heap_use_after_delete(int); int double_delete(int);
int macro_add(int); int plus_one(int);
int macro_parameters(int, int); int macro_locals(); int macro_shadow();
bool null_argument(decltype(nullptr));
bool pointer_unary_plus(); bool null_pointer_unary_plus(); int before_lifetime_comparison();
// Link inputs outside the extraction scope do not turn missing IR into axioms.
int missing(int x) { return x; }
struct Guard { Guard(); ~Guard(); };
Guard::Guard() {} Guard::~Guard() {}
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::string name = argv[1];
    long long first = std::strtoll(argv[2], nullptr, 10);
    int x = static_cast<int>(first), y = std::atoi(argv[3]);
    try {
        long long result;
        using namespace specimen;
        if (name == "branch_loop") result = branch_loop(x);
        else if (name == "wrap") result = wrap(static_cast<unsigned>(first));
        else if (name == "wide") { std::cout << "normal:" << wide(std::strtoull(argv[2], nullptr, 10)); return 0; }
        else if (name == "narrow") result = narrow(static_cast<unsigned>(first));
        else if (name == "quotient") result = quotient(x, y);
        else if (name == "remainder") result = remainder(x, y);
        else if (name == "shift") result = shift(x, y);
        else if (name == "arithmetic_right") result = arithmetic_right(x, y);
        else if (name == "logical") result = logical(x != 0, y);
        else if (name == "conditional") result = conditional(x != 0, y);
        else if (name == "discarded_comma") result = discarded_comma();
        else if (name == "discarded_statement") result = discarded_statement();
        else if (name == "discarded_conditional") result = discarded_conditional(x != 0);
        else if (name == "discarded_nested") result = discarded_nested();
        else if (name == "discarded_effects") result = discarded_effects();
        else if (name == "discarded_deref") result = discarded_deref();
        else if (name == "internal_call") result = internal_call(x);
        else if (name == "plus_one") result = plus_one(x);
        else if (name == "recursive") result = recursive(x);
        else if (name == "throw_negative") result = throw_negative(x);
        else if (name == "catch_negative") result = catch_negative(x);
        else if (name == "catch_all") result = catch_all(x);
        else if (name == "noexcept_escape") result = noexcept_escape(x);
        else if (name == "heap_roundtrip") result = heap_roundtrip(x);
        else if (name == "heap_zero") result = heap_zero();
        else if (name == "heap_throw_initializer") result = heap_throw_initializer(x);
        else if (name == "heap_use_after_delete") result = heap_use_after_delete(x);
        else if (name == "double_delete") result = double_delete(x);
        else if (name == "macro_add") result = macro_add(x);
        else if (name == "macro_parameters") result = macro_parameters(x, y);
        else if (name == "macro_locals") result = macro_locals();
        else if (name == "macro_shadow") result = macro_shadow();
        else if (name == "null_argument") result = null_argument(nullptr);
        else if (name == "pointer_unary_plus") result = pointer_unary_plus();
        else if (name == "null_pointer_unary_plus") result = null_pointer_unary_plus();
        else if (name == "before_lifetime_comparison") result = before_lifetime_comparison();
        else return 3;
        std::cout << "normal:" << result;
    } catch (int e) {
        std::cout << "exception:int:" << e;
    } catch (const std::bad_alloc&) {
        std::cout << "exception:std::bad_alloc";
    }
}
