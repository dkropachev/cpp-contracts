// Source for both Clang extraction and the compiled differential runner.
namespace specimen {

int branch_loop(int n) {
    int total = 0;
    while (n > 0) {
        int previous = n;
        n -= 1;
        if (n == 2) continue;
        total += previous;
        if (total > 20) break;
    }
    return total;
}

unsigned wrap(unsigned x) { return x + 1u; }
unsigned long long wide(unsigned long long x) { return x + 1ull; }
int narrow(unsigned x) { return static_cast<signed char>(x); }
int quotient(int x, int y) { return x / y; }
int remainder(int x, int y) { return x % y; }
int shift(int x, int n) { return x << n; }
int arithmetic_right(int x, int n) { return x >> n; }
bool logical(bool choose, int divisor) { return choose && 10 / divisor > 0; }
int conditional(bool choose, int x) { return choose ? x : -x; }
int plus_one(int x) { return x + 1; }
int internal_call(int x) { return plus_one(x); }
int recursive(int x) { if (x <= 0) return 0; return recursive(x - 1); }

int throw_negative(int x) {
    int before = x;
    if (x < 0) {
        int during = -x;
        throw during;
    }
    return before;
}

int catch_negative(int x) {
    try {
        int inner = x;
        return throw_negative(inner);
    } catch (int e) {
        return -e;
    }
}

int catch_all(int x) {
    try { return throw_negative(x); }
    catch (...) { return 42; }
}

int noexcept_escape(int x) noexcept { return throw_negative(x); }

int heap_roundtrip(int x) {
    int* p = new int(x);
    int result = *p;
    *p = x + 1;
    result += *p;
    delete p;
    return result;
}

int heap_zero() {
    int* p = new int();
    int result = *p;
    delete p;
    return result;
}

int heap_throw_initializer(int x) {
    int* p = new int(throw_negative(x));
    int result = *p;
    delete p;
    return result;
}

int heap_indeterminate() {
    int* p = new int;
    int result = *p;
    delete p;
    return result;
}

int heap_use_after_delete(int x) {
    int* p = new int(x);
    delete p;
    return *p;
}

int double_delete(int x) {
    int* p = new int(x);
    delete p;
    delete p;
    return x;
}

int scope_escape() {
    int* p;
    {
        int inner = 7;
        p = &inner;
    }
    return *p;
}

int automatic_uninitialized() { int x; return x; }
int discarded_comma() { int x; return (x, 7); }
int discarded_statement() { int x; x; (x); (void)x; return 9; }
int discarded_conditional(bool choose) { int x; int y; (choose ? x : y); return 11; }
int discarded_nested() { int x; return ((x, x), 13); }
int discarded_effects() { int x = 0; (x = 3, x = 4); return x; }
int discarded_deref() { int* p = new int; *p; delete p; return 17; }
int empty_return() {}

#define SPECIMEN_ADD_ONE(x) ((x) + 1)
int macro_add(int x) { return SPECIMEN_ADD_ONE(x); }
#define SPECIMEN_FUNCTION int macro_parameters(int a, int b) { return a - b; }
SPECIMEN_FUNCTION
#define SPECIMEN_LOCALS int a = 1; int b = 2;
int macro_locals() { SPECIMEN_LOCALS return a + b; }
#define SPECIMEN_SHADOW int a = 7;
int macro_shadow() { int a = 1; { SPECIMEN_SHADOW a += 1; } return a; }
bool null_argument(decltype(nullptr) p) { return !p; }

int missing(int);
int missing_caller(int x) { return missing(x); }
int missing_outer(int x) { return missing_caller(x); }

int unsupported_switch(int x) {
    switch (x) { case 1: return 4; default: return 5; }
}
int unsupported_caller(int x) { return unsupported_switch(x); }
int unsupported_outer(int x) { return unsupported_caller(x); }

struct Guard { Guard(); ~Guard(); };
int nontrivial_lifetime() { Guard g; return 1; }
int arrays(int n) { int* p = new int[n]; delete[] p; return 0; }
int computed_noexcept(int x) noexcept(false) { return x; }
float floating(float x) { return x + 1.0f; }
int unspecified_effects(int x) { return plus_one(x) + x; }
int uninitialized_friendly() { unsigned char x; unsigned char y = x; return 0; }
int thread_storage() { thread_local int x = 1; return x; }
int cast_aliasing() { unsigned x = 0; (int&)x = 1; return x; }
int parameter_attribute(int x __attribute__((unused))) { return x; }
bool pointer_unary_plus() { int x = 1; int* p = &x; return +p == p; }
bool null_pointer_unary_plus() { int* p = nullptr; return +p == p; }
int before_lifetime_comparison() { int x = (&x == &x); return x; }
bool dangling_pointer_bool() { int* p = new int(1); delete p; return p; }
bool dangling_pointer_not() { int* p = new int(1); delete p; return !p; }

} // namespace specimen
