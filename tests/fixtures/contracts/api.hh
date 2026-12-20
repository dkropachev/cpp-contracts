#pragma once
namespace sample {
int overloaded(int declaration_name);
long overloaded(long value);
int declaration_only(int value);
int unnamed(unsigned, bool arg0);
int reserved(unsigned self, bool arg0_self);
template<class T> T identity(T value) { return value; }
template<class T> requires (sizeof(T) > 1) T constrained(T x) { return x; }
template<class T> requires (sizeof(T) > 2) T constrained(T x) { return x; }
class Counter {
    struct Private { int payload; };
    unsigned count = 0;
    bool closed = false;
    int values[2] = {};
public:
    bool is_closed() const noexcept { return closed; }
    unsigned get_count() const noexcept { return count; }
    bool enter() noexcept { if (closed) return false; ++count; return true; }
    Private secret(Private value) { return value; }
    int get() const & { return 1; }
    int get() && { return 2; }
    Counter copy() const { return *this; }
    void loop(unsigned limit) { for (unsigned i = 0; i < limit; ++i) ++count; }
    int index(int* values, unsigned position) { return values[position]; }
};
#define MAKE_FUNCTION(NAME) int NAME(int x) { return x + 1; }
MAKE_FUNCTION(macro_function)
inline auto callable = [](int x) { return x + 1; };
inline auto capture_callable = [f = [](int x) { return x + 2; }] (int x) { return f(x); };
struct Error { int code; };
inline Error fail() { throw Error{1}; }
}
