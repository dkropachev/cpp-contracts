#pragma once
#include "detail.hh"
#include "../vendor/helper.hh"
#include "../generated/helper.hh"
#include "../tests/helper.hh"
#include "../apps/helper.hh"

namespace sample {
int overloaded(int declaration_name);
long overloaded(long value);
void declaration_only(int value);
template<class T> T identity(T value) { return value; }
template<class T, int N> T identity(T value) { return value + N; }
template<> inline int identity<int>(int value) { return value + 1; }
template<class T> requires (sizeof(T) > 1) int constrained(T value) { return 1; }
template<class T> requires (sizeof(T) == 1) int constrained(T value) { return 2; }
template<class T> int member_constraint(T left) requires requires { left.left; } { return 1; }
template<class T> int member_constraint(T right) requires requires { right.right; } { return 2; }
template<class T> concept Small = sizeof(T) == 1;
template<class T> concept Large = sizeof(T) > 1;
template<Small T> int concept_pick(T) { return 1; }
template<Large T> int concept_pick(T) { return 2; }
template<class T, int N> concept Sized = sizeof(T) == N;
template<Sized<1> T> int sized_pick(T) { return 1; }
template<Sized<2> T> int sized_pick(T) { return 2; }
inline int abbreviated_pick(Small auto value) { return 1; }
inline int abbreviated_pick(Large auto value) { return 2; }
#define SMALL_REQUIREMENT(T) requires (sizeof(T) == 1)
#define LARGE_REQUIREMENT(T) requires (sizeof(T) > 1)
template<class T> int macro_pick(T) SMALL_REQUIREMENT(T) { return 1; }
template<class T> int macro_pick(T) LARGE_REQUIREMENT(T) { return 2; }
void prohibited(int) = delete;
#define DELETED_FUNCTION = delete
void macro_prohibited(int) DELETED_FUNCTION;

template<class T> struct Stable {
    int n;
    Stable() requires (sizeof(T) > 0) : n(1) {}
};
template<class T> auto make_closure(T value) {
    return [value]<class... U>(U&&...) { return value; };
}
inline int use_closures() {
    auto one = make_closure(1);
    auto two = make_closure(2L);
    return one(1) + two(2);
}

template<class T> struct Box {
    T get() const & noexcept { return T{}; }
};
template<class T> struct Box<T*> {
    T* get() const && noexcept { return nullptr; }
};

struct Hidden {
private:
    struct Private {};
public:
    Private secret();
    Hidden() = default;
    ~Hidden() = default;
    Hidden(const Hidden&) = delete;
    int operator()(int value) const & noexcept { return value; }
    explicit operator bool() const { return true; }
    template<class U> int method_template(U) const && noexcept { return 1; }
};
struct ImplicitOnly { int value; };
inline auto first = [](int value) { return value + 1; };
inline auto second = [](int value) { return value + 2; };
inline auto empty = [] { return 3; };
inline auto generic = []<class T>(T value) { return value; };
inline auto capture = [nested = [] { return 1; }] { return nested(); };
inline auto capture_value = [value = [] { return 2; }()] { return value; };
inline struct { int method() { return 4; } } unnamed;
MAKE_FUNCTION(from_macro)

#ifdef NDEBUG
inline int release_only() { return 5; }
#endif
}
