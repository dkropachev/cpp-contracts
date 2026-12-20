#pragma once

namespace nested_macro_constraint {
#define ONE(N) template<class T> requires(sizeof(T) > N) int f(T x) { return N; }
#define BOTH ONE(1) ONE(2)
BOTH
#undef BOTH
#undef ONE

template<class T> requires(sizeof(T) > 1) int f(T renamed);
template<class T> requires(sizeof(T) > 2) int f(T renamed);
}
