#pragma once
#define MAKE_FUNCTION(name) inline int name(int value) { return value + 7; }
inline constexpr int dependency_value = 6;
