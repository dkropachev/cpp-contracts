#!/usr/bin/env bash
set -euo pipefail

# Ordinary C++ build and unit tests — requires only a C++23 compiler (no proof tools, no Rust).
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD_DIR="${BUILD_DIR:-$ROOT_DIR/build}"
CXX="${CXX:-clang++}"

mkdir -p "$BUILD_DIR"
"$CXX" -std=c++23 -c "$ROOT_DIR/src/math_ops.cc" -o "$BUILD_DIR/math_ops.o"
"$CXX" -std=c++23 "$BUILD_DIR/math_ops.o" "$ROOT_DIR/tests/test_math.cc" -o "$BUILD_DIR/test_math"
"$BUILD_DIR/test_math"
