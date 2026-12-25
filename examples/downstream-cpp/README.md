# Downstream C++ CI Example

This fixture demonstrates adopting `cpp-contracts` in a C++23 project without
putting proof tools on the ordinary build and unit-test path.

## Layout

- [`src/math_ops.cc`](src/math_ops.cc) — ordinary C++23 implementation with no proof-tool headers or macros.
- [`src/math_ops.cc.contracts.hpp`](src/math_ops.cc.contracts.hpp) — adjacent contract sidecar bound to Clang AST canonical IDs.
- [`tests/test_math.cc`](tests/test_math.cc) — ordinary unit tests.
- [`contracts/profiles.json`](contracts/profiles.json) — declared profile matrix (`c++23`/`c++26` x `dev`/`debug`/`release`).
- [`scripts/build_and_test.sh`](scripts/build_and_test.sh) — ordinary build and test command (compiler only).
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) — copyable CI workflow with separate ordinary, bounded PR, and nightly wider lanes.

## Ordinary Build and Unit Tests (No Proof Tools)

```sh
./scripts/build_and_test.sh
```

No `cpp-contracts`, `libclang`, Rattle, AnTT, Bazel, or Rust toolchain is required.

## Bounded PR Verification vs. Wider Suite

- **Pull requests**: `bounded-contract-verification` runs only `--profile c++23-dev`
  and `--include-prefix src`. The other 5 profiles (`c++23-debug`, `c++23-release`,
  `c++26-dev`, `c++26-debug`, `c++26-release`) remain explicitly recorded as
  `unexamined` in the retained report artifact.
- **Nightly / release**: `wider-nightly-verification` expands across additional
  dialects and optimization modes when triggered on `schedule` or `workflow_dispatch`.
- **Evidence retention**: `build/contracts-pr` (or `build/contracts-nightly`) is
  uploaded with `if: always()` so checker failures and proof receipts remain
  inspectable.
