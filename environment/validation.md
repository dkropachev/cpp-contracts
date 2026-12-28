# Environment acceptance run

On 2026-12-20, the locked image build and a fresh full smoke invocation
completed successfully at infrastructure revision
`0bbff2f405a0a0c8403ef820c663d743f5ce0d5b`. The subsequent documentation
record does not change the environment recipe or smoke inputs.

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- toolchain identity
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- toolchain check \
  --image ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e \
  --strict-accepted --probe-container --check-workflows .github/workflows
```

(The original 2026-12-20 acceptance run built and smoke-tested the locked image
at revision `0bbff2f405a0a0c8403ef820c663d743f5ce0d5b`; ongoing lockfile,
image-digest, and local/container probe verification now runs natively via
`xtask toolchain` above.)

The checkout used the synchronized Seastar baseline
`ae7e346cdbf94d3419bd960a61cb07619673160f`. The image was recreated from the
digest-pinned base and checksum/revision-pinned downloads; completed setup
layers survived an interrupted build, and the entire Rattle bootstrap ran
to completion in the recovered build. No prebuilt Rattle executable or
substitute proof checker was supplied.

| Identity | Observed value |
|---|---|
| Lock SHA256 | `3dc01e39609ed624352dac6c73b427b646636acd61dcd4ef2fc2196e701ea2e9` |
| Image tag | `cpp-contracts-toolchain:2a0efe4a04f4d5a1` |
| Image ID | `sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d` |
| Clang | `22.1.8`, target `x86_64-unknown-linux-gnu` |
| Base image lock `python_version` (unused by native Rust tooling) | `3.14.8` |
| Rattle/AnTT source revision | `3237c1496bb7566637d2bacf51c67d8c984d4e56` |
| Rattle binary SHA256 | `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0` |
| Environment cache key | `befe2e6831f348f4aaab08c032964edb574e55d76977989d0b377efa96b06619` |
| Container execution UID/GID | `1003:1003`, matching the invoking host user |

The bootstrap completed stages one through five. Its last two optimized
outputs matched byte for byte. The bootstrap explicitly states that no
theorem covers the resulting compiler executable. Its expected stage-one
omissions were reported before stage two; see the README's bootstrap limits.

| Smoke check | Result |
|---|---|
| C++23 dev, debug, release | All three fixture ASTs and real `gate::try_enter` header ASTs passed |
| C++26 dev, debug, release | All three fixture ASTs and real `gate::try_enter` header ASTs passed |
| AnTT identity theorem | Exit 0; one declaration admitted, none rejected or with holes |
| Separate `antt-core` recheck | Exit 0; eight modules and 1159 items checked; displayed `smoke.identity : (n : ℕ) → n ≡ n`, with no native extensions or axioms |
| False equality `n ≡ 0` | Exit 1 with `TypeMismatch`, as required |
| Rattle `//tests/programs/separate/a` | Exit 0; 22 Bazel actions completed, including contract and theorem checks, with prechecked bundles disabled |

The full report returned `passed`, with six individual profile results and
all ten top-level checks. It recorded binary and dependency-lock hashes,
the exact commands, baseline revision, input fingerprints, and the cache
key above. It left complete Seastar builds, whole-library verification,
source-linked C++ proofs, and executable C++ assurance unexamined.
Direct C++ input to Rattle remains unsupported. This run does not establish
complete C++26 conformance or correctness of the trusted toolchain.

The generated report is `build/environment/environment-report.json`; its
command logs are in `build/environment/run-uzroa_y_/` for this invocation.
These local artifacts are ignored by Git. The build log and generated
report are evidence of this run, not a promise of byte-identical future
Docker images. See [README.md](README.md) for the trusted components and
recreation commands. Twelve evidence-runner regression tests also passed,
including Docker timeouts, stale-result invalidation, partial-profile
failure publication, late container receipts after cancellation, and prompt
Docker cleanup errors, and malformed setup or receipt shapes. An additional
actual forced-stop check confirmed
that command logs stayed readable and owned by the host user.
