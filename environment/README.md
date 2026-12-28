# Reproducible development environment

The lock file pins the Linux x86-64 base image by digest, Clang 22.1.8,
Rattle and AnTT from the same source revision, Rust nightly,
and checksum-verified rustup and Bazel downloads. Rattle's revision also pins
its Cargo and Bazel dependency lock files. No operating-system package update
runs during image creation. All repository tooling (`contracts`, `cargo contracts`,
and `xtask`) is 100% native Rust with zero Python runtime dependency.

Use Docker on an x86-64 Linux machine with AVX2, network access, at least
32 GiB of available memory, and approximately 100 GiB of free disk for the
image, bootstrap, and cold proof build. The upstream bootstrap normally takes
four to six hours. This setup requests four Cargo jobs where the upstream
scripts preserve that setting and limits stage-one jobs to four. The
embedded AnTT image build clears that setting; it and later bootstrap
stages can use more cores. Docker and the host kernel are
prerequisites outside the image.

From the repository root, use the native Rust `xtask` CLI:

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- toolchain identity
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- toolchain check --strict-accepted --check-workflows .github/workflows
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- toolchain publish --dry-run
```

The Seastar checkout must be clean and match the synchronized revision in
[`docs/baselines/seastar.json`](../docs/baselines/seastar.json). A local copy
can be prepared without changing existing fork branches:

```sh
git clone --no-checkout https://github.com/dkropachev/seastar.git /path/to/seastar
git -C /path/to/seastar checkout --detach ae7e346cdbf94d3419bd960a61cb07619673160f
```

The image build downloads only pinned inputs, bootstraps Rattle through five
stages, compares its last two optimized outputs byte for byte, and builds
AnTT and its separate core checker. That comparison is a bootstrap check;
it does not prove the final compiler executable. Network services must
retain the pinned objects; the lock does not provide an offline mirror.

The upstream stage-one bootstrap deliberately leaves some functions
uncompiled and prints their names. Those functions trap if called; the
bootstrap's `skipped` and `uncompiled` lists define its permitted omissions.
The upstream build checks those lists before continuing to stage two. This
message is an expected bootstrap limitation, not evidence that every
compiler function was compiled or verified. See the pinned
[bootstrap backend limits](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/BACKEND.md#what-it-leaves-out).

For builds that must continue after a terminal or agent session closes,
run the build command under a persistent job manager. On a Linux host
with a user systemd manager, for example:

```sh
systemd-run --user --unit=cpp-contracts-toolchain-build --remain-after-exit \
  --working-directory="$PWD" \
  --property=StandardOutput=append:/tmp/cpp-contracts-toolchain-build.log \
  --property=StandardError=inherit \
  cargo run --manifest-path "$PWD/rust/Cargo.toml" -p xtask --locked -- toolchain publish --push
systemctl --user status cpp-contracts-toolchain-build.service
```

The unit retains its exit result. A running job is not successful build
evidence; require its successful exit and the complete smoke report.

`identity` exposes lock data and a lock checksum for downstream report/cache
consumers. The image tag also incorporates the Dockerfile, so a recipe edit
cannot select an image built from an earlier recipe. Smoke reports include
the actual image ID, tool binary digests, toolchain/dependency locks,
profile data, infrastructure revision, smoke-input fingerprints and an
`environment_cache_key`. This key identifies environment inputs; later
verification caches must additionally include source, contracts,
dependencies and models. Recreating pinned inputs does not promise that
Docker layer timestamps or complete images are byte-identical.

## Checks and profile scope

Smoke execution writes `build/environment/environment-report.json` and
per-command output in a new run directory. These generated files are not
committed. Each invocation first replaces any previous successful report
with a running state. Failure, timeout or interruption produces no current
successful environment evidence. A killed process can leave `running`,
which is not a passing result. Smoke subprocesses have local deadlines,
including Docker preflight, a three-hour outer execution limit, and a
30-second cleanup limit. The wrapper attempts to remove its own container
on exit and reports failed communication with Docker. Image builds have a
24-hour limit. Each declared extraction profile has an individual status;
a failed profile retains earlier evidence and leaves later profiles
explicitly unexamined.

The container runs as the invoking host user's UID/GID, so logs remain
accessible even if the container is forcibly stopped. It writes a separate
receipt; only the host publishes the current report after cleanup. A late
container write cannot replace a failed invocation's current report.

The six profiles in `profiles.json` combine C++23/C++26 with dev, debug and
release compilation flags. These are standalone extraction profiles,
including the declared target and CPU, rather than complete Seastar build
configurations. Each checks actual Clang ASTs for a free function, member,
template and lambda. With `--seastar`, each also parses the actual baseline
`gate.hh` and checks the extracted `gate::try_enter` declaration. The header
uses Seastar's default scheduling-group count of 16, taken from the pinned
source's `CMakeLists.txt`; it does not use copied method bodies. Full
Seastar translation-unit builds, inventories and library verification
remain explicitly unexamined.

The proof smoke checks an AnTT identity theorem, rechecks its emitted core
with the separate checker, and requires rejection of a false equality with
the expected type diagnostic. The positive run writes to a new cache for
the core recheck; the negative run disables caching. It then builds
the pinned Rattle `tests/programs/separate/a` target, with prechecked proof
bundles disabled. This checks real Rattle contracts, including a maximum
function, through the tool's normal checked build. It does not establish
correspondence to a C++ implementation.

The [recorded acceptance run](validation.md) identifies a completed image
recreation and full smoke check. Generated reports remain local; rerun the
commands above to obtain evidence for your environment.

For a quick host/container diagnostic without running full proof suites:

```sh
cargo run --manifest-path rust/Cargo.toml -p contracts-cli --locked -- doctor --check-container
```

This validates `contracts.toml` (when present), probes host tool binaries
(`clang++`, `clang-query`, `rustc`, `cargo`, `antt`, `antt-core`, `podman`,
`docker`), and previews the hardened container delegation plan (`--rm --network
none`). It is a local environment diagnostic only — it does not invoke proof
checkers or replace full verification, and unexamined profiles remain
explicitly unexamined. An installed `-std=c++26` option and passing fixture do
not establish complete C++26 conformance. Rattle accepts Rattle programs, not
C++; direct C++ input is unsupported. Source-linked C++ proofs and executable
assurance require downstream correspondence work.

## Trusted components and assumptions

This environment trusts the pinned container image and its operating-system
libraries, Docker, the host kernel/processor, Git and download/checksum
tools, Rust/Cargo and C/C++ compilers, Bazel/build scripts and dependency
resolvers, Clang's AST extraction, and this project's smoke/report code.
The image's digest pins its system libraries; their correctness is assumed.
Download checksums and source revisions identify inputs and do not prove
their correctness.

AnTT's kernel, elaborator, serialization, native extensions when enabled,
third-party crates and Rust toolchain remain trusted. Its fast checker
normally trusts caches; this smoke uses new caches and additionally
rechecks the positive theorem with `antt-core`. That does not certify the
surrounding executable or all possible statements. See the pinned
[AnTT trusted-base description](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md#trusted-base).

Rattle additionally trusts its frontend, MIR semantics, program logic and
library specifications, machine/runtime models, driver and bootstrap.
Its machine assumptions include an x86-64-v3 processor and Linux behavior
described by its model. Foreign code and unsupported constructs have further
limits. This environment makes no executable-level C++ assurance claim.
The pinned [bootstrap explanation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/README.md)
and [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md)
define these boundaries.

Run the native Rust toolchain/environment regression checks with:

```sh
cargo test --manifest-path rust/Cargo.toml -p xtask --locked
```
