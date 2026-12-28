# `contracts.toml` Configuration Reference

`contracts.toml` is the declarative, fail-closed project manifest consumed by the native Rust `contracts` CLI (`contracts` and `cargo contracts`).

All sections are parsed strictly with `#[serde(deny_unknown_fields)]`: unknown keys, weakening flags, or invalid values fail closed immediately with exit code `2`.

## Discovery and Symlink Safety

- Pass `--config <PATH>` to select an explicit configuration file, or omit it to let `contracts` walk upward from `--root` (or the current working directory) searching for `contracts.toml`.
- Symlinks at any ancestor directory or at `contracts.toml` itself are rejected fail-closed (`SymlinkRejected`).
- All repository-relative paths in `contracts.toml` must be normalized POSIX relative paths (no `..`, no leading/trailing `/`, no `\`, no NUL bytes).

## Complete Schema (`schema_version = 1`)

```toml
schema_version = 1

[project]
name = "seastar"
language = "cpp"                         # "cpp" or "rust"
upstream_readonly = "scylladb/seastar"   # optional read-only upstream guard
source_roots = ["include/seastar", "src"]
exclude_prefixes = ["build", "tests"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"                     # MUST be "both" (fail closed otherwise)
allow_axioms = false                     # MUST be false (fail closed if true)
allow_holes = false                      # MUST be false (fail closed if true)

[boundaries]
registry = "contracts/boundaries.toml"   # .toml or legacy .json registry path
require_canonical = true

[profiles.cpp23-dev]
std = "c++23"
mode = "dev"
compile_commands = "build/dev/compile_commands.json"

[profiles.rust-dev]
mode = "dev"
cargo_profile = "dev"
target_triple = "x86_64-unknown-linux-gnu"
features = []

[budgets]
max_cold_elapsed_ms = 600000             # >= 1
max_warm_elapsed_ms = 60000              # >= 1
min_warm_cache_hit_rate = 0.90           # finite in [0.0, 1.0]
max_incremental_reverified_ratio = 0.20  # finite in [0.0, 1.0]
max_peak_memory_kib = 4194304            # >= 1

[exec.pilots.semaphore]
header = "include/seastar/core/semaphore.hh"
sidecar = "include/seastar/core/semaphore.hh.contracts.hpp"
harness = "contracts/exec/semaphore_harness.cc"
models_dir = "contracts/exec/models"
profiles = ["cpp23-dev"]                 # every profile must be declared in [profiles]
```

## Non-Negotiable Verification Integrity Invariants

| Field | Required Value | Failure Mode |
| --- | --- | --- |
| `schema_version` | `1` | Rejected (`ConfigValidation`) |
| `toolchain.antt_kernel` | `"both"` | Rejected (`ConfigValidation`) — dual-kernel checking cannot be disabled |
| `toolchain.allow_axioms` | `false` | Rejected (`ConfigValidation`) — silent axioms are forbidden |
| `toolchain.allow_holes` | `false` | Rejected (`ConfigValidation`) — proof holes are forbidden |
| Unknown fields anywhere | Disallowed | Rejected (`ConfigParse`, `deny_unknown_fields`) |

## Related Documents

- [User Flows & CLI Guide](user-flows.md)
