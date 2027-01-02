# `contracts.toml` and `contracts/boundaries.toml` Manifest Reference

This document specifies the complete declarative schemas, fail-closed validation rules, and annotated C++ and Rust examples for:

1. **`contracts.toml`** — repository-level contract verification manifest (`contracts-schema`).
2. **`contracts/boundaries.toml`** — trust and impossibility boundary registry (`contracts-boundaries`, `#211`–`#219`).

Both formats are deserialized strictly with `#[serde(deny_unknown_fields)]`: any unknown key, weakening toggle, symlinked path, or invalid value fails closed immediately with exit code `2`.

---

## Part 1: `contracts.toml` (`schema_version = 1`)

### Discovery and Filesystem Safety

- Pass `--config <PATH>` to select an explicit manifest, or omit it to let `contracts` walk upward from `--root` (or CWD) looking for `contracts.toml`.
- Symlinks at any ancestor directory or at `contracts.toml` itself fail closed (`SymlinkRejected`, `exit 2`).
- Every repository-relative path in `contracts.toml` must be a **normalized relative POSIX path**: no `..`, no leading or trailing `/`, no `\`, no Windows drive prefixes, no surrounding whitespace, and no NUL bytes.

### Section-by-Section Schema

#### Top-Level Fields

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `schema_version` | `u32` | Yes | Must strictly be `1`. |
| `project` | table | Yes | Project identity and source roots. |
| `toolchain` | table | Yes | Pinned container image, lockfile, and dual-kernel integrity settings. |
| `boundaries` | table | Yes | Boundary registry location and canonical enforcement policy. |
| `profiles` | map of tables | Yes | Non-empty map of `[profiles.<id>]` build/verification configurations. |
| `rust_dependencies` | map of tables | No | Cargo selections required during Rust scorecard replay. |
| `rust_artifacts` | map of tables | No | Library packages to rebuild for artifact accounting in all profiles. |
| `rust_mutations` | map of tables | No | Expected compiler IDs and violations in a conditional compilation control. |
| `rust_checks` | table | No | Require checked Rust source proofs and enforce per-profile floors. |
| `features` | table | No | Optional compile-time feature-space strategy, exclusions, and FIM caps (`#185`, `#339`). |
| `usage` | table | No | Optional downstream/user-specific feature & API entrypoint shrinking slice. |
| `progress` | table | No | Optional 3-tier progress defaults (`discharged_by_safety` MUST remain `false`; Tier 1 async premises only). |
| `budgets` | table | No | Optional incremental latency, hit-rate, and RSS budgets. |
| `exec` | table | No | Optional M2 executable assurance pilot declarations (`[exec.pilots.<name>]`). |

#### `[project]`

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `name` | `string` | Yes | Non-empty project name. |
| `language` | `"cpp" \| "rust"` | Yes | Primary repository language. |
| `upstream_readonly` | `string` | No | Optional read-only upstream repository identifier (e.g. `"scylladb/seastar"`). |
| `source_roots` | `string[]` | Yes | Non-empty list of normalized relative POSIX source directories. |
| `exclude_prefixes` | `string[]` | No | Normalized relative POSIX prefixes excluded from inventory/scaffolding. |

#### `[toolchain]` (Non-Negotiable Integrity Invariants)

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `image` | `string` | Yes | Non-empty OCI image reference, must not start with `-` or contain whitespace/control chars; immutable `@sha256:<64-hex>` required for CI/proofs. |
| `lock_file` | `string` | Yes | Normalized relative POSIX path to `environment/toolchain.lock.json`. |
| `antt_kernel` | `string` | Yes | **MUST strictly be `"both"`** (`antt` + `antt-core`); fails closed otherwise. |
| `allow_axioms` | `bool` | Yes | **MUST strictly be `false`**; fails closed if `true`. |
| `allow_holes` | `bool` | Yes | **MUST strictly be `false`**; fails closed if `true`. |

#### `[boundaries]`

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `registry` | `string` | Yes | Normalized relative POSIX path to `contracts/boundaries.toml`. |
| `require_canonical` | `bool` | No (default `true`) | Require canonical category ordering and schema compliance. |

#### `[profiles.<id>]`

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `std` | `string` | No | C++ language standard (e.g. `"c++23"`, `"c++26"`). |
| `mode` | `string` | No | Build mode (e.g. `"dev"`, `"debug"`, `"release"`). |
| `compile_commands` | `string` | No | Normalized relative POSIX path to C++ `compile_commands.json`. |
| `target_triple` | `string` | No | Target triple (e.g. `"x86_64-unknown-linux-gnu"`). |
| `features` | `string[]` | No | Cargo feature list (entries must be non-empty). |
| `cargo_profile` | `string` | No | Cargo profile name (e.g. `"dev"`, `"release"`). |
| `cfgs` | `string[]` | No | Optional custom `--cfg` flags forwarded to `rustc` during extraction and feature planning (no whitespace/control chars). |
| `rustflags` | `string[]` | No | Optional raw `rustc` flags forwarded via `CARGO_ENCODED_RUSTFLAGS` (no control chars). |

#### `[rust_dependencies.<group>]`

Declare one group for each dependency verification run. Use a unique
name made of letters, digits, underscores and internal hyphens.

```toml
[rust_dependencies.transport]
package = "client"
profile = "rust-dev"
features = ["streaming"]
no_default_features = false
dependencies = ["bytes", "futures-core"]
```

`package` names the Cargo parent and `profile` must exist in `[profiles]`.
`dependencies` must contain distinct package names, including after Cargo
normalizes hyphens to underscores. Specify the parent package's local
`features` explicitly for this build. They default to an empty list and
`no_default_features` defaults to false. Two names cannot select the same
profile, parent, default setting, feature set and dependency set.

Cargo can compile a development dependency even when the parent compiler
does not load the crate. For such a dependency, keep its package name in
`dependencies` and also list it in `compiled_only`. The list defaults to
empty and must be a distinct subset of `dependencies`. Each listed crate
must have a compiled inventory, source proofs and a unique compiler unit.
The verifier rejects a loaded provider listed as `compiled_only` and an
unloaded provider requested as an import. A separate proof cannot close
calls in the parent or increase its verified import count.

Use [the verification CLI](cli.md) to build each group and replay the
complete set. Each group needs fresh compiler evidence for every requested
crate. A workspace target that happens to have the same name cannot supply
that evidence.

#### `[rust_artifacts.<package>]`

Declare each library required in the artifact matrix. An empty package
table still requires a certified build in every declared profile.

```toml
[rust_artifacts.client]
min_object_proofs.rust-dev = 1
linked_bins = ["tools/inspect"]

[rust_artifacts.transport]
```

Supply one `exec rust` receipt per package to `scorecard --matrix`.
Use the profile's configured features with Cargo defaults. Additional
feature selections are separate experiments. The optional
`min_object_proofs` map requires at least the specified number of
source-to-object proofs per named profile.

The optional `linked_bins` array names distinct `package/bin` pairs in
the workspace. Each binary must link the exact archive of this library.
The [linked image check](rust-linkage.md) rebuilds all entries and binds
each supported fragment to its placement and runtime provider manifest.
The whole program remains unproved.

#### `[rust_mutations.<group>]`

Each group names a `package`, declared `profile` and one additional `cfg`
identifier that enables a negative control. List the exact rustc target
IDs from the variant under `functional`, `progress` or `undeclared`. At
least one is required. A target can have independent source and progress
violations. `undeclared` requires a missing external call contract on an
existing definition. Use the checkout's regular verifier and profile flags
to obtain the IDs from a real extraction.

```sh
contracts --root "$PWD" verify --manifest-path Cargo.toml --package policy \
  --profile rust-dev --cfg negative --json
contracts --root "$PWD" mutate --rust-group invert --json >controls.json
contracts --root "$PWD" mutate --rust-group invert --replay controls.json --json
```

The first command should report the intended violations. The other commands
run both builds in fresh directories. They require a passing baseline, every
declared violation in the variant and no additional source or progress
violations. A build failure, missing proof or unexpected definition cannot
serve as a detected mutation. Replay compares the complete canonical report.
This is a test of existing conditional source. It grants no proof credit.

#### `[rust_checks]`

```toml
[rust_checks]
deny_cleanup_only = true
deny_unwind = true
min_annotations = 8
min_postconditions = 10
min_protocol_claims = 3
min_proved_protocols = 2
min_proved_progress = 6
feature_shards = { rust-dev = 2, rust-release = 4 }
```

With this section present, Cargo verification and source replay require
each target to be proved or conditional, each theorem to have a passing
dual-kernel receipt with zero axioms and holes, and no progress violation.
`deny_cleanup_only` rejects workspace proofs based on unwind cleanup alone.
It defaults to false. Explicitly imported dependency targets retain their
own unwind policy. Expanded macro probes always reject cleanup-only proofs.
`deny_unwind` also rejects an explicit `exits(unwind)` on any compiler target
in the workspace, including generated implementations.

The minima default to zero and apply independently to each all-target profile.
`min_annotations` counts distinct direct contract attribute sites in the
compiler extraction. It includes nontrivial predicates, frame and ordering
clauses, progress and decreases. Repeated expansions of a single attribute
count once. Inherited contracts and inactive source declarations do not count.
`min_postconditions` counts compiler definitions with a nontrivial postcondition.
`min_protocol_claims` counts targets with progress premises beyond the default
scheduler assumptions. These three counts measure declarations only.
`min_proved_protocols` counts those explicit progress claims with a conditional
proof and `min_proved_progress` counts unconditional progress proofs.

The optional `feature_shards` map pins a positive shard count for every
declared profile. `features reconcile` then rejects a different partition
even if the submitted shards are internally consistent with each other.

#### `[rust_checks.expectations.<id>]`

Pin the shape of the input space for a Boolean predicate in
`contracts/expectations.json` using its requirement ID.

```toml
[rust_checks.expectations.before]
rows = 3
integer_rank_parameters = ["left", "right"]
zero_anchored = false
```

`expectations mutate` and `expectations verify` require each named predicate
in every profile. The verifier derives the table from live compiler evidence.
It checks the ordered list of integer parameters, whether comparison with
zero participates and the number of distinct triggered inputs. Each input
must have one detected single-row mutation. A pure Boolean table uses
`integer_rank_parameters = []` and `zero_anchored = false`. Removing a
required ID, changing its domain or leaving a candidate without a source
or implication proof fails the gate. Independent approval remains a separate
requirement of `verify`.

#### `[features]` (Optional — `#185` / `#339` Feature-Space Policy)

| Field | Type | Default | Rule |
| --- | --- | --- | --- |
| `packages` | `string[]` | `[]` | Workspace packages in scope (empty = infer from `source_roots`). |
| `exclude` | `string[]` | `[]` | Explicitly excluded unstable/experimental features (fail-closed if stale or unknown). |
| `strategy` | `"exhaustive" \| "interference-components" \| "per-crate-exhaustive" \| "user-pinned" \| "t-wise" \| "explicit"` | `"interference-components"` | Coverage strategy over the active feature space. Soundness is always computed by static AST + Cargo FIM analysis, never blindly trusted from TOML. |
| `t_wise_strength` | `usize` | None | Required in `2..=6` when `strategy = "t-wise"`; rejected for other strategies. |
| `selected` | `string[]` | `[]` | Pinned feature set when `strategy = "user-pinned"`. |
| `no_default_features` | `bool` | `false` | Whether `--no-default-features` applies in `"user-pinned"` mode. |
| `mutually_exclusive` | `string[][]` | `[]` | Groups of `>= 2` features expected to fail compilation together. |
| `max_component_size` | `usize` | `6` | Fail-closed cap in `1..=16` on coupled FIM component size. |
| `max_builds_per_profile` | `usize` | `64` | Fail-closed cap (`>= 1`) on planned builds per profile. |
| `equivalence_mode` | `"mir-and-normalized-elf" \| "strict-byte-hash"` | `"mir-and-normalized-elf"` | Artifact equivalence criterion across orthogonal / dead-`cfg` builds. |
| `target_kinds` | `string[]` | `[]` | Cargo target kinds included in workspace verification (`"lib"`, `"proc-macro"`, `"bin"`, `"example"`, `"bench"`; empty defaults to `["lib"]`). |

#### `[usage]` (Optional — User-Specific Verification Shrinking)

| Field | Type | Default | Rule |
| --- | --- | --- | --- |
| `consumer_name` | `string` | None | Non-empty label for the downstream consumer slice. |
| `features` | `string[]` | `[]` | Concrete features enabled by the consumer. |
| `no_default_features` | `bool` | `false` | Whether `--no-default-features` is used by the consumer. |
| `pin_features` | `bool` | `true` | If `true`, collapses the feature space to 1 pinned config/profile; if `false`, prunes only features unreachable from `entrypoints`. |
| `consumer_manifest` | `string` | None | Normalized relative POSIX path to a consumer `Cargo.toml`. |
| `entrypoints` | `string[]` | `[]` | Public API symbols or prefixes invoked by the consumer; call-graph closure shrinks definitions, instances, boundaries, and AnTT obligations to this reachable slice. |
| `crates` | `string[]` | `[]` | Optional subset of workspace crates directly imported by the consumer. |

#### `[progress]` (Optional — 3-Tier Liveness & Progress Policy)

| Field | Type | Default | Rule |
| --- | --- | --- | --- |
| `discharged_by_safety` | `bool` | `false` | **MUST strictly be `false`**; setting `true` fails closed. |
| `defaults.async_premises` | `string[]` | `[]` | Applies strictly to suspending `async fn`s; only Tier 1 premises (`"runnable_eventually_polled"`, `"wake_eventually_delivered"`) are permitted here. Tier 2 timer/peer/external premises must be declared explicitly per function or trait. |
| `defaults.boundary_id` | `string` | None | Optional non-empty `#219` boundary ID for default async executor fairness. |

#### `[budgets]` (Optional)

| Field | Type | Rule |
| --- | --- | --- |
| `max_cold_elapsed_ms` | `u64` | `>= 1` |
| `max_warm_elapsed_ms` | `u64` | `>= 1` |
| `min_warm_cache_hit_rate` | `f64` | Finite value in `[0.0, 1.0]` |
| `max_incremental_reverified_ratio` | `f64` | Finite value in `[0.0, 1.0]` |
| `max_peak_memory_kib` | `u64` | `>= 1` |

#### `[exec.pilots.<name>]` (Optional)

| Field | Type | Required | Rule |
| --- | --- | --- | --- |
| `header` | `string` | Yes | Normalized relative POSIX path to target header/source file. |
| `sidecar` | `string` | Yes | Normalized relative POSIX path to adjacent `.contracts.hpp` sidecar. |
| `harness` | `string` | Yes | Normalized relative POSIX path to executable pilot harness. |
| `models_dir` | `string` | Yes | Normalized relative POSIX path to pilot AnTT model directory. |
| `profiles` | `string[]` | Yes | Non-empty list of profile IDs; **every profile must be declared in `[profiles]`**. |

---

### Annotated Example: C++ Repository (Seastar / CMake)

```toml
schema_version = 1

[project]
name = "seastar"
language = "cpp"
upstream_readonly = "scylladb/seastar"
source_roots = ["include/seastar", "src"]
exclude_prefixes = ["build", "tests", "demos", "apps"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles."c++23-dev"]
std = "c++23"
mode = "dev"
compile_commands = "build/dev/compile_commands.json"
target_triple = "x86_64-unknown-linux-gnu"

[profiles."c++23-debug"]
std = "c++23"
mode = "debug"
compile_commands = "build/debug/compile_commands.json"
target_triple = "x86_64-unknown-linux-gnu"

[profiles."c++23-release"]
std = "c++23"
mode = "release"
compile_commands = "build/release/compile_commands.json"
target_triple = "x86_64-unknown-linux-gnu"

[budgets]
max_cold_elapsed_ms = 600000
max_warm_elapsed_ms = 60000
min_warm_cache_hit_rate = 0.90
max_incremental_reverified_ratio = 0.20
max_peak_memory_kib = 4194304

[exec.pilots.semaphore]
header = "include/seastar/core/semaphore.hh"
sidecar = "include/seastar/core/semaphore.hh.contracts.hpp"
harness = "contracts/exec/semaphore_harness.cc"
models_dir = "contracts/exec/models"
profiles = ["c++23-dev", "c++23-release"]
```

### Annotated Example: Rust Repository (Cargo / Scylla Driver)

```toml
schema_version = 1

[project]
name = "scylla-rust-driver"
language = "rust"
upstream_readonly = "scylladb/scylla-rust-driver"
source_roots = ["scylla/src", "scylla-cql/src", "scylla-proxy/src"]
exclude_prefixes = ["target", "build", "examples"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles.rust-dev]
mode = "dev"
cargo_profile = "dev"
target_triple = "x86_64-unknown-linux-gnu"
features = []

[profiles.rust-release]
mode = "release"
cargo_profile = "release"
target_triple = "x86_64-unknown-linux-gnu"
features = []

[budgets]
max_cold_elapsed_ms = 300000
max_warm_elapsed_ms = 30000
min_warm_cache_hit_rate = 0.90
max_incremental_reverified_ratio = 0.25
max_peak_memory_kib = 4194304
```

---

## Part 2: `contracts/boundaries.toml` (`schema_version = 1`)

The boundary registry explicitly catalogs components where unconditional source-level proof is impossible (third-party FFI, OS kernel syscalls, hardware DMA, optimizing compilers, caller callbacks, generated/unexamined dimensions).

### Top-Level Fields & Vocabularies

| Field | Type | Description |
| --- | --- | --- |
| `schema_version` | `u32` | Must be `1`. |
| `kind` | `string` | `"boundary-registry"` (native M3) or `"seastar-boundary-registry"` (Seastar canonical). |
| `repository` | `string` | Repository identifier (e.g. `"org/repo"`). |
| `[scope]` | table | `branch` (optional), `declared_profiles` (list), `policy_statement` (non-empty string). |
| `[verdict_vocabulary]` | table | Optional explicit vocabulary assertion (`all`, `allowed_for_boundaries`, `unconditionally_forbidden_for_boundaries`, `annotation_readiness_separate`). |
| `[[categories]]` | array | Category definitions (`id`, `title`, `description`). |
| `[[entries]]` | array | Cataloged boundary entries. |
| `[[external_attestations]]` | array | Optional inline `ExternalProofAttestation` records (`#600`, see [`docs/schemas-v0.1.md`](schemas-v0.1.md#22-externalproofattestation-external_attestations--contractsattestationstoml)). |

#### Allowed Values

- **Native `categories[].id` allowlist**: `impossibility`, `ffi`, `syscall_and_kernel`, `compiler_and_toolchain`, `callback_and_policy`, `generated_and_unexamined`.
- **Seastar canonical `categories[].id` (exact required order)**: `third-party-ffi-and-libraries`, `kernel-hardware-and-low-level-runtime`, `optimizing-compiler-and-coroutine-lowering`, `undecidable-environment-and-caller-generality`, `generated-and-unexamined-dimensions`.
- **`boundary_kind` allowlist**: `external-trusted-component`, `impossible-unconditional-guarantee`, `unverified-toolchain`, `generated-code-boundary`, `unexamined-configuration-dimension`.
- **`boundary_class` allowlist** (optional; derived from `boundary_kind` when omitted):
  - `unverified-tcb` — external binaries/FFI, unverified compilers, generated code, unexamined build dimensions (cannot be downgraded to `specification-premise`; forces whole-repo `unconditional_proved = false` and caps matching targets at `conditional`).
  - `specification-premise` — irreducible domain/liveness/environment premises (`impossible-unconditional-guarantee` only).
- **`required_assumptions[].category` allowlist**: `external_ffi_abi`, `os_kernel_syscall`, `hardware_dma_memory`, `compiler_translation`, `peer_network_liveness`, `scheduler_fairness`, `realtime_timing_bound`, `caller_callback_contract`, `fault_termination_model`, `generator_interface_contract`, `build_configuration_scope`.
- **`allowed_verdicts` allowlist**: subset of `["conditional", "non-callable", "interface-contract", "assumed-boundary", "unsupported", "unexamined"]` — **`"proved"` is unconditionally forbidden** and must appear in `forbidden_verdicts`.
- **`sources[].scope` allowlist**: `"whole-file"` or `"symbol-scoped"`.
- **`progress_policy`**:
  - `discharged_by_safety` **MUST be `false`**.
  - `requires_separate_progress_premises` **MUST be `true`**.

### Annotated Example: `contracts/boundaries.toml` (C++ or Rust)

```toml
schema_version = 1
kind = "boundary-registry"
repository = "my-org/my-service"

[scope]
branch = "main"
declared_profiles = ["c++23-dev", "c++23-release"]
policy_statement = "Cataloged boundaries may never claim unconditional proved verdicts; safety proofs never discharge progress."

[verdict_vocabulary]
all = ["proved", "conditional", "violated", "unproved", "unsupported", "tool-error", "unexamined"]
allowed_for_boundaries = ["conditional", "unsupported", "unexamined"]
unconditionally_forbidden_for_boundaries = ["proved"]
annotation_readiness_separate = ["ready", "pending"]

[[categories]]
id = "syscall_and_kernel"
title = "OS Kernel and Syscall Boundaries"
description = "Linux kernel syscalls, io_uring/epoll completion guarantees, and hardware DMA semantics."

[[categories]]
id = "ffi"
title = "Third-Party FFI and External Libraries"
description = "External C/C++/Rust libraries linked across FFI boundaries."

[[entries]]
id = "linux-epoll-syscall"
category = "syscall_and_kernel"
title = "Linux epoll_wait / io_uring kernel boundary"
boundary_kind = "external-trusted-component"
target_patterns = ["reactor::poll_once", "reactor::wait_and_process_events"]
rationale = "Kernel syscall implementations and hardware interrupt delivery lie outside user-space source."
strongest_achievable_guarantee = "Conditional safety and progress given explicit kernel syscall and scheduler fairness premises."
issues = ["my-org/my-service#42"]
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/core/reactor_backend.cc"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "kernel-epoll-wakeup"
category = "os_kernel_syscall"
description = "Linux epoll_wait delivers readiness notifications for registered descriptors without silent loss."
discharge_path = "Documented Linux kernel ABI guarantee; cannot be discharged from user-space source alone."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Event-loop liveness requires explicit kernel wakeup and reactor fairness premises."
```

### Anti-Hollowing & Diff Rules (`contracts boundaries diff`)

Any PR modifying `contracts/boundaries.toml` is checked fail-closed by `contracts boundaries diff --base ... --head ...`. The diff fails with exit code `1` if the head registry:

- Drops an existing boundary entry ID.
- Downgrades `boundary_class` from `unverified-tcb` to `specification-premise` or changes `boundary_kind`.
- Removes any `sources` entry, `target_patterns` entry, or `required_assumptions` entry.
- Adds `"proved"` to `allowed_verdicts` or removes `"proved"` from `forbidden_verdicts`.
- Adds weakening keys (`enforced = false`, `weakened = true`, `active = false`, `required = false`, `waived = true` — rejected at parse time by `deny_unknown_fields`).
- Sets `progress_policy.discharged_by_safety = true` or `requires_separate_progress_premises = false`.

---

## Related Documents

- [Frozen `v0.1.0` Schema Inventory](schemas-v0.1.md)
- [Quickstarts (`v0.1.0`)](quickstart.md)
- [Native Rust CLI Reference](cli.md)
- [Verification Coverage Metrics](verification-metrics.md)
- [End-to-End User Flows](user-flows.md)
