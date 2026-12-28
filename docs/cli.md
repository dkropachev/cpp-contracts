# Commands, reports and bounded checks

Run `python3 -m cpp_contracts --help` from this checkout, or put the checkout on
`PYTHONPATH`. The unified commands call the inventory, contract, coverage and
verification APIs. Existing component CLIs remain available. No handwritten
verification program is accepted as a substitute for original C++ source.

This is development work for [#13](https://github.com/dkropachev/cpp-contracts/issues/13).
The accepted image has been published and its hosted runtime consumer passed.
The user authorized the existing public image, pinned by manifest digest.
`CPP_CONTRACTS_PROOF_IMAGE` is configured to the verified publication below. Full acceptance still requires successful configured PR checks,
source-linked CLI verification, ownership/async and core Seastar regression integration. The current bounded source checks do not establish those
deliverables. No source-linked proved result is reported by this document.

## Fresh runs and exit codes

Every checking command requires `--output-directory` naming a **new** directory
below the original source checkout's `build/` directory. Choose a different
directory for every attempt. Existing directories are rejected even if their
previous invocation failed. The source checkout's `build` directory must not
redirect through a symlink. Generated JSON is published atomically.

`run.json` records `running`, `completed`, `interrupted` or `tool-error`, the
command, timestamps, original source root and each retained JSON artifact's
SHA256. Completed runs additionally record an atomic `terminal_seal` binding
the command, source root, timestamps, `completed` state and `exit_code`.
A killed or failed process leaves an unsealed incomplete run; it cannot inherit
a previous run's success or be promoted to `completed`. Argument-parser failures
occur before a run is created; existing historical directories remain untouched.
An accepted invocation publishes only into its own new directory.

| Exit | Meaning |
| --- | --- |
| `0` | The requested check passed in the selected inputs. Inventory requires every explicitly selected profile to be inventoried. Ordinary verification requires a proved result and each selected profile checked. With `--suite`, exit 0 instead means the declared suite cases passed; the complete shared report can remain globally incomplete. |
| `1` | A completed check did not meet its gate: missing/stale/incomplete annotations, changed pending work, an unexamined selected profile, unsupported verification, or another non-proved proof outcome. Inspect the retained JSON for the exact distinction. |
| `2` | Argument/input/tool error, unavailable or mismatched tool, malformed evidence, invalid output path, or interrupted run without a completed exit. |
| `130` | A caught keyboard interruption. The new run is marked interrupted. |

`completed` describes an invocation, not a successful proof. Its `exit_code`
still matters. Proof outcomes remain `proved`, `conditional`, `violated`,
`unproved`, `unsupported` and `tool-error`; exit codes do not merge their JSON
meaning. Annotation `pending`/`ready` and coverage backlog are separate fields.

## Inventory and adjacent contracts

For example, with actual paths to an original source checkout and its configured
compilation database:

```sh
python3 -m cpp_contracts inventory \
  --source-root /work/seastar \
  --compilation-database /work/seastar/build/dev/compile_commands.json \
  --profiles environment/profiles.json \
  --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev \
  --output-directory /work/seastar/build/contracts/inventory-001

python3 -m cpp_contracts scaffold \
  --inventory /work/seastar/build/contracts/inventory-001/inventory.json \
  --output-directory /work/seastar/build/contracts/scaffold-001

python3 -m cpp_contracts lint \
  --inventory /work/seastar/build/contracts/inventory-001/inventory.json \
  --output-directory /work/seastar/build/contracts/lint-001
```

Scaffolding creates absent sidecars and preserves existing edits. It does not
approve contracts or complete new entries in an existing sidecar. Lint reparses
the original source, binds canonical identities and checks current annotations;
an old inventory cannot hide source edits. Generated reports include all
declared profiles, with nonselected profiles explicitly unexamined.

Repeat `--profile`, `--include-prefix` and `--exclude-prefix` when needed.
`--libclang` selects the actual library. Generated wrapper translation units
require the explicit `--parse-excluded-translation-units` opt-in; original source
annotation exclusions still apply. See [inventory](inventory.md),
[contracts](contracts.md) and [coverage](coverage.md) for their exact boundaries.

For complete inventories whose full TU evidence exceeds memory, add `--durable`
to `inventory` or `check`. This explicit mode supports both a single
`--compilation-database` (retaining `inventory/` and `durable-inventory.json`)
and repeated `--configuration PROFILE=PATH` pairs (retaining one
`inventory-profile-N/` store and `durable-inventory-profile-N.json` reference
per selected profile without loading all full JSON archives into memory).
It does not expand full archives into JSON objects or drop pending functions.

```sh
python3 -m cpp_contracts inventory \
  --source-root /source --compilation-database /runtime/commands.json \
  --profiles /runtime/profiles.json \
  --toolchain-lock /runtime/environment/toolchain.lock.json \
  --profile c++23-dev --durable \
  --output-directory /source/build/contracts/durable-001

python3 -m cpp_contracts inventory \
  --source-root /source \
  --configuration c++23-dev=/runtime/dev-commands.json \
  --configuration c++23-debug=/runtime/debug-commands.json \
  --profiles /runtime/profiles.json \
  --toolchain-lock /runtime/environment/toolchain.lock.json \
  --profile c++23-dev --profile c++23-debug --durable \
  --output-directory /source/build/contracts/durable-multi-001

python3 -m cpp_contracts lint \
  --inventory-directory /source/build/contracts/durable-001/inventory \
  --output-directory /source/build/contracts/lint-002

python3 -m cpp_contracts lint \
  --configuration-directory c++23-debug=/source/build/contracts/durable-multi-001/inventory-profile-0 \
  --configuration-directory c++23-dev=/source/build/contracts/durable-multi-001/inventory-profile-1 \
  --output-directory /source/build/contracts/lint-multi-002
```

`scaffold` and `lint` accept mutually exclusive `--inventory` JSON,
`--inventory-directory` single durable store, and repeated
`--configuration-directory PROFILE=DIRECTORY` per-profile durable store inputs.
Each durable command validates the complete store(s) once and keeps the reader
open through result publication. Before annotation or coverage work it rechecks
the store(s) and resolves the original command paths again. Annotation consumers
recover types and native evidence from every originally parsed TU.
`check --durable` still extracts current source and runs the installed coverage
policy against the immutable trusted-base baseline. It does not bootstrap a
baseline or accept a historical store as evidence for changed source. These
operations require separate finite compiler, memory and disk budgets; bounded
host tests do not measure full-profile cost.

Durable operations require the store's exact producer implementation and
original source, input and backend paths. A different tooling checkout cannot
silently reuse the store. Annotation readiness remains separate from proof, and
all declared unexamined profiles remain visible. The existing Seastar full-profile
artifact has no accepted annotation baseline or completed consumer policy gate.

Each run records a small `durable-inventory-reference` with exact hashes and
sizes for the four fixed store files. Fresh stores belong to that run; an
explicit earlier input stays an external reference and is not copied. Historical
`report` checks those raw bytes using bounded block reads, rejects missing,
concurrently replaced, corrupt or aliased stores, and displays recorded counts and profiles.
It does not invoke a current producer, decompress the logical archive, revalidate
current source or establish a proof. An external store must remain available at
its recorded path for that historical report to validate.

For different actual compilation databases per profile, use repeated
`--configuration PROFILE=PATH` instead of `--compilation-database`:

```sh
python3 -m cpp_contracts inventory \
  --source-root /work/seastar \
  --configuration c++23-dev=/work/seastar/build/c++23-dev/library-compile_commands.json \
  --configuration c++26-release=/work/seastar/build/c++26-release/library-compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev --profile c++26-release \
  --output-directory /work/seastar/build/contracts/configurations-001
```

Configuration IDs must exactly match the selected profiles. Each database is
parsed only for its named profile. The command retains each complete inventory
and combines them using the coverage module's provenance checks. This example
examines two profiles and leaves four unexamined; it does not establish six-profile
or whole-library coverage.

## PR completion gate (`check` / `coverage-check`)

`check` (also available via the `coverage-check` alias) performs current
inventory, original-source contract lint and the [coverage policy](coverage.md).
It reads the persisted annotation baseline from an immutable ancestor commit
using Git, rather than from mutable PR-head bytes.
The caller must select the trusted PR base. In GitHub PR checks, obtain that
exact SHA from the event's `pull_request.base.sha`; never infer it from a PR
body, comment, proposed branch name or head-supplied baseline reset.

```sh
python3 -m cpp_contracts coverage-check \
  --source-root /work/seastar \
  --compilation-database /work/seastar/build/dev/compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev \
  --base-revision "$PR_BASE_SHA" \
  --baseline-path contracts/coverage/initial.json \
  --output-directory /work/seastar/build/contracts/pr-check-001
```

Coverage reports carry explicit `declared_profiles`, `examined_profiles` and
`unexamined_profiles` lists and keep `annotation_completeness` strictly
separate from `proof_status` (always `unproved`).

`PR_BASE_SHA` must be a complete 40-character commit identity already available
in the source history. Fetch enough fork history to prove ancestry. The baseline
must exist at that commit, have the schema/fingerprint expected by the coverage
module, and identify source/synchronization revisions ancestral to that base.
The policy file's exact blob hash and base revision enter the retained report.
Editing or deleting the head copy does not reset the gate.

After successful inventory, ordinary `check` validates the trusted base and
runs source lint once. Coverage uses that same fresh result. With a valid
base, the command retains `lint.json`, `baseline.json` and `coverage.json`
even when lint fails. If base lookup or validation fails, the command still
runs lint and saves `lint.json`. A lint failure determines the exit code.
If lint passes, the command reports the base error and exits with code 2.

The gate rejects missing and stale bindings, newly introduced or changed pending
functions, narrowed visibility and previously examined profiles that disappear.
Unchanged pending entries remain explicit backlog. Completing annotations does
not prove them. Current source, contract, dependency, model/proof bytes, profile
definitions and toolchain identities participate in the coverage fingerprints.
The annotation completion gate (`check`) and default `verify` mode never reuse a
previous run's success; opt-in incremental verification (`--evidence-store`)
reuses only immutable checked evidence bound to a versioned `proof_input_key`
as described below.

Use `--configuration` pairs when the historical baseline covers distinct actual
profile databases. Retain all previously examined profiles; a single-profile
example cannot silently narrow a six-profile baseline. Seastar-specific baseline,
configuration/header audit and CI invocation belong in `dkropachev/seastar`.

## Verification and historical reports

The verification command invokes the high-level source-linked API; it does not
consume an arbitrary generated Rattle counterpart. Before entering that backend,
it retains a fresh `inventory.json` and `lint.json`. Unsupported or unexamined
selected source and rejected annotations return a completed gate failure with
exit 1; genuine extraction or tool failures return exit 2. The backend then
independently re-extracts and revalidates its actual inputs; its typed contracts
are retained separately as `verified-contracts.json` when it returns:

```sh
python3 -m cpp_contracts verify \
  --source-root /work/seastar \
  --compilation-database /work/seastar/build/dev/compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev \
  --rattle-root /opt/rattle/rattle \
  --antt /usr/local/bin/antt --antt-core /usr/local/bin/antt-core \
  --bazel /usr/local/bin/bazel --timeout 1800 \
  --output-directory /work/seastar/build/contracts/verification-001
```

The actual backend subset and trust boundary are defined in
[verification](verification/README.md). `--strategy` selects only installed
`scalar` (default), `shared`, `lifetime`, `async` or `state-preservation`
integrations. `--strategy shared` routes C++ scalar extraction through the
language-neutral shared verification input and backend pipeline (producing
`shared-input.json` and `shared-verification-report`).
The lifetime integration uses the accepted record-lifetime v4 subset and its
documented assumptions. The async and independent AST-state integrations remain
development snapshots. An
unsupported record, cleanup path, coroutine or internal callee remains explicit
in the actual selected strategy; it cannot become an assumed implementation
through this command. In particular, the example does not promise to prove Seastar's
whole library. `--counterexamples` accepts the backend's JSON mapping from
canonical function IDs to unsigned arguments; a failed proof becomes `violated`
only after the backend has checked the required counterevidence and correspondence.

`--backend dev|o3` selects the concrete compiler preset. `--whole-program`
requires `--backend o3`; fallback requires explicit `--allow-backend-fallback`.
The backend configuration participates in the generated manifest and proof-tool
identity. There are no arbitrary compiler flags or dynamic plugin imports.

`--build-jobs` and `--build-memory-mb` select the installed immutable
`BuildResources` scheduling configuration (defaults 2/12000). The allowed ranges
are 1..256 jobs and 128..1048576 MiB. Nondefault scheduling is bound in tool identity
and checker receipts. These options do not change theorem policy or the pinned
Rattle rule's 12 proof threads.

`--source-components` explicitly selects the shared source-component assessment
instead of the full MIR gate. It always returns a non-proved outcome and exit 1
unless an input/tool error requires exit 2. Checked source/kernel/safety/ownership
or AST component receipts are retained without becoming full proofs. The report
keeps the available per-function outcomes and all actual check statuses.
`--expected-outcomes PATH` supplies an installed non-scalar strategy's explicit
canonical-ID outcome map; `--async-factor-target ID` selects the async strategy's
checked proof factoring. Neither option supplies a verdict or replaces source.
The default remains full verification, including actual Rattle/MIR checking.

Repeat `--selected-definition ID` to include exact canonical supporting source
definitions. This adds supporting definitions without hiding other original
annotation rows. Repeat `--checked-target PROFILE=ID` to select proof work within
the explicitly selected profiles. The backend still validates the whole input
scope; unselected rows remain `unproved` with a selection reason, and partial
full verification remains globally `incomplete` even if every selected target
checks. Ordinary verification returns exit 1 for that partial result. With
`--suite`, the suite case policy controls the exit code; it does not promote the
shared partial report to proved.

For `--strategy lifetime`, repeat `--native-lifecycle-owner ID` and
`--builtin-target ID` to configure the installed `LifetimeEvidence` collector.
The command passes that same instance to the strategy and shared verifier, which
own initial/final collection and validation. IDs must be distinct canonical
`clang:` identities. These options accept no report file or custom collector.
`--loop-bounds PATH` accepts the lifetime strategy's JSON object mapping actual
loop IDs to integers 0..8. The chosen bounds restrict that modeled execution;
they are not an unbounded-loop theorem. Native/builtin collection and loop bounds
are rejected for the other strategy names until those integrations support them.

Each verification run retains actual IR, typed contracts, provenance bindings,
checker logs, generated obligations and fresh checker outputs. A source-contract
AnTT theorem alone is insufficient for a source-linked proved outcome. Without
`--evidence-store`, no old proof directory or successful report is reused.

### Incremental verification, conservative widening, and independent replay

Both `verify` (across all five installed strategies: `scalar`, `shared`,
`lifetime`, `async`, and `state-preservation`) and `verify-rust` accept opt-in
incremental verification flags:

```sh
python3 -m cpp_contracts verify \
  --source-root /work/project \
  --compilation-database /work/project/build/compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev --include-prefix src \
  --strategy async \
  --progress-premise fair-scheduler \
  --rattle-root /opt/rattle/rattle \
  --antt /usr/local/bin/antt --antt-core /usr/local/bin/antt-core \
  --bazel /usr/local/bin/bazel \
  --evidence-store /work/cache/contracts-evidence \
  --previous-index /work/project/build/contracts/verify-001/index.json \
  --max-workers 2 \
  --output-directory /work/project/build/contracts/verify-002
```

- `--evidence-store PATH` selects a separate immutable checked-evidence directory.
  It must not be a symlink and must not overlap `--output-directory` or a Rust
  `--target-dir`. In C++ `verify`, it supports `scalar`, `shared`, `lifetime`,
  `async`, and `state-preservation`, and cannot be combined with `--suite`,
  `--checked-target` or `--selected-definition`.
- `--previous-index PATH` supplies a prior run's `index.json` (`incremental-verification-index`)
  for conservative affected-contract selection across callers and callees. It
  requires `--evidence-store`. Corrupt, symlinked, or missing index files fall
  back conservatively to full scope.
- `--max-workers N` bounds concurrent prover jobs (`1..16`, default `2`).
- `--progress-premise PREMISE` (repeatable, global or `TARGET_ID=PREMISE`)
  records explicit fairness/progress premises bound into `proof_input_key`,
  `theorem_digest`, and `replay-bundle.json`. Progress remains strictly separate
  from safety (`progress.discharged_by_safety: false`); altering any premise
  invalidates affected obligations and transitive callers.

Every incremental run performs fresh source/IR extraction and revalidates
source, contract, dependency, profile/configuration, feature/macro/template
expansion, model/strategy, fairness/progress premise, compiler/frontend,
verifier, and proof-tool identities before and after checking. Whenever a
dependency closure is incomplete (unknown or dangling internal callees, missing
dependency edges, incomplete extraction/closure, or inconsistent previous graph
edges), selection **conservatively widens** to re-verify all potentially
affected targets with explicit `widened_reasons` rather than reusing cached
evidence.

Each evidence entry is strictly keyed by its versioned `proof_input_key`,
`theorem_digest`, `strategy`, `profile_id`, `profile_configuration_fingerprint`,
`assumptions`, `progress_premises`, and integrity digest. Tampered, corrupt,
symlinked, weaker, wrong-scope, cross-profile, cross-configuration,
cross-strategy, or non-passing records fail closed, and simulated or real
kernel failures never reuse prior cached success. Each incremental run retains
`index.json`, `replay-bundle.json` (`verification-replay-bundle`),
`verification.json`, and its strategy inputs (`shared-input.json` for
`scalar`/`shared`/Rust, or `ir.json` and `verified-contracts.json` for
`lifetime`/`async`/`state-preservation`), along with structured cost telemetry
in `verification.json` (`incremental.run_mode`, `incremental.metrics` covering
extraction/selection/proof/total wall time, peak RSS, worker concurrency,
selected and reused obligations, hits/misses, and `widened_reasons`).

#### Independent replay and clean-vs-incremental equivalence (`replay`)

`replay` independently validates a packaged `replay-bundle.json` (or run
directory) in two strictly separated phases—`source_correspondence` and
`model_proof_validity`—and optionally checks clean-vs-incremental verdict
equivalence:

```sh
python3 -m cpp_contracts replay \
  --bundle /work/project/build/contracts/verify-002 \
  --compare-bundle /work/project/build/contracts/verify-clean \
  --evidence-store /work/cache/contracts-evidence \
  --fresh-input /work/project/build/contracts/verify-clean/shared-input.json \
  --expected-strategy shared \
  --expected-proof-scope full \
  --format json
```

- `--bundle PATH` accepts a `replay-bundle.json` file or run directory.
- `--compare-bundle PATH` compares coverage, per-claim verdicts, theorem
  digests, proof input keys, assumptions, fairness/progress premises, and
  counterexamples against a reference clean run.
- `--evidence-store PATH` cross-verifies reused and passing receipts directly
  against the immutable evidence store (failing closed on missing, tampered,
  symlinked, cross-profile, or cross-strategy records).
- `--fresh-input PATH` (optionally paired with `--fresh-contracts PATH` for C++
  IR strategies) checks `source_correspondence` independently against fresh
  extraction without conflating it with `model_proof_validity`.
- `--expected-strategy`, `--expected-proof-scope`, and repeatable
  `--progress-premise` enforce exact strategy, scope, and premise correspondence.

`replay` exits `0` only when integrity, `source_correspondence`,
`model_proof_validity`, whole-driver coverage, and (if requested)
clean-vs-incremental `equivalence` all pass; `1` for validly recorded
incomplete/unproved/conditional runs or equivalence discrepancies; and `2` for
tampered digests, corrupt/missing/cross-configuration evidence, source drift,
or invalid inputs.

#### Complete-coverage CI gate and consolidated reporting (`coverage-gate` / `gate`)

`coverage-gate` (also available via the `gate` alias) enforces complete
functional coverage, independent replay soundness (#186), configuration-matrix
completeness, and boundary-registry compliance (#219) across multi-profile C++
and Rust CI runs, publishing consolidated machine-readable JSON
(`complete-coverage-gate-report`) and human-readable Markdown reports:

```sh
python3 -m cpp_contracts coverage-gate \
  --coverage-manifest build/ci/coverage.json \
  --replay-bundle build/ci/c++23-dev/replay-bundle.json \
  --replay-bundle build/ci/c++26-release/replay-bundle.json \
  --clean-replay-bundle build/ci/clean/c++23-dev/replay-bundle.json \
  --clean-replay-bundle build/ci/clean/c++26-release/replay-bundle.json \
  --profile-matrix environment/profiles.json \
  --boundary-registry contracts/boundaries/impossible-and-trusted.json \
  --boundary-report build/ci/boundary-report.json \
  --evidence-store .cache/contracts-evidence \
  --require-clean-equivalence \
  --require-boundary-registry \
  --write-json build/ci/gate-report.json \
  --write-markdown build/ci/gate-report.md \
  --format text
```

- **Manifest join**: joins (1) an inventory/coverage manifest
  (`annotation-coverage`, `rust-workspace-coverage`, or
  `rust-function-inventory`), (2) one or more `verification-replay-bundle`
  artifacts (verified independently via `verify_replay_bundle` and paired with
  `--clean-replay-bundle` via `compare_clean_and_incremental`), (3) an optional
  `--profile-matrix` (`profile-matrix` JSON or `environment/profiles.json`),
  and (4) an optional/required `--boundary-registry` + `--boundary-report`
  compatible with Seastar's `impossible-and-trusted.json` schema.
- **Strict taxonomy and non-conflation**: proof outcomes (`proved`,
  `conditional`, `violated`, `unproved`, `unsupported`, `tool-error`) are
  strictly separated from annotation readiness (`ready`/`pending`) and from
  conditional progress (`progress.discharged_by_safety: false`).
- **Fail-closed whole-project completeness**: any missing or unexamined
  profile, `pending > 0`, non-empty `unobserved_source_files`, unchecked
  reachable helper or internal callee treated as an axiom, stale/unreplayed
  proof, dirty source tree (unless `--allow-dirty`), unverified
  clean-vs-incremental equivalence, clean-vs-incremental disagreement, or
  dropped/weakened/unconditionally promoted boundary blocks a passing verdict.
  Conditional targets, active assumptions, or cataloged boundaries preserve all
  explicit premises and can never promote the consolidated verdict to
  unconditional `proved` (`unconditional_proved: false`, rejected under
  `--require-unconditional-proved`).
- **Exit codes**:
  - `0`: whole-project complete gate passed (`overall_verdict` is `proved` or
    `conditional` with `report_sha256` integrity digest).
  - `1`: policy, coverage, completeness, proof (`violated`/`unproved`/uncataloged
    `unsupported`), staleness, equivalence, or boundary/progress-separation
    failure.
  - `2`: `tool-error`, tampered integrity digest, corrupt evidence store, or
    invalid/symlinked/missing input path.

### Rust contract verification (`verify-rust`)

`verify-rust` verifies a Rust crate's `#[contract(...)]` annotations through the
pinned nightly `rustc_driver` and shared Rattle/AnTT scalar backend without
requiring Clang or C++ inventory:

```sh
python3 -m cpp_contracts verify-rust \
  --manifest-path /work/crate/Cargo.toml \
  --package my_crate \
  --profile dev \
  --declared-profile rust-dev --declared-profile rust-release \
  --target-dir /work/crate/build/rust-target \
  --driver-binary /work/cpp-contracts/rust/driver/target/debug/cpp-contracts-rustc-driver \
  --toolchain-lock environment/toolchain.lock.json \
  --rattle-root /opt/rattle/rattle \
  --antt /usr/local/bin/antt --antt-core /usr/local/bin/antt-core \
  --bazel /usr/local/bin/bazel \
  --output-directory /work/crate/build/contracts/rust-verify-001
```

Repeat `--feature` (or pass `--no-default-features`) to select crate features,
`--declared-profile` to keep unselected profiles explicitly `unexamined` in the
report, and `--checked-target PROFILE=CANONICAL_ID_OR_QUALIFIED_NAME` to bound
proof work within an extracted profile (cannot be combined with `--evidence-store`).
The verifier resolves names and IDs from the initial compiler extraction and
records the selected pairs in the report. Other functions remain unproved.
The final freshness check runs a separate extraction. Without `--target-dir`,
each extraction uses a fresh Cargo target directory.
`--toolchain` defaults to `nightly-2026-08-20`. Backend, scheduling,
`--source-components`, `--counterexamples` and incremental options
(`--evidence-store`, `--previous-index`, `--max-workers`) follow the same exit
codes and freshness rules as `verify`. See [packaging](packaging.md) and
[downstream CI](downstream-ci.md) for the `cargo-contracts` wrapper and CI lanes.

```sh
python3 -m cpp_contracts report \
  --run /work/seastar/build/contracts/verification-001
python3 -m cpp_contracts report \
  --run /work/seastar/build/contracts/verification-001 --format json
python3 -m cpp_contracts report \
  --run /work/seastar/build/contracts/verification-001 --require-completed --require-success
```

`report` checks the run's JSON artifact digests, atomic `terminal_seal` and
structural states. It displays **historical evidence**, explicitly
`recorded-not-revalidated`, with current source status `not-revalidated` and
current proof status `unproved`. It never reruns extraction or a kernel,
authenticates an untrusted report producer, or certifies current source. Use a
new checking invocation for current results.
Pass `--require-completed` to fail closed (exit 2, no report output) if the run
is `running`, `interrupted` or `tool-error`, or `--require-success` to fail
closed unless the run completed with exit code `0`.
An unfinished, interrupted or tool-error run remains incomplete and omits any
retained partial proof, incremental-index, replay-bundle or Wave 1 assessment artifacts
(`checked-verification`, `source-contract-assessment`, `source-proof-suite`,
`shared-verification-report`, `incremental-verification-index`,
`verification-replay-bundle`, `complete-coverage-gate-report`,
`async-entry-assessment`, `async-suite-assessment`,
`preservation-evidence-summary`, `preservation-to-codegen-bridge`,
`abi-linking-boundary-assessment`) from display; changed/missing registered
artifacts or tampered completion seals fail report loading.
Running manifests cannot carry an exit code, finish timestamp or terminal seal.
Interrupted and tool-error manifests must retain exits 130 and 2 respectively
without a terminal seal; inconsistent state/code records are malformed input and
return exit 2.
The reader supports historical scalar/record IR versions 1/2 and the installed
record-lifetime v4/v5/v6 dialects, as well as `shared-verification-input`,
`shared-verification-report`, `incremental-verification-index`,
`async-entry-assessment`, `async-suite-assessment`,
`preservation-evidence-summary`, `preservation-to-codegen-bridge` and
`abi-linking-boundary-assessment`. Versions
4/5/6 are checked by their installed structural validator, including the exact
semantics identity. Historical versions 1/2 have metadata and identity checks,
not complete validation of every legacy node rule. Unknown versions, missing
function identities and malformed v4/v5/v6 IR return exit 2.
These checks do not establish source correspondence or authenticate the historical
producer.

The JSON report (`summarize`) and unified combiner (`combine_reports`) preserve
component provenance rather than flattening away meaning: `source_revision`,
`source_dirty`, `profile`, `declared_profiles`, `examined_profiles`,
`unexamined_profiles`, `trusted_assumptions` (`trusted_components` and
`external_assumptions`), `obligation_locations`, `dependency_status`, and
optional `async_assessment`, `preservation_summary`, `codegen_bridge` and
`abi_boundaries`. Annotation readiness (`pending`/`ready`) and coverage
(`proof_status: "unproved"`) never promote to `proved`, and safety verification
never discharges progress (`progress.discharged_by_safety: false`). Text output
shows separate annotation/proof counts and explicit profile statuses,
coverage/baseline summaries, incremental cache/metrics counts when present,
then each target's source/revision, outcome, assumptions, dependency closure,
check statuses and generated obligation paths. The JSON preserves the complete
underlying artifacts. The report shows a dependency closure only when exactly
one IR function or shared-input unit matches the profile and target IDs and its
source, dependency and IR fingerprints match the proof binding. Shared units
also require a matching unit fingerprint. Missing, ambiguous or stale evidence
is labelled `not-recorded`. Digests establish identities, not semantic proofs.

## Bounded PR regressions and manual full verification

### Source proof suites

Add `--suite PATH` to `verify` to use the installed `Case`, `Suite` and
`run_suite` API. The JSON plan contains `name`, `required_areas`, `cases` and
optional `progress_premises` and `require_negative_per_area`. Each case contains
`name`, canonical `target_id`, selected `profile_id`, `areas`, optional
`expected_outcome` (`proved`, `conditional` or `violated`) and optional
`external_assumptions`. JSON arrays become the API's immutable tuples. Unknown
fields, imported reports and `--source-components` are rejected before
extraction.

The suite needs a positive case for every declared area and at least one
negative case (or a negative case per area when `require_negative_per_area` is
true). Conditional cases require explicit assumptions. Negatives require source
or kernel refusal, checked concrete counterevidence (with arguments, AnTT
elaboration, and both-kernel receipts), MIR correspondence, and a checked
backend verdict action graph; timeout, tool-error, dirty-tree, unsupported or
unproved results cannot satisfy a negative case. Area labels do not prove that
cases implement the intended semantics. The actual source, contracts and checked
obligations must establish those claims.

The command calls `run_suite` once. The suite calls the shared full verifier once
with the same installed strategy, source evidence and selection options.
`suite/suite.json`, `suite/report.json` and the entire `suite/verification/` tree
remain in the fresh run. Root JSON artifacts retain the plan, suite result,
complete shared verification, IR and typed contracts for `report`.

Exit 0 means the declared suite cases passed their policy. The shared proof
report can still be globally incomplete, and pending annotations, unselected
rows and unexamined profiles remain explicit. Progress always remains unproved,
with its declared premises. Exit 1 means incomplete suite cases; genuine tool
errors return 2. Interrupted runs omit partial suite proof results from display.
The suite API integration is not evidence that the Seastar core suite has passed.

The C++ tooling workflow (`.github/workflows/contract-checks.yml`) runs strict
source regressions in the pinned base image and required proof regressions in a
separately configured accepted proof image, while `.github/workflows/rust-checks.yml`
runs the separate Rust stable/nightly/bounded-proof lane without Clang (shared
changes trigger both; see [downstream CI](downstream-ci.md)).
Pushing a new commit to a pull request cancels its previous automatic tooling
run. Explicit reruns, pushes to main and manual proof runs remain independent.
`scripts/ci.py` fails when a required test skips, is an expected failure, fails or errors; missing proof
tools are not a successful CI configuration. Source tests exercise real Clang
inventory, contract lint and immutable historical-policy comparisons, including
missing, stale and new/changed pending annotations.

The proof job requires repository variable `CPP_CONTRACTS_PROOF_IMAGE` to name a
published immutable `ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:…` digest.
Its installed lock must exactly match the checked-out lock. That variable must
be configured only after #4's actual bootstrap, stage comparison and smoke
acceptance, and publication of that exact image. A missing image fails the job;
it does not disable the job or satisfy #13 acceptance. Publication, the distinct
hosted runtime consumer and the bounded hosted proof selection have succeeded
for the accepted image at the historical source revision described below.
The user selected the existing public publication at
`ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`.
The workflow requires that exact manifest and accepted config
`sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d`.
Its public pull requires no registry login or package-access grant.

The proof runner sets `CPP_CONTRACTS_TEST_ARTIFACTS` to a fresh evidence directory.
The bounded `proof` selection names sixteen required tests. Hosted CI runs them in
five jobs using the same proof runner. `cli-positive` checks successful CLI
verification, source components and freshness. It also checks the instantiated
cleanup fixture with caller-owned receivers, four cleanup paths, a double
cleanup witness and rejection of an incorrect outcome. The accounting fixture
checks both branches for every 64-bit count, including unsigned wrap and
the release of the receiver and its scalar fields. These are source
component checks with no MIR verdict for cleanup. The same job checks the
direct getter and its frame equation with both kernels, then changes the
selected field and requires rejection at the value theorem. The separate `closed-calls` job
builds the three-crate program, retains the verdict's MIR and proof inputs,
and checks separately compiled baseline declarations.
`cli-violation` checks a wrong
contract and its counterexample. It also runs the pilot's scalar source and
AST component checks, including the incorrect contract, stale inputs and
relabelled reports. `source-freshness` checks a source change while
the exact owned Bazel build invocation is held and checks missing-tool classification.
The `codegen` job runs a nonempty scalar entry through both dev and whole-program O3,
compares the source and MIR layers, and rechecks artifact identities.
Both presets run in sequence inside the same 12 GiB container.

On four CPUs, `codegen`, `cli-positive`, `cli-violation`, `source-freshness`
and `tool-freshness` allow two concurrent Bazel actions within an 8192 MB
scheduling budget. The core and std library theorems each reserve 10665 MB
and run alone. Smaller runners and the `closed-calls`, `bounded` and
`preservation-exceptional` selections keep one Bazel job.

The `proof-regressions` job requires success from all five jobs. The race uses
a PID file descriptor to hold that build parent across the mutation; it does
not attest that a Rattle or kernel child is live. This entails six fresh MIR traversals
(two CLI invocations, the build race, the three-crate program and two scalar presets), source-component checks, original-source
invalidation and explicit unexamined profiles. Tests cannot skip or become
expected failures. `tests.json` records exact selected IDs, hashes, failures and
the full test files deferred by this bounded selection. Each hosted job uploads
its own artifact with the selection name. This selection does not
certify the complete scalar, lifetime, async or preservation matrix.

Actual original inputs, generated obligations, command/log receipts and regular
checked executable/theorem/verdict copies are staged under `retained/` with
SHA256s. Git metadata, symlinks and private `bazel-*` output/cache trees are
excluded from the hosted artifact; original local evidence remains on disk.
The regression summary does not promote a source-component assessment to a full
proof. A failed or interrupted run remains incomplete or failed.

The source workflow limits execution to30minutes with a40-minute job limit,
based on the measured121-test local run of860.394seconds plus room for a cold
image pull and slower hosted compute. It retains every source test.

The Linux CLI proof regression uses an isolated child subreaper for its3900-second
invocation deadline. On timeout or interruption, it kills and reaps its owned CLI
and checker descendants, including separate sessions, with a10-second cleanup
limit. Unresolved cleanup fails the regression. This is test-process ownership;
it does not establish checker correctness or a proof result.
Proof execution is bounded to
90minutes with a95-minute controller limit, a120-minute job limit, a20-minute image-pull limit and time for retention. These
bounds allow multiple cold traversals; actual local/hosted costs must still be
recorded. The workflow uploads manifests, test summaries and staged proof evidence
for14days even after a failure. Missing setup remains visibly incomplete. The
image guard rejects an absent or non-immutable repository variable before any
proof image pull. The user authorized this existing public digest; no visibility or token-scope
change is performed by this code. The configured variable alone does not prove
that a source-linked CI run passed.

The first local bounded run failed: two cold MIR core builds were killed by
the exact8 GiB container's memory cgroup. Its failed receipts remain retained;
the CLI negative-contract assertions were not reached. The follow-up configuration
uses2 CPUs,12 GiB with no additional swap, one Bazel job and12000 MiB scheduling
memory. Its actual local bounded run passed all three selected tests in3447.552
seconds at clean `a90f4ce6fd29a663e37e446dc79337641971ba25`, with no skips,
expected failures or errors. The positive CLI check retained source/kernel/MIR
receipts; the wrong contract retained checked counterevidence and MIR; the
source-race check rejected a global report after the source changed. Its old
watcher observed analysis-start text; it did not establish process liveness
across the mutation. Source-component mode remained unproved. The688 monitor samples
recorded no OOM kills and owned cleanup completed. Memory peak reached the12 GiB
limit, so this observation does not guarantee future capacity. This bounded
result does not establish the complete manual matrix.

Hosted run50682642113 subsequently passed121 source tests in828.539seconds and
the three bounded proof methods in2504.068seconds without skips or expected
failures. It executed GitHub's merge commit
`040ee93414a396b96cf2ceff3a708b7652125fee`, whose tree exactly equalled branch
head `956b99aeca15dd79e29875f311938f9db0dbfe09`. Both downloaded artifact hashes,
299 registered proof files,173 unchanged tracked files and owned cleanup were
verified. The old source-race timing qualification applies to this run too;
tool-race was not selected. These historical receipts precede the accepted
verification update and renamed PIDFD-based race, so they are not a current
run of that updated implementation. Memory peak reached12 GiB with no observed
OOM kill. Final candidate checks remain necessary after dependency integration.
Before pulling an image, the host guard requires13 GiB available memory,
2 effective CPUs and50 GiB free on Docker's actual storage filesystem.
The proof container uses up to four of the host's effective CPUs and checks its
own CPU quota and 12 GiB memory limit.
The50 GiB minimum covers the local bounded run's three cold MIR targets at
approximately9 GB each, the13.94 GB image, approximately4.33 GB compressed
layers and a margin. The controller checks it again at launch. It does not guarantee
future fit. The standard public
runner's documented14 GB storage baseline alone is insufficient. An actual
insufficient runner fails visibly; this workflow does not purchase larger compute.
The controller records exact-container memory/current/peak/events every5seconds,
terminal state, frozen tracked inputs and bounded ownership-checked cleanup.

Local equivalents inside the accepted environment are:

```sh
python3 scripts/ci.py source --output-directory build/ci/source-local-001
python3 scripts/run_proof_ci.py --output-directory build/ci/proof-local-002 \
  --control-directory build/ci/proof-local-002-control
# Inside an accepted container with explicit >=12 GiB memory and >=2 CPUs:
CPP_CONTRACTS_TEST_BUILD_JOBS=1 CPP_CONTRACTS_TEST_BUILD_MEMORY_MB=12000 \
python3 scripts/ci.py full --output-directory build/ci/full-local-001
```

`full` runs the entire verification (including both renamed Bazel-build source
and tool races and `CheckerHandshakeTests`), scheduling/selection/evidence,
native capture/query/role/supporting-definition, CLI proof, lifetime/adapter/loop,
async/shard/component, and independent AST-preservation regression files in the
current checkout. It retains the same real evidence and rejects required skips,
expected failures and errors. Each test class receives a distinct retained
directory for its entire setup, test, teardown and class-cleanup lifecycle.
Run it manually on local compute with an outer
resource/deadline supervisor suitable for the whole matrix; it dispatches no
upstream workflow. An installed snapshot whose full corpus fails remains
incomplete, even if its bounded subset passes. Core Seastar #12 integration and
the actual fork policy invocation remain required; current local fixtures and
component APIs do not discharge those deliverables. Manual original-source
`verify` can additionally use the actual selected profile database and fresh
run directories shown above.
