# Annotation coverage and initial backlog

Coverage consumes the actual Clang inventory and reruns adjacent contract lint.
Every inventoried function/profile pair must have exactly one fresh attached
contract, including explicitly defaulted and deleted functions. Annotation
readiness and proof success are separate: all coverage proof states are
`unproved`, even when every annotation is ready. For the full 6-axis proof
coverage scorecard (Breadth, Depth L0–L4, 3-Tier Progress, Trust/Closure, and
Integrity/Budgets and Specification Adequacy), see [Verification Coverage Metrics](verification-metrics.md).

## Freeze the initial backlog

First synchronize the experiment fork and record the resulting commit, as in
[the baseline record](baselines/seastar.json). Bootstrap verifies that this
record names the upstream synchronization commit and that the source checkout
contains that commit as an ancestor. Only then does it create absent sidecars;
it preserves existing ready annotations and hand edits. Lint must pass before a
baseline can be published. The synchronization record is a reviewed input, not
an independently authenticated remote-history attestation.

```sh
contracts scaffold --from-inventory build/inventory.json
contracts check --trusted-baseline <GIT_SHA>:contracts/coverage/initial-backlog.json
```

Persist the baseline with the library's sidecars. The command creates it
atomically and refuses to overwrite an existing baseline. A policy reset must
be reviewed explicitly; rerunning bootstrap after a failure would excuse the
very changes the gate is intended to detect. A failed bootstrap can leave new
pending sidecar files for inspection, but publishes no baseline. Existing
sidecars are never regenerated automatically when functions are added or
bindings become stale. Review and add the new declaration blocks or refresh
binding metadata while retaining the annotations.

## Check changes

```sh
contracts check \
  --trusted-baseline <GIT_SHA>:contracts/coverage/initial-backlog.json \
  --format json --output build/annotation-coverage
contracts gate --all-profiles --format json
```

Unchanged initial pending functions pass as visible `backlog`. New or changed
pending functions fail with `completion-required`. A ready annotation passes
the completion policy after lint verifies the required clauses and their types.
Source/dependency/profile/toolchain edits first invalidate stale bindings at
lint; updating a binding alone cannot turn a changed pending function into
accepted backlog. Changes to models, type contracts or handwritten proof input
bytes also change the review and proof input fingerprints. Shared type-contract
changes conservatively invalidate every function in their profile.

A scope restriction or removal of a previously inventoried profile fails.
Disappearing baseline identities fail with `function-unexamined`: a reduced
compilation database must not silently erase obligations. Actual deletions and
identity changes need explicit reviewed policy maintenance. New in-scope source
files absent from an inventoried profile fail with `new-unobserved-source`.

Exit code 0 means the annotation policy passed for the inventoried inputs; it
is not a whole-library coverage or proof claim. Code 1 means policy or lint
failure. Code 2 means invalid inputs, environment failure or output failure.
A check removes the old output before processing current inputs, so failed
runs cannot leave an earlier passing report at that path. Output may not alias
an input. Reports are atomically published.

## Whole-library boundary

Reports retain the inventory's exact scope, declared profile definitions and
all profile statuses, including unexamined configurations. They audit actual
in-scope C/C++ source/header files and list `unobserved_source_files` per
profile. This includes headers entirely absent from the compilation database.
Conventional tests, apps, third-party code, generated output and sidecars use
the inventory's own exclusion policy; coverage does not invent exclusions.

An observed file does not establish that all conditional functions in it were
examined. `whole_library_status` is therefore copied from the inventory without
upgrading its claim, even when all observed annotations are ready. Compilation
DB completeness, standalone header visibility, generated dependencies and
configuration-specific definitions need their own explicit evidence. The
initial six standalone extraction profiles do not establish full Seastar build
configurations. Actual Seastar coverage artifacts belong in `dkropachev/seastar`.

## API and schema

Native Rust coverage and gate helpers live in `contracts-sidecar` and
`contracts-gate` (`rust/crates/contracts-gate`), exposed via `contracts backlog`,
`contracts check --trusted-baseline`, and `contracts gate --all-profiles`.

Schema 1 baselines have kind `annotation-baseline`, synchronization provenance,
source revision/dirty state, scope, source files, profiles and function entries.
`baseline_fingerprint` detects accidental mutations; it is not a signature or
an authorization mechanism. Protect the baseline with normal code review.

Coverage reports have kind `annotation-coverage`, `status`, diagnostics,
`whole_library_status`, `annotation_completeness` (`backlog`, `incomplete`,
`complete-in-inventoried-inputs`, or `unknown` on lint failure), `proof_status`
and functions with canonical ID/profile, source, explicit classification,
annotation status, completion (`backlog`, `complete` or `required`), review
status and current review/proof input fingerprints. They do not accept stored
proof success or reuse a past successful result. Backend evidence must match
these fingerprints and independently discharge its obligations.

Run the native Rust coverage and gate tests:

```sh
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-sidecar -p contracts-gate
```
