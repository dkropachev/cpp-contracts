# Commands, reports and bounded checks

Run `python3 -m cpp_contracts --help` from this checkout, or put the checkout on
`PYTHONPATH`. The unified commands call the inventory, contract, coverage and
verification APIs. Existing component CLIs remain available. No handwritten
verification program is accepted as a substitute for original C++ source.

This is development work for [#13](https://github.com/dkropachev/cpp-contracts/issues/13).
Full acceptance still requires the accepted proof image, successful configured
PR checks, high-level verification regressions, ownership/async support and the
core Seastar suite. The current bounded source checks do not establish those
deliverables. No source-linked proved result is reported by this document.

## Fresh runs and exit codes

Every checking command requires `--output-directory` naming a **new** directory
below the original source checkout's `build/` directory. Choose a different
directory for every attempt. Existing directories are rejected even if their
previous invocation failed. The source checkout's `build` directory must not
redirect through a symlink. Generated JSON is published atomically.

`run.json` records `running`, `completed`, `interrupted` or `tool-error`, the
command, timestamps, original source root and each retained JSON artifact's
SHA256. A killed process leaves an incomplete run. It cannot inherit a previous
run's success. Argument-parser failures occur before a run is created; existing
historical directories remain untouched. An accepted invocation publishes only
into its own new directory.

| Exit | Meaning |
| --- | --- |
| `0` | The requested check passed in the selected inputs. Inventory requires every explicitly selected profile to be inventoried. Verification requires its actual checked result to be proved and each selected profile checked. |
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

## PR completion gate

`check` performs current inventory, original-source contract lint and the
[coverage policy](coverage.md). It reads the persisted annotation baseline from
an immutable ancestor commit using Git, rather than from mutable PR-head bytes.
The caller must select the trusted PR base. In GitHub PR checks, obtain that
exact SHA from the event's `pull_request.base.sha`; never infer it from a PR
body, comment, proposed branch name or head-supplied baseline reset.

```sh
python3 -m cpp_contracts check \
  --source-root /work/seastar \
  --compilation-database /work/seastar/build/dev/compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev \
  --base-revision "$PR_BASE_SHA" \
  --baseline-path contracts/coverage/initial.json \
  --output-directory /work/seastar/build/contracts/pr-check-001
```

`PR_BASE_SHA` must be a complete 40-character commit identity already available
in the source history. Fetch enough fork history to prove ancestry. The baseline
must exist at that commit, have the schema/fingerprint expected by the coverage
module, and identify source/synchronization revisions ancestral to that base.
The policy file's exact blob hash and base revision enter the retained report.
Editing or deleting the head copy does not reset the gate.

The gate rejects missing and stale bindings, newly introduced or changed pending
functions, narrowed visibility and previously examined profiles that disappear.
Unchanged pending entries remain explicit backlog. Completing annotations does
not prove them. Current source, contract, dependency, model/proof bytes, profile
definitions and toolchain identities participate in the coverage fingerprints.
There is no successful-result cache in the unified CLI.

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
[verification](verification/README.md). The initial backend's unsupported records,
cleanup, async or internal callees do not become assumed implementations through
this command. In particular, the example does not promise to prove Seastar's
whole library. `--counterexamples` accepts the backend's JSON mapping from
canonical function IDs to unsigned arguments; a failed proof becomes `violated`
only after the backend has checked the required counterevidence and correspondence.

Each verification run retains actual IR, typed contracts, provenance bindings,
checker logs, generated obligations and fresh checker outputs. A source-contract
AnTT theorem alone is insufficient for a source-linked proved outcome. No old
proof directory or successful report is reused.

```sh
python3 -m cpp_contracts report \
  --run /work/seastar/build/contracts/verification-001
python3 -m cpp_contracts report \
  --run /work/seastar/build/contracts/verification-001 --format json
```

`report` checks the run's JSON artifact digests and structural states. It displays
**historical evidence**, explicitly `recorded-not-revalidated`, with current
source status `not-revalidated` and current proof status `unproved`. It never
reruns extraction or a kernel, authenticates an untrusted report producer, or
certifies current source. Use a new checking invocation for current results.
An unfinished, interrupted or tool-error run remains incomplete; changed/missing
registered artifacts fail report loading.

The JSON report preserves the component artifacts rather than flattening away
meaning. Source revisions/dirty state, exact profiles and toolchain, typed
contracts, source-located diagnostics/obligations, internal dependency states,
trusted components and external assumptions remain in the original artifact
fields. Text output summarizes annotation and proof counts separately, with
explicit profile statuses. Digests establish identities, not semantic proofs.

## Bounded PR regressions and manual full verification

The tooling workflow runs strict source regressions in the pinned base image and
required proof regressions in a separately configured accepted proof image.
`scripts/ci.py` fails when a required test skips, is an expected failure, fails or errors; missing proof
tools are not a successful CI configuration. Source tests exercise real Clang
inventory, contract lint and immutable historical-policy comparisons, including
missing, stale and new/changed pending annotations.

The proof job requires repository variable `CPP_CONTRACTS_PROOF_IMAGE` to name a
published immutable `ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:…` digest.
Its installed lock must exactly match the checked-out lock. That variable must
be configured only after #4's actual bootstrap, stage comparison and smoke
acceptance, and publication of that exact image. A missing image fails the job;
it does not disable the job or satisfy #13 acceptance. No accepted image or
successful hosted run has been established by this draft.

The proof runner sets `CPP_CONTRACTS_TEST_ARTIFACTS` to its fresh
`proof-evidence` directory. The verification tests retain their actual source
inputs, generated obligations and checker receipts there. `tests.json` records
the retained file hashes, excluding fixture Git metadata. Retained files remain
evidence of those particular test invocations; the regression summary does not
promote a source-component assessment to a full proof.

The workflow bounds source execution to 10 minutes and proof execution to 15
minutes, with overall job limits covering setup. It uploads the available run
records for 14 days even when a check fails. Missing setup or interrupted runs
remain visibly incomplete. Local equivalents are:

```sh
python3 scripts/ci.py source --output-directory build/ci/source-local-001
python3 scripts/ci.py proof --output-directory build/ci/proof-local-001
```

These are regression commands, not the full Seastar proof suite. Full verification
runs manually on local compute with explicit actual profile databases, the source
suite inputs and fresh run directories. It dispatches no upstream workflow.
Ownership/exception, async/shard and core Seastar regressions must join the strict
proof suite when #10–#12 deliver them. High-level `verify` success/failure and all
relevant freshness mutations must also run through the actual accepted backend
before this issue is complete. Current source-only tests and standalone AnTT
checks do not discharge those remaining criteria.
