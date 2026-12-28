# Durable full-profile inventory

`inventory()` remains the ordinary in-memory API. `inventory_durable()` is an
explicit alternative for inventories whose complete TU receipts and merged
function observations exceed the available memory. It runs the same ordered
profile loop, native replay, canonical identity, merge/conflict and finalization
rules over the complete compilation database. It does not combine reduced-DB
reports or infer coverage from partial checkpoints.

```sh
contracts inventory --profile c++23-dev --durable \
  --compilation-database build/dev/compile_commands.json \
  --output /output/new-inventory --format json
```

The output directory must be new. There is no overwrite, recovery or resume API.
An interrupted run retains an explicitly incomplete journal and cannot be opened
as a completed inventory. A semantically unsupported full run retains its failed
report; annotation consumers reject failed profiles, as the ordinary APIs do.

Storage uses SQLite for canonical entries, the defaulted-declaration collision
index, dependencies, complete ordered TU evidence and final functions. Completed
TU writes commit together. Once a profile is finalized, its function rows move
from the canonical ID index into the ordered function array. Each row keeps its
payload and checksum until the profile visibility update.

Native parsing and per-TU extraction retain their existing resource needs.
Only profile accumulation moves to disk. The original
full record fields remain in storage and in `inventory.json.gz`. A canonical
stream encoder computes the exact ordinary logical profile input fingerprint
without constructing the entire JSON string in memory. It encodes small
string-only objects such as dependency records in one call, preserving sorted
keys and ASCII escapes. Larger objects and nested values still stream in parts.
After final validation, `manifest.json` is the atomic completion marker.
A final archive without that marker is not a completed result.

The manifest binds the native Rust `contracts-frontend-cpp` crate version,
exact configuration file bytes, chunk/archive bytes, complete logical report,
profile inputs and journal counts. Readers reject symlinks, nonregular or aliased
artifact files, unexpected journal paths, corruption, missing/reordered records,
incomplete profiles, stale installed implementations and concurrent artifact
changes. Hashes detect changes; they are not signatures or independent source
attestation. Guarded current-source/native replay remains required.

When opening an inventoried profile, the reader checks the order of disk-backed
function IDs while hashing the logical report. It validates each command while
recomputing the profile input fingerprint. CLI dispatch rechecks command paths
against the live filesystem, including paths for excluded translation units.

## Annotation and backlog access

Use the native Rust CLI durable consumers rather than loading a multi-GiB archive:

```sh
contracts inventory --all-profiles --durable --output /output/new-inventory --format json
contracts scaffold --from-inventory /output/new-inventory/manifest.json
contracts lint --strict-hygiene --format json
contracts gate --all-profiles --format json
```

For multi-profile configurations with separate per-profile compilation databases,
`contracts inventory --all-profiles --durable` keeps per-TU compressed chunks on
disk, computes `profile_visibility` and `configuration_reports` identically to
`contracts-gate`, and never loads full multi-GiB archives into memory.
Unexamined profiles remain explicit and `proof_status` remains `unproved`.

Each consumer first validates the complete unprojected database/archive and full
profile fingerprints. Its explicit working index retains all function fields
used by binding, stub generation, original type recovery, predicate checking and
backlog policy. Only arrays unused by those consumers are absent from the
in-memory index: dependencies, declarations, references, translation_units,
type_observations and macro_provenance. Their full values remain in the sealed
store/archive. Complete TU records, including native evidence, are read one at a
time. No source/receipt validation is skipped.

`source_types` reparses every originally parsed TU with its exact arguments and
compares full original/native evidence. Excluded commands and unexamined profiles
retain their statuses and are not reparsed. Scaffold and lint each perform this
expensive replay. Bootstrap calls both, so it performs two full-profile replays;
an unchanged coverage check performs another. Plan finite deadlines and disk
budgets for these stages separately. They are not cheap file reads. Typed
metadata, sidecar blocks and resulting compact lint/baseline reports remain in
memory and must also be included in the resource estimate. The durable path
provides no universal memory bound for arbitrarily large individual functions,
records, translation units or annotations.

Missing/stale bindings, new or changed pending annotations, defaulted/deleted
classification, source/model/toolchain invalidation and unexamined configuration
reporting retain the ordinary policy. Ready annotations remain unproved.

## Evidence and limits

Full report access is explicit via the Rust `contracts_frontend_cpp::durable`
reader or `contracts report`:

```sh
contracts report --run /output/new-inventory --format json
```

The descriptor's integrity does not authorize changed source bytes or certify
whole-library coverage. Retain the source/target/header/exclusion audit and
unexamined configurations. Retain original failed/interrupted reports under
their actual producer identities. Per-TU checkpoints are partial evidence only;
only one complete finalization establishes a profile input fingerprint.
