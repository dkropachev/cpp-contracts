# Durable full-profile inventory

`inventory()` remains the ordinary in-memory API. `inventory_durable()` is an
explicit alternative for inventories whose complete TU receipts and merged
function observations exceed the available memory. It runs the same ordered
profile loop, native replay, canonical identity, merge/conflict and finalization
rules over the complete compilation database. It does not combine reduced-DB
reports or infer coverage from partial checkpoints.

```python
from cpp_contracts.inventory.durable import inventory_durable, open_inventory

manifest = inventory_durable(
    '/output/new-inventory', source_root, compilation_database, profiles, lock,
    selected_profiles=['c++23-dev'],
    include_prefixes=('include', 'src'),
    exclude_prefixes=('include/seastar/testing', 'src/testing'),
    parse_excluded_translation_units=True,
)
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

For each full scan of a sealed function or TU array, the reader streams keys,
payloads and checksums through one ordered SQLite cursor. It checks each
position and checksum before decoding a fresh record, then verifies the array
length. Indexed reads still fetch one record. Writable finalization pages
through keys so it can update rows between reads.

Native parsing and per-TU extraction retain their existing resource needs.
Only profile accumulation moves to disk. The original
full record fields remain in storage and in `inventory.json.gz`. A canonical
stream encoder computes the exact ordinary logical profile input fingerprint
without constructing the entire JSON string in memory. It encodes small
string-only objects such as dependency records in one call, preserving sorted
keys and ASCII escapes. Larger objects and nested values still stream in parts.
After final validation, `manifest.json` is the atomic completion marker.
A final archive without that marker is not a completed result.

The manifest binds Python/SQLite versions, every inventory/contracts/coverage implementation module,
exact configuration file bytes, database/archive bytes, complete logical report,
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

Use explicit durable consumers rather than loading a multi-GiB archive:

```python
from cpp_contracts.contracts.durable import scaffold_durable, lint_durable
from cpp_contracts.coverage.durable import bootstrap_durable, check_durable

created = scaffold_durable('/output/new-inventory')
checked = lint_durable('/output/new-inventory')
baseline, created = bootstrap_durable('/output/new-inventory', synchronization)
coverage = check_durable('/output/new-inventory', baseline)
```

For multi-profile configurations with separate per-profile compilation databases,
pass a `{profile_id: inventory_directory}` mapping to `open_inventories()`,
`open_durable()`, `scaffold_durable()`, `lint_durable()`, `bootstrap_durable()`
or `check_durable()`. Each store must examine only its named profile and agree
on source root, revision, toolchain, profile definitions and scope. The combined
view (`CombinedDurableInventory`) keeps every profile's SQLite TU journal on
disk, computes `profile_visibility` and `configuration_reports` identically to
`cpp_contracts.coverage.combine()`, and never loads full `inventory.json.gz`
archives into memory. Unexamined profiles remain explicit and `proof_status`
remains `unproved`.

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

Full report access is explicit:

```python
with open_inventory('/output/new-inventory') as stored:
    # stored.report is an explicit disk-backed logical report, not a generic
    # replacement for json.load. The ordinary APIs continue to accept dicts.
    pass
```

The descriptor's integrity does not authorize changed source bytes or certify
whole-library coverage. Retain the source/target/header/exclusion audit and
unexamined configurations. Retain original failed/interrupted reports under
their actual producer identities. Per-TU checkpoints are partial evidence only;
only one complete finalization establishes a profile input fingerprint.
