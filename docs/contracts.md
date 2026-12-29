# Adjacent typed comment contracts

`contracts-sidecar` (`rust/crates/contracts-sidecar`, invoked via `contracts scaffold` and `contracts lint`) scaffolds and checks adjacent
`<source-filename>.contracts.hpp` files against the original Clang AST.
The sidecar has only symbolic type declarations, function declarations and
comments. It does not include or copy an original implementation.
The C++ compiler ignores contract comments; the linter parses and type-checks
them independently. Passing lint establishes annotation binding and typing,
not the truth of a contract or a proof result.

Use the pinned environment and an [inventory](inventory.md) first:

```sh
contracts scaffold --from-inventory build/inventory.json --format json
contracts lint --strict-hygiene --format json
```

`LIBCLANG_LIBRARY` or `--libclang` selects the matching pinned shared library
when running live parse checks (`contracts check`). All inputs and outputs are
typed Rust data serialized as canonical JSON; no Clang cursor or type outlives
its translation unit.

`canonical_record_identity(clang, type_, source_context)` exposes the same
record identity used by contract typing as `{id, usr, cpp}`. Call it while the
original Clang translation unit is live. It canonicalizes aliases and top-level
cv qualifiers, preserves distinct namespace and template-specialization
identities, and rejects non-record inputs with `SourceError`. The existing
record IDs and sidecar type bindings remain unchanged. Source-type records and
lint `types` entries also expose `usr`, allowing exact joins with source
ownership/lifetime lowering without guessing names or copying an ID algorithm.
This identity join supplies no ownership or invariant proof.

Scaffolding creates absent adjacent files with explicit `status pending` entries;
it preserves an existing sidecar, including handwritten changes. It does not
silently repair stale bindings or promote a contract to ready. Missing entries
in an existing file must be added using a fresh scaffold in a separate checkout
and reviewed. Output reports must be JSON files whose resolved paths remain
under the source root's `build/` directory; an ancestor directory merely named
`build` does not qualify. Links that escape that directory are rejected.
The CLI publishes reports atomically. On failure it removes an earlier generated
report at a validated destination, including when a previously valid input
becomes unreadable. It preserves unrelated source files. Exit 0 means
scaffolding or lint succeeded, 1 means source-linked lint diagnostics, and
2 means an input/tool/output error. A failed inventory cannot be linted as a
passing partial contract set. Declared unexamined profiles remain explicit.

## Source ownership and binding

Each block begins with `//@ target` and a generated `//@ bind` JSON line.
Keep that generated line. It contains the canonical inventory ID, full canonical
signature, qualifiers, template context/parameters, owner, profile fingerprints
and toolchain lock fingerprint. The readable target includes parameter types,
const/ref qualifiers and exception specification. A target without enough
template context is ambiguous. Identity comes from the inventory's public
canonical identity helper, including its constraint and anonymous-context rules.

For a native C++ function, the inventory hashes the compact, sorted JSON
object with keys `usr`, `canonical_type`, `constraints`, `template_constraints`
and `anonymous_contexts`. Each enclosing template contributes its constraint
list, including an empty list. An anonymous context contributes the expansion
location and, if distinct, the spelling location. Only internal or no-linkage
declarations include `internal_source`. Cursor kind is metadata. Regenerate
inventories and any bindings produced by a different key format together.
A mismatched ID cannot be recovered by matching names or locations alone.

The definition owns a redeclared function's single contract. A declaration-only
API owns its declaration contract. Include repetition does not create another
contract. Member stubs have explicit `self`; other arguments retain the owning
declaration's names. Unnamed arguments become `argN`. Parameters named `self`,
`result` or `exception` become `argN_self`, `argN_result` or `argN_exception`
to keep specification symbols distinct. If a generated name collides with an
original parameter, trailing underscores are added until it is unique.
Symbolic forward-declared aliases
represent inaccessible, dependent and unnamed types. The comments retain their
original C++ spelling. A symbolic type can bind an entry and support abstract
equality; unsupported arithmetic and field access on a dependent type produce
an explicit typing diagnostic.

Annotation lines form one group attached to the immediately following generated
declaration. Blank lines are allowed. A continuation line starts with
`//@` and four spaces. Intervening statements, other comments, changed stubs,
function bodies and missing declarations do not detach annotations silently:
the linter rejects the block. When a canonical ID has identical binding, stub
and selector across all observed profiles, a single combined block binds all
observed profiles. When conditional compilation changes a canonical function's
owner file/line/column/offset, ownership (`definition` vs `declaration`),
signature, qualifiers or stub across profiles, `scaffold` emits and `lint`
validates **disjoint profile-scoped blocks**, each placed in its own
`owner["file"] + ".contracts.hpp"` sidecar and carrying its exact profile
subset in `//@ bind`. Across all blocks for a canonical ID, the `profiles`
subsets must be strictly pairwise disjoint (any overlap fails with `duplicate`),
their union must equal the exact set of observed profiles (any missing profile
fails with `missing`), and every profile in a block must match that block's
binding, adjacent file, stub and exact source/dependency/input/toolchain
fingerprints. `//@ pure` permissions apply strictly to the profile subset bound
by that block and never leak across disjoint blocks. Defining-type blocks
(`//@ type`) similarly stay combined when their location matches across
profiles and carry an explicit `"profiles"` list when a record's defining
location differs across profiles.
Full original signatures, source ownership and fingerprints are checked again
when lint runs. The original source is reparsed with the exact inventoried
commands, and parsed dependency bytes must still match the inventory.
The selected driver and loaded libclang files must match the inventory's exact
file receipts before and after revalidation; matching version text alone is
insufficient. Each sidecar profile binding includes the inventory's complete
input fingerprint, including those tool identities and compile contexts.
Source, dependency, macro, compile-option, profile and toolchain changes require
fresh inventory and reviewed bindings. Diagnostics carry sidecar or original
source locations.

Revalidation also checks the native role backend's query/frontend/helper receipts
and replays each TU's exact native role evidence, including separately hashed
driver-only availability dependencies. Missing legacy receipts or changed role
facts require a fresh inventory and reviewed bindings. Existing handwritten
clauses remain unchanged when bindings are refreshed; matching IDs alone do not
authorize a stale binding.

## Annotation language

A completed function states all four boundary clauses explicitly:

```cpp
//@ status ready
//@ requires amount >= 0
//@ ensures result >= old(amount)
//@ throws false
//@ modifies nothing
```

`requires`, `ensures` and `throws` are boolean expressions. `result` is available
only in normal postconditions. `old(expression)` is a single function-entry
snapshot, available in normal and exceptional postconditions; it preserves
the expression's type and emits an unproved value/heap snapshot obligation.
Nested snapshots and snapshots of `result` fail typing. Pointer indexing emits
an unproved bounds/lifetime obligation. `modifies` accepts addressable original
parameters, fields or indexed footprints, or the explicit empty footprint
`nothing`. Each line names one footprint; repeat the line for multiple entries.

Typed exceptional outcomes can name an original record type or a canonical
integer/bool type observed in the original AST:

```cpp
//@ throws project::Error : exception.code != 0
//@ throws unsigned int : exception == 64
```

The `exception` symbol has that original type only within this outcome.
Scalar payloads retain their original Clang width and signedness, including
types recovered directly from throw operands. Use the observed canonical C++
spelling (`unsigned int`, for example); guessed widths, unobserved spellings,
unsupported scalar kinds and unknown or ambiguous exception types fail.
Comparing an integer payload uses the same explicit `to-math` conversion as
other mathematical predicates. Source metadata exposes these exact types in
`scalar_types`; each typed outcome retains `exception_type` on its boolean
predicate AST and binds `exception` with that type. A plain boolean `throws` clause
specifies the exceptional outcome without binding an exception object.
Exceptional guarantees, `noexcept` consistency, frame validity and all other
truth claims remain proof obligations.

Expressions support parameters, explicit `self`, private original fields,
`result`, `old`, `true`/`false`, decimal integer literals, pure models, named AnTT
predicates, `.`, `->`, indexing, parentheses, `!`, unary `+`/`-`, `&&`, `||`,
`==>` (right associative), comparisons, `+`, `-`, `*`, `/`, `%` and `?:`.
Assignments, arbitrary C++ calls, executable snippets and unknown syntax fail.
Logical operators require booleans; no implicit integer-to-boolean conversion
is allowed. Floating-point, overload-driven arithmetic, dependent arithmetic
and implicit mixed-width machine conversions are currently unsupported.

Contract arithmetic defaults to mathematical integers, independently of the
source IR's machine arithmetic. A machine integer used in a mathematical
operation is represented by an explicit `to-math` AST node: the exact integer
value is embedded without machine wraparound. `math(value)` writes that
conversion explicitly. Thus `old(self.get_count()) + (result ? 1 : 0)` has the
mathematical meaning used by the parent epic; it does not silently wrap.
This specification still needs an obligation showing the original machine
implementation meets it, including its no-overflow conditions.

`machine(value + 1)` instead retains the original integer width/signedness and
emits defined-behavior guards. Signed overflow is undefined; unsigned overflow
uses modulo `2^bits`. Integer literals may adopt an existing operand's exact
machine type only when representable. Other mixed types require an explicit
choice of domain and are rejected. Division/remainder always emit nonzero
divisor obligations. These guards are unproved; lint is not a range solver.

## Models, types, loops and ownership

Generated type blocks sit beside the defining type, even when only a function
in another file references it. Add type invariants and ghost resources there:

```cpp
//@ type { ...generated original type identity and location... }
//@ invariant self.count >= 0
//@ ghost owns(self)
//@ model nonempty(self) -> bool = self.count > 0
//@ antt on_owner_shard(self) -> bool
struct record_generated_identity;
```

`model name(symbol, ...) -> bool|integer = expression` defines a typed pure
specification expression. Parameters refer to typed symbols in the enclosing
type/function scope. Definitions can call previously declared models;
they cannot call arbitrary source methods. Type models are visible in member
contracts. `antt name(symbol, ...) -> bool|integer` declares a named AnTT
predicate and an unproved proof obligation; it supplies no trusted axiom.

A source member is callable from specifications only when its own canonical
contract has the explicit argument-free `//@ pure` marker. Calls resolve one
matching original overload and emit the canonical callee dependency and an
unproved `model-correspondence` obligation. Overload selection considers
original declarations before checking whether the
selected declaration is marked pure. A less-preferred pure overload cannot
replace an unmarked original winner. Function `result` receivers also retain
the original reference return category. The marker permits typing a call;
it does not establish purity, contract readiness or correctness. In particular,
an internal pending/unproved getter cannot become a trusted dependency in the
proof backend. `on_owner_shard` can be declared beside its type as a named AnTT
predicate without pretending that a constant model proves shard ownership.

`loop-invariant N : predicate` binds a boolean expression to loop ordinal `N`
in the original function AST and includes that loop's source location. Current
loop predicates use function parameters and reachable fields, not arbitrary
block-local C++ variables. Unknown ordinals fail. `ghost owns(object)` and
`ghost borrowed(object)` introduce typed ownership resources for addressable
objects. Resource transition, separation and lifetime proofs are downstream
obligations; these declarations do not implement an ownership prover.

`//@ proof filename.antt` links an optional adjacent handwritten AnTT file.
The linter requires the file to exist, records its byte hash and leaves it
unproved. It accepts no path traversal. Generated AnTT/Rattle programs and
evidence belong in the build directory, never in the adjacent source sidecar.

## Backend interface and checks

Schema 1 lint output has `kind: contract-lint`, `status`, source-linked
`diagnostics`, `source_root`, explicit `profiles`, `toolchain_fingerprint`,
`contracts` and `types`, including on source/tool revalidation failure.
Unavailable tooling has a `tool-error` diagnostic and CLI exit 2; stale source
has a `stale-inventory` diagnostic and exit 1. Each function has `target_id`,
`profile_id`, `status: pending|ready`,
`source`, `annotation_source`, `source_fingerprint`, `dependency_fingerprint`,
`contract_fingerprint`, `models`, `pure`, optional `proof` with file/hash, and
`predicates` keyed by `requires`, `ensures`, `throws`, `modifies`,
`loop-invariant` and `ghost`. Typed nodes have `op`, `type`, `source` and
operation-specific children/obligations. Types are original-width `integer`,
`bool`, `pointer`, `array`, `record`, `void`, explicitly unsupported `symbolic`,
`mathematical-integer` or `ownership-resource`. Source model calls expose
their canonical dependency ID and `trust: unproved`.

The IR/backend joins functions by canonical ID, profile and current
source/dependency fingerprints. Evidence/cache consumers must also include
the profile input and toolchain fingerprints, contract/model fingerprints,
type invariants and handwritten proof byte hashes. Every obligation and
`proof_status` starts unproved. Annotation state and proof success remain
separate. No Rattle/AnTT proof is claimed by this module.

Source metadata records native Clang top-level const qualification separately
from type spellings in `readonly_types`. The expression parser accepts this
set through its `readonly_types` keyword; direct callers using source-derived
types must supply it and the function's `result_category` for postconditions.
Pure source calls retain reference result categories and
constness, including through snapshots and compatible conditional branches.
Distinct dependent/symbolic types retain their original canonical spelling for
model argument compatibility. Handwritten proof links must resolve within the
same adjacent directory; links to another directory are rejected.

Run the native Rust sidecar and Clang regression suites:

```sh
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-sidecar -p contracts-frontend-cpp
```

Fixtures cover overloads, constrained templates, lambdas, macros, private types
and fields, declaration/definition ownership, pure getters, multiline snapshots
and ternaries, invalid predicates ignored by C++ compilation, missing/detached/
duplicate/ambiguous/stale entries, typed exceptions, arithmetic domains,
type-local models/invariants, named predicates, loop anchors, ghost resources
and six declared profiles. Regression inputs also cover incomplete predicates,
generated-name collisions, qualified pure receivers, const indexed footprints,
new include dependencies, exceptional ternaries, machine conditional literals,
malformed inventory shapes, exact scalar exceptional payloads and CLI source-file preservation.
Actual Seastar sidecars and experiment evidence live
in `dkropachev/seastar`, as required by the repository boundary.
