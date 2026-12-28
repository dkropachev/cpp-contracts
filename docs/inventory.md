# Clang source inventory

The inventory command reads actual C++ translation units through the pinned
libclang C API. It produces function identities, source locations, declarations,
profile visibility and invalidation inputs. It does not check contracts or prove
any property of the program.

Use the environment from [environment/README.md](../environment/README.md).
No third-party Python module is required. `libclang.so` and the matching
`clang++` driver must match `environment/toolchain.lock.json`; set
`LIBCLANG_LIBRARY` and, if needed, `CLANGXX` to their paths.

## Run

Supply a standard `compile_commands.json` with unwrapped compiler commands.
Both `arguments` arrays and shell-quoted `command` strings are accepted; shell
commands are parsed as data and never executed. Relative paths are resolved
against each command's `directory`. Output, dependency-file and existing dialect
flags are removed; the declared profile's dialect, target, CPU and mode flags
are appended. This lets dev/debug profiles remove `NDEBUG` and release profiles
define it even if the original build used another mode.

For a CMake header probe, set `"preserve_compilation_flags": true` in a
separate profile manifest. Declare one dialect and one mode, for example
`"dialects": ["gnu++23"]` and `"modes": {"dev": ["-O2"]}`. The dialect,
explicit target and CPU must each appear exactly once and match the manifest.
Three mode shapes are supported.

* A single optimization level from `-O0` to `-O3` checks just the optimization
  level and disallows sanitizers. CMake controls debug info and macros.
* For sanitized Debug use `["-g", "-fsanitize=address", "-fsanitize=undefined", "-fsanitize=vptr"]`.
  Clang's default optimization remains implicit.
* For RelWithDebInfo use `["-O2", "-g", "-DNDEBUG"]`.

The two full modes check the ordered optimization, `-g`, sanitizer and
`NDEBUG` flags, including absence where omitted. Other permitted arguments
can appear between them. No `-UNDEBUG` or other smoke override is appended.

This opt-in path accepts the pinned absolute `clang++` driver, a limited set
of CMake flags, optional trailing `-o output`, and a final `-c source`.
It keeps the flag order and original working directory. Libclang receives
the selected resource directory, working directory and C++ input language
explicitly. Unsupported shapes fail closed. Ordinary and disk-backed
inventories replay the same argument selection. The new profile and
implementation affect fingerprints. Review generated binding updates
before reusing any contract assessment.

```sh
python3 -m cpp_contracts.inventory \
  --source-root /source \
  --compilation-database /source/build/compile_commands.json \
  --profiles environment/profiles.json \
  --toolchain-lock environment/toolchain.lock.json \
  --include-prefix include --include-prefix src \
  --parse-excluded-translation-units \
  --output build/inventory.json
```

Run from this checkout, or put it on `PYTHONPATH`. An optional repeated
`--profile c++23-dev` selects profiles; all other declared profiles remain
explicitly `unexamined`. Additional generated/vendor locations can be excluded
with repeated root-relative `--exclude-prefix` arguments.
`--parse-excluded-translation-units` explicitly permits generated/test wrapper
translation units, such as CMake header-check probes, to expose their included
library headers. Functions in excluded paths still never require annotations.
Without this option, excluded wrapper translation units remain unexamined.

Exit code 0 means selected profiles were inventoried or explicitly unexamined;
it is not a whole-library coverage claim. Code 1 means a selected profile is
`unsupported` or has a `tool-error`, with diagnostics in the JSON. Code 2 means
input/environment/output handling failed. After argument parsing and input/output
path validation, an inventory failure removes the old report at the requested
output path. Completed reports are published atomically.
The output path must differ from the input JSON paths.

## Schema 1

The report has `kind: source-inventory`, `source_revision`, `source_dirty`,
`toolchain`, `profile_definitions`, `scope` and one result per declared profile.
Revision and dirty status are `null` when Git cannot determine them. Byte
fingerprints describe the actual parsed inputs even if the worktree is dirty or
changes after parsing. The revision alone does not identify those bytes.

`toolchain.driver_executable` contains the selected driver's resolved executable
`path` and `sha256`. The public `driver_identity(compiler=None)` helper resolves
the supplied driver or `CLANGXX`/default PATH selection and computes this receipt
without caching its bytes. Version and resource-directory queries use that exact
resolved executable; the resource cache also includes its byte hash. This is
the driver selected for inventory queries and subsequent explicit replay, not
evidence that compilation-database commands were executed.
`toolchain.libclang_library` identifies the on-disk file supplying the actual
bound Clang version symbol through `dladdr`; `Clang.library_identity()` exposes
the same receipt. An unavailable identity is explicit as
`{"status": "unresolved", "reason": ...}` and cannot support exact-library replay.

Both file receipts are checked before and after extraction. They cover the
observed executable/DSO files, not an immutable execution snapshot, interpreter,
dynamic runtime dependency closure, plugins or complete filesystem probe set.
The pinned environment remains a separate trust input. Profile
`input_fingerprint` includes these toolchain receipts; canonical function IDs
and source/dependency-file fingerprints keep their existing meanings. Consumers
that require tool identity must join the report's toolchain receipt to the
function and TU context. Historical reports without receipts remain historical
evidence; exact-driver/library replay needs a fresh inventory and cannot infer
those bytes from a matching version string.

`toolchain.native_role_backend` additionally identifies the pinned `clang-query`
binary, its resolved frontend/runtime library files, the exact query and diagnostic
serialization commands, and every installed inventory Python module. These bytes
are checked before and after role capture and enter each profile input fingerprint.
Moving replay logic into a helper therefore does not hide it from invalidation.
The native diagnostic format is restricted to Clang 22.1.8 and bounded in time and
output size. Unexpected, truncated, unresolved or ambiguous evidence fails the
profile; it cannot supply an empty successful constraint key.
Native command failures identify their capture phase, configured execution
budget and executable. A timeout remains a failed profile; it does not establish
source coverage or successful role extraction.
Repeated physical source anchors are retained in the native facts. An owner
actually needed for a callable identity must have an unambiguous role join;
unrelated external declarations do not establish a global location-uniqueness rule.

Every parsed TU records a verified `native_roles` receipt, including wrappers
with no functions or role-sensitive declarations. Receipts bind exact original arguments, parsed dependency buffers,
preprocessing branches/macro expansions, verified file aliases and native
owner/root/part facts. Source traversal plus a lambda-source supplement exclude
implicit template instances. The role transport supplies no callable IDs.

Native driver dependency emission also records successful availability probes,
such as `__has_include`, that libclang did not parse. These are labelled
`driver_only_dependencies`, separately from the TU's parsed `dependencies`. Their
paths and bytes are frozen and hashed, and enter observing functions' dependency
fingerprints. Discovery freezes original parsed bytes and runs Clang with
`-M` to collect dependency paths, including system headers. This preprocessing
pass suppresses warnings. The original parse, frozen replay and native query
still check diagnostics. Acceptance uses a new VFS with `fallthrough: false`,
requires identical original/replayed parsed buffers and preprocessing, and
runs the full `-fsyntax-only -MD` driver pass. Its dependency closure must
match the frozen parsed and driver-only files exactly.
Directory aliases create only individual frozen-file entries; they never
redirect a virtual directory into the live filesystem.

Driver-only dependencies cannot authorize semantic reads whose original bytes
libclang did not expose. A native raw-lexer guard rejects `#embed`, including
empty embedded files, macro-expanded filenames and inactive directives. It uses
CINDEX lexer candidates from the original buffers and bounded native raw-token
`StartOfLine` evidence. It avoids tokenization only for ASCII buffers that
cannot spell the identifier. Possible line splices inside the identifier,
trigraph backslashes, universal escapes, NUL bytes and non-ASCII bytes all
retain native tokenization. No embedded paths are inferred from source text.
Ordinary macro stringification remains supported when its hash has a unique
non-directive native record. Clean `#` and `%:` introducers are supported by the
guard; cleaned or ambiguous introducer evidence fails explicitly. Inactive embed
directives remain unsupported because repeated includes can have different
active branches at the same physical offset. The guard format/flags and its
implementation bytes enter the backend receipt and profile fingerprints.

A profile result has `id`, `status`, `reason`, `translation_units`, `excluded`
counts and `functions`. Status is `inventoried`, `unexamined`, `unsupported` or
`tool-error`. A rejected or failed translation unit prevents publication of a
partial function list for that profile. Modules, PCH, response files and compiler
launcher wrappers require an expanded compilation database and are reported
unsupported. Clang diagnostics retain severity and original source locations.

Function records contain:

Conversion operators use libclang's `CXXConversion` cursor kind; conversion
function templates use `FunctionTemplate`. Both use the shared function cursor
traversal and canonical identity scheme, including references to instantiated
conversion templates.

| Field | Meaning |
| --- | --- |
| `id`, `usr` | Canonical identity and Clang's underlying USR. |
| `qualified_name`, `display_name` | Names and overload display text. Names alone are not identities. |
| `signature`, `canonical_signature`, `result_type`, `parameters` | Full function type, canonical type and parameter names/types. |
| `template_parameters`, `template_context`, `contexts`, `qualifiers`, `access` | Template declarations, enclosing types/namespaces, const/static/ref and exception-specification classification. |
| `classification` | `definition`, `declaration-only`, `defaulted` or `deleted`. |
| `declarations`, `owner`, `ownership` | Original spelling/expansion locations and ranges; a definition owns the contract when present, otherwise its declaration does. |
| `macro_provenance` | Macro expansion and definition locations for generated function declarations. |
| `references` | Referenced function identities and call/reference locations; `external` marks symbols outside the annotation scope. This is not permission to assume their contracts. |
| `translation_units` | Observing compile-command contexts, retaining distinct flags for the same source file. |
| `implicit_defaulted_exception`, `type_observations` | Whether an implicit defaulted exception specification was normalized to its unevaluated source declaration; observed types, exception values and unnormalized qualified/display names for each observing TU context. |
| `source_fingerprint`, `dependency_fingerprint` | Conservative source and transitive-input hashes. |
| `profile_visibility` | Visible/absent for inventoried profiles; otherwise the profile's explicit status. |

For each function declaration, the inventory resolves each distinct filename
once across the expansion location, spelling location and both range endpoints.
Each location retains its own line, column and byte offset. Scope checks and
subsequent declarations resolve their paths independently.

Exception-specification values follow Clang's `CXCursor_ExceptionSpecificationKind`:
0 none, 1 dynamic-empty, 2 dynamic, 3 MS-any, 4 basic `noexcept`, 5 computed
`noexcept`, 6 unevaluated, 7 uninstantiated, 8 unparsed and 9 no-throw; -1 means
the cursor has no applicable function exception specification. Clang may lazily
evaluate a defaulted function's implicit exception specification when used.
For directly spelled `= default` declarations without an explicit exception
specification or overlapping macro expansion, the source signature omits that
inferred suffix and the source exception classification remains 6. Raw evaluated
signatures and classifications remain in `type_observations`, with their TU
contexts. Contradictory evaluated results reject the profile. Explicit and
macro-obscured exception specifications retain strict type/qualifier checks;
different types for the same defaulted source declaration reject the profile.
`source_function_type(clang, cursor, source)` exposes these normalized source
spellings to downstream AST consumers; native types retain their evaluated state.

Identities combine canonical Clang USRs with canonical types and associated
constraint records. Records retain native expression kinds, canonical types,
bound declaration roles, operators and literal tokens, plus concept identities
and type-constraint arguments. When CINDEX flattens a requires-expression and
omits dependent member names, its expanded semantic declaration supplies the
requirement body; only that compiler-rendered text is tokenized. Bound names
come from the AST and member selectors retain their member names. The same key
representation applies to directly spelled and macro-generated declarations.
Source-anchored compilation warnings must match the original
CAPI parse in order, location and message. The closed native driver and query
must produce identical warning and note records after resolving only captured
VFS file aliases. Those records enter each TU receipt. Errors, unknown output,
unfrozen paths and changed or missing diagnostics remain unsupported.

`capture_query(clang, tu, source, *, queries, transport_id, timeout=120,
max_bytes=134217728, expected=None)` is the public transaction for additional
native matcher transports. `queries` must be a bounded immutable tuple of single
commands: the existing traversal/output settings and balanced `match` commands.
Clang interprets matcher semantics. Command files, control characters and other
commands are rejected. A versioned transport identifier and the actual calling
module's file identity bind the static producer. The result contains
`raw_output` bytes and a schema 1 `native-query-transaction` receipt. The receipt
binds the exact commands, framing format, original TU arguments and working
directory, parsed and driver-only bytes, preprocessing, diagnostics, native
tools and output digest. The same closed transaction supplies associated roles;
there is no second replay policy for a custom matcher.

An optional `expected` previous result must retain its raw bytes and complete
receipt. Their digest and receipt fingerprint must agree. Every deterministic
input field must match the fresh transaction. A native dump's temporary pointer
addresses can change between processes, so fresh raw bytes have their own
digest. Consumers must validate their typed records, original source context
and unique canonical joins; a query-local pointer is never a persistent callable
identity. Generic framing checks do not assign endpoint semantics. A selected
constructor or owning-record destructor observation alone proves no cleanup
schedule. Existing associated-role receipts keep exact normalized-role and
historical replay checks; changed producer receipts require fresh inventory.

Associated roles come from native AST ownership, not from the presence of a
direct CINDEX expression: return-type `decltype`, default arguments, `noexcept`,
conditional `explicit` and constructor initializers are excluded. Native Expr
and TypeLoc ownership also recovers constraints CINDEX flattened into reference
children. Reference candidates retain native canonical USRs and bound argument
order; missing, ambiguous or uncovered roots fail explicitly. Already represented
expressions and opaque RequiresExpr records keep their existing key form.
Clang's USRs alone collide for some
dependent member-pointer overloads and omit associated constraints. Anonymous contexts
also need a root-relative source anchor because distinct lambdas can have the
same USR. Internal-linkage functions include their relative source path. Named
overloads survive body edits and checkout relocation; moving an anonymous
function's source anchor can change its identity. Implicit template-call
specializations resolve to their source template using native declaration
provenance and matching expansion/spelling locations. Explicit specialization
declarations retain their own identity even when one macro expansion emits the
primary template and specialization together.
For an out-of-line implicit member, CINDEX may place the instance's canonical
cursor at its definition while the source template canonicalizes at an earlier
declaration. If both native definitions exist, their declaration-name expansion
and spelling anchors must agree to use the same source pattern. An extent or
borrowed return-type location cannot establish that correspondence. The existing
explicit-source-specialization exclusion still applies. This corrects affected
implicit reference targets; no historical failed inventory receives fabricated IDs.

Anonymous-type location decorations resolve include-path aliases such as
`src/core/../net/header.hh` to the same physical root-relative file. This
normalization applies only to Clang's location decorations outside quoted
semantic literals. Physical declaration anchors and strict qualified-name
validation remain in force; `type_observations` retain each TU's original
qualified and display name spellings.

Macro-obscured anonymous contexts additionally retain spelling anchors. If
distinct canonical declarations in one live TU still share an identity, the
profile is explicitly unsupported rather than merging them. For example,
repeating the same inner lambda macro within one outer expansion can make
Clang's USR, expansion and spelling anchors indistinguishable. No ordinal
identity is invented for that case.

The corrected constraint representation changes IDs for affected constrained
functions from earlier development revisions. Those inventories, sidecar
bindings and cached evidence must be regenerated. Already-correct direct
unconstrained function/lambda IDs retain their anchors and key representation;
historical results are never relabelled with a newly computed identity.
Formerly omitted variable-template constraints on standard-library constructors
now contribute to their keys. Formerly misclassified declarator or initializer
expressions no longer contribute. These are intentional identity corrections,
requiring fresh inventories and reviewed downstream bindings.

Ordinary libclang traversal omits compiler-generated implicit functions.
Lambda call operators are recovered from the actual closure declaration; this
also exposes generic and zero-parameter lambdas. Explicit defaulted and deleted
functions, including free/friend comparison definitions, remain annotation entries.
Deletion/defaulting is read from method predicates or Clang's semantic declaration
printer, with implementation bodies and initializers suppressed. Implicit constructors referenced by code
can appear as unresolved dependencies without becoming annotation entries or
trusted axioms.

## Scope and invalidation

The default library scope is the source root. Tests, apps, vendor/external code,
generated/build directories, contract sidecars and system headers are excluded.
The exact conventional path components and configured prefixes are in `scope`.
Projects must declare additional generated or third-party paths explicitly.
Functions are inventoried only when visible in the supplied translation units
and their included headers. A partial compilation database does not establish
whole-library completeness; `scope.whole_library_status` keeps that limit
explicit. Standalone header scans do not establish a full Seastar build profile.
Distinct per-profile compilation databases can be extracted into separate
disk-backed stores and combined through [durable inventory](inventory-durable.md)
without loading all full JSON archives into memory at once.

Redeclarations and repeated header inclusion converge on canonical entries.
Source hashes cover entire files containing their declarations/definitions;
this can invalidate more than one function after an edit. Dependency hashes
cover each observing translation unit's whole transitive include closure,
including excluded and system headers, plus its exact command context. Hashes
come from Clang's parsed file buffers, not a later disk reread. Conflicting
file snapshots across translation units reject the profile. Macro-definition,
included-type and compiler-flag changes therefore invalidate dependent entries
even when the function's own file is unchanged.

Cache consumers must also use the profile `input_fingerprint` and toolchain
`lock_fingerprint`; a ready annotation or an inventoried function is never proof
evidence. `source_revision` and function names are insufficient cache keys.

Some nested macros give CAPI an intermediate spelling location while the native
AST diagnostic retains the entire expansion stack. The exact endpoint lookup
remains the first path. Its fallback only enumerates stacks containing the real
expansion and intermediate spelling anchors; those shared anchors cannot select
a declaration. A guarded native matcher must independently match the genuine
CAPI declaration kind, qualified name, raw/canonical function type and supported
namespace/linkage context, returning exactly one complete recorded owner stack.
Repeated or constraint-different same-signature matches remain unsupported.
Unknown contexts, incomplete transport, root overlap and missing constraint
coverage retain their existing failures.

When no owner stack has an intermediate frame, the scan still enforces its
200,000-cursor limit and checks function expansion and spelling starts against
the frozen buffers. It resolves each Clang file handle once per scan, skips
owner lookups and produces an empty plan without a supplemental query.

The fallback prepares metadata before publishing each TU receipt, deduplicates
selectors and prepares the complete deterministic query census before the first
supplement. Version 2 packs exact typed selectors into bounded native
`decl(eachOf(...))` commands with independent alphabetic binding discriminators.
A native record must name exactly one planned discriminator from its command;
all matching occurrences remain separate, including repeated/shared anchors.
Unknown/multiple tags, truncation, zero and ambiguous matches retain strict
refusals. Transport labels never become callable identities.

Packing retains the existing 960-owner, 65536-character command, 256KiB aggregate,
128-command and output bounds. Commands are partitioned into guarded transactions
only when all caps hold. The plain-data pre-query plan records every selector,
label, command, transaction and stable fingerprint before execution, and enters
normalized fact identity. Observers can retain it even when a later query fails.
It performs no frontend replay for each declaration. Supplemental diagnostic-only raw outputs
and complete query receipts are retained in `native_roles.macro_owner_evidence`;
they contain no process addresses and remain part of exact fresh-report and
historical-replay comparison. The toolchain receipt binds the helper bytes,
transport version and bounds. Every supplemental seal is checked independently;
its complete original input context and transport caller/framing/flags must
equal the base transaction. This includes availability-only dependencies,
preprocessing, VFS, diagnostics and tools, so bytes cannot change between
otherwise valid transactions. This mechanism supplies declaration-role evidence,
not a body, annotation readiness, proof or an expansion of annotation scope.

## Python integration and checks

`cpp_contracts.inventory.inventory(source_root, compilation_database, profiles,
toolchain_lock, *, selected_profiles=None, include_prefixes=(".",),
exclude_prefixes=(), parse_excluded_translation_units=False, library=None)` returns
the report as Python data.
`SourceContext`, `canonical_identity` and `compilation_arguments` expose the same
identity/path/command handling for downstream extraction. `Clang.parse(path,
arguments)` is a context manager; cursors, types and locations must not outlive
its translation unit. `Clang.file_contents(handle, path)` reads its parsed
buffer and `Clang.tokens(cursor, extent=None)` reads actual Clang tokens.
With `annotate=True`, tokens also expose their raw AST cursors within that TU
lifetime. `function_cursors(clang, tu, source_context)` yields
`(cursor, is_lambda)` with the inventory's same traversal and exclusion policy,
including nested capture-initializer lambdas.

During fresh contract type recovery, the loop walk supplies `function_cursors`
with up to 4,096 ordered child lists per matched function via `child_replay`.
The iterator reuses a list only for the identical parent cursor object at the
front of the deque. If the walks diverge, it discards the remaining lists and
asks libclang for children. The deque stays within the live translation unit.
The record and throw-operand walk remains separate.

Run integration fixtures inside the pinned environment:

```sh
LIBCLANG_LIBRARY=/usr/local/lib64/libclang.so \
  python3 -m unittest discover -s tests -v
```

The fixtures exercise overloads, constrained templates, explicit specialization,
implicit instantiation references, constructors/destructors/operators,
private/unnamed types, generic/zero-parameter lambdas, macros, repeated includes,
profile visibility and failure handling. Mutation checks cover source,
macro-dependency, command and post-parse disk changes. They do not claim a
whole-library Seastar inventory or any proof result.

Associated-role capture holds a private lexical query session across its base
query and supplemental macro-owner batches. It reuses only original-buffer
semantic-read preparation and one verified frozen-overlay CAPI replay. Each
actual query still rereads original CAPI buffers and preprocessing/diagnostics,
discovers current driver-only availability, reads probe bytes, verifies owned
overlay bytes and physical aliases, runs closed dependency replay, compares
diagnostics, and rechecks tools/caller and context before and after execution.
A changed closure is rejected rather than adopted. Public `capture_query` calls
each own a fresh session; no cache crosses TUs or capture lifetimes.

The existing TU epoch token tracks wrapper lifetime only. It does not represent
a native reparse revision. Session reuse separately verifies original invocation,
parsed bytes, preprocessing and diagnostics. The CAPI wrapper has no reparse
method; tests use the official native reparse API to demonstrate that a changed
AST at the same handle/epoch is rejected, while an unchanged reparse can retain
identical evidence. Disposed/replaced TUs are rejected before native access.
