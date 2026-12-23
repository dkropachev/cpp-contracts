# Executable pilot development

Issue 18 remains unproved. The selected route requires the representative
stateful Seastar gate pilot and a checked process observation for its identified
closed Rattle executable. The scheduling scalar probe exercises integration;
it does not satisfy that acceptance criterion.

`cpp_contracts.executable.pilot.assess_components` invokes the existing fresh
source-contract and independent AST-model preservation APIs. Select actual
canonical Clang identities with immutable `Target(profile_id, target_id, role)`
values. The APIs reparse the original C++ under its real compilation context,
generate obligations, and invoke actual AnTT and both kernels. Their source,
contract, IR, dependency, profile and implementation bindings must agree.
Historical JSON and claimed proof statuses are not accepted as input.

The fresh output must be inside the source repository's build directory. It
contains both complete component reports, encoded models/theorems, checker logs
and a `pilot.json` join. The shared run manifest finishes with exit code 1 and
the executable outcome remains `unproved`, even when both component obligations
check. Component tool errors retain exit code 2. Interrupted, stale or failed
invocations cannot reuse earlier outputs.
Pass the same explicit `targets` to `require_current_components`. It rebuilds
the join from both retained reports, rechecks each selected source binding
and compares the retained files and current inputs. This is a freshness
check. Authentication of historical proof results remains outside its scope.

`assess_source_scope` prepares an obligation map through the public lifetime
extraction and typed-contract APIs. It retains the complete fresh IR and typed
contracts, selected canonical targets, actual source references, supporting
definitions and source-located unsupported obligations. Supporting definitions
remain outside annotation scope. An empty lowered dependency list does not
establish closure when source lowering stopped. Missing source references stay
explicit. The output has no checked theorems or executable, and its completed
run returns 1. Pass the same explicit `targets` to `require_current_source_scope`.
It reparses the inputs and compares the retained IR, typed contracts and
complete map, including target roles, assumptions and pending obligations. The shared source APIs use Clang/native AST
tooling. Neither pilot API checks a theorem, builds Rattle MIR/backend artifacts
or executes the pilot, and an extracted body is not a proof.

The [actual gate source map 003](gate-source-scope-003.md) completed under its
frozen configured context with both source-input passes and all joins. It
retains unsupported gate/optional bodies and the unselected engagement helper.
The producer/Run exited 1 with an unproved map; the controller separately
failed cleanup parsing with exit 2, preserved alongside an independent absence
receipt. No source-to-executable edge was proved.

`check_composition_inputs` consumes the public #17 `revalidate_composed` API,
which also invokes #15's public source-operand freshness check. The selected
canonical target and profile must match the actual retained source relation.
It reports currentness of scoped scalar source/call/ABI model components only,
with an always-unproved executable outcome. It does not manufacture missing
literal `Compiles`/`IsBuiltFrom`, object/link, entry or process witnesses. The
scalar fixture's source relation cannot fill the stateful gate's source edge.
Saved composition inputs also bind the installed implementation and model path.
After a normal dependency installation, compose a fresh report through the
public API from retained evidence; do not rewrite historical paths or identity
fields. The source component must still pass its public freshness check under
its actual dependency installation.

The current API does not generate an executable, a whole-program verdict or a
process contract. Required next integrations are the full IR/MIR relation,
source preservation for actual stateful gate operations, checked dev and O3
code generation, ABI/link/runtime composition and a main that invokes the
generated operation under checked entry invariants. The process observation
must connect its result/state to the source contract. An empty main, eliminated
operation, native trace or matching executable digest cannot fill these edges.

Every final run must retain all observing compile contexts, generated headers,
macros, source/contract/model/toolchain identities, exact backend choices and
fallbacks, link order/runtime/ABI/model inputs, launch assumptions and published
ELF bytes. Source, contract, dependency, model, compiler, flag, link input and
binary mutations must invalidate dependent evidence. Unsupported/conditional
boundaries and unexamined profiles remain explicit. Progress requires separate
premises and obligations.

Reusable orchestration belongs here; original Seastar sidecars, experiments and
evidence recipes belong in `dkropachev/seastar`. The upstream repository remains
read-only. Follow the accepted [route](../route.md) stop conditions and trusted
base. No claim concerns a normal Clang-built Seastar executable.

### Source definition coverage

The source map follows explicit source references and lowered calls through
ordinary, supporting and native lifecycle definitions. A lowered call can
identify an implicit destructor even when its name never appears in the
calling expression. Each absent lowered target stays in
`unresolved_dependencies` with its caller and original classification.
`unselected_references` retains missing source references separately. Duplicate
definition identities prevent mapping. An empty list of missing edges cannot
establish completeness when lowering itself is unsupported.
