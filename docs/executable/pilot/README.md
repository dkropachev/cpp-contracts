# Executable pilot development

Issue 18 remains unproved. The selected route requires the representative
stateful Seastar gate pilot and a checked process observation for its identified
closed Rattle executable. The scheduling scalar probe exercises integration;
it does not satisfy that acceptance criterion.

`contracts-exec` / `contracts-seastar` (`contracts exec pilot`, `contracts exec verify`, and `contracts seastar pilot`) invokes the existing fresh
source-contract and independent AST-model preservation APIs. Select actual
canonical Clang identities with immutable `Target(profile_id, target_id, role)`
values (`target_id` must match `clang:<64-lowercase-hex>`). The APIs reparse
the original C++ under its real compilation context, generate obligations, and
invoke actual AnTT and both kernels. Their source, contract, IR, dependency,
profile, strategy, AnTT tool, and implementation bindings must agree.
Historical JSON and claimed proof statuses are not accepted as input.

The fresh output must be inside the source repository's build directory. It
contains both complete component reports, encoded models/theorems, checker logs
and a `pilot.json` join. The shared run manifest finishes with exit code 1 and
the executable outcome remains `unproved`, even when both component obligations
check. Component or top-level preservation tool errors retain exit code 2.
Interrupted, stale or failed invocations cannot reuse earlier outputs. Each
report records `source_revision`, `source_dirty`, `obligation_locations`,
`unexamined_profiles`, explicit `unsupported_boundaries`,
`conditional_boundaries`, `limitations`, and structured `progress`
(`outcome: "unproved"`, `discharged_by_safety: false`).
Pass the same explicit `targets` to `require_current_components`. It rebuilds
the join from both retained reports, checks retained `input-ir.json` and
`input-contracts.json` against `inputs_fingerprint`, rechecks each selected
source binding, verifies no symlinks redirect evidence or `proof-cache`, and
compares the retained files and current inputs. This is a freshness check.
Authentication of historical proof results remains outside its scope.

For scalar checks with default extraction options, the final freshness check
in each API uses one fresh IR and contract extraction for both components.
Preservation still captures the AST independently. Each component also
rechecks its own inputs after running its proof tools. Explicit extraction
options and other preservation semantics keep separate freshness captures.

`assess_source_scope` prepares an obligation map through the public lifetime
extraction and typed-contract APIs. It retains the complete fresh IR and typed
contracts, selected canonical targets, actual source references, supporting
definitions, `assumed_dependencies` (any `used_as_axiom` edge),
`unsupported_definitions`, `closure_complete`, and source-located
`obligation_locations`. Supporting definitions remain outside annotation scope.
An empty lowered dependency list does not establish closure when source lowering
stopped (`closure_complete` remains `false`). Missing source references stay
explicit. The output has no checked theorems or executable, and its completed
run returns 1. Pass the same explicit `targets` to `require_current_source_scope`.
It reparses the inputs and compares the retained IR, typed contracts and
complete map, including target roles, boundaries, assumptions, structured
progress, and pending obligations. The shared source APIs use Clang/native AST
tooling. Neither pilot API checks a theorem, builds Rattle MIR/backend artifacts
or executes the pilot, and an extracted body is not a proof.

The [actual gate source map 003](gate-source-scope-003.md) completed under its
frozen configured context with both source-input passes and all joins. It
retains unsupported gate/optional bodies and the unselected engagement helper.
The producer/Run exited 1 with an unproved map; the controller separately
failed cleanup parsing with exit 2, preserved alongside an independent absence
receipt. No source-to-executable edge was proved.

`check_composition_inputs`, `check_literal_composition_inputs`, and
`check_interface_composition_inputs` consume the public #17 revalidators
(`revalidate_composed`, `revalidate_literal_composition`, and
`revalidate_interface_composition`), enforcing exact canonical `Target`
matching across all internal source bindings, refusing promoted non-`unproved`
outcomes, surfacing explicit `role_limitation` (so a scalar fixture cannot
supply the stateful gate pilot), and preserving structured progress and
unsupported/conditional boundaries. They do not manufacture missing literal
`Compiles`/`IsBuiltFrom`, object/link, entry or process witnesses. Saved
composition inputs also bind the installed implementation and model path.
After a normal dependency installation, compose a fresh report through the
public API from retained evidence; do not rewrite historical paths or identity
fields. The source component must still pass its public freshness check under
its actual dependency installation.

`compose_evidence_chain`, `validate_evidence_chain`, and
`invalidated_chain_reasons` (together with the 4-stage Seastar pilot APIs
`compose_seastar_pilot_chain` and `revalidate_seastar_pilot_chain`) join and
cross-check all retained pilot stages:
1. Stage 1: source-level contract verification (`pilot-component-assessment` /
   `source_evidence`),
2. Stage 2: compiler-IR preservation (#15 `preservation_summary` via
   `verify_preservation_summary` and `propagate_to_claim`),
3. Stage 3: optimization & codegen preservation (#16 `dev` and `O3` whole-program
   `preservation-to-codegen-bridge`, literal compilation certificate, and
   axiom-clean dual-kernel `Program.theorem` checked via constructive `seplogic`
   cache isolation with exit `0` and zero `--allow-axioms`),
4. Stage 4: ABI, linking, and external runtime boundary composition (#17
   `abi-linking-boundary-assessment` and live ELF boundary inspection).

Every cross-stage source, contract, type-contract, dependency, IR, profile,
toolchain, AnTT binary/library, backend preset/flag, compiler/Rattle/external/
constructive-isolation model, ABI, build/link input, and ELF byte digest is
verified. Automated 10-axis invalidation covers: (1) source, (2) contract,
(3) dependency, (4) profile, (5) model (including constructive `seplogic`
isolation overlay), (6) toolchain, (7) build inputs, (8) link inputs, (9) ELF
digest, and (10) single-byte ELF flip (including header/middle/tail bit flips
and symlinked binaries) — every mutation fails closed with exact axis
attribution. Explicit C++ unwinding, foreign code/FFI, and user-assembly
boundaries remain non-silent and unpromotable (`unsupported` when present),
and `progress` stays strictly separate (`discharged_by_safety: false`,
`outcome: "unproved"`). The chain outcome is never promoted to unconditional
`proved` while required executable preservation witnesses remain pending.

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
`unselected_references` retains missing source references separately.
`assumed_dependencies` records any dependency marked `used_as_axiom`.
Duplicate definition identities prevent mapping. An empty list of missing edges
cannot establish completeness when lowering itself is unsupported.
