# Source-to-IR preservation development

Issue [#15](https://github.com/dkropachev/cpp-contracts/issues/15) remains open.
This component checks an actual-source-linked **AST-model → verification-IR**
relation for a restricted scalar fragment. It does not establish ISO C++ model
adequacy, IR-to-Rattle-MIR correspondence, heap/lifetime/exception preservation,
backend preservation or an executable guarantee. These remain required work,
including the semantic extensions from #10 and actual MIR checks from #9.

`capture` inventories the original C++ with shared canonical identities and
function traversal. It reparses every observing command, checks the parsed
buffer hashes against that inventory, and retains all buffer bytes, cursor
kinds, canonical Clang types, token spellings, source extents, operators,
parameter declaration locations and literal values. It does not reconstruct the
AST from verification IR or invoke the IR Lowerer.

`AstModel` independently encodes that captured tree into `AstScalar.antt` v1.
The existing #9 serializer independently encodes verification IR into
`Scalar.antt`. The generated theorem universally quantifies the actual unsigned
machine inputs and their range bounds:

```text
(p0 : ℕ) → p0 < 2^32 →
  AstScalar.execute source_ast environment ≡ Scalar.run verification_ir environment
```

The theorem is generated from both actual trees. Its `refl` proof succeeds only
when the independent evaluators reduce to the same result expression. This is a
conservative check: a semantically equivalent alternate translation may require
additional lemmas. There is no finite-input enumeration or handwritten
counterpart function. Wrong operations, widths and branch choices fail the
relation; a successful source-contract theorem cannot replace this relation.
Source contracts are retained and bound but this check does not prove them.

The fragment includes unsigned 32/64-bit by-value inputs/results, initialized
parameter reads, nonnegative literals, unsigned conversions, wrapping addition,
subtraction and multiplication, scalar comparisons, boolean operations, pure
conditional expressions, and terminal return/if-else scopes. Its observations
are the normal returned scalar; there are no stores, address escapes, calls,
heap operations, local objects, exceptions, loops or runtime cleanup in the
admitted fragment. Signed arithmetic and guards are refused rather than
strengthening source preconditions. Unknown nodes, attributes, ambiguous
parameter expansion locations and incomplete/dependent functions are refused.
Every internal callee still needs a checked relation; no axiom is introduced.

`assess` is the source-linked development entry point. It freshly extracts and
lints original C++, captures its AST separately, checks canonical targets,
source/dependency/profile identities and every observing context, creates fresh
private proof projects, invokes actual AnTT and both kernels, and checks inputs
again before writing a report. It never accepts caller-authored observation JSON
as source assurance. Low-level `generate` accepts in-memory inputs for testing
wrong translations; its output is an obligation, never an assurance verdict.

The assessment always remains `unproved` (or a more specific unsupported/tool
failure), even when its AST-model relation is `checked`. It is not a source or
executable proof report. Current checker support identifies standalone host
AnTT binaries as development tools, without claiming the accepted full Rattle
environment. No proof cache or previous success is reused. Time limits, failed
proofs and tool errors remain distinct; no failure alone establishes violation.

Reports retain exact commands, exit codes, logs and their hashes, both-kernel
core statements, checker binary and upstream/library identities, complete source
contract/type/model inputs, source/dependency/profile/toolchain identities,
AST observations, IR, and semantic/implementation identities. Hashes bind these
inputs; the theorem is the semantic check. `require_current_inputs` rejects
source, contract, dependency, compiler/flags/profile, model, implementation,
checker, generated-theorem or log changes. It checks freshness only and is not
an independent proof verifier. Artifacts must remain immutable; publication and
the digest/checking implementation remain trusted.

The trusted base explicitly includes Clang parsing/type checking, low-level AST
capture, the adequacy of this restricted C++ AST model, IR reification and the
declared interpreter semantics, AnTT elaboration/kernels/native Nat, installed
checker binaries and the driver. The two models are independently defined but
share the intended machine arithmetic rules: equality does not prove those
rules adequate for ISO C++. Later composition must retain these assumptions or
discharge them. Rattle frontend/backend/process trust has not been removed by
this development check.

Full acceptance still requires representative actual-source control flow,
arithmetic, heap/lifetime and exceptional behavior at all required relations;
wrong-translation negatives; unsupported/assumption propagation into dependent
claims; complete relevant input invalidation; accepted dependency integration;
and fresh review. Scalar progress alone does not close #15.
