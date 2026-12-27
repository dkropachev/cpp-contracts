# Rust source to MIR preservation

For a selected inline contract, `verify_preservation` checks the typed source
body and the actual MIR from `mir_drops_elaborated_and_const_checked`. In a
single pinned Cargo invocation the compiler adapter records the function
text from the source map, typed HIR, resolved calls and drop-elaborated CFG.
The source adapter walks the HIR without consulting MIR. The MIR adapter
expands each supported successor without deciding which branch executes.
Each side retains its own local bindings. The proof checks executions of
the two resulting programs.

For a proof through the MIR consumed by code generation, see
[optimized MIR preservation](rust-lowering.md) and pass `codegen=True`.

## Run and replay

In the pinned proof image run
`python3 -m unittest -v tests.test_rust_preservation`. The tests make a
temporary Cargo package with inline contracts. To check a package of your
own, select a fresh output directory and every local callee by qualified
name. For example, a package named `limits` might expose this function.

```rust
#[cpp_contracts_macros::contract(requires(x < 127), ensures(result == x + 1))]
pub fn increment(x: i8) -> i8 { x + 1 }
```

```python
from cpp_contracts.verification.preservation import verify_preservation
from tests.test_rust_source_proofs import TOOLS

for profile in ("dev", "release"):
    report = verify_preservation(
        "limits/Cargo.toml", "environment/toolchain.lock.json",
        "build/preservation-" + profile, TOOLS, package="limits",
        profile=profile, panic="unwind", roots=["limits::increment"],
        witnesses={"limits::increment": [128]},
    )
    assert report["passed"], report.get("reason")
```

Witnesses use parameter order and target bit patterns. Here 128 represents
the minimum i8. The default is zero for every parameter. Each witness proves
the entry condition is inhabited. The preservation theorem ranges over
**all** width-correct inputs, even those excluded by the contract.

The result directory retains `spec.json`, AnTT sources, logs, proof cache
and `report.json`. Pass decoded `spec.json` as `expected` to require exact
replay. The checker extracts fresh inputs before and after proof checking
and compares compiler, source, dependencies, typed trees, witnesses, inline
metadata, target, configuration, MIR stage, semantic modules and proof tool
identities. Each profile needs its own proof. A successful report requires
the named certificate with no axioms in both `new` and `proved` kernels.
Unsupported semantics, unproved goals and tool failures all block success.

## Checked relation

For each function, the certificate includes `admitted`, `sourceLaw`,
`preserves` and `mirLaw` with a function index. The two laws require normal
return, the postcondition and the specified write footprint for every
admitted input with sufficient resources. The correspondence theorem in
[Preservation.antt](../cpp_contracts/verification/Preservation.antt) compares
the following observations for every input and first failing allocation.

| Observation | Requirement |
| --- | --- |
| Entry | The two parameter maps use the same bit patterns and mutable referent. Signed integers use two's complement at the compiler width. |
| Results and control | Both computations return the same scalar, unwind, abort on panic or abort on allocation failure. Both interpreters follow the evaluated condition, including checked failures and early returns. Internal temporaries and block numbers are private. |
| Memory | A single exclusive cell can be read and updated. All writes appear in order and the final value agrees. Each allocated byte gets a new serial number and a tracked owner. |
| Effects | The ordered trace agrees on writes, successful allocations and initialized bytes, destruction by serial number, and local call and return identities and values. Core arithmetic and Option methods are primitives. |
| Cleanup | Source return or unwind drains initialized owners in reverse declaration order. MIR must execute its own explicit drops in that order, with no outstanding owner at return or resumed unwind. Abort has no cleanup guarantee. |
| Progress | The interpreter recurses on finite program trees. It must produce a valid terminal observation on each side. No cycle, unbounded silent computation or arbitrary missing successor can satisfy this relation. |

The allocation environment supplies the serial of the first failed
allocation. Zero means all succeed. Exhaustion aborts immediately, so this
covers every possible allocation decision sequence for these functions.
The return laws use zero. The universal relation checks the failure paths
as well. A failed proof says the theorem was not established.

## Supported semantics and trust

The [executable route](executable/route.md) separates source interpretation,
correspondence and code generation. Here the shared scalar contract
translator, `Scalar.antt` evaluator, `Collections.antt` ownership list and
dual-kernel certificate checker support the first two obligations up to
rustc MIR. There is no Rattle backend, LLVM, ABI, binary, async progress or
whole-program conclusion.

* Select safe, synchronous, monomorphic functions with a ready inline
  scalar contract. Supported expressions include scalar bindings, comparisons,
  integer casts, simple branches, early returns and direct loads and stores
  through one exclusive scalar input. Ordinary addition, subtraction and
  multiplication use the observed overflow mode. Explicit wrapping operations
  and checked operations followed by `Option::unwrap` have distinct rules.
* Direct local calls require a selected unary scalar leaf with an unrestricted
  entry contract. Its body executes in a separate frame and must return
  normally. The proof checks the leaf independently and at the call.
* The heap fragment admits outer-scope `let` bindings initialized by
  `Box::new` on a byte. A pair of byte boxes may have one field moved into
  a new binding immediately after initialization. Other owner moves,
  escaping owners and aliases are unsupported. Unknown
  destructors, indirect calls, generics, reborrows, unsafe code, opaque
  adjustments, nested effectful expressions, loops and expansions exceeding
  4096 MIR block visits are blockers. This fragment is narrower than the
  [exit checker](rust-exits.md).
* Trust includes rustc parsing, macro expansion, type and borrow checking,
  correct serialization of the typed HIR and MIR, and translation into the
  formal commands and contract expressions. Rust lowering from HIR to MIR is
  the step being compared. The library premises cover pinned integer and
  Option operations, valid initialized exclusive borrows, no external
  interference, and fresh allocation or terminal exhaustion with non-panicking
  byte deallocation. The AnTT definitions, elaborator, two kernels, native
  arithmetic, evidence tools and installed toolchain remain trusted.

The mutation tests change only fresh MIR observations, leaving HIR and the
inline contract intact. A reversed branch still satisfies a weak range law.
A changed intermediate store preserves both the result and final memory.
Skipping an unwind drop affects only an input excluded by the return law.
Each must fail the correspondence goal itself.
