# Rust codegen MIR to LLVM IR

## Check a Cargo library

Run the following commands inside the pinned proof image with the matching
compiler wrapper in `CPP_CONTRACTS_DRIVER_BIN`.

```sh
contracts --root "$repo" --output "$out" exec rust \
  --manifest-path "$repo/Cargo.toml" --package "$package" \
  --profiles rust-dev,rust-release --json
```

Each certified profile contains the following inventories.

* `mir_to_llvm` has one entry per extracted definition keyed by rustc
  definition hash. A `pointwise` entry refers to the existing bitwise
  proof under `source_to_optimized`. A `word-paths` entry retains the
  optimized MIR, LLVM definition and module context, partition digest,
  compiler settings, both observation trees and exact interaction symbols.
  An `unsupported` entry records the outstanding obligation.
* `llvm_instances` lists rustc's full code generation inventory including
  shims, statics, external definitions and repeated copies across codegen
  units. Only an exact match on unit, definition hash and emitted symbol
  can receive proof credit. Instances with open interactions are
  conditional. Unmatched symbols remain unproved even if another
  instance of that definition has a proof.

* [`llvm_to_machine`](rust-machine.md) pairs each compiler instance with
  its x86-64 object result. A proof of an emitted body can stand on its
  own while the earlier MIR step is still open.

Successful execution means the reported proofs checked in both kernels.
It gives no whole-library, linked-executable, progress or independent
approval credit. `--eval-only` omits both semantic inventories.
`contracts scorecard` rebuilds declared libraries and checks fresh
inventories, artifacts and complete kernel receipts against the submitted
matrix. See [the artifact replay procedure](rust-lowering.md).

### Acyclic word operations

The direct path interpreter checks safe, monomorphic Rust functions on
Linux x86-64. It supports one or two 64-bit integer arguments with an
integer result, and updates through an exclusive borrow of a pair of
unsigned 64-bit integers with a word argument and optional owned guard.
The guard must be a local struct containing one unsigned word with a
destructor. The target layout must give the two fields offsets 0 and 8,
size 16 and alignment 8. Compiler-observed widths, alignment and field
offsets feed the `layout_` theorem for each definition.

The `paths_` theorem compares independent executions of optimized MIR and
LLVM for arbitrary input words. The terms model bit masks, complement,
signed and unsigned constant shifts, same-width casts, negation, unsigned
addition with carry, comparisons, branches, private spills and phi nodes.
They preserve ordered field stores, final memory, return values, panic
kind, destructor arguments, resumed unwind and termination after a second
panic. Each checked operation uses the actual MIR and LLVM operators.
Overshifts, unaccounted blocks, unsupported flags such as `add nuw`,
unmatched landing pads and incomplete exception records prevent a proof.

The external interface assumes valid Rust arguments and the pinned Rust
ABI. An exclusive borrow supplies initialized aligned storage disjoint
from private stack allocations. Overflow reports expose the panic kind
and continuation. The panic runtime, diagnostic location and formatting,
effects of a destructor or its glue, and personality implementation
remain external. The compiler identifies all panic and destructor
symbols. An interaction records the result for each continuation without
claiming its callee has been verified. The path interpreter does not
support cyclic control flow, general calls, arbitrary references,
additional integer widths, enum representations, or inlined copies.

### Reproduce the controls

```sh
cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
  --lib changes_to_optimized_mir_paths -- --ignored --nocapture
```

This test compiles a Cargo library twice under both profiles, including
release overflow checks. It executes normal returns and catches overflow
and destructor panics. It checks equality of the fresh reports and the
dual-kernel evidence. Independent mutations change comparison signedness,
a byte offset, an unwind edge, an overflow flag, the required alignment
and a function attribute.
A different supported comparison reaches the kernels and fails the
observation equality. The test also removes a compiler instance and
attempts to promote a conditional proof.

## Other LLVM translation rules

The standalone and inline adapters below have their own proof obligations.
The Cargo library check only claims the directly emitted relations
recorded in its inventories.

## Compiler observations

The [codegen MIR capture](rust-lowering.md) reads the actual
`instance_mir` query and the codegen partition inventory. The same compiler
process emits LLVM text for those partitions. The driver adds the LLVM
output to the session after rustc parses the Cargo options. Asking for
`--emit=llvm-ir` on the command line can force a single codegen unit and
disable local ThinLTO. This adapter retains the selected partitioning and
optimization settings. It supports no LTO and local ThinLTO. It never changes
inlining or rewrites production sources.

The adapter reads only fresh outputs named by rustc under this build's
target directory. It checks the target, module identity, compiler-selected
symbols and all matching inline domains. Missing files, missing scopes,
unexpected copies, split symbols, aliases and cross-crate LTO block the
proof. `spec.json` holds the emitted bodies and their module context, the
source and both MIR observations, the typed programs for replay and the
transformation settings. The checker repeats extraction after replay.
Hashes bind the inputs and checked tools. The semantic argument comes
from the generated AnTT project.

## What the kernels check

The project retains the source, input MIR and codegen MIR theorems and
adds the following obligations. Every goal belongs to the certificate
checked by both kernels with native natural arithmetic and no axioms.

| Goal | Statement |
| --- | --- |
| `llvmLayout` | The observed Rust and LLVM geometries, parameter guarantees and access alignments agree with the storage model. |
| `emits` | On every input satisfying the typed source contract, execution of `instance_mir` and execution of the emitted body terminate validly and agree on all external observations. |
| `llvmLaw` | The LLVM body returns normally and satisfies the source postcondition and memory updates directly. |
| `llvmBound` | Arithmetic adjacent to a selected inline interval is defined on all typed inputs and establishes the bound needed at the interval. |
| `emitsInline` | On the entire live input range the emitted scalar interval agrees with the actual MIR fragment, including specialized entries. |

The standalone translator reuses the
[shared LLVM parser and data layout engine](executable/llvm-ir.md).
It follows both successors of every branch, resolves phi inputs at their
predecessor and freezes each SSA read in a fresh register. It preserves the
ordered history of writes, final storage and returned value. Unsupported
calls, memory effects, cycles, unvisited blocks, unknown intrinsics, volatile
or atomic operations and unrecognized metadata block translation. A
recognized bounds or arithmetic panic call ending in `unreachable` generates
an invalid execution. AnTT must show this path cannot occur on admitted
inputs. Tests include a direct read where this follows from a nontrivial
contract precondition.

The target is little-endian Linux x86-64 with the pinned Rust ABI and LLVM
default calling convention. LLVM integers denote fixed-width bit patterns.
A Rust boolean result uses the zero-extended i1 ABI. On a byte spill its
discriminant must be 0 or 1 before a `trunc nuw`. Other enum ABIs are
unsupported here. Addition wraps unless flags require unsigned or signed
representability. Range attributes and poison-generating flags become
validity checks. The modeled `llvm.umax.i64` intrinsic performs an unsigned
comparison. Dead or unchosen computations do not license new assumptions
about the selected result.

## Byte storage and observations

A shared byte slice carries one data pointer and a capacity. Its length
cannot exceed `isize::MAX`. Its data pointer is non-null even when empty.
A mutable buffer has Rust type `&mut (&mut [u8], usize)`. The wrapper reads
its referent and field layouts. The verified tuple has data, capacity and
logical length at byte offsets 0, 8 and 16. A safe mutable borrow supplies
exclusive access to live, initialized, disjoint storage with no concurrent
observer. Those premises justify the supported parameter attributes
including `noalias`, alignment, dereferenceability and read-only access
where applicable. Non-capture follows from the closed pointer operations.
An instruction-level alias promise needs its own rule and blocks the
standalone adapter.

Pointers retain their allocation and byte offset. A private stack object
allows whole, consistently typed accesses. A buffer data pointer can only
come from the indicated header field. Byte GEPs must have an index below
capacity on each executed path. Together with a valid non-wrapping
allocation this justifies the observed `inbounds` and `nuw` promises.
Uninitialized loads, pointer fabrication, offset mismatches, indirect
pointer stores and escaping stack references are unsupported.

The selected two-argument lookup and append signatures expose one
arbitrary byte in the contract. For lookup, `bytes.byte` denotes the
initial byte at the supplied index. For append, `buf.byte` follows the
byte at the entry logical length even after `buf.len` changes. Out of range
it is an arbitrary unchanged input that cannot be dereferenced. The
interpreters check that every actual byte access has this same frozen
index and is in bounds. Every store records its index and value. Hence the
rest of the allocation stays unchanged for arbitrary initial contents.
Capacity ranges from empty to the largest safe byte allocation. The
logical length and index range independently over all 64-bit patterns.
The suite checks empty and maximum witnesses as well as the universal goals.

## Inline scope and limits

The inline mode follows pure unary scalar MIR sites and further LLVM copies
of their owners. It uses the exact rustc symbol, scope domains emitted by
LLVM for inlined noalias arguments, SSA names derived from MIR locals,
instruction order, use sites and domain counts. These identities are
trusted attribution. The arithmetic equivalence is checked independently
for every copy. Each external SSA input is assumed initialized, defined
and non-poison on entry. This covers the live word, the extracted byte
used as a shift count and the two unsigned operands of the wide producer.
The corresponding register names appear in the interval and auxiliary
records. The proof starts at those values. A mask bounds a defined count
and cannot repair a poison operand. Caller loads, return values and phi
inputs supplying these operands require separate proofs. Only two
transformations currently have rules.

* A live wrapping add can become XOR followed by a shift consumer.
  AnTT checks XOR against the actual MIR addition for all input bits. The
  adjacent mask and zero extension must leave a defined shift count.
* A guarded wide narrowing and a constant bypass can become nested LLVM
  selects. The adapter binds both incoming MIR edges, the producer and
  the output operand. It proves the widened scale and division fit before
  the sign-sensitive comparison. A speculative `trunc nuw` can be poison
  when the input exceeds the narrow type. Its only use must reach the
  masking select. Definedness is required whenever it contributes to the
  output. The result reaches a specific store operand, possibly through
  matching value and pointer phi edges.

The inline claim starts at the selected live input and ends at the
consumer operand. It excludes the enclosing function's other instructions,
the caller's loads and stores, later uses, progress and external effects.
A downstream gate can require the exact reviewed input and destination for
each copy. Full-body mode instead accounts for all instructions of its
selected standalone symbol. It makes no claim for independently optimized
copies in other crates.

The trusted boundary includes rustc typing and borrow checking, faithful
compiler serialization and attribution, well-formed LLVM SSA, the shared
parser, the translation rules, the target ABI, adequate stack and AnTT's
native arithmetic. A changed compiler or profile requires new evidence.
The relation stops at optimized LLVM IR. Instruction selection, object
code, linking and execution are separate obligations.

[Machine preservation](rust-machine.md) continues from these same LLVM
definitions to selected Linux x86-64 object bytes. Its dev call rule
accepts a direct unary `u64` call to a selected total, effect-free LLVM
leaf. It checks the leaf as an independent root and executes its body at
the actual argument in the caller's proof.
