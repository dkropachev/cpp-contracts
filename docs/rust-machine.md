# Checking Rust output in Linux x86-64 object files

Use the [LLVM preservation entry point](rust-llvm.md) with
`codegen=True, llvm=True, machine=True`. The certificate includes all
upstream obligations. Two additional goals for each standalone function
compare its machine execution with LLVM and check its contract directly.
An inline-only selection also requires `inline_sites`. It gets one
LLVM-to-machine theorem per selected SSA interval.

Run `cargo contracts exec x86 --lang rust --profile release --json` and
`cargo test --manifest-path rust/Cargo.toml --locked -p contracts-exec` in the pinned image
with the nightly toolchain and rustc-dev mounted as in Rust CI. CI gives
the suite an independent 900-second deadline. Both AnTT kernels must
accept the same certificate without axioms. A successful proof reports
`machine: checked`. Linkage remains unproved and the report makes no
executable or temporal validity claim.

## Artifact and target

The extractor uses the ordinary rustc library output beside the optimized
LLVM files. It requests no changes to codegen units, optimization, LTO or
inlining. For each selected LLVM definition it requires the matching
fresh GNU archive, exactly one object for the codegen unit and the matching
ELF64 function occupying its complete text section. The proof binds the
archive path relative to the output directory, member offset, length and
object digest, exact symbol bytes, section offsets, relocations, LLVM,
target, implementation and pinned tools.

Dev rustc can randomize the temporary suffix of a member name. The two
build receipts in `report.json` retain both literal archive digests and
member names. The stable identity uses the codegen unit and the complete
object bytes. The proof stops if the second extraction changes those
bytes or any other proof input. Other objects in the archive are outside
the claim.

The shared [target checker](executable/target-x86-64.md) supplies ELF
reification, instruction decoding, feature checks, architectural state,
stack, calls and CFG exploration. The older [#16 backend](codegen/)
handles a Rattle static PIE and a small scalar encoding. Its linked image
and entry assumptions do not apply to relocatable rustc library members,
Rust ABI lowering or inlined transfers.

The target is `x86_64-unknown-linux-gnu`, baseline `x86-64`, with no
explicit CPU extensions. Each instruction must be available in that
feature set. TLSGD patch locations can occur elsewhere in the same
object. A selected straight-line interval cannot overlap any relocation.
Standalone locations must match the decoded operand and PC-relative
addend. The symbol record retains every required patch. The ABI summary
also lists undefined targets, including dead panic helpers. A live
call requires a selected total scalar leaf with checked body, argument
and result. The downstream linker must bind each reference to that
definition without interposition or an instruction rewrite.

## What the kernels check

The adapter translates the returning paths from the shared executor into
the same finite `Program` calculus as LLVM. The guard of each path
contains the decoded conditional transfers. In this mode both branch
edges are explored. A panic contributes no returning path. The default
arm is `invalid`, so a missing return for any admitted input fails the
theorem. AnTT compares the exit tag, result, exclusive cell and ordered
events, including calls, byte writes and length updates. Each read of a
slice byte must use its frozen index and satisfy the allocation bound.
A write of the wrong width or to an unsupported field stops translation.

The checked examples include signed 32-to-64 extension at both signed
boundaries, unsigned widening, the full token domain, a timeout floor
implemented by a comparison and add-with-carry, a dev call and its
optimized equivalent, slice lookup, a preconditioned read, a mutable
byte and append to an existing allocation. Empty and full inputs include
the error path with no writes. The dev functions exercise real stack
spills, the red zone and stack alignment at calls. The tests also change
the machine branch, register, stack adjustment, relocation, carry,
constant, store width and field displacement. Byte controls recompute
the symbol digest before reification.

The progress argument requires finite acyclic decoded paths, a valid
return address and CPU forward progress. The register executor checks
callee-saved registers, balanced stack and 16-byte call alignment. It
also clobbers the red zone and caller-saved state across a call. Unknown
calls, recursive calls, unwinding machine paths, loops, allocation
routines, vectors, atomics and general Rust ABIs are outside this mode.

## Inline sites and trusted premises

The caller supplies one reviewed site per LLVM region. A record gives
a symbol selector, exact SSA input, ordered half-open byte ranges relative
to the function, low register, optional high register, output register,
clobbered integer registers and private eight-byte spill offsets from
the current stack pointer. Each hoisted constant lists the candidate
instruction ranges that set its register before the input is available.
Every producer must compute the same register and value. A separate
`copy` range may move that value to another 64-bit register before the
dynamic input arrives. The checker follows the source into that copy and
keeps only its destination live at the arithmetic interval. Both registers
count as clobbers. Interleaved caller stack stores have separate exact
offsets and values. A single 64-bit value or a bounded 128-bit
value split into low and high words is admitted. The latter represents
the LLVM value after scaling, before narrowing. For example, a zero test
can OR both halves before a conditional move. Negating the high word sets
the borrow used by a self-subtract to form a saturation mask.

The checker decodes every byte within these ranges and executes the
supported register, flag and private spill operations. The proof assumes
correct attribution and instruction boundaries, live input values at
the indicated registers, dead scratch locations, private aligned slots
and preservation of the required live values across gaps. The report
records each range and its instruction count. A repeated range can model
a machine tail shared by distinct LLVM paths. This proves a conditional
transfer to the result register. It excludes the surrounding code,
arrival at the interval, the producer of the input, gaps, consumers and
other instances.

The trusted front end includes Cargo and rustc attribution, archive and
ELF parsing, byte decoding, the System V mapping for these pinned Rust
signatures, symbolic execution and translation to AnTT. The kernels
check the resulting universal arithmetic, return coverage and observation
relations. They do not independently decode x86 bytes. The proof assumes
a correctly operating CPU, valid disjoint allocations, sufficient stack,
no intervening observers or faults and the [LLVM premises](rust-llvm.md).
It makes no claim for final linked bytes, the loader or the running
driver.

[Reservation and coroutine events](rust-events.md) use the same archive
and x86 decoder support to check selected synchronization and cleanup paths.

For a closed unary leaf, [static linkage](rust-linkage.md) extends this
certificate to a fixed request and three peer outcomes. The dynamic
application inventory keeps separate open obligations.
