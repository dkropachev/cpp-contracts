# Rust Inline Contracts (`cpp-contracts-macros`)

`rust/contracts-macros` is a standalone, zero-dependency procedural macro crate
that builds on stable Cargo with zero runtime overhead and no dependency on the
verification toolchain.

## Attribute Syntax

Attach one `#[contract(...)]` attribute directly above a Rust function definition:

```rust
use cpp_contracts_macros::contract;

#[contract(
    requires(true),
    ensures(result <= a && result <= b && (result == a || result == b))
)]
pub fn min_u32(a: u32, b: u32) -> u32 {
    if a <= b { a } else { b }
}
```

### Contracts for generated methods

Use `#[contract_derive_method(Trait, ensures(...))]` on the type that owns
a derived implementation. The supported traits each have one required method.

| Selector | Method | Example for a fieldless enum |
| --- | --- | --- |
| `Clone` | `clone` | `ensures(result == self.tag)` |
| `PartialEq` | `eq` | `ensures(result == (self.tag == other.tag))` |
| `Default` | `default` | `ensures(result == 0)` when the default discriminant is zero |

The extractor resolves the standard trait through rustc, checks that the
method comes from a derive expansion and requires the exact implementing
type and associated trait item. A helper type or an unrelated
trait with the same spelling cannot supply a proof. Duplicate method
specifications, conflicting trait-wide contracts and missing derives fail
extraction. Other methods inherit `#[contract_derives(...)]` if supplied.

These attributes declare obligations. The generated MIR and its proof
determine whether they hold. A tag check alone says nothing about the
contents of a variant's fields.

### Copying a complete value

Use `#[contract_derive_method(Clone, ensures(result == copy_of(arg0)))]`
when a generated method copies its entire shared receiver. In a handwritten
method use `#[contract(ensures(result == copy_of(arg0)))]`. This describes
the Rust value in the referent. It makes no claim about padding bytes or
the behavior of a user-defined equality operation.

The compiler must report a direct copy from the dereferenced first
argument to the return place, with no projection into the value, cast,
other statement or call. The two kernels check the transfer for every
possible referent. The [sequence checker](rust-collections.md#inline-mir-contracts-for-sequence-operations)
also supports reconstruction of unsigned records. It compares the source
of every field with its declared position in the result.

### Returning a borrowed value and a counter

For a two-field record, use
`ensures(same_ref(result.data, arg0) && result.position == 0)`.
The first clause requires the original shared reference, including its
metadata. The second names an unsigned field and its initial value.
The extractor traces shared reborrows of the complete input into the
returned struct and reads the actual literal from the aggregate.
The verifier resolves the two field names against the return type.
It checks both positions and the values in one theorem. Reborrowing
a subfield or subslice cannot establish this contract.

### Checking enum returns

Use `#[contract(ensures(result == variant(Absent)))]` for a function
that directly returns a variant without fields. Other variants may
carry nested data. The compiler must emit a single assignment of the
empty aggregate to the return place followed by a return. The verifier
resolves `Absent` against the declared output type and checks the
variant index, discriminant and empty field list against the actual MIR.
An unknown variant, a payload or an extra write cannot establish this
contract. The `rust_transactions` integration test checks both a change
to the constructor and an independent change to the postcondition.

### Preserving enum payloads

Use `#[contract_derive_from(First, Second)]` on an enum to specify two
derived `From` conversions. For each listed variant the compiler resolves
the single field type and uses it to identify the corresponding
`From<Input>` implementation. The expected constructor comes from the
attribute, independently of the implementation body. Use
`#[contract(ensures(result == variant(First, arg0)))]` for a handwritten
conversion. Here `arg0` denotes the complete first argument.

The verifier follows whole-value moves and copies to the returned
aggregate. The checked statement compares the variant index, discriminant
and transferred value for every input token. It requires a direct
single-block construction without calls, field projections or cleanup
paths. An implicit unsizing coercion qualifies only if the complete input
and output types agree after erasing regions. Type-changing casts are
unsupported. Generic output types can qualify because the proof uses
the entire argument without inspecting its representation. Exit safety
and termination need separate proofs.

A shared reference to a single-field, non-dropping integer wrapper can
supply a complete scalar value to a derived `Clone` contract. Use
`ensures(result == self.0)` for a tuple struct. The extractor checks the
actual dereferenced type and field mapping before lowering that copy.

### Supported Clauses

- `requires(<expr>)`: optional precondition (at most one per attribute; combine
  multiple preconditions with `&&`). Defaults to `true` when omitted.
- `ensures(<expr>)`: optional postcondition (at most one per attribute; combine
  multiple postconditions with `&&`). At least one of `requires` or `ensures`
  must be present.

- For a mutable slice, vector or slice iterator, use the
  [sequence postconditions](rust-collections.md#inline-mir-contracts-for-sequence-operations)
  with `modifies` to specify the returned value and the mutation footprint.
- For a byte cursor, specify [partial consumption and rollback](rust-collections.md#partial-consumption-and-rollback)
  with a result and complete final state for every input length.
- `modifies(x)` declares the caller-visible scalar behind `x: &mut T`.
  Repeat the clause once per exclusive integer or boolean input. In a postcondition
  `x` denotes its final value, and `old(x)` denotes its entry value.

```rust
#[contract(
    modifies(x),
    ensures(result == old(x) && x == old(x).wrapping_add(1))
)]
pub fn advance(x: &mut u32) -> u32 {
    let before = *x;
    *x = before.wrapping_add(1);
    before
}
```

### Supported Expression Grammar

- Return value: `result` (valid only inside `ensures(...)` outside `old(...)`).
- Entry snapshot: `old(<expr>)` (valid once inside `ensures(...)`).
  A shared reference to an integer binds its referent as an input. Named
  integer fields such as `pair.left` bind the initial field value. This is
  also the value of `old(pair.left)` if the body updates an owned copy.
  Shared reads cannot observe writes through other parameters in this subset.
- Explicit arithmetic domain conversions:
  - `math(<expr>)`: mathematical integer arithmetic.
  - `machine(<expr>)`: source machine integer arithmetic.
  - Explicit wrapping method calls: `a.wrapping_add(b)`, `a.wrapping_sub(b)`,
    `a.wrapping_mul(b)`.
- Decimal and hexadecimal integer literals accept Rust integer suffixes
  through 128 bits. The extractor range-checks typed literals using the
  compiler target for `usize` and `isize`. The grammar also accepts booleans.
- Unary operators: `!`, `-`, `+`.
- Binary operators: `*`, `/`, `%`, `+`, `-`, `<<`, `>>`, `&`, `^`, `|`, `==`, `!=`, `<`, `<=`, `>`, `>=`,
  `&&`, `||`, `==>` (implication).
- Conditionals: `if <cond> { <then> } else { <else> }`.

Refer to fixed array inputs with a constant decimal index such as
`bytes[0]`. Dynamic indices in the Rust implementation require a bounds
proof, for example `requires(i < 2)` for a two-element array.

Use `bytes.len` to refer to the length of a shared byte slice. Fixed byte
observations such as `bytes[1]` can appear in postconditions when the
compiler has exposed that constant offset. Guard reads using the length,
for example `requires(bytes.len >= 2)`.

An immutable slice field of a shared struct also exposes its length. For
example, `self.items.len` corresponds to the metadata of the borrowed
`items: &[T]` field. The extractor follows the compiler's field index,
reference copy and shared reborrow into the slice length or emptiness
operation. Only the length is available through this projection. Reading
elements and mutating the field require additional evidence.

For supported enum inputs, `v.tag` denotes the logical discriminant.
Shared inputs can use dense wire codes declared out of numeric order.
For directly constructed fieldless results with unsigned representation,
`result` is the unsigned discriminant.
A variant with an integer payload binds it by variant name. For example,
`ensures(result == if v.tag == 0 { 0 } else { v.Some })` specifies an
`Option<u16>` unwrapped with a zero default. The receipt lists each tag and
payload binding. A witness must include a valid tag and the payload slots
in the recorded order. Only the active payload is read by the source body.

Use `x.cast_unsigned()` for the unsigned interpretation of a signed
machine value at the same width. An unsigned `NonZero` field in a shared
record denotes its nonzero integer value. The scalar input range and
counterexamples both exclude zero for this field. The extractor checks
the core type and its inherent `get` method.

Ordinary mathematical expressions use exact integer addition, subtraction
and multiplication. Signed division truncates toward zero. Explicit
`wrapping_add`, `wrapping_sub` and `wrapping_mul` preserve the low bits,
including for signed operands.

Machine shifts reduce the count modulo the width of the left operand. Use
a precondition such as `requires(n < 64)` to exclude a shift panic for a
64-bit value. The backend checks divisors in evaluated postcondition terms
for zero. Division in a precondition requires a positive literal divisor.

### Unsupported Positions and Diagnostics

The macro fails at compile time with span-located `compile_error!` diagnostics for:

- Malformed or empty clauses, unknown clause names, or unsupported syntax.
- Duplicate `requires(...)` or `ensures(...)` clauses in one attribute.
- Duplicate `#[contract(...)]` attributes on the same function.
- `result` or `old(...)` inside `requires(...)`, or nested `old(old(...))`.
- Non-function items (`struct`, `enum`, `trait`, `impl`, `mod`, `const`, `static`)
  and bodyless `fn` declarations ending in `;`.

## Inert HIR Metadata Encoding

The macro leaves the function signature and body completely unchanged and
attaches a versioned inert attribute:

```rust
#[doc = "cpp-contracts:v1:<base64(canonical-json)>"]
```

The decoded JSON object has fields:

- `schema_version`: `1`
- `macro_version`: crate version string (e.g. `"0.1.0"`)
- `requires`: array of normalized precondition expression strings
- `ensures`: array of normalized postcondition expression strings
- `modifies` lists exclusive input names when present

The Rust verification frontend (`rust/driver`) reads this attribute directly
from `rustc` HIR/TyCtxt on the compiler-selected `DefId`, checks the schema
version explicitly (rejecting missing or unsupported versions), and type-checks
every clause against the compiler-resolved function signature.

## Single atomic events

Use an explicit ordering for a direct call to an unsigned atomic word.

```rust
#[contract(
    ordering(Acquire), modifies(word),
    ensures(result == old(word) && word == (old(word) | mask))
)]
fn claim(word: &AtomicU64, mask: u64) -> u64 {
    word.fetch_or(mask, Ordering::Acquire)
}
```

Here `old(word)` denotes the value observed by the operation at its
linearization point. The postcondition describes the value written by this
event. Another thread may already have changed it when the function returns.
A load has an observation only and takes no `modifies` clause.

The order must match the compiler-resolved constant exactly. The source
obligation checks the equality of the declared and extracted order alongside
the scalar result and any update. This check alone establishes no
happens-before relationship between threads. The atomic operation semantics
are trusted at the Rust library boundary. Rattle checks the scalar transition
over arbitrary old values. It does not execute a concurrent memory model.

## Borrowed prefix results

A reader taking `(count: usize, buf: &mut &'a [u8])` and returning
`Result<&'a [u8], E>` can specify success and cursor length.

```rust
#[contract(
    modifies(buf),
    ensures(result == (count <= old(buf.len))
        && buf.len == if result { old(buf.len) - count } else { old(buf.len) })
)]
```

In this fragment `result` is the success flag. The compiler adapter requires
the returned success value to be the prefix produced by `split_at(count)`.
It admits only the matching suffix for a write through the exclusive cursor.
The entry length ranges from zero through the target's `isize::MAX`. The count
ranges over all `usize` values. A separate guard checks every executed split.
Error payload fields and the contents of individual bytes are outside this
logical signature.

## Exclusive record updates

For a flat record of integers and booleans with no destructor,
`modifies(self)` or `modifies(record)` expands to all the fields of the
exclusive input. Direct writes through that reference affect the named field
on the current path. A return supplies every field, including those left
unchanged. Each final field has a separate Rattle correspondence obligation.
For a method returning `()` the contract refers only to parameters and
state. Its generated scalar return is the constant zero and there is no
contract symbol named `result`.
