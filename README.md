# Verified Rust with Charon, Aeneas and Lean

A small, complete example of formally verifying Rust code.
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust functions in
[`src/lib.rs`](src/lib.rs) into Lean 4.
[`proofs/LeanProofExampl/Specs.lean`](proofs/LeanProofExampl/Specs.lean)
states what they do, and
[`proofs/LeanProofExampl/Proofs.lean`](proofs/LeanProofExampl/Proofs.lean)
proves it.

## What is proved

| Function | Assumes | Proved |
| --- | --- | --- |
| `midpoint(lo, hi)` | `lo <= hi` | It does not overflow, and it returns exactly `(lo + hi) / 2`. |
| `binary_search(v, x)` | `v` is sorted | It terminates without panicking. It returns `Some(i)` with `v[i] == x` if `x` occurs in `v`, and `None` otherwise. |
| `bubble_sort(v)` | nothing | It terminates without panicking, and it returns the elements of `v` sorted in non-decreasing order. |
| `open_and_sort(path)` | the model of the Rust library, see below | It terminates without panicking. It returns `Err(FileOpen)` if the file cannot be read, `Err(ParseError)` if a word of the file is not a `u32`, and otherwise `Ok(v)`, where `v` holds the numbers of the file, sorted. |

The specifications, as stated in
[`Specs.lean`](proofs/LeanProofExampl/Specs.lean):

```lean
def MidpointSpec : Prop :=
  ∀ (lo hi : Usize), lo.val ≤ hi.val →
    midpoint lo hi ⦃ m => m.val = (lo.val + hi.val) / 2 ⦄

def BinarySearchSpec : Prop :=
  ∀ (v : Slice U32) (x : U32), v.val.Pairwise (· ≤ ·) →
    binary_search v x ⦃ r =>
      match r with
      | some i => i.val < v.length ∧ v.val[i.val]! = x
      | none => x ∉ v.val ⦄

def BubbleSortSpec : Prop :=
  ∀ (v : alloc.vec.Vec U32),
    bubble_sort v ⦃ r => r.val.Pairwise (· ≤ ·) ∧ r.val.Perm v.val ⦄

def OpenAndSortSpec : Prop :=
  ∀ (filename : std.path.Path),
    open_and_sort filename ⦃ r =>
      match Model.readToString filename with
      | .Err _ => r = .Err .FileOpen
      | .Ok content =>
        match (Model.splitWhitespace (Model.deref content)).val.mapM Model.parseU32 with
        | .error _ => r = .Err .ParseError
        | .ok ns => ∃ v, r = .Ok v ∧ v.val.Pairwise (· ≤ ·) ∧ v.val.Perm ns ⦄
```

`f args ⦃ r => P r ⦄` means that `f args` terminates without failing, and
that its result `r` satisfies `P r`. `lo.val` is the value of the machine
integer `lo` as an unbounded natural number, and `v.val` is the list of the
elements of the slice `v`. `r.val.Perm v.val` means that `r` and `v` have the
same elements, counted with multiplicity.

`Specs.lean` contains no proofs, so it is the only Lean file you need to read
to know what is guaranteed. `Proofs.lean` proves the specifications as
`midpoint_spec : MidpointSpec`, `binary_search_spec : BinarySearchSpec`,
`bubble_sort_spec : BubbleSortSpec` and `open_and_sort_spec : OpenAndSortSpec`,
and Lean rejects the build if any of them is missing or wrong.

### The model of the Rust library

`open_and_sort` calls Rust library functions that Aeneas does not translate:
`std::fs::read_to_string`, the conversion of a `String` to `str`,
`str::split_whitespace` and its iterator, and `str::parse::<u32>`. Aeneas
declares them as axioms in `Code/FunsExternal_Template.lean`.
[`Code/FunsExternal.lean`](proofs/LeanProofExampl/Code/FunsExternal.lean)
defines them instead, with the same names and types. The definitions do not
fail, and their results come from `opaque` functions named after the Rust
functions: Lean knows nothing about these except their types.

- `Model.readToString path` is what `std::fs::read_to_string(path)` returns:
  the contents of the file at `path`, or an error. It is the file system.
- `Model.deref s` is the `str` that the `String` `s` dereferences to. Rust
  calls `deref` implicitly in `content.split_whitespace()`, and Aeneas makes
  the call explicit.
- `(Model.splitWhitespace s).val` is the list of the words that
  `s.split_whitespace()` returns, in order. The model represents the iterator
  by the list of the words that it has not returned yet, so the loop ends. The
  type of `Model.splitWhitespace` also says that there are at most as many
  words as bytes, as a word is never empty: the proof needs it to show that
  the `Vec` of numbers cannot overflow.
- `Model.parseU32 w` is what `w.parse::<u32>()` returns: the value of `w` as a
  `u32`, or the `ParseIntError` that says why it is not one. It is an
  `Except`, Lean's equivalent of Rust's `Result`.

So `OpenAndSortSpec` holds whatever these functions compute. It does not say
which numbers a file holds: that is up to Rust's `split_whitespace` and
`parse`. The model is trusted, like Aeneas's translation: Lean does not check
that these Rust functions do not panic, or that there are at most as many
words as bytes. But the model cannot be contradictory: unlike an axiom, an
`opaque` declaration needs a value of its type, which Lean checks.

The loop is written as a `for` loop rather than `.map(..).collect()`, because
Aeneas's Lean library does not model the `map` and `collect` methods of
iterators yet: the Lean code it generates for them does not compile.

## How it works

```
src/lib.rs ──Charon──▶ LLBC ──Aeneas──▶ Lean model ◀── proofs ──Lean──▶ ✔
```

1. **Charon** hooks into the Rust compiler and exports the crate's MIR as
   LLBC (Low-Level Borrow Calculus), in `target/lean_proof_exampl.llbc`.
2. **Aeneas** translates the LLBC into pure Lean functions, in
   [`proofs/LeanProofExampl/Code/Funs.lean`](proofs/LeanProofExampl/Code/Funs.lean).
   Each Rust operation that can panic returns a `Result`, which is a failure
   exactly when the Rust code would panic. For example, `midpoint` becomes
   (comments added):

   ```lean
   def midpoint (lo : Std.Usize) (hi : Std.Usize) : Result Std.Usize := do
     let i ← hi - lo        -- fails if hi < lo
     let i1 ← i / 2#usize
     lo + i1                -- fails if the sum overflows
   ```

   The `while` loop of `binary_search` becomes the recursive function
   `binary_search_loop`, and `v[mid]` becomes `Slice.index_usize v mid`,
   which fails if `mid` is out of bounds.
3. **Lean** checks the proofs. They mostly use Aeneas's tactics: `step`
   applies the specification of each operation or function call, and
   `scalar_tac` proves the arithmetic side conditions. The loop is proved by
   well-founded recursion on `hi - lo`, with this invariant: every element of
   `v[..lo]` is `< x`, and every element of `v[hi..]` is `> x`.

Aeneas declares the library functions it does not translate in
`Code/FunsExternal_Template.lean` (and their types in
`Code/TypesExternal_Template.lean`), as axioms. `make extract` regenerates
these templates, which are not committed. The model imports
`Code/FunsExternal.lean` and `Code/TypesExternal.lean` instead, which are
written by hand from the templates: they replace the axioms with definitions
and `opaque` declarations (see "The model of the Rust library" above).

## Try to break it

Change the body of `midpoint` to the textbook `(lo + hi) / 2`, then run
`make extract verify`. Lean rejects `midpoint_spec`, because it cannot prove
that `lo + hi` fits in a `usize`:

```
unsolved goals
case hmax
lo hi : Usize
h : ↑lo ≤ ↑hi
⊢ ↑lo + ↑hi ≤ Usize.max
```

This is the overflow bug that sat unnoticed in the JDK's binary search for
years. A test catches it only if someone thinks of the right input; the proof
covers every input.

## Running it

You need [rustup](https://rustup.rs),
[elan](https://github.com/leanprover/elan) (Lean's version manager), `make`
and `curl`. The prebuilt Aeneas release supports Linux (x86-64 and aarch64)
and macOS (Apple silicon).

| Command | What it does |
| --- | --- |
| `make verify` | Checks the proofs. It needs only Lean. The first run downloads the Aeneas Lean library and the Mathlib cache, about 8 GB in `proofs/.lake/`. |
| `make setup` | Downloads the pinned Aeneas release, which includes a matching Charon, into `.tools/` and checks its SHA-256. Also installs the Rust nightly that Charon needs. |
| `make extract` | Regenerates the Lean model from `src/lib.rs`. Run it after changing the Rust code, then run `make verify`. If the Rust code calls new library functions, also add models of them to the `*External.lean` files, from their declarations in the `*External_Template.lean` files. |
| `make test` | Runs the Rust tests. |
| `make` | Runs `test`, `extract` and `verify`. |

The generated Lean code is committed, so checking the proofs needs neither
Charon nor Aeneas.

## Layout

```
src/lib.rs                      the verified Rust code, with tests
src/main.rs                     a small demo program
proofs/LeanProofExampl/Code/    the Lean model, generated by Aeneas (do not edit),
                                except *External.lean: the model of the Rust
                                library functions it uses, written by hand
proofs/LeanProofExampl/Specs.lean    the specifications, without proofs
proofs/LeanProofExampl/Proofs.lean   the proofs
proofs/lakefile.toml            the Lean project; pins the Aeneas Lean library
scripts/setup.sh                installs Charon and Aeneas
Makefile                        the pipeline
```

## Versions

Everything is pinned to the Aeneas release
[`nightly-2026.12.02-c5d8af8`](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.02-c5d8af8),
which bundles Charon 0.1.332. The proofs use Lean `v4.36.0` and Mathlib
`v4.36.0`. Charon runs on Rust `nightly-2026-11-25`; the crate itself builds
with stable Rust.

The Aeneas binary and the Aeneas Lean library must come from the same
release. To upgrade, change these together:

- `AENEAS_TAG`, the SHA-256 values and `RUST_NIGHTLY` in `scripts/setup.sh`
  (`RUST_NIGHTLY` is in the release's `rust-toolchain` file),
- `rev` in `proofs/lakefile.toml`,
- `proofs/lean-toolchain`, which must match the release's
  `backends/lean/lean-toolchain`.

Then run `make setup`, `cd proofs && lake update`, and `make`. A newer Aeneas
may generate different code or rename tactics, so the proofs may need changes.

## Further reading

- [The Aeneas tutorial](https://github.com/AeneasVerif/aeneas/tree/main/tests/lean/Tutorial),
  which also covers mutable borrows, recursive data types and traits.
- [The Aeneas documentation](https://github.com/AeneasVerif/aeneas/tree/main/documentation),
  including a tactics reference.
