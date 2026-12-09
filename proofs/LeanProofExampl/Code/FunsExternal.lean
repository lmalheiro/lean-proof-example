-- [lean_proof_exampl]: external functions.
-- Written by hand from FunsExternal_Template.lean, which Aeneas generates: it
-- declares as axioms the Rust library functions that Aeneas does not
-- translate. This file defines them instead, with the same names and types,
-- which Funs.lean uses. The definitions do not fail, and their results come
-- from `opaque` functions named after the Rust functions: Lean knows nothing
-- about these except their types, so the proofs hold whatever they compute.
-- This model is trusted: Lean does not check that the Rust functions do not
-- panic, or what the types of the `opaque` functions say about them.
module
public import Aeneas
public import LeanProofExampl.Code.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open lean_proof_exampl

/-! ## The model

Each `opaque` function below gives the result of the Rust function that it is
named after, and the definition of that Rust function, further down, returns
it. Its type is the type of that result in `FunsExternal_Template.lean`,
without Aeneas's `Result`: the Rust function does not panic.
`splitWhitespace` and `parseU32` say how their types differ.

The specifications, in `Specs.lean`, use these functions too. Unlike an axiom,
an `opaque` declaration needs a value of its type, which Lean checks: so these
declarations cannot be contradictory. -/

namespace Model

/-- What `std::fs::read_to_string(path)` returns: the contents of the file at
`path`, or an error. This is the file system. -/
opaque readToString (path : std.path.Path) :
    core.result.Result String core.io.error.Error :=
  .Ok ""

/-- What `Deref::deref(s)` returns: the `str` that the `String` `s`
dereferences to. Rust calls it implicitly: `content.split_whitespace()` is
`content.deref().split_whitespace()`. -/
opaque deref (s : String) : Str := Slice.new U8

/-- The words that the iterator `s.split_whitespace()` returns, in order: in
Rust, `s.split_whitespace().collect::<Vec<&str>>()`. A word is never empty, so
there are at most as many words as bytes.

The template declares `split_whitespace`, which returns the iterator, and the
iterator's `next` method. Below, the iterator is the list of the words that it
has not returned yet: so a loop over it ends. -/
opaque splitWhitespace (s : Str) : {ws : List Str // ws.length ≤ s.length} :=
  ⟨[], by simp⟩

/-- What `w.parse::<u32>()` returns: the value of `w` as a `u32`, or why it is
not one. It is an `Except`, Lean's equivalent of Rust's `Result`, so that the
specifications can parse a list of words with `List.mapM`. -/
opaque parseU32 (w : Str) : Except core.num.error.ParseIntError U32 :=
  .ok default

end Model

/-! ## The Rust functions -/

/-- [core::convert::{impl core::convert::AsRef<U> for &'_0 T}::as_ref]:
    Source: '/rustc/library/core/src/convert/mod.rs', lines 719:4-719:26
    Name pattern: [core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref]
    Visibility: public

    Model: `<&T as AsRef<U>>::as_ref` calls `<T as AsRef<U>>::as_ref`. -/
@[rust_fun "core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref"]
def Shared0T.Insts.CoreConvertAsRef.as_ref
  {T : Type _} {U : Type _} (AsRefInst : core.convert.AsRef T U) :
  T → Result U :=
  AsRefInst.as_ref

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u32}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1649:12-1649:68; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1881:0-1881:57
    Name pattern: [core::num::{core::str::traits::FromStr<u32, core::num::error::ParseIntError>}::from_str]
    Visibility: public

    Model: `Model.parseU32`. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u32, core::num::error::ParseIntError>}::from_str"]
def U32.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
  Result (core.result.Result Std.U32 core.num.error.ParseIntError) :=
  ok (match Model.parseU32 s with
    | .ok n => .Ok n
    | .error e => .Err e)

/-- [core::str::iter::{impl core::iter::traits::iterator::Iterator<&'a str> for core::str::iter::SplitWhitespace<'a>}::next]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 1313:4-1313:41
    Name pattern: [core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::SplitWhitespace<'a>, &'a str>}::next]
    Visibility: public

    Model: returns the next word, if any. -/
@[rust_fun
  "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::SplitWhitespace<'a>, &'a str>}::next"]
def
  core.str.iter.SplitWhitespace.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next
  (iter : core.str.iter.SplitWhitespace) :
  Result ((Option Str) × core.str.iter.SplitWhitespace) :=
  match iter with
  | [] => ok (none, [])
  | w :: ws => ok (some w, ws)

/-- [core::str::{str}::split_whitespace]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 1231:4-1231:57
    Name pattern: [core::str::{str}::split_whitespace]
    Visibility: public

    Model: an iterator over `Model.splitWhitespace s`. -/
@[rust_fun "core::str::{str}::split_whitespace"]
def core.str.Str.split_whitespace (s : Str) :
  Result core.str.iter.SplitWhitespace :=
  ok (Model.splitWhitespace s).val

/-- [core::str::{str}::parse]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 2797:4-2797:56
    Name pattern: [core::str::{str}::parse]
    Visibility: public

    Model: `s.parse::<F>()` calls `F::from_str(s)`. -/
@[rust_fun "core::str::{str}::parse"]
def core.str.Str.parse
  {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst :
  core.str.traits.FromStr F Clause0_Err) :
  Str → Result (core.result.Result F Clause0_Err) :=
  traitsFromStrInst.from_str

/-- [std::fs::read_to_string]:
    Source: '/rustc/library/std/src/fs.rs', lines 396:0-396:68
    Name pattern: [std::fs::read_to_string]
    Visibility: public

    Model: `Model.readToString`. -/
@[rust_fun "std::fs::read_to_string"]
def std.fs.read_to_string
  {P : Type _} (coreconvertAsRefPPathInst : core.convert.AsRef P std.path.Path)
  (p : P) :
  Result (core.result.Result String core.io.error.Error) := do
  let path ← coreconvertAsRefPPathInst.as_ref p
  ok (Model.readToString path)

/-- [std::path::{impl core::convert::AsRef<std::path::Path> for std::path::Path}::as_ref]:
    Source: '/rustc/library/std/src/path.rs', lines 3873:4-3873:29
    Name pattern: [std::path::{core::convert::AsRef<std::path::Path, std::path::Path>}::as_ref]
    Visibility: public

    Model: the identity. -/
@[rust_fun
  "std::path::{core::convert::AsRef<std::path::Path, std::path::Path>}::as_ref"]
def std.path.Path.Insts.CoreConvertAsRefPath.as_ref (p : std.path.Path) :
  Result std.path.Path :=
  ok p

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2946:4-2946:27
    Name pattern: [alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref]
    Visibility: public

    Model: `Model.deref`. -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) :
  Result Str :=
  ok (Model.deref s)
