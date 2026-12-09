-- [lean_proof_exampl]: external types.
-- Written by hand from TypesExternal_Template.lean, which Aeneas generates:
-- the Rust library types that Aeneas does not translate. The types whose
-- values the proofs never look into are `opaque`. The others are modelled by
-- a Lean type; this model is trusted, as it is not checked against Rust.
module
public import Aeneas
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

/-- [core::io::error::Error]
    Source: '/rustc/library/core/src/io/error.rs', lines 87:0-87:16
    Name pattern: [core::io::error::Error]
    Visibility: public -/
@[rust_type "core::io::error::Error"]
opaque core.io.error.Error : Type

/-- [core::num::error::ParseIntError]
    Source: '/rustc/library/core/src/num/error.rs', lines 69:0-69:24
    Name pattern: [core::num::error::ParseIntError]
    Visibility: public -/
@[rust_type "core::num::error::ParseIntError"]
opaque core.num.error.ParseIntError : Type

/-- [core::str::iter::SplitWhitespace]
    Source: '/rustc/library/core/src/str/iter.rs', lines 1278:0-1278:30
    Name pattern: [core::str::iter::SplitWhitespace]
    Visibility: public

    Model: the words that the iterator has not returned yet. -/
@[rust_type "core::str::iter::SplitWhitespace"]
abbrev core.str.iter.SplitWhitespace : Type := List Str

/-- [std::path::Path]
    Source: '/rustc/library/std/src/path.rs', lines 2352:0-2352:15
    Name pattern: [std::path::Path]
    Visibility: public -/
@[rust_type "std::path::Path"]
opaque std.path.Path : Type
