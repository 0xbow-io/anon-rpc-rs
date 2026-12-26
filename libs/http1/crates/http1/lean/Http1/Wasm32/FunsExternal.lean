/-
The functions the wasm32 extraction leaves external: `<&[T]>::default` and
`Option::unwrap_or_default`. Neither has a `#[cfg]` on the target, so inside the namespace
`http1.wasm32` their names resolve to the host extraction's (`Http1.FunsExternal`). `check.sh`
fails when the extraction needs any other.
-/
module
public import Aeneas
public import Http1.Wasm32.Types
public import Http1.FunsExternal
