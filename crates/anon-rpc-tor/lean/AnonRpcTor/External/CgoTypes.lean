/-
The external types the cgo group's functions reach. Each `opaque` is the Aeneas template's placeholder,
to be replaced by a definition that matches the Rust documentation or binds to the proved crate's
own extraction: a placeholder says nothing about the code, so no theorem may rest on one.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

end anon_rpc_tor
