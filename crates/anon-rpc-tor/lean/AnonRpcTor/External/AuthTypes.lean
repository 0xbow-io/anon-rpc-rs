/-
The external types the auth group's functions reach, each bound to the proved crate's own
extraction: the same Lean type, so the crate's theorems speak about the values the extraction here
passes around.
-/
module
public import Aeneas
public import Ct.Types
public import KeccakKmac.Types
public import RsaVerify.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

end anon_rpc_tor
