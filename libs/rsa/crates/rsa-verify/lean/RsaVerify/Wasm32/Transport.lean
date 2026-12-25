/-
`carry_over_rsa_wasm32`: a theorem of the host's proofs, carried by `EccField.Transport` to the
wasm32 `simd128` build's extraction (`RsaVerify.Transport.config`). The two extractions are the
namespaces `rsa_verify` and `rsa_verify.wasm32`.
-/
import RsaVerify.Transport
import RsaVerify.Wasm32.Funs

open Lean Elab Command

namespace RsaVerify.Wasm32.Transport

elab "carry_over_rsa_wasm32 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver (RsaVerify.Transport.config `wasm32 `Wasm32) theorems)

end RsaVerify.Wasm32.Transport
