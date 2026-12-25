/-
The host's theorems, carried over to the wasm32 extraction with `simd128` (`EccEcdsa.Transport`) on
top of sha2-hmac's proofs for the target. Each lands under `ecc_ecdsa.wasm32`, with the code names
of that namespace in its statement: the DER signature decoder and encoder, and RFC 6979's nonces.
-/
import EccEcdsa.Wasm32.Transport
import EccEcdsa.Proofs.Nonces
import EccEcdsa.Proofs.DerEncode
import EccEcdsa.Proofs.DerSignature

carry_over_ecdsa_wasm32
  ecc_ecdsa.Der.decode_signature_spec ecc_ecdsa.Der.encode_signature_spec ecc_ecdsa.Rfc.new_spec
  ecc_ecdsa.Rfc.candidate_spec ecc_ecdsa.Rfc.reject_spec ecc_ecdsa.Rfc.max_candidates_eq
