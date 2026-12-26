/-
sha2-hmac's SHA-512 as wasm32 without `simd128` compiles it: each step does what the host's does,
because sha2-hmac's package proves the two builds' functions equal. `Transport` puts these theorems
in place of the host's.
-/
import Ed25519.Wasm32.FunsExternal
import Sha2Hmac.Proofs.Hash512
import Sha2Hmac.Proofs.Wasm32

open Aeneas Aeneas.Std Result
open Sha2Hmac (w8)
open Sha2Hmac.C512 (Abs)
open Sha2.Spec (Bytes.sha512 Sha512.HashValue Sha512.H0_512)

namespace ed25519.wasm32

theorem sha512_new_spec : sha2_hmac.sha512.Sha512.new ⦃ h => Abs Sha512.H0_512 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.new = _ from _root_.sha2_hmac.wasm32.sha512.Sha512.new.host_eq]
  exact Sha2Hmac.C512.sha512_new_spec

theorem sha512_update_spec (S0 : Sha512.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha512.Sha512) (data : Slice Std.U8) (hm : Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.update = _ from
    _root_.sha2_hmac.wasm32.sha512.Sha512.update.host_eq]
  exact Sha2Hmac.C512.sha512_update_spec S0 m h data hm hb

theorem sha512_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha512.Sha512)
    (hm : Abs Sha512.H0_512 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha512 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.finalize = _ from
    _root_.sha2_hmac.wasm32.sha512.Sha512.finalize.host_eq]
  exact Sha2Hmac.C512.sha512_finalize_spec m h hm hb

end ed25519.wasm32
