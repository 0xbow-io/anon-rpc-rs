/-
sha2-hmac's hashers as the wasm32 `simd128` build compiles them: each step does what the host's
does, because sha2-hmac's package proves the two builds' functions equal. `RsaVerify.Transport` puts
these theorems in place of the host's.
-/
import RsaVerify.Wasm32.Transport
import Sha2Hmac.Proofs.Hash256
import Sha2Hmac.Proofs.Hash512
import Sha2Hmac.Proofs.Simd128

open Aeneas Aeneas.Std Result
open Sha2Hmac (w8)
open Sha2.Spec (Bytes.sha224 Bytes.sha256 Bytes.sha384 Bytes.sha512 Bytes.sha512_224
  Bytes.sha512_256 Sha256.HashValue Sha512.HashValue)

namespace rsa_verify.wasm32

theorem sha224_new_spec :
    sha2_hmac.sha256.Sha224.new ⦃ h => Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_224 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha256.Sha224.new = _ from _root_.sha2_hmac.simd128.sha256.Sha224.new.host_eq]
  exact Sha2Hmac.C256.sha224_new_spec

theorem sha224_update_spec (S0 : Sha256.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha256.Sha224)
    (data : Slice Std.U8) (hm : Sha2Hmac.C256.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha224.update h data
      ⦃ h' => Sha2Hmac.C256.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha256.Sha224.update = _ from
    _root_.sha2_hmac.simd128.sha256.Sha224.update.host_eq]
  exact Sha2Hmac.C256.sha224_update_spec S0 m h data hm hb

theorem sha224_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha256.Sha224)
    (hm : Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha224.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha224 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha256.Sha224.finalize = _ from
    _root_.sha2_hmac.simd128.sha256.Sha224.finalize.host_eq]
  exact Sha2Hmac.C256.sha224_finalize_spec m h hm hb

theorem sha256_new_spec :
    sha2_hmac.sha256.Sha256.new ⦃ h => Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_256 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha256.Sha256.new = _ from _root_.sha2_hmac.simd128.sha256.Sha256.new.host_eq]
  exact Sha2Hmac.C256.sha256_new_spec

theorem sha256_update_spec (S0 : Sha256.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha256.Sha256)
    (data : Slice Std.U8) (hm : Sha2Hmac.C256.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha256.update h data
      ⦃ h' => Sha2Hmac.C256.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha256.Sha256.update = _ from
    _root_.sha2_hmac.simd128.sha256.Sha256.update.host_eq]
  exact Sha2Hmac.C256.sha256_update_spec S0 m h data hm hb

theorem sha256_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha256.Sha256)
    (hm : Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha256.Sha256.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha256 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha256.Sha256.finalize = _ from
    _root_.sha2_hmac.simd128.sha256.Sha256.finalize.host_eq]
  exact Sha2Hmac.C256.sha256_finalize_spec m h hm hb

theorem sha384_new_spec :
    sha2_hmac.sha512.Sha384.new ⦃ h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_384 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha384.new = _ from _root_.sha2_hmac.simd128.sha512.Sha384.new.host_eq]
  exact Sha2Hmac.C512.sha384_new_spec

theorem sha384_update_spec (S0 : Sha512.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha512.Sha384)
    (data : Slice Std.U8) (hm : Sha2Hmac.C512.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha384.update h data
      ⦃ h' => Sha2Hmac.C512.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha384.update = _ from
    _root_.sha2_hmac.simd128.sha512.Sha384.update.host_eq]
  exact Sha2Hmac.C512.sha384_update_spec S0 m h data hm hb

theorem sha384_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha512.Sha384)
    (hm : Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_384 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha384.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha384 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha512.Sha384.finalize = _ from
    _root_.sha2_hmac.simd128.sha512.Sha384.finalize.host_eq]
  exact Sha2Hmac.C512.sha384_finalize_spec m h hm hb

theorem sha512_new_spec :
    sha2_hmac.sha512.Sha512.new ⦃ h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.new = _ from _root_.sha2_hmac.simd128.sha512.Sha512.new.host_eq]
  exact Sha2Hmac.C512.sha512_new_spec

theorem sha512_update_spec (S0 : Sha512.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha512.Sha512)
    (data : Slice Std.U8) (hm : Sha2Hmac.C512.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512.update h data
      ⦃ h' => Sha2Hmac.C512.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.update = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512.update.host_eq]
  exact Sha2Hmac.C512.sha512_update_spec S0 m h data hm hb

theorem sha512_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha512.Sha512)
    (hm : Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha512 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha512.Sha512.finalize = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512.finalize.host_eq]
  exact Sha2Hmac.C512.sha512_finalize_spec m h hm hb

theorem sha512_224_new_spec :
    sha2_hmac.sha512.Sha512_224.new
      ⦃ h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_224 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_224.new = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_224.new.host_eq]
  exact Sha2Hmac.C512.sha512_224_new_spec

theorem sha512_224_update_spec (S0 : Sha512.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha512.Sha512_224)
    (data : Slice Std.U8) (hm : Sha2Hmac.C512.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512_224.update h data
      ⦃ h' => Sha2Hmac.C512.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_224.update = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_224.update.host_eq]
  exact Sha2Hmac.C512.sha512_224_update_spec S0 m h data hm hb

theorem sha512_224_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha512.Sha512_224)
    (hm : Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512_224.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha512_224 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_224.finalize = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_224.finalize.host_eq]
  exact Sha2Hmac.C512.sha512_224_finalize_spec m h hm hb

theorem sha512_256_new_spec :
    sha2_hmac.sha512.Sha512_256.new
      ⦃ h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_256 [] h.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_256.new = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_256.new.host_eq]
  exact Sha2Hmac.C512.sha512_256_new_spec

theorem sha512_256_update_spec (S0 : Sha512.HashValue) (m : List Std.U8)
    (h : _root_.sha2_hmac.sha512.Sha512_256)
    (data : Slice Std.U8) (hm : Sha2Hmac.C512.Abs S0 m h.engine)
    (hb : m.length + data.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512_256.update h data
      ⦃ h' => Sha2Hmac.C512.Abs S0 (m ++ data.val) h'.engine ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_256.update = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_256.update.host_eq]
  exact Sha2Hmac.C512.sha512_256_update_spec S0 m h data hm hb

theorem sha512_256_finalize_spec (m : List Std.U8) (h : _root_.sha2_hmac.sha512.Sha512_256)
    (hm : Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha2_hmac.sha512.Sha512_256.finalize h ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map w8) = Bytes.sha512_256 (Sha2Hmac.Model.bytes (m.map w8)) ⦄ := by
  rw [show sha2_hmac.sha512.Sha512_256.finalize = _ from
    _root_.sha2_hmac.simd128.sha512.Sha512_256.finalize.host_eq]
  exact Sha2Hmac.C512.sha512_256_finalize_spec m h hm hb

end rsa_verify.wasm32
