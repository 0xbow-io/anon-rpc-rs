/-
Ed25519 on a wasm32 build with `simd128`. The extraction covers `src/lib.rs` again, with
sha2-hmac's `simd128` SHA-512 under it (`Ed25519.Simd128.FunsExternal`). Its functions are the
wasm32 build's with one SHA-512 in place of the other, and sha2-hmac's package proves the two
SHA-512s equal, so `carry_def` proves every function equal to the wasm32 build's and the theorems
of `Ed25519.Wasm32.Proofs.CarryOver` hold here.
-/
import Ed25519.Simd128.Funs
import Ed25519.Wasm32.Proofs.CarryOver
import Sha2Hmac.Proofs.Simd128

open Aeneas Aeneas.Std Result

namespace ed25519.wasm32.simd128

theorem sha2_hmac.sha512.Sha512.new.host_eq :
    @sha2_hmac.sha512.Sha512.new = @ed25519.wasm32.sha2_hmac.sha512.Sha512.new :=
  _root_.sha2_hmac.simd128.sha512.Sha512.new.host_eq.trans
    _root_.sha2_hmac.wasm32.sha512.Sha512.new.host_eq.symm

theorem sha2_hmac.sha512.Sha512.update.host_eq :
    @sha2_hmac.sha512.Sha512.update = @ed25519.wasm32.sha2_hmac.sha512.Sha512.update :=
  _root_.sha2_hmac.simd128.sha512.Sha512.update.host_eq.trans
    _root_.sha2_hmac.wasm32.sha512.Sha512.update.host_eq.symm

theorem sha2_hmac.sha512.Sha512.finalize.host_eq :
    @sha2_hmac.sha512.Sha512.finalize = @ed25519.wasm32.sha2_hmac.sha512.Sha512.finalize :=
  _root_.sha2_hmac.simd128.sha512.Sha512.finalize.host_eq.trans
    _root_.sha2_hmac.wasm32.sha512.Sha512.finalize.host_eq.symm

carry_def SigningKey.from_seed from ed25519.wasm32
carry_def SigningKey.public_key from ed25519.wasm32
carry_def SigningKey.sign from ed25519.wasm32
carry_def SigningKey.sign_unhardened from ed25519.wasm32
carry_def verify from ed25519.wasm32
carry_def verify_strict from ed25519.wasm32
carry_def verify_strict_secret from ed25519.wasm32

open Ecc25519 Ecc25519.Edwards Ecc.Spec
open _root_.ecc_25519 (octets)
open _root_.ecc_25519.wasm32 (PtRepr)

/-- `from_seed`: the key pair of RFC 8032 §5.1.5. -/
theorem from_seed_key (seed : Array Std.U8 32#usize) :
    SigningKey.from_seed seed ⦃ key => KeyOf key (octets seed) ⦄ := by
  rw [SigningKey.from_seed.host_eq]
  exact CarryOver.from_seed_key seed

/-- `sign_unhardened` is RFC 8032 §5.1.6's signature. -/
theorem sign_unhardened_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign_unhardened key message ⦃ out =>
      octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ := by
  rw [SigningKey.sign_unhardened.host_eq]
  exact CarryOver.sign_unhardened_spec key sk hk message hm

/-- `sign` returns RFC 8032 §5.1.6's signature or reports `FaultDetected`; it never returns
another signature. -/
theorem sign_hardened_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign key message ⦃ r =>
      (∀ out, r = .Ok out → octets out = Ed25519.sign sha512L sk (sOctets message)) ∧
      (∀ e, r = .Err e → e = Error.FaultDetected) ⦄ := by
  rw [SigningKey.sign.host_eq]
  exact CarryOver.sign_hardened_spec key sk hk message hm

/-- `sign` returns RFC 8032 §5.1.6's signature. -/
theorem sign_ok_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign key message ⦃ r =>
      ∃ out, r = .Ok out ∧ octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ := by
  rw [SigningKey.sign.host_eq]
  exact CarryOver.sign_ok_spec key sk hk message hm

/-- `verify` is RFC 8032's cofactored verification. The code multiplies by `k mod L` where the
specification multiplies by `k`, and `[8L]P = O` (`curve_smul_8L`) equates the two. -/
theorem verify_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify pub message sig ⦃ r =>
      (r = .Ok () ↔ Ed25519.verify sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  rw [verify.host_eq]
  exact CarryOver.verify_spec pub message sig hm

/-- `verify_strict` accepts exactly when Stellar's verifier, `verifyStellar`, does. -/
theorem verify_strict_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify_strict pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  rw [verify_strict.host_eq]
  exact CarryOver.verify_strict_spec pub message sig hm

/-- `verify_strict_secret` accepts exactly when `verifyStellar` does. -/
theorem verify_strict_secret_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify_strict_secret pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  rw [verify_strict_secret.host_eq]
  exact CarryOver.verify_strict_secret_spec pub message sig hm

end ed25519.wasm32.simd128
