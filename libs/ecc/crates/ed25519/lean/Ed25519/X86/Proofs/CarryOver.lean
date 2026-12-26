/-
The Ed25519 theorems of the host proofs for the x86_64 build, written out. `Carried.lean`
carries each proof over, and this file states what it proved, so the statements below are read
and checked as any other: every code name in them is `ed25519.x86`'s, the extraction for
`x86_64-apple-darwin`, and every specification name is the one the host theorems use.
`key_of` spells out what the compound relation `KeyOf` says on x86_64.
-/
import Ed25519.X86.Proofs.Carried

open Aeneas Aeneas.Std Result

namespace ed25519.x86.CarryOver

open Ecc25519 Ecc25519.Edwards Ecc.Spec
open _root_.ecc_25519 (octets toPt)
open _root_.ecc_25519.x86 (PtRepr)
open _root_.ecc_field (val)

theorem key_of (key : SigningKey) (sk : Bytes) :
    KeyOf key sk ↔
      octets key.public = Ed25519.encodePoint
        (Ed25519.curve.smul (Ed25519.secretScalar (sha512L sk)) Ed25519.curve.g) ∧
      octets key.prefix = (sha512L sk).drop 32 ∧
      _root_.ecc_25519.x86.scalar.SRepr key.scalar (Ed25519.secretScalar (sha512L sk) % Ed25519.L) ∧
      PtRepr key.point
        (toPt (Ed25519.curve.smul (Ed25519.secretScalar (sha512L sk)) Ed25519.curve.g)) :=
  Iff.rfl

/-! ## Ed25519 -/

/-- `from_seed`: the key pair of RFC 8032 §5.1.5. -/
theorem from_seed_key (seed : Array Std.U8 32#usize) :
    SigningKey.from_seed seed ⦃ key => KeyOf key (octets seed) ⦄ :=
  ed25519.x86.from_seed_key seed

/-- `sign_unhardened` is RFC 8032 §5.1.6's signature. -/
theorem sign_unhardened_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign_unhardened key message ⦃ out =>
      octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ :=
  ed25519.x86.sign_unhardened_spec key sk hk message hm

/-- `sign` returns RFC 8032 §5.1.6's signature or reports `FaultDetected`; it never returns
another signature. -/
theorem sign_hardened_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign key message ⦃ r =>
      (∀ out, r = .Ok out → octets out = Ed25519.sign sha512L sk (sOctets message)) ∧
      (∀ e, r = .Err e → e = Error.FaultDetected) ⦄ :=
  ed25519.x86.sign_hardened_spec key sk hk message hm

/-- `sign` returns RFC 8032 §5.1.6's signature. -/
theorem sign_ok_spec (key : SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    SigningKey.sign key message ⦃ r =>
      ∃ out, r = .Ok out ∧ octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ :=
  ed25519.x86.sign_ok_spec key sk hk message hm

/-- `verify` is RFC 8032's cofactored verification. The code multiplies by `k mod L` where the
specification multiplies by `k`, and `[8L]P = O` (`curve_smul_8L`) equates the two. -/
theorem verify_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify pub message sig ⦃ r =>
      (r = .Ok () ↔ Ed25519.verify sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ :=
  ed25519.x86.verify_spec pub message sig hm

/-- `verify_strict` accepts exactly when Stellar's verifier, `verifyStellar`, does. -/
theorem verify_strict_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify_strict pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ :=
  ed25519.x86.verify_strict_spec pub message sig hm

/-- `verify_strict_secret` accepts exactly when `verifyStellar` does. -/
theorem verify_strict_secret_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    verify_strict_secret pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ :=
  ed25519.x86.verify_strict_secret_spec pub message sig hm

/-- `from_seed`: the key pair of RFC 8032 §5.1.5. -/
theorem from_seed_spec (seed : Array Std.U8 32#usize) :
    SigningKey.from_seed seed ⦃ sk =>
      octets sk.public =
        Ed25519.encodePoint (Ed25519.curve.smul (Ed25519.secretScalar (sha512L (octets seed)))
          Ed25519.curve.g) ∧
      octets sk.prefix = (sha512L (octets seed)).drop 32 ∧
      _root_.ecc_25519.x86.scalar.SRepr sk.scalar
        (Ed25519.secretScalar (sha512L (octets seed)) % Ed25519.L) ∧
      PtRepr sk.point
        (toPt (Ed25519.curve.smul (Ed25519.secretScalar (sha512L (octets seed))) Ed25519.curve.g))
      ⦄ :=
  ed25519.x86.from_seed_spec seed

end ed25519.x86.CarryOver
