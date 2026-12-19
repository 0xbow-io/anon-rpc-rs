import Sha2Hmac.Proofs.Inst512

/-!
# Lemmas the HMAC-based derivations share

Byte-list and slice facts, and the clone of a keyed HMAC, that MGF1 here and the HKDF, PBKDF2 and
scrypt packages beside this one use.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.Common

open HmacP

theorem extract_bytes (l : List UInt8) (n : Nat) :
    (Model.bytes l).extract 0 n = Model.bytes (l.take n) := by
  apply ByteArray.ext
  simp [Model.bytes]

theorem ceil_cover (L Lo : Nat) (hL : 0 < L) : Lo ≤ (Lo + L - 1) / L * L := by
  have h1 := Nat.div_add_mod (Lo + L - 1) L
  have h2 := Nat.mod_lt (Lo + L - 1) hL
  rw [Nat.mul_comm] at h1
  omega

theorem w8_ofNat (x : Std.U8) : w8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [w8_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

section Rust
variable {H D S : Type} {inst : hash.HashFunction H D S} {Hs : Sha2.Spec.HashFunction}
  {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop} {dv : D → List Std.U8}

theorem clone_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8) (mac : hmac.Hmac H D S)
    (h : HAbs Hs Abs KS K m mac) :
    hmac.Hmac.Insts.CoreCloneClone.clone inst.corecloneCloneInst inst mac ⦃ mac' =>
      HAbs Hs Abs KS K m mac' ⦄ := by
  obtain ⟨ki, ko, hki, hko, hin, hout⟩ := h
  have hc := law.clone
  have hsc := law.state_clone
  unfold hmac.Hmac.Insts.CoreCloneClone.clone hmac.KeyedState.Insts.CoreCloneClone.clone
  step with hc _ _ hin as ⟨t, ht⟩
  step with hsc _ _ hout as ⟨ks, hks⟩
  exact ⟨ki, ko, hki, hko, ht, hks⟩

end Rust

theorem setSlice_take {α} (l s : List α) (o : Nat) (h : o + s.length ≤ l.length) :
    (l.setSlice! o s).take (o + s.length) = l.take o ++ s := by
  have h1 : (l.take o ++ s).length = o + s.length := by simp; omega
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
    List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1])]

/-- Hides list facts from `scalar_tac`, whose preprocessing loops on them. -/
def Hide (p : Prop) : Prop := p

end Sha2Hmac.Common
