/-
Octet strings and wipes, as the Edwards proofs here and the X25519 and Ed25519 packages read them:
an extracted octet as the specification's, the little-endian integers of both kinds of octet
string, and a wipe of an array of `Plain` items.
-/
import Ecc25519.Proofs.Basic

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc.Spec

/-- The little-endian integer of a list of octets. -/
def leL (l : List Std.U8) : Nat := l.foldr (fun x acc => x.val + 256 * acc) 0

theorem leNat_eq {n : Std.Usize} (b : Array Std.U8 n) : leNat b = leL b.val := rfl

theorem mapM_const {T : Type} (d : T) (l : List T) :
    l.mapM (fun _ => (ok d : Result T)) = ok (List.replicate l.length d) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, ih]
    simp only [bind_tc_ok, pure_tc_eq, List.length_cons, List.replicate_succ]

/-- An octet of the extracted code as the specification's octet. -/
def w8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

/-- An array of octets as the specification's octet string, in the same order. -/
def octets {n : Std.Usize} (a : Array Std.U8 n) : Bytes := a.val.map w8

theorem w8_toNat (x : Std.U8) : (w8 x).toNat = x.val := rfl

theorem w8_eq_ofNat (x : Std.U8) : w8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat.inj
  rw [w8_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

/-- The little-endian integer of a specification octet string. -/
def leU (l : Bytes) : Nat := l.foldr (fun x acc => x.toNat + 256 * acc) 0

theorem leU_map (l : List Std.U8) : leU (l.map w8) = leL l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (w8 x).toNat + 256 * leU (l.map w8) = x.val + 256 * leL l
    rw [ih, w8_toNat]

theorem leL_byte : ∀ (l : List Std.U8) (i : Nat), i < l.length →
    leL l / 2 ^ (8 * i) % 256 = (l[i]!).val
  | [], i, h => by simp at h
  | x :: l, i, h => by
    show (x.val + 256 * leL l) / 2 ^ (8 * i) % 256 = _
    cases i with
    | zero =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by scalar_tac)]
      rfl
    | succ i =>
      rw [show 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) by ring, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (show x.val < 256 by scalar_tac),
        zero_add, leL_byte l i (by simp at h; omega)]
      rfl

theorem field_bytes_eq : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl

/-- A wipe of an array of `Plain` items returns. -/
theorem wipe_spec {T : Type} {N : Std.Usize} (P : ct_wipe.wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket P) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe ct_wipe.wipe.Wipe.Blanket
    ct_wipe.wipe.Wipe.Blanket.wipe
  simp only [hd, mapM_const, bind_ok, List.length_replicate]
  rw [dif_pos (by simp), WP.spec_ok]; trivial

end ecc_25519
