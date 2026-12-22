import Aead.Spec.Ctr
import AesGcm.Proofs.GcmCtrLoop

/-!
# Counter mode's keystream, in the forms the code computes

`Ctr.counter T1 j` is `[(int(T1) + j) mod 2^128]_128`, and the 32-bit increment `inc_32` that the
GCM kernels run agrees with it on a run of blocks that does not wrap the low 32 bits. `XorAt`
says that a buffer is another XOR the keystream from an octet offset, and composes over the
pieces a call splits its buffer into.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrMode

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr

/-- Appendix B.1's counter blocks in closed form. -/
theorem counter_eq (T1 : Block) (j : Nat) :
    Ctr.counter T1 j = ofInt ((int T1 + j) % 2 ^ 128) := by
  induction j with
  | zero => rw [Ctr.counter, Nat.add_zero, Nat.mod_eq_of_lt (int_lt T1), ofInt_int]
  | succ j ih =>
    rw [Ctr.counter, ih, Ctr.inc, int_ofInt _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_mod]
    congr 2

/-- Octet `i` of the keystream in closed form. -/
theorem keystream_eq (ciph : Block → Block) (T1 : Block) (i : Nat) :
    Ctr.keystream ciph T1 i =
      (ciph (ofInt ((int T1 + i / 16) % 2 ^ 128)))[i % 16]'(Nat.mod_lt _ (by decide)) := by
  simp only [Ctr.keystream, counter_eq]

/-- Inside a run that leaves the low 32 bits unwrapped, `inc_32` is the full increment. -/
theorem incN_run (c k : Nat) (hc : c < 2 ^ 128) (h : c % 2 ^ 32 + k < 2 ^ 32) :
    incN c k = (c + k) % 2 ^ 128 := by
  unfold incN
  rw [Nat.mod_eq_of_lt h]
  have e : c / 2 ^ 32 * 2 ^ 32 + c % 2 ^ 32 = c := Nat.div_add_mod' c _
  have : c + k < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

/-- `d` is `d0` XOR the keystream `ks` from octet `o`. -/
def XorAt (ks : Nat → UInt8) (o : Nat) (d0 d : List Std.U8) : Prop :=
  d.length = d0.length ∧ ∀ j < d.length, toU8 d[j]! = toU8 d0[j]! ^^^ ks (o + j)

theorem XorAt.nil (ks : Nat → UInt8) (o : Nat) : XorAt ks o [] [] := by
  simp [XorAt]

theorem getElem!_append_lt (a b : List Std.U8) (j : Nat) (h : j < a.length) :
    (a ++ b)[j]! = a[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left h]

theorem getElem!_append_ge (a b : List Std.U8) (j : Nat) (h : a.length ≤ j) :
    (a ++ b)[j]! = b[j - a.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right h]

theorem XorAt.append {ks : Nat → UInt8} {o : Nat} {a0 a b0 b : List Std.U8}
    (ha : XorAt ks o a0 a) (hb : XorAt ks (o + a0.length) b0 b) :
    XorAt ks o (a0 ++ b0) (a ++ b) := by
  obtain ⟨hal, ha⟩ := ha
  obtain ⟨hbl, hb⟩ := hb
  refine ⟨by simp [hal, hbl], fun j hj => ?_⟩
  by_cases hj' : j < a.length
  · rw [getElem!_append_lt _ _ _ hj', getElem!_append_lt _ _ _ (by omega)]
    exact ha j hj'
  · rw [getElem!_append_ge _ _ _ (by omega), getElem!_append_ge _ _ _ (by omega), hal,
      hb (j - a0.length) (by simp at hj; omega)]
    congr 2
    omega

theorem XorAt.offset {ks : Nat → UInt8} {o o' : Nat} {d0 d : List Std.U8} (h : o = o')
    (hx : XorAt ks o d0 d) : XorAt ks o' d0 d := h ▸ hx

end AesGcm.CtrMode
