import Sha2Hmac.Proofs.Hash512

/-!
# MGF1's mask on byte lists

`gL` is RFC 8017's `T` after some number of counters, and `Masked` says a buffer is another with
`T`'s first bytes XORed in. Both loops that compute MGF1 keep it: `mgf1_xor`'s, one digest at a
time, and the paired one of each hash engine.
-/

open Aeneas Aeneas.Std Result
open sha2_hmac

namespace Sha2Hmac.HmacP

/-- The specification hash on byte lists. -/
def hl (Hs : Sha2.Spec.HashFunction) (l : List UInt8) : List UInt8 :=
  (Hs.hash (Model.bytes l)).data.toList

theorem bytes_toList (x : ByteArray) : Model.bytes x.data.toList = x := by
  apply ByteArray.ext; simp [Model.bytes]

theorem bytes_hl (Hs : Sha2.Spec.HashFunction) (l : List UInt8) :
    Model.bytes (hl Hs l) = Hs.hash (Model.bytes l) := bytes_toList _

theorem w8_xor (x y : Std.U8) : w8 (x ^^^ y) = w8 x ^^^ w8 y := rfl

theorem hl_len (Hs : Sha2.Spec.HashFunction) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (l : List UInt8) : (hl Hs l).length = Hs.L := by
  simp [hl, hHL]

theorem wipe_bytes_spec (s : Slice Std.U8) : wipe.wipe_bytes s ⦃ _ => True ⦄ := by
  unfold wipe.wipe_bytes
  step*

theorem wipe_words32_spec (w : Array Std.U32 8#usize) : wipe.wipe_words32 w ⦃ _ => True ⦄ := by
  simp [wipe.wipe_words32]

theorem wipe_words64_spec (w : Array Std.U64 8#usize) : wipe.wipe_words64 w ⦃ _ => True ⦄ := by
  simp [wipe.wipe_words64]

attribute [step] wipe_bytes_spec wipe_words32_spec wipe_words64_spec

end Sha2Hmac.HmacP

namespace Sha2Hmac.Mgf1P

open HmacP

/-- `T` of RFC 8017 appendix B.2.1 after the counters `0` to `n - 1`, on byte lists. -/
def gL (Hs : Sha2.Spec.HashFunction) (seed : List UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => gL Hs seed n ++ hl Hs (seed ++ Model.beBytes 4 n)

section Model
variable (Hs : Sha2.Spec.HashFunction) (seed : List UInt8)

theorem gL_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (n : Nat) :
    (gL Hs seed n).length = n * Hs.L := by
  induction n with
  | zero => simp [gL]
  | succ n ih => rw [gL, List.length_append, ih, hl_len Hs hHL, Nat.succ_mul]

theorem gL_add (c k : Nat) : ∃ X, gL Hs seed (c + k) = gL Hs seed c ++ X := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ hl Hs (seed ++ Model.beBytes 4 (c + k)), by
      rw [← Nat.add_assoc, gL, hX, List.append_assoc]⟩

theorem take_gL (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c d Lo : Nat)
    (hc : Lo ≤ c * Hs.L) (hd : Lo ≤ d * Hs.L) :
    (gL Hs seed c).take Lo = (gL Hs seed d).take Lo := by
  have key : ∀ c d, c ≤ d → Lo ≤ c * Hs.L →
      (gL Hs seed c).take Lo = (gL Hs seed d).take Lo := by
    intro c d hcd hc
    obtain ⟨X, hX⟩ := gL_add Hs seed c (d - c)
    rw [show d = c + (d - c) by omega, hX,
      List.take_append_of_le_length (by rw [gL_len Hs seed hHL]; exact hc)]
  rcases Nat.le_total c d with h | h
  · exact key c d h hc
  · exact (key d c h hd).symm

end Model

theorem get_set (l : List Std.U8) (k j : Nat) (x : Std.U8) (hk : k < l.length) :
    (l.set k x)[j]! = if j = k then x else l[j]! := by
  by_cases h : j = k
  · subst h
    simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hk,
      Option.getD_some]
  · simp only [h, ↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem get!_eq {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem get_append {α} [Inhabited α] (a b : List α) (j : Nat) :
    (a ++ b)[j]! = if j < a.length then a[j]! else b[j - a.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem!_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

theorem get_take {α} [Inhabited α] (l : List α) (n j : Nat) (h : j < n) : (l.take n)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem map_get (l : List Std.U8) (j : Nat) : (l.map w8)[j]! = w8 l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem max_blocks_spec : mgf1.MGF1_MAX_BLOCKS ⦃ x => x.val = 2 ^ 32 ⦄ := by
  unfold mgf1.MGF1_MAX_BLOCKS
  apply WP.spec_mono (U64.ShiftLeft_IScalar_spec 1#u64 32#i32 (by decide) (by decide))
  rintro z ⟨hz, _⟩
  rw [hz]
  simp [Nat.shiftLeft_eq, U64.size, IScalar.toNat, U64.numBits]

/-- `out` is `data` with the first `off` bytes of `T` after `c` counters XORed in. -/
def Masked (Hs : Sha2.Spec.HashFunction) (seed : List UInt8) (data out : List Std.U8) (c off : Nat) :
    Prop :=
  out.length = data.length ∧ ∀ j, (out.map w8)[j]! =
    if j < off then (data.map w8)[j]! ^^^ (gL Hs seed c)[j]! else (data.map w8)[j]!

theorem masked_zero (Hs : Sha2.Spec.HashFunction) (seed : List UInt8) (data : List Std.U8) :
    Masked Hs seed data data 0 0 := ⟨rfl, fun j => by simp⟩

/-- XORing the digest of counter `c` after the first `c` keeps `Masked`. -/
theorem masked_step (Hs : Sha2.Spec.HashFunction) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (seed : List UInt8) (data d d1 : List Std.U8) (c off off1 : Nat) (dig : List UInt8)
    (hm : Masked Hs seed data d c off) (hoff : off = c * Hs.L)
    (hdig : dig = hl Hs (seed ++ Model.beBytes 4 c)) (hl1 : d1.length = d.length)
    (h1 : ∀ j, (d1.map w8)[j]! = if off ≤ j ∧ j < off1 then (d.map w8)[j]! ^^^ dig[j - off]!
      else (d.map w8)[j]!) (hle : off ≤ off1) : Masked Hs seed data d1 (c + 1) off1 := by
  obtain ⟨hdl, hd⟩ := hm
  refine ⟨hl1.trans hdl, fun j => ?_⟩
  have hgc : (gL Hs seed (c + 1))[j]! = if j < off then (gL Hs seed c)[j]! else dig[j - off]! := by
    rw [gL, get_append, gL_len Hs _ hHL, ← hoff, hdig]
  rw [h1 j, hgc, hd j]
  by_cases h2 : j < off
  · simp [h2, show ¬ off ≤ j by omega, show j < off1 by omega]
  · by_cases h3 : j < off1
    · simp [h2, h3, show off ≤ j by omega]
    · simp [h2, h3]

/-- Once the counters cover the buffer, how many there were doesn't matter. -/
theorem masked_cover (Hs : Sha2.Spec.HashFunction) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (seed : List UInt8) (data out : List Std.U8) (c c' : Nat)
    (hm : Masked Hs seed data out c data.length) (hc : data.length ≤ c * Hs.L)
    (hc' : data.length ≤ c' * Hs.L) : Masked Hs seed data out c' data.length := by
  refine ⟨hm.1, fun j => ?_⟩
  rw [hm.2 j]
  split
  · next hj =>
    congr 1
    rw [← get_take _ data.length j hj, ← get_take (gL _ _ _) data.length j hj,
      take_gL Hs _ hHL c _ _ hc hc']
  · rfl

end Sha2Hmac.Mgf1P
