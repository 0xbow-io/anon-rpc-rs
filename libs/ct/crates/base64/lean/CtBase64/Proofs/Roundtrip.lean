/-
Decoding inverts encoding, on lists: the bytes that four symbol values give (`decW`) regroup into
the same values, and the symbol values of `group` decode back to the bytes. Together with the
counts below, these turn the kernels' results into `Encodes`.
-/
import CtBase64.Proofs.Decode

open Aeneas Aeneas.Std Result

namespace ct_base64

theorem group_at (v : List Std.U8) (q p : Nat) (hp : p < 4) :
    group v (4 * q + p) =
      if p = 0 then byteAt v (3 * q) / 4
      else if p = 1 then byteAt v (3 * q) % 4 * 16 + byteAt v (3 * q + 1) / 16
      else if p = 2 then byteAt v (3 * q + 1) % 16 * 4 + byteAt v (3 * q + 2) / 64
      else byteAt v (3 * q + 2) % 64 := by
  unfold group
  rw [show (4 * q + p) / 4 = q by omega, show (4 * q + p) % 4 = p by omega]

theorem byteAt_lt (bs : List Std.U8) (j : Nat) : byteAt bs j < 256 := by
  unfold byteAt; split
  · have := (bs[j]! : Std.U8).hBounds; scalar_tac
  · omega

theorem group_lt (bs : List Std.U8) (k : Nat) : group bs k < 64 := by
  have := byteAt_lt bs (3 * (k / 4)); have := byteAt_lt bs (3 * (k / 4) + 1)
  have := byteAt_lt bs (3 * (k / 4) + 2)
  simp only [group]; split_ifs <;> omega

theorem byteAt_past (bs : List Std.U8) (j : Nat) (hj : bs.length ≤ j) : byteAt bs j = 0 := by
  unfold byteAt; split <;> omega

/-- Bytes that decode from values below 64 regroup into those values. -/
theorem group_decW (v : List Std.U8) (w : Nat → Nat) (hw : ∀ j, w j < 64)
    (hb : ∀ k, byteAt v k = decW w k) (k : Nat) : group v k = w k := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 4 ∧ k = 4 * q + p := ⟨k / 4, k % 4, by omega, by omega⟩
  rw [group_at v q p hp, hb, hb, hb, show 3 * q = 3 * q + 0 by rfl, decW_at w q 0 (by omega),
    decW_at w q 1 (by omega), decW_at w q 2 (by omega)]
  have := hw (4 * q); have := hw (4 * q + 1); have := hw (4 * q + 2); have := hw (4 * q + 3)
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- The symbol values of `v`'s encoding, zero past its last symbol, decode back to `v`. -/
theorem decW_group (v : List Std.U8) (k : Nat) :
    decW (fun j => if j < symbolCount v.length then group v j else 0) k = byteAt v k := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 3 ∧ k = 3 * q + p := ⟨k / 3, k % 3, by omega, by omega⟩
  rw [decW_at _ q p hp]
  have g0 : group v (4 * q) = byteAt v (3 * q) / 4 := by simpa using group_at v q 0 (by omega)
  have g1 : group v (4 * q + 1) = byteAt v (3 * q) % 4 * 16 + byteAt v (3 * q + 1) / 16 := by
    simpa using group_at v q 1 (by omega)
  have g2 : group v (4 * q + 2) = byteAt v (3 * q + 1) % 16 * 4 + byteAt v (3 * q + 2) / 64 := by
    simpa using group_at v q 2 (by omega)
  have g3 : group v (4 * q + 3) = byteAt v (3 * q + 2) % 64 := by
    simpa using group_at v q 3 (by omega)
  rw [g0, g1, g2, g3]
  have hx := byteAt_lt v (3 * q); have hy := byteAt_lt v (3 * q + 1)
  have hz := byteAt_lt v (3 * q + 2)
  have px : v.length ≤ 3 * q → byteAt v (3 * q) = 0 := byteAt_past v _
  have py : v.length ≤ 3 * q + 1 → byteAt v (3 * q + 1) = 0 := byteAt_past v _
  have pz : v.length ≤ 3 * q + 2 → byteAt v (3 * q + 2) = 0 := byteAt_past v _
  unfold symbolCount
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> simp only [↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    Nat.add_zero] <;> split_ifs <;> omega

/-- The number of bytes that `L` symbols decode to. -/
def decLen (L : Nat) : Nat := 3 * (L / 4) + 3 * (L % 4) / 4

theorem symbolCount_mod (n : Nat) : symbolCount n % 4 ≠ 1 := by unfold symbolCount; omega

theorem decLen_symbolCount (n : Nat) : decLen (symbolCount n) = n := by
  unfold decLen symbolCount; omega

theorem symbolCount_decLen (L : Nat) (h : L % 4 ≠ 1) : symbolCount (decLen L) = L := by
  unfold decLen symbolCount; omega

theorem get_append (l1 l2 : List Std.U8) (k : Nat) :
    (l1 ++ l2)[k]! = if k < l1.length then l1[k]! else l2[k - l1.length]! := by
  by_cases h : k < l1.length
  · simp [getElem!_def, List.getElem?_append_left h, h]
  · simp [getElem!_def, List.getElem?_append_right (Nat.le_of_not_lt h), h]

theorem getElem!_take' (l : List Std.U8) (n j : Nat) (hj : j < n) : (l.take n)[j]! = l[j]! := by
  simp [getElem!_def, hj]

theorem getElem!_drop' (l : List Std.U8) (n j : Nat) : (l.drop n)[j]! = l[n + j]! := by
  simp [getElem!_def, List.getElem?_drop]

theorem value_take (al : Alphabet) (l : List Std.U8) (n j : Nat) (hj : j < n) :
    value al (l.take n) j = value al l j := by
  unfold value; rw [getElem!_take' l n j hj]

theorem valid_take (al : Alphabet) (l : List Std.U8) (n j : Nat) (hj : j < n) :
    Valid al (l.take n) j ↔ Valid al l j := by
  unfold Valid; rw [getElem!_take' l n j hj]

theorem value_drop (al : Alphabet) (l : List Std.U8) (n j : Nat) :
    value al (l.drop n) j = value al l (n + j) := by
  unfold value; rw [getElem!_drop']

theorem valid_drop (al : Alphabet) (l : List Std.U8) (n j : Nat) :
    Valid al (l.drop n) j ↔ Valid al l (n + j) := by
  unfold Valid; rw [getElem!_drop']

theorem decByte_take (al : Alphabet) (l : List Std.U8) (B k : Nat) (hk : k < 3 * B) :
    decByte al (l.take (4 * B)) k = decByte al l k := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 3 ∧ k = 3 * q + p := ⟨k / 3, k % 3, by omega, by omega⟩
  rw [decByte_eq, decByte_eq, decW_at _ q p hp, decW_at _ q p hp,
    value_take al l _ _ (by omega), value_take al l _ (4 * q + 1) (by omega),
    value_take al l _ (4 * q + 2) (by omega), value_take al l _ (4 * q + 3) (by omega)]

theorem decByte_drop (al : Alphabet) (l : List Std.U8) (B k : Nat) :
    decByte al (l.drop (4 * B)) k = decByte al l (3 * B + k) := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 3 ∧ k = 3 * q + p := ⟨k / 3, k % 3, by omega, by omega⟩
  rw [decByte_eq, decByte_eq, show 3 * B + (3 * q + p) = 3 * (B + q) + p by omega,
    decW_at _ _ _ hp, decW_at _ _ _ hp]
  simp only [value_drop, Nat.mul_add, Nat.add_assoc]

end ct_base64
