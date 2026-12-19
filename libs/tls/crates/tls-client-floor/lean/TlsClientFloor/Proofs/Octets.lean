import TlsClientFloor.Proofs.Bridge

/-!
# Octet strings as lists

The TLS specification's octet strings are `ByteArray`s and the curve and ML-KEM specifications' are
lists. These lemmas read one as the other.
-/

open Aeneas Aeneas.Std Result

namespace TlsClientFloor

open TlsClient TlsClient.CodecP

theorem toList_loop (b : ByteArray) : ∀ n i r, b.size - i = n →
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  have hs : b.data.toList.length = b.size := Array.length_toList
  intro n
  induction n with
  | zero =>
    intro i r h
    unfold ByteArray.toList.loop
    rw [if_neg (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ n ih =>
    intro i r h
    have hi : i < b.data.toList.length := by omega
    unfold ByteArray.toList.loop
    rw [if_pos (by omega), ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hi]
    have : b.get! i = b.data.toList[i] := by
      change b.data[i]! = _
      rw [getElem!_pos b.data i (by simpa using hi)]
      simp
    rw [this]; simp

/-- `ByteArray.toList` is the list of its octets. -/
theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop b _ 0 [] rfl]; simp

theorem bs_toList (l : List Std.U8) : (bs l).toList = l.map w8 := by rw [toList_eq, bs_data]

theorem ofList_map (l : List Std.U8) : Tls.Spec.ofList (l.map w8) = bs l := rfl

theorem w8_ofNat (x : Std.U8) : UInt8.ofNat x.val = w8 x := by
  apply UInt8.toNat_inj.mp
  rw [w8_toNat, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)

theorem map_ofNat (l : List Std.U8) : l.map (fun b => UInt8.ofNat b.val) = l.map w8 :=
  List.map_congr_left fun x _ => w8_ofNat x

theorem foldlM_loop {β : Type} (f : β → UInt8 → β) (b : ByteArray) (h : b.size ≤ b.size) :
    ∀ i j a, i + j = b.size →
      ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) b b.size h i j a =
        (b.data.toList.drop j).foldl f a := by
  have hs : b.data.toList.length = b.size := Array.length_toList
  intro i
  induction i with
  | zero =>
    intro j a hj
    unfold ByteArray.foldlM.loop
    rw [dif_neg (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ i ih =>
    intro j a hj
    unfold ByteArray.foldlM.loop
    rw [dif_pos (by omega), List.drop_eq_getElem_cons (by omega), List.foldl_cons]
    exact ih (j + 1) _ (by omega)

/-- The TLS specification's big-endian integer is SEC 1's. -/
theorem bytesToNat_eq (b : ByteArray) :
    Tls.Spec.bytesToNat b = Ecc.Spec.octetsToInteger b.toList := by
  rw [toList_eq]
  unfold Tls.Spec.bytesToNat Ecc.Spec.octetsToInteger ByteArray.foldl ByteArray.foldlM
  rw [dif_pos (le_refl _)]
  exact foldlM_loop _ b (le_refl _) (b.size - 0) 0 0 (by omega)

end TlsClientFloor
