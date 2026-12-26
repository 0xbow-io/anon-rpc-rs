/-
FIPS 186-5 §6.4.1 step 2's integer of a hash, for a curve whose order has `8 k` bits: the integer
of the hash's leftmost `k` octets, or of the whole of a shorter hash.
-/
import EccEcdsa.Proofs.DerDecode
import Ecc.Spec.Ecdsa

open Ecc.Spec

namespace ecc_ecdsa.Digest

theorem octets_append (a b : Bytes) :
    octetsToInteger (a ++ b) = octetsToInteger a * 256 ^ b.length + octetsToInteger b := by
  induction a with
  | nil => simp [octetsToInteger]
  | cons x a ih =>
    rw [List.cons_append, Der.octets_cons, ih, Der.octets_cons, List.length_append, pow_add]
    ring

/-- The leftmost octets, by a shift of the octets after them. -/
theorem octets_shift (a b : Bytes) :
    octetsToInteger (a ++ b) / 2 ^ (8 * b.length) = octetsToInteger a := by
  have hb := Der.octets_lt b
  rw [octets_append, pow_mul]
  generalize b.length = k at hb ⊢
  have e : (2 ^ 8 : Nat) = 256 := by norm_num
  rw [e, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, add_zero]

/-- `bits2int` of a hash of any length is the integer of its leftmost `k` octets. -/
theorem bitsToInt_eq (n k : Nat) (hn : Ecdsa.bitLen n = 8 * k) (H : Bytes) :
    Ecdsa.bitsToInt n H = octetsToInteger (H.take k) := by
  unfold Ecdsa.bitsToInt
  simp only [hn]
  by_cases h : 8 * k ≥ 8 * H.length
  · rw [ite_eq_left h, List.take_of_length_le (by omega)]
  · rw [ite_eq_right h]
    have hs := octets_shift (H.take k) (H.drop k)
    rw [List.take_append_drop, List.length_drop] at hs
    rw [← hs, show 8 * H.length - 8 * k = 8 * (H.length - k) by omega]

end ecc_ecdsa.Digest
