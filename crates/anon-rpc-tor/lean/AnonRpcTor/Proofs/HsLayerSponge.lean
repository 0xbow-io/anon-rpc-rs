/-
The byte sponge of keccak-kmac's specification (`Keccak.SpongeBytes`) in the steps
`RunningSha3` (`src/onion/crypt.rs`) takes: a run of octets that stays within one block
(`absorb_chunk`), a run of zeros (`absorb_zeros`), and the first octets squeezed out of a block
(`squeeze_head`). `RunningSha3::update` absorbs a slice a block at a time with `xor_into`,
`skip` absorbs the zeroed `Digest` field without touching the lanes, and `digest` pads and reads
the first 32 octets of the state, which for SHA3-256 (rate 136 octets) is the whole output.
-/
import Keccak.SpongeBytes

namespace AnonRpcTor.Proofs.HsSponge

open Keccak.SpongeBytes Keccak.Lanes

/-- The octets `vs` added into the state from octet `p` on, one at a time. -/
def xorList : Lanes → Nat → List UInt8 → Lanes
  | A, _, [] => A
  | A, p, v :: vs => xorList (xorByte A p v) (p + 1) vs

theorem xorByte_zero (A : Lanes) (p : Nat) : xorByte A p 0 = A := by
  unfold xorByte
  rw [xorBits_congr A (g := fun _ => false) (fun t _ => by simp), xorBits_false]

theorem absorb_append (R : Nat) (st : Lanes × Nat) (a b : List UInt8) :
    absorb R st (a ++ b) = absorb R (absorb R st a) b := by
  simp [absorb, List.foldl_append]

/-- A run of octets that ends at or before the end of the block. -/
theorem absorb_chunk (R : Nat) (vs : List UInt8) :
    ∀ (A : Lanes) (p : Nat), p < R → p + vs.length ≤ R →
    absorb R (A, p) vs =
      if p + vs.length = R then (keccakPL 24 (xorList A p vs), 0) else (xorList A p vs, p + vs.length) := by
  induction vs with
  | nil => intro A p hp _; simp [absorb, xorList]; omega
  | cons v vs ih =>
    intro A p hp hl
    simp only [List.length_cons] at hl
    simp only [absorb, List.foldl_cons]
    by_cases h : p + 1 = R
    · have hv : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv
      simp [absorbByte, h, xorList]
    · have e : absorbByte R (A, p) v = (xorByte A p v, p + 1) := by simp [absorbByte, h]
      rw [e]
      have := ih (xorByte A p v) (p + 1) (by omega) (by omega)
      simp only [absorb] at this
      rw [this]
      simp only [xorList, List.length_cons]
      rw [show p + 1 + vs.length = p + (vs.length + 1) by omega]

/-- A run of zeros shorter than a block leaves the lanes as they are, permuting once at the end
of the block if the run reaches it. -/
theorem absorb_zeros (R : Nat) (z : Nat) :
    ∀ (A : Lanes) (p : Nat), p < R → p + z < 2 * R →
    absorb R (A, p) (List.replicate z 0) =
      if p + z < R then (A, p + z) else (keccakPL 24 A, p + z - R) := by
  induction z with
  | zero => intro A p hp _; simp [absorb, hp]
  | succ z ih =>
    intro A p hp hz
    rw [List.replicate_succ]
    simp only [absorb, List.foldl_cons]
    by_cases h : p + 1 = R
    · have e : absorbByte R (A, p) 0 = (keccakPL 24 A, 0) := by
        simp [absorbByte, h, xorByte_zero]
      rw [e]
      have := ih (keccakPL 24 A) 0 (by omega) (by omega)
      simp only [absorb] at this
      rw [this]
      have h1 : 0 + z < R := by omega
      have h2 : ¬ (p + (z + 1) < R) := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 1; omega
    · have e : absorbByte R (A, p) 0 = (A, p + 1) := by simp [absorbByte, h, xorByte_zero]
      rw [e]
      have := ih A (p + 1) (by omega) (by omega)
      simp only [absorb] at this
      rw [this]
      rw [show p + 1 + z = p + (z + 1) by omega]

/-- The position of a sponge stays inside the block. -/
theorem absorb_lt (R : Nat) (hR : 0 < R) (vs : List UInt8) :
    ∀ st : Lanes × Nat, st.2 < R → (absorb R st vs).2 < R := by
  induction vs with
  | nil => intro st h; simpa [absorb] using h
  | cons v vs ih =>
    intro st h
    simp only [absorb, List.foldl_cons]
    apply ih
    unfold absorbByte
    split <;> simp <;> omega

/-- The first `n` octets squeezed from a fresh block of rate above `n`. -/
theorem squeeze_head (R : Nat) (A : Lanes) : ∀ (n p : Nat), p + n ≤ R →
    squeeze R n (A, p) = (List.range n).map (fun k => getByte A (p + k)) := by
  intro n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p hp
    simp only [squeeze]
    rw [if_neg (by omega), ih (p + 1) (by omega), List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

end AnonRpcTor.Proofs.HsSponge
