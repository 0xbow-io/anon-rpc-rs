/-
Facts about the specification's prime field `Ecc.Spec.Fp` that the code's proofs meet: the
value of `pow` is the integer power modulo `p`, and for a prime `p ≥ 3` the specification's
inverse by the extended Euclidean algorithm is the code's inverse by Fermat's little theorem,
`a^(p-2) mod p`, zero included.
-/
import Ecc.Spec.PrimeField
import Mathlib

namespace ecc_field

open Ecc.Spec

variable {p : Nat} [NeZero p]

theorem fp_one_val : (1 : Fp p).val = 1 % p := rfl

theorem fp_mul_val (a b : Fp p) : (a * b).val = a.val * b.val % p := rfl

theorem fp_add_val (a b : Fp p) : (a + b).val = (a.val + b.val) % p := rfl

omit [NeZero p] in
theorem fp_ext {a b : Fp p} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

theorem fp_pow_val (a : Fp p) (e : Nat) : (Fp.pow a e).val = a.val ^ e % p := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [Fp.pow]
    split
    · rename_i h; subst h; rw [pow_zero]; rfl
    · rename_i h
      have hh := ih (e / 2) (by omega)
      have he : e = e / 2 * 2 + e % 2 := (Nat.div_add_mod' e 2).symm
      split
      · rename_i ho
        simp only [fp_mul_val, hh]
        conv => rhs; rw [he, ho, pow_add, pow_mul, pow_one, sq]
        simp [Nat.mul_mod]
      · rename_i ho
        have ho : e % 2 = 0 := by omega
        simp only [fp_mul_val, hh]
        conv => rhs; rw [he, ho, add_zero, pow_mul, sq]
        simp [Nat.mul_mod]

/-- The invariant of the specification's Euclidean algorithm: the coefficients stay those of
`a` modulo `p`, so the result times `a` is the gcd. -/
theorem euclid_spec (a : Nat) (r' : Nat) :
    ∀ r s s' : Nat, (s : ZMod p) * a = r → (s' : ZMod p) * a = r' →
      (Fp.euclid p r r' s s' : ZMod p) * a = Nat.gcd r r' := by
  induction r' using Nat.strong_induction_on with
  | _ r' ih =>
    intro r s s' hs hs'
    rw [Fp.euclid]
    split
    · rename_i h; subst h; simpa using hs
    · rename_i h
      have hg : Nat.gcd r r' = Nat.gcd r' (r % r') := by
        rw [Nat.gcd_comm r r', Nat.gcd_rec r' r, Nat.gcd_comm]
      rw [hg]
      apply ih (r % r') (Nat.mod_lt _ (by omega)) r' s' _ hs'
      have hlt : r / r' * s' % p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))
      have hd := Nat.mod_add_div r r'
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_mod]
      have hr : (r : ZMod p) = ((r % r' : Nat) : ZMod p) + r' * (r / r' : Nat) := by
        conv_lhs => rw [← hd]
        push_cast; ring
      rw [hr] at hs
      push_cast at hs hs' ⊢
      rw [ZMod.natCast_self]
      linear_combination hs - ((r / r' : Nat) : ZMod p) * hs'

/-- For a prime `p ≥ 3`, the specification's inverse is `a^(p-2) mod p`, zero included. -/
theorem fp_inv_val (hp : p.Prime) (hp3 : 3 ≤ p) (a : Fp p) :
    (Fp.inv a).val = a.val ^ (p - 2) % p := by
  have := Fact.mk hp
  show Fp.euclid p p a.val 0 1 % p = _
  rcases Nat.eq_zero_or_pos a.val with h0 | hpos
  · rw [h0, Fp.euclid, dite_eq_left_of_eq_true (eq_self 0), zero_pow (by omega), Nat.zero_mod]
  · have hcop : Nat.gcd p a.val = 1 :=
      (Nat.Coprime.gcd_eq_one (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos a.isLt)))
    have hs := euclid_spec (p := p) a.val a.val p 0 1 (by simp) (by simp)
    rw [hcop, Nat.cast_one] at hs
    have ha0 : (a.val : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hpos a.isLt
    have hf := ZMod.pow_card_sub_one_eq_one ha0
    rw [← ZMod.natCast_eq_natCast_iff']
    have hsplit : p - 1 = (p - 2) + 1 := by omega
    rw [hsplit, pow_succ] at hf
    push_cast
    linear_combination (a.val : ZMod p) ^ (p - 2) * hs - (↑(Fp.euclid p p a.val 0 1) : ZMod p) * hf

end ecc_field
