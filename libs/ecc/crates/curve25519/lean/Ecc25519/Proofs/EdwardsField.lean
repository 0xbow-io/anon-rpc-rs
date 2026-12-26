/-
The facts about `F = ZMod p` that make Edwards25519's addition law complete: `d` is not a square
and `−1` is. Non-residuosity is Euler's criterion, `d^((p − 1)/2) = −1`, which `powMod` checks by
square-and-multiply in the kernel.
-/
import Ecc25519.Proofs.Sqrt
import Ecc25519.Proofs.CurveEdwards

namespace Ecc25519

/-- `b^e mod m` by square-and-multiply over the `fuel` low bits of `e`. -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    let r := powMod m fuel (b * b % m) (e / 2)
    if e % 2 = 1 then r * b % m else r

theorem powMod_eq (m : Nat) : ∀ fuel b e, e < 2 ^ fuel → powMod m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e he; simp at he; subst he; simp [powMod]
  | succ n ih =>
    intro b e he
    have hh : e / 2 < 2 ^ n := by rw [pow_succ] at he; omega
    simp only [powMod, ih _ _ hh]
    have hb : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [pow_mul, sq]
    rw [← Nat.pow_mod, hb]
    split
    · rw [Nat.mod_mul_mod, ← pow_succ]
      congr 2
      omega
    · congr 2
      omega

theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h
  have h' : ((2 : Nat) : F) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  unfold p at h'
  norm_num at h'

/-- `d` of RFC 8032 §5.1 in `F`. -/
def dE : F := (Ecc.Spec.Ed25519.d : F)

theorem d_pow_half : dE ^ (p / 2) = -1 := by
  have h : Ecc.Spec.Ed25519.d ^ (p / 2) % p = p - 1 := by
    rw [← powMod_eq p 255 _ _ (by unfold p; norm_num)]
    decide +kernel
  unfold dE
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_sub (by unfold p; norm_num),
    ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem dE_ne_zero : dE ≠ 0 := by
  intro h
  have := d_pow_half
  rw [h, zero_pow (by unfold p; norm_num)] at this
  exact absurd this.symm (neg_ne_zero.mpr one_ne_zero)

theorem dE_not_sq : ∀ t : F, t ^ 2 ≠ dE := by
  intro t ht
  have hs : IsSquare dE := ⟨t, by rw [← ht, sq]⟩
  rw [ZMod.euler_criterion p dE_ne_zero, d_pow_half] at hs
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F
  exact h2 (by linear_combination -hs)

end Ecc25519
