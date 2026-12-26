/-
The twiddle table of `src/ntt.rs`: each entry `ZETAS[k]`, `k = 1, …, 255`, is FIPS 204's
`zetas[k]` times the Montgomery factor `2^32` modulo `q`, and lies in `[-(q - 1)/2, (q - 1)/2]`.
The kernel checks the 255 entries against the specification's definition of `zetas`.
-/
import MlDsaVerify.Proofs.RoundingTable
import MlDsa.Spec.Ntt

open Aeneas Aeneas.Std
open ml_dsa_verify

namespace MlDsaVerify

/-- Whether `ZETAS[i]` is `zetas[i] · 2^32 mod q`, centered. -/
def zetaOk (i : Nat) : Bool :=
  let z := (ntt.ZETAS.val[i]!).val
  decide ((z - ((MlDsa.Spec.zetas i).val : Int) * 4294967296) % 8380417 = 0) &&
    decide (-4190208 ≤ z ∧ z ≤ 4190208)

theorem zetas_check : allRange zetaOk 9 1 255 = true := by
  decide +kernel

theorem zetas_table (k : Nat) (h1 : 1 ≤ k) (h2 : k < 256) :
    ((ntt.ZETAS.val[k]!).val - ((MlDsa.Spec.zetas k).val : Int) * 4294967296) % 8380417 = 0 ∧
      -4190208 ≤ (ntt.ZETAS.val[k]!).val ∧ (ntt.ZETAS.val[k]!).val ≤ 4190208 := by
  have := allRange_spec _ 9 1 255 zetas_check (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at this
  simp only [zetaOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2.1, this.2.2⟩
