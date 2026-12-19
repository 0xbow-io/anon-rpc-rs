/-
The table behind `Rounding.lean`: the reference implementation's division-free `r₁` equals FIPS
204's on every `c = ⌈r / 128⌉` with `r < q`, for both values of `γ₂`. The kernel evaluates both
forms on all 65,474 values of `c`, splitting the range in halves so that its recursion stays
shallow.
-/
import MlDsaVerify.Proofs.Basic

namespace MlDsaVerify

/-- The reference implementation's `r₁` for `2γ₂ = (q - 1)/16`, from `c = ⌈r / 128⌉`. -/
def rustHigh32 (c : Int) : Int := ((c * 1025 + 2097152) / 4194304) % 16

/-- FIPS 204's `r₁` for `2γ₂ = (q - 1)/16`, from `c = ⌈r / 128⌉`. -/
def specHigh32 (c : Int) : Int :=
  let t := (128 * c + 261887) / 523776
  if t = 16 then 0 else t

/-- The reference implementation's `r₁` for `2γ₂ = (q - 1)/44`, from `c = ⌈r / 128⌉`. -/
def rustHigh88 (c : Int) : Int :=
  let t := (c * 11275 + 8388608) / 16777216
  if t > 43 then 0 else t

/-- FIPS 204's `r₁` for `2γ₂ = (q - 1)/44`, from `c = ⌈r / 128⌉`. -/
def specHigh88 (c : Int) : Int :=
  let t := (128 * c + 95231) / 190464
  if t = 44 then 0 else t

/-- Whether `p` holds on `lo, …, lo + n - 1`, splitting the range in halves `d` times, so that
the kernel's recursion stays `d` deep. -/
def allRange (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, n => n == 0 || (n == 1 && p lo)
  | d + 1, lo, n =>
    if n ≤ 1 then n == 0 || p lo
    else allRange p d lo (n / 2) && allRange p d (lo + n / 2) (n - n / 2)

theorem allRange_spec (p : Nat → Bool) (d lo n : Nat) (h : allRange p d lo n = true) :
    ∀ i < n, p (lo + i) = true := by
  induction d generalizing lo n with
  | zero =>
    intro i hi
    simp only [allRange, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · omega
    · have : i = 0 := by omega
      subst this; simpa using h2
  | succ d ih =>
    intro i hi
    simp only [allRange] at h
    split at h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · omega
      · have : i = 0 := by omega
        subst this; simpa using h
    · simp only [Bool.and_eq_true] at h
      by_cases hi2 : i < n / 2
      · exact ih lo (n / 2) h.1 i hi2
      · have := ih (lo + n / 2) (n - n / 2) h.2 (i - n / 2) (by omega)
        rwa [show lo + n / 2 + (i - n / 2) = lo + i by omega] at this

theorem high32_check :
    allRange (fun c => rustHigh32 (c : Int) == specHigh32 (c : Int)) 17 0 65474 = true := by
  decide +kernel

theorem high88_check :
    allRange (fun c => rustHigh88 (c : Int) == specHigh88 (c : Int)) 17 0 65474 = true := by
  decide +kernel

theorem high32_table (c : Int) (h0 : 0 ≤ c) (h1 : c ≤ 65473) : rustHigh32 c = specHigh32 c := by
  have := allRange_spec _ 17 0 65474 high32_check c.toNat (by omega)
  rw [Nat.zero_add, Int.toNat_of_nonneg h0] at this
  simpa using this

theorem high88_table (c : Int) (h0 : 0 ≤ c) (h1 : c ≤ 65473) : rustHigh88 c = specHigh88 c := by
  have := allRange_spec _ 17 0 65474 high88_check c.toNat (by omega)
  rw [Nat.zero_add, Int.toNat_of_nonneg h0] at this
  simpa using this
