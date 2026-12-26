/-
`decompress` against the specification's decodings: `decodePoint?` (RFC 8032 §5.1.3, FIPS 186-5
§7.3) with `strict` set and `decodePointLenient?` without it.
-/
import Ecc25519.Proofs.EdwardsDecode

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

/-- `2^255` as the specification elaborates it, with core's `Pow ℕ ℕ` rather than Mathlib's monoid
power. The terms below that meet the specification's are written with it, because the kernel
exhausts memory comparing the two instances under a symbolic `leNat bytes % 2^255`. -/
local notation "P255" => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 255

theorem pow255_eq : (2 : Nat) ^ 255 = P255 := rfl

/-- `decompress` with `strict` set is RFC 8032 §5.1.3's decoding (FIPS 186-5 §7.3): it refuses
exactly the octets `decodePoint?` refuses and otherwise returns the decoded point. -/
theorem decompress_strict_spec (bytes : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.decompress bytes true ⦃ o =>
      (Ed25519.decodePoint? (octets bytes) = none → o = none) ∧
      ∀ Q, Ed25519.decodePoint? (octets bytes) = some Q →
        ∃ q, o = some q ∧ PtRepr q (toPt Q) ⦄ := by
  apply WP.spec_mono (decompress_spec bytes true)
  rintro o ⟨hrej, hacc⟩
  have hl : ¬ (octets bytes).length ≠ Ed25519.octets := fun h => h (octets_length bytes)
  have hsg : leNat bytes / P255 = signOf bytes := by rw [← pow255_eq]; rfl
  -- `recoverX` is held abstract: reducing its square-root chain on a symbolic `y` exhausts
  -- memory.
  generalize hD : Ed25519.decodePoint? (octets bytes) = D
  unfold Ed25519.decodePoint? at hD
  rw [if_neg hl, leInteger_octets] at hD
  by_cases hy : leNat bytes % P255 < Ed25519.p
  · have hYz : Ecc25519.toZ (⟨leNat bytes % P255, hy⟩ : Ed25519.F) = yOf bytes := by
      show ((leNat bytes % P255 : Nat) : F) = _
      rw [← pow255_eq]; rfl
    have hy' : leNat bytes % 2 ^ 255 < p := by rw [pow255_eq]; exact hy
    obtain ⟨hn, hsome⟩ := recoverX_spec ⟨leNat bytes % P255, hy⟩
    rw [hYz] at hn hsome
    rw [dif_pos hy] at hD
    generalize Ed25519.recoverX = R at hn hsome hD
    dsimp only at hD
    rcases hr : R ⟨leNat bytes % P255, hy⟩ with _ | x
    · rw [hr] at hD
      subst hD
      exact ⟨fun _ => hrej (Or.inr (Or.inl (hn.mp hr))), fun Q h => by cases h⟩
    · rw [hr] at hD
      dsimp only at hD
      have hR : HasRoot (yOf bytes) := by by_contra h; rw [← hn, hr] at h; cases h
      have hpm := hsome x hr
      have hz0 := root_zero hpm
      by_cases hz : x.val = 0 ∧ leNat bytes / P255 = 1
      · simp only [hz, and_self, ↓reduceIte] at hD
        subst hD
        exact ⟨fun _ => hrej (Or.inr (Or.inr ⟨rfl, hz0.mp hz.1, hsg ▸ hz.2⟩)), fun Q h => by cases h⟩
      · simp only [hz, ↓reduceIte] at hD
        subst hD
        obtain ⟨q, hq, hpr⟩ := hacc (by
          rintro (⟨-, h⟩ | h | ⟨-, h0, h1⟩)
          · exact h hy'
          · exact h hR
          · exact hz ⟨hz0.mpr h0, hsg ▸ h1⟩)
        refine ⟨fun h => (by cases h), fun Q hQ => ⟨q, hq, ?_⟩⟩
        cases hQ
        have e : ∀ P : Ed25519.Point, toPt P = decoded bytes → PtRepr q (toPt P) :=
          fun P h => h ▸ hpr
        apply e
        unfold toPt decoded
        rw [← hsg]
        exact congrArg₂ EdwardsPoint.mk
          (fix_toZ hpm _ (by rw [hsg]; exact signOf_le bytes)) hYz
  · rw [dif_neg hy] at hD
    subst hD
    have hy' : ¬ leNat bytes % 2 ^ 255 < p := by rw [pow255_eq]; exact hy
    exact ⟨fun _ => hrej (Or.inl ⟨rfl, hy'⟩), fun Q h => by cases h⟩

/-- `decompress` without `strict` is the decoding Stellar's verifier applies
(`decodePointLenient?`): `y` reduced modulo `p`, and `x = 0` with sign bit 1 accepted as `x = 0`. -/
theorem decompress_lenient_spec (bytes : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.decompress bytes false ⦃ o =>
      (Ed25519.decodePointLenient? (octets bytes) = none → o = none) ∧
      ∀ Q, Ed25519.decodePointLenient? (octets bytes) = some Q →
        ∃ q, o = some q ∧ PtRepr q (toPt Q) ⦄ := by
  apply WP.spec_mono (decompress_spec bytes false)
  rintro o ⟨hrej, hacc⟩
  have hl : ¬ (octets bytes).length ≠ Ed25519.octets := fun h => h (octets_length bytes)
  generalize hD : Ed25519.decodePointLenient? (octets bytes) = D
  unfold Ed25519.decodePointLenient? at hD
  rw [if_neg hl, leInteger_octets] at hD
  have hYz : Ecc25519.toZ (Fp.ofNat (leNat bytes % P255) : Ed25519.F) = yOf bytes := by
    rw [zE_ofNat, ← pow255_eq]; rfl
  have hsg : leNat bytes / P255 = signOf bytes := by rw [← pow255_eq]; rfl
  obtain ⟨hn, hsome⟩ := recoverX_spec (Fp.ofNat (leNat bytes % P255))
  rw [hYz] at hn hsome
  generalize Ed25519.recoverX = R at hn hsome hD
  dsimp only at hD
  rcases hr : R (Fp.ofNat (leNat bytes % P255)) with _ | x
  · rw [hr] at hD
    subst hD
    exact ⟨fun _ => hrej (Or.inr (Or.inl (hn.mp hr))), fun Q h => by cases h⟩
  · rw [hr] at hD
    dsimp only at hD
    subst hD
    have hR : HasRoot (yOf bytes) := by by_contra h; rw [← hn, hr] at h; cases h
    have hpm := hsome x hr
    obtain ⟨q, hq, hpr⟩ := hacc (by
      rintro (⟨h, -⟩ | h | ⟨h, -⟩)
      · cases h
      · exact h hR
      · cases h)
    refine ⟨fun h => (by cases h), fun Q hQ => ⟨q, hq, ?_⟩⟩
    cases hQ
    have e : ∀ P : Ed25519.Point, toPt P = decoded bytes → PtRepr q (toPt P) :=
      fun P h => h ▸ hpr
    apply e
    unfold toPt decoded
    rw [← hsg]
    exact congrArg₂ EdwardsPoint.mk
      (fix_toZ hpm _ (by rw [hsg]; exact signOf_le bytes)) hYz

end ecc_25519
