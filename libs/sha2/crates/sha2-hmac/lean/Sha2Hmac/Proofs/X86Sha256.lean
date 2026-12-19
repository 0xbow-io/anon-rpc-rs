import Sha2Hmac.Proofs.Arm256
import X86_64.ShaLanes

/-!
# Intel's SHA-256 instructions against the specification

The instruction models in `lean/x86-64` (`X86_64`) are Intel's pseudocode on bit vectors; the
specification (`libs/sha2/lean`) computes on `UInt32`. `Arm256.L a b c d` is the register holding
the words `a` to `d` in lanes 0 to 3. Two `SHA256RNDS2` with `K + W` in the four lanes are four of
the specification's rounds (`group4`), and `SHA256MSG1`, `PALIGNR`, `PADDD` and `SHA256MSG2` on the
last sixteen schedule words give the next four (`schedule4`).
-/

open Sha2.Spec X86_64

namespace Sha2Hmac.X86Sha256

open Arm256 (L rotr32_eq shr32_eq round4)

/-- The specification's working variables as `SHA256RNDS2` holds them. -/
def toR (v : Sha256.Vars) : Rnds :=
  ⟨v.a.toBitVec, v.b.toBitVec, v.c.toBitVec, v.d.toBitVec, v.e.toBitVec, v.f.toBitVec,
    v.g.toBitVec, v.h.toBitVec⟩

theorem Sigma0_eq (x : UInt32) : X86_64.Sigma0 x.toBitVec = (Sha256.Sigma0 x).toBitVec := by
  simp only [X86_64.Sigma0, Sha256.Sigma0, UInt32.toBitVec_xor]
  rw [rotr32_eq x 2 2 rfl (by decide) (by decide), rotr32_eq x 13 13 rfl (by decide) (by decide),
    rotr32_eq x 22 22 rfl (by decide) (by decide)]

theorem Sigma1_eq (x : UInt32) : X86_64.Sigma1 x.toBitVec = (Sha256.Sigma1 x).toBitVec := by
  simp only [X86_64.Sigma1, Sha256.Sigma1, UInt32.toBitVec_xor]
  rw [rotr32_eq x 6 6 rfl (by decide) (by decide), rotr32_eq x 11 11 rfl (by decide) (by decide),
    rotr32_eq x 25 25 rfl (by decide) (by decide)]

theorem sigma0_eq (x : UInt32) : X86_64.sigma0 x.toBitVec = (Sha256.sigma0 x).toBitVec := by
  simp only [X86_64.sigma0, Sha256.sigma0, UInt32.toBitVec_xor]
  rw [rotr32_eq x 7 7 rfl (by decide) (by decide), rotr32_eq x 18 18 rfl (by decide) (by decide),
    shr32_eq x 3 3 rfl (by decide) (by decide)]

theorem sigma1_eq (x : UInt32) : X86_64.sigma1 x.toBitVec = (Sha256.sigma1 x).toBitVec := by
  simp only [X86_64.sigma1, Sha256.sigma1, UInt32.toBitVec_xor]
  rw [rotr32_eq x 17 17 rfl (by decide) (by decide), rotr32_eq x 19 19 rfl (by decide) (by decide),
    shr32_eq x 10 10 rfl (by decide) (by decide)]

theorem Ch_eq (x y z : UInt32) :
    X86_64.Ch x.toBitVec y.toBitVec z.toBitVec = (Sha256.Ch x y z).toBitVec := rfl

theorem Maj_eq (x y z : UInt32) :
    X86_64.Maj x.toBitVec y.toBitVec z.toBitVec = (Sha256.Maj x y z).toBitVec := rfl

/-- One iteration of `SHA256RNDS2`'s loop with `WK = W_t + K_t` is the specification's round. -/
theorem next_eq (v : Sha256.Vars) (k w : UInt32) :
    (toR v).next (w + k).toBitVec = toR (Sha256.round v k w) := by
  simp only [Rnds.next, toR, Sha256.round, Sigma0_eq, Sigma1_eq, Ch_eq, Maj_eq,
    ← UInt32.toBitVec_add, Rnds.mk.injEq, UInt32.toBitVec_inj, and_true, true_and]
  constructor <;> ac_rfl

theorem add_L (a b c d e f g h : UInt32) :
    _mm_add_epi32 (L a b c d) (L e f g h) = L (a + e) (b + f) (c + g) (d + h) := by
  simp only [L, add_epi32_lanes, UInt32.toBitVec_add]

/-- The working variables as the kernel keeps them between instructions: `A`, `B`, `E`, `F`. -/
def ABEF (v : Sha256.Vars) : BitVec 128 := L v.f v.e v.b v.a

/-- The working variables as the kernel keeps them between instructions: `C`, `D`, `G`, `H`. -/
def CDGH (v : Sha256.Vars) : BitVec 128 := L v.h v.g v.d v.c

/-- `SHA256RNDS2` runs two of the specification's rounds. -/
theorem rnds2_eq (v : Sha256.Vars) (k0 k1 w0 w1 x2 x3 : UInt32) :
    _mm_sha256rnds2_epu32 (CDGH v) (ABEF v) (L (w0 + k0) (w1 + k1) x2 x3) =
      ABEF (Sha256.round (Sha256.round v k0 w0) k1 w1) := by
  have h := sha256rnds2_lanes v.a.toBitVec v.b.toBitVec v.c.toBitVec v.d.toBitVec v.e.toBitVec
    v.f.toBitVec v.g.toBitVec v.h.toBitVec (w0 + k0).toBitVec (w1 + k1).toBitVec x2.toBitVec
    x3.toBitVec
  have e : (Rnds.mk v.a.toBitVec v.b.toBitVec v.c.toBitVec v.d.toBitVec v.e.toBitVec
      v.f.toBitVec v.g.toBitVec v.h.toBitVec) = toR v := rfl
  simp only [e, next_eq] at h
  exact h

/-- Two rounds turn `A`, `B`, `E`, `F` into `C`, `D`, `G`, `H`. -/
theorem cdgh_two (v : Sha256.Vars) (k0 k1 w0 w1 : UInt32) :
    CDGH (Sha256.round (Sha256.round v k0 w0) k1 w1) = ABEF v := rfl

/-- Two `SHA256RNDS2` on `W + K`, the second on its upper two lanes, run four of the
specification's rounds. -/
theorem group4 (v : Sha256.Vars) (k0 k1 k2 k3 w0 w1 w2 w3 : UInt32) :
    let wk := _mm_add_epi32 (L w0 w1 w2 w3) (L k0 k1 k2 k3)
    let r := round4 v k0 k1 k2 k3 w0 w1 w2 w3
    let c := _mm_sha256rnds2_epu32 (CDGH v) (ABEF v) wk
    c = CDGH r ∧ _mm_sha256rnds2_epu32 (ABEF v) c (_mm_shuffle_epi32 0x0e wk) = ABEF r := by
  intro wk r c
  have hc : c = ABEF (Sha256.round (Sha256.round v k0 w0) k1 w1) := by
    simp only [c, wk, add_L, rnds2_eq]
  refine ⟨?_, ?_⟩
  · rw [hc]; rfl
  · rw [hc, ← cdgh_two v k0 k1 w0 w1]
    have hs : _mm_shuffle_epi32 0x0e wk = L (w2 + k2) (w3 + k3) (w0 + k0) (w0 + k0) := by
      simp only [wk, add_L]
      exact shuffle_epi32_0e _ _ _ _
    rw [hs, rnds2_eq]
    rfl

/-- `SHA256MSG1` on the words from `W_t`: `W_{t+j} + σ0(W_{t+j+1})` for `j` from 0 to 3. -/
def S1 (M : Block32) (t : Nat) : BitVec 128 :=
  let W := C256.sch M
  L (W t + Sha256.sigma0 (W (t + 1))) (W (t + 1) + Sha256.sigma0 (W (t + 2)))
    (W (t + 2) + Sha256.sigma0 (W (t + 3))) (W (t + 3) + Sha256.sigma0 (W (t + 4)))

theorem msg1_eq (M : Block32) (t : Nat) :
    let W := C256.sch M
    _mm_sha256msg1_epu32 (L (W t) (W (t + 1)) (W (t + 2)) (W (t + 3)))
      (L (W (t + 4)) (W (t + 5)) (W (t + 6)) (W (t + 7))) = S1 M t := by
  intro W
  simp only [L, sha256msg1_lanes, sigma0_eq, ← UInt32.toBitVec_add, S1, W]

/-- `SHA256MSG1`'s sum, `W_{t+9}` to `W_{t+12}` through `PALIGNR`, and `SHA256MSG2` give `W_{t+16}`
to `W_{t+19}`. -/
theorem schedule4 (M : Block32) (t : Nat) :
    let W := C256.sch M
    _mm_sha256msg2_epu32
        (_mm_add_epi32 (S1 M t)
          (_mm_alignr_epi8 4 (L (W (t + 12)) (W (t + 13)) (W (t + 14)) (W (t + 15)))
            (L (W (t + 8)) (W (t + 9)) (W (t + 10)) (W (t + 11)))))
        (L (W (t + 12)) (W (t + 13)) (W (t + 14)) (W (t + 15))) =
      L (W (t + 16)) (W (t + 17)) (W (t + 18)) (W (t + 19)) := by
  intro W
  have e : ∀ j, W (t + j + 16) = Sha256.sigma1 (W (t + j + 14)) + W (t + j + 9) +
      Sha256.sigma0 (W (t + j + 1)) + W (t + j) := fun j => by
    simp only [W]
    rw [C256.sch_ge M (t + j + 16) (by omega)]
    simp only [show t + j + 16 - 2 = t + j + 14 by omega, show t + j + 16 - 7 = t + j + 9 by omega,
      show t + j + 16 - 15 = t + j + 1 by omega, show t + j + 16 - 16 = t + j by omega]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e0 e1 e2 e3
  have h16 : W t + Sha256.sigma0 (W (t + 1)) + W (t + 9) + Sha256.sigma1 (W (t + 14)) =
      W (t + 16) := by
    rw [e0]; ac_rfl
  have h17 : W (t + 1) + Sha256.sigma0 (W (t + 2)) + W (t + 10) + Sha256.sigma1 (W (t + 15)) =
      W (t + 17) := by
    rw [e1]; ac_rfl
  have h18 : W (t + 2) + Sha256.sigma0 (W (t + 3)) + W (t + 11) + Sha256.sigma1 (W (t + 16)) =
      W (t + 18) := by
    rw [e2]; ac_rfl
  have h19 : W (t + 3) + Sha256.sigma0 (W (t + 4)) + W (t + 12) + Sha256.sigma1 (W (t + 17)) =
      W (t + 19) := by
    rw [e3]; ac_rfl
  have ha : _mm_alignr_epi8 4 (L (W (t + 12)) (W (t + 13)) (W (t + 14)) (W (t + 15)))
      (L (W (t + 8)) (W (t + 9)) (W (t + 10)) (W (t + 11))) =
      L (W (t + 9)) (W (t + 10)) (W (t + 11)) (W (t + 12)) := alignr_epi8_4 _ _ _ _ _ _ _ _
  rw [ha]
  simp only [S1, add_L]
  simp only [L, sha256msg2_lanes, sigma1_eq, ← UInt32.toBitVec_add, W] at h16 h17 h18 h19 ⊢
  simp only [h16, h17, h18, h19]

end Sha2Hmac.X86Sha256
