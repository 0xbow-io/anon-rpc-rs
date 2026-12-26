/-
One lookup of the paired table against RFC 8878 section 4.2.2: the symbols an entry gives are the
ones the stream's next codes name, read from a register's top bits.
-/
module
public import ZstdDecoder.Proofs.Pairs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- A code that lies within a register's valid bits names the frame's symbol, whatever the
bits after it: section 4.2.2's prefix codes (`decode_prefix`). -/
theorem frame_code (full : List Nat) (B F q m R s n : Nat) (hc : Complete full B) (hreg : Reg F q m R)
    (hn : n ≤ m) (hBq : B ≤ q) (hR : R < 2 ^ 64)
    (hd : decodeWindow full B (R / 2 ^ (64 - B)) = some (s, n)) :
    decodeWindow full B (F / 2 ^ (q - B) % 2 ^ B) = some (s, n) := by
  have hB := hc.2.1
  have hx : R / 2 ^ (64 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (64 - B) = 64 by omega]; exact hR
  obtain ⟨s', n', hd', hn1, hnB, hpre⟩ := decode_prefix full B _ hc hx
  rw [hd] at hd'
  injection hd' with h; injection h with hs hn'; subst hs hn'
  obtain ⟨h1, h2, h3⟩ := hreg
  apply hpre _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [frame_top F q B n hnB hBq, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 64 - B + (B - n) = (64 - m) + (m - n) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, h3,
    frame_top F q m n hn h2]

/-- One symbol whose code lies within the register's valid bits. -/
theorem run_step_code (full : List Nat) (B F lo a k0 m0 i c R s n : Nat) (l : List Nat)
    (hc : Complete full B) (hBlo : B ≤ lo)
    (hrun : Run full B F lo a k0 m0 i c R l) (hn : c + n ≤ m0) (hk : k0 + m0 ≤ 63)
    (hR : R < 2 ^ 64) (hd : decodeWindow full B (R / 2 ^ (64 - B)) = some (s, n)) :
    Run full B F lo a k0 m0 (i + 1) (c + n) (R * 2 ^ n % 2 ^ 64) (l ++ [s]) := by
  have hB := hc.2.1
  have hx : R / 2 ^ (64 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (64 - B) = 64 by omega]; exact hR
  obtain ⟨s', n', hd', hn1, hnB, -⟩ := decode_prefix full B _ hc hx
  rw [hd] at hd'
  injection hd' with h; injection h with hs hn'; subst hs hn'
  obtain ⟨hl, hcB, hm, hA⟩ := hrun
  refine ⟨by simp [hl], by rw [Nat.mul_succ]; omega, ?_, fun hlo => ?_⟩
  · rw [show k0 + (c + n) = k0 + c + n by omega]
    exact marker_shift R (k0 + c) n hm (by omega)
  obtain ⟨hreg, hcase⟩ := hA hlo
  have hrs := reg_shift F (a - c) (m0 - c) R n hreg (by omega)
  rw [show a - c - n = a - (c + n) by omega, show m0 - c - n = m0 - (c + n) by omega] at hrs
  refine ⟨hrs, ?_⟩
  rw [frameFrom_snoc]
  rcases hcase with h | ⟨h, hlt⟩
  · rw [h]
    simp only [Option.bind_some, frameFrom]
    by_cases hq : B ≤ a - c
    · rw [frame_code full B F (a - c) (m0 - c) R s n hc hreg (by omega) hq hR hd]
      by_cases hfit : lo + n ≤ a - c
      · left
        simp only [if_pos hfit, Option.map_some]
        congr 2
        omega
      · right
        simp only [if_neg hfit]
        exact ⟨rfl, by omega⟩
    · right
      refine ⟨?_, by omega⟩
      split <;> (try rw [if_neg (by omega)]) <;> rfl
  · right
    rw [h]
    exact ⟨rfl, by omega⟩

/-- The top `n` of the bits `u` to `u + n` below the top of a `w`-bit value. -/
theorem top_bits_w (Y u n w : Nat) (h : u + n ≤ w) :
    Y * 2 ^ u % 2 ^ w / 2 ^ (w - n) = Y / 2 ^ (w - u - n) % 2 ^ n := by
  have e1 : (2 : Nat) ^ w = 2 ^ (w - u) * 2 ^ u := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : (2 : Nat) ^ (w - n) = 2 ^ (w - u - n) * 2 ^ u := by rw [← Nat.pow_add]; congr 1; omega
  have e3 : (2 : Nat) ^ (w - u) = 2 ^ (w - u - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, Nat.mul_mod_mul_right, e2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos u), e3,
    Nat.mod_mul_right_div_self]

/-- One lookup of the pair table, as RFC 8878 section 4.2.2 reads the symbols it gives: the
next one or two codes of the register, each within its valid bits, are the frame's symbols. -/
theorem pair_lookup (full : List Nat) (B F lo a k0 m0 i c R : Nat) (l : List Nat)
    (hc : Complete full B) (hBlo : B ≤ lo) (hrun : Run full B F lo a k0 m0 i c R l)
    (hc11 : c + 11 ≤ m0) (hk : k0 + m0 ≤ 63) (hR : R < 2 ^ 64)
    (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256) :
    ∃ syms bits, pairEntry full B (R / 2 ^ 53) =
        bits + 256 * syms[0]! + 65536 * syms[1]?.getD 0 + 2 ^ 30 * syms.length ∧
      1 ≤ bits ∧ bits ≤ 11 ∧ (syms.length = 1 ∨ syms.length = 2) ∧ (∀ s ∈ syms, s < 256) ∧
      Run full B F lo a k0 m0 (i + syms.length) (c + bits) (R * 2 ^ bits % 2 ^ 64) (l ++ syms) := by
  have hB1 := hc.1
  have hB := hc.2.1
  have hx : R / 2 ^ (64 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (64 - B) = 64 by omega]; exact hR
  have hxw : R / 2 ^ 53 / 2 ^ (11 - B) = R / 2 ^ (64 - B) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 53 + (11 - B) = 64 - B by omega]
  obtain ⟨s1, n1, hd1, hn11, hn1B, -⟩ := decode_prefix full B _ hc hx
  have hs1 := hsym _ hx s1 n1 hd1
  set y := R / 2 ^ 53 * 2 ^ n1 % 2048 with hy
  have hy2 : y / 2 ^ (11 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (11 - B) = 11 by omega]
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨s2, n2, hd2, hn21, hn2B, hpre2⟩ := decode_prefix full B _ hc hy2
  have hs2 := hsym _ hy2 s2 n2 hd2
  have hrun1 := run_step_code full B F lo a k0 m0 i c R s1 n1 l hc hBlo hrun (by omega) hk hR hd1
  unfold pairEntry
  rw [hxw, hd1]
  simp only
  rw [← hy, hd2]
  simp only
  by_cases h12 : n1 + n2 ≤ 11
  · rw [if_pos h12]
    set R1 := R * 2 ^ n1 % 2 ^ 64 with hR1
    have hR1lt : R1 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
    have hx1 : R1 / 2 ^ (64 - B) < 2 ^ B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (64 - B) = 64 by omega]; exact hR1lt
    have hd2' : decodeWindow full B (R1 / 2 ^ (64 - B)) = some (s2, n2) := by
      apply hpre2 _ hx1
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 - B + (B - n2) = 64 - n2 by omega,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 11 - B + (B - n2) = 11 - n2 by omega,
        hR1, top_bits R n1 n2 (by omega), hy, show (2048 : Nat) = 2 ^ 11 from rfl,
        top_bits_w _ n1 n2 11 h12, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3
      omega
    have hrun2 := run_step_code full B F lo a k0 m0 (i + 1) (c + n1) R1 s2 n2 (l ++ [s1]) hc hBlo hrun1
      (by omega) hk hR1lt hd2'
    refine ⟨[s1, s2], n1 + n2, by simp, by omega, h12, Or.inr rfl, by simp [hs1, hs2], ?_⟩
    have e : R1 * 2 ^ n2 % 2 ^ 64 = R * 2 ^ (n1 + n2) % 2 ^ 64 := by
      rw [hR1, Nat.mod_mul_mod, Nat.pow_add, Nat.mul_assoc]
    rw [← e, show c + (n1 + n2) = c + n1 + n2 by omega, show i + [s1, s2].length = i + 1 + 1 by simp,
      show l ++ [s1, s2] = l ++ [s1] ++ [s2] by simp]
    exact hrun2
  · rw [if_neg h12]
    refine ⟨[s1], n1, by simp, hn11, by omega, Or.inl rfl, by simp [hs1], ?_⟩
    simpa using hrun1

end zstd_decoder
