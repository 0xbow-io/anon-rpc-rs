/-
A complete prefix code decodes a window from its code alone: the symbol `decodeWindow` finds
depends only on the window's top Number_of_Bits bits. So reading the frame's own bytes below a
stream's start, as the decoder does, decodes what the RFC's zero padding does whenever the code
fits in the stream, and runs past the start exactly when the RFC's reading does.
-/
module
public import ZstdDecoder.Proofs.Decode
public import ZstdDecoder.Spec.Literals
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- What section 4.2.1 guarantees of an accepted tree (`tree_facts`). -/
def Complete (full : List Nat) (B : Nat) : Prop :=
  1 ≤ B ∧ B ≤ 11 ∧ (∀ w ∈ full, w ≤ B) ∧ (full.map huffShare).sum = 2 ^ B

/-- Every window decodes, to a code of 1 to Max_Number_of_Bits bits, and every window that
starts with the same code decodes to the same symbol. -/
theorem decode_prefix (full : List Nat) (B x : Nat) (hc : Complete full B) (hx : x < 2 ^ B) :
    ∃ s n, decodeWindow full B x = some (s, n) ∧ 1 ≤ n ∧ n ≤ B ∧
      ∀ x', x' < 2 ^ B → x' / 2 ^ (B - n) = x / 2 ^ (B - n) → decodeWindow full B x' = some (s, n) := by
  obtain ⟨hB1, hB, hle, htot⟩ := hc
  have htop := below_top full B hle htot
  obtain ⟨j, k, hj, hk, h1, h2⟩ := locate full B x hB1 htop hx
  refine ⟨_, _, decodeWindow_at full B j k x hj hk hle htot h1 h2, by omega, by omega, ?_⟩
  intro x' _ hx'
  obtain ⟨a, ha⟩ := below_aligned full B j (by omega) hle htot
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [show B - (B - j) = j by omega] at hx'
  have e0 : below full j + k * 2 ^ j = (a + k) * 2 ^ j := by rw [ha]; ring
  have e1 : below full j + (k + 1) * 2 ^ j = (a + k + 1) * 2 ^ j := by rw [ha]; ring
  rw [e0] at h1; rw [e1] at h2
  have hxa : x / 2 ^ j = a + k := (div_eq_iff_range x (a + k) _ hp).mpr ⟨h1, h2⟩
  rw [hxa] at hx'
  have := (div_eq_iff_range x' (a + k) _ hp).mp hx'
  exact decodeWindow_at full B j k x' hj hk hle htot (by rw [e0]; exact this.1)
    (by rw [e1]; exact this.2)

/-- Two windows that agree on their top `m` bits decode alike whenever either's code fits in
those bits, and otherwise both codes are longer than `m`. -/
theorem decode_agree (full : List Nat) (B x y m : Nat) (hc : Complete full B) (hx : x < 2 ^ B)
    (hy : y < 2 ^ B) (hm : m ≤ B) (hxy : x / 2 ^ (B - m) = y / 2 ^ (B - m)) :
    ∃ s n, decodeWindow full B x = some (s, n) ∧ 1 ≤ n ∧ n ≤ B ∧
      (n ≤ m → decodeWindow full B y = some (s, n)) ∧
      (m < n → ∃ s' n', decodeWindow full B y = some (s', n') ∧ m < n' ∧ 1 ≤ n' ∧ n' ≤ B) := by
  obtain ⟨s, n, hd, hn1, hnB, hpre⟩ := decode_prefix full B x hc hx
  have hcut : ∀ u v k, k ≤ m → u / 2 ^ (B - m) = v / 2 ^ (B - m) →
      u / 2 ^ (B - k) = v / 2 ^ (B - k) := by
    intro u v k hk huv
    have e : 2 ^ (B - k) = 2 ^ (B - m) * 2 ^ (m - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, huv]
  refine ⟨s, n, hd, hn1, hnB, fun hnm => hpre y hy (hcut y x n hnm hxy.symm), fun hmn => ?_⟩
  obtain ⟨s', n', hd', hn1', hnB', hpre'⟩ := decode_prefix full B y hc hy
  refine ⟨s', n', hd', ?_, hn1', hnB'⟩
  by_contra hle
  have := hpre' x hx (hcut x y n' (by omega) hxy)
  rw [hd] at this
  injection this with h
  injection h with _ h2
  omega

/-- Decoding as the decoder does, on the frame's own bits `F`: windows read the frame below bit
`q`, whatever lies below the stream's start `lo`, and a code that needs bits below `lo` stops. -/
def frameFrom (full : List Nat) (B F lo : Nat) : Nat → Nat → Option (List Nat × Nat)
  | 0, q => some ([], q)
  | c + 1, q =>
    match decodeWindow full B (F / 2 ^ (q - B) % 2 ^ B) with
    | some (s, n) => if lo + n ≤ q then (frameFrom full B F lo c (q - n)).map fun r => (s :: r.1, r.2)
      else none
    | none => none

theorem pow_split (a b : Nat) (h : b ≤ a) : (2 : Nat) ^ a = 2 ^ b * 2 ^ (a - b) := by
  rw [← Nat.pow_add]; congr 1; omega

/-- Bits `a` to `a + b` of a number cut to its low `L` bits, when they lie below `L`. -/
theorem mod_div_mod (G L a b : Nat) (h : a + b ≤ L) : G % 2 ^ L / 2 ^ a % 2 ^ b = G / 2 ^ a % 2 ^ b := by
  rw [pow_split L a (by omega), Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

/-- The top `min p B` bits of the RFC's window at stream bit `p` are the stream's bits. -/
theorem window_top (bytes : List Nat) (G L p B : Nat) (hX : le bytes = G % 2 ^ L) (hp : p ≤ L) :
    spec.window bytes p B / 2 ^ (B - min p B) = G / 2 ^ (p - min p B) % 2 ^ min p B := by
  unfold spec.window
  rw [hX]
  by_cases hpB : B ≤ p
  · rw [Nat.min_eq_right hpB, Nat.sub_self, Nat.pow_zero, Nat.div_one, pow_split p B hpB,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos B),
      mod_div_mod G L (p - B) B (by omega)]
  · have hm : min p B = p := Nat.min_eq_left (by omega)
    rw [hm, Nat.sub_self, Nat.pow_zero, Nat.div_one, pow_split B p (by omega),
      Nat.mul_comm (2 ^ p), ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos p),
      Nat.mul_comm (2 ^ (B - p)) (2 ^ p), Nat.mul_mod_mul_right,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hp)]

/-- The top `m` bits of the frame's window at frame bit `q`. -/
theorem frame_top (F q B m : Nat) (hm : m ≤ B) (hq : B ≤ q) :
    F / 2 ^ (q - B) % 2 ^ B / 2 ^ (B - m) = F / 2 ^ (q - m) % 2 ^ m := by
  rw [pow_split B (B - m) (by omega), Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show q - B + (B - m) = q - m by omega, show B - (B - m) = m by omega]

/-- The decoder's reading of the frame is the RFC's reading of the stream: a stream whose bytes
are the frame's bits `lo` to `lo + L` decodes alike from every bit `p ≤ L`. -/
theorem frame_eq (full : List Nat) (B F lo L : Nat) (bytes : List Nat) (hc : Complete full B)
    (hlo : B ≤ lo) (hX : le bytes = F / 2 ^ lo % 2 ^ L) :
    ∀ c p, p ≤ L → frameFrom full B F lo c (lo + p) =
      (decodeFrom full B bytes c p).map fun r => (r.1, lo + r.2) := by
  intro c
  induction c with
  | zero => intro p _; rfl
  | succ c ih =>
    intro p hp
    set m := min p B
    have hm : m ≤ B := Nat.min_le_right _ _
    have hxy : spec.window bytes p B / 2 ^ (B - m) = F / 2 ^ (lo + p - B) % 2 ^ B / 2 ^ (B - m) := by
      rw [window_top bytes (F / 2 ^ lo) L p B hX hp, frame_top F (lo + p) B m hm (by omega),
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show lo + (p - m) = lo + p - m by omega]
    obtain ⟨s, n, hd, hn1, hnB, hfit, hlong⟩ := decode_agree full B (spec.window bytes p B)
      (F / 2 ^ (lo + p - B) % 2 ^ B) m hc
      (Nat.mod_lt _ (Nat.two_pow_pos B)) (Nat.mod_lt _ (Nat.two_pow_pos B)) hm hxy
    simp only [frameFrom, decodeFrom]
    rw [hd]
    by_cases hnp : n ≤ p
    · rw [hfit (by simp only [m]; omega)]
      simp only [hnp, ite_true, show lo + n ≤ lo + p by omega,
        show lo + p - n = lo + (p - n) by omega, ih (p - n) (by omega)]
      cases decodeFrom full B bytes c (p - n) <;> rfl
    · obtain ⟨s', n', hd', hn', -, -⟩ := hlong (by simp only [m]; omega)
      rw [hd']
      simp only [hnp, ite_false, show ¬ lo + n' ≤ lo + p by simp only [m] at hn'; omega]
      rfl

end zstd_decoder
