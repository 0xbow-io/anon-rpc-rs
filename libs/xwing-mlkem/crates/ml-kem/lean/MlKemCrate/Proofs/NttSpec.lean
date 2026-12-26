/-
FIPS 203 Algorithms 9 and 10 (`NTT`, `NTTInv`) as seven layers each, in the shape the Rust computes
them (`src/mlkem/poly.rs`, `ntt_layer` and `invntt_layer`): `NTT_layers` and `NTTInv_layers`.

A layer of half-length `len` is stated coefficient by coefficient (`ctVal`, `gsVal`): coefficient
`k` lies in block `k / (2 len)` and is the top of its butterfly when `k mod 2 len < len`. The
standard's counter `i` runs on across layers (`1, 2, …, 127` forward, `127, …, 1` inverse), so the
layer whose counter starts at `b` uses `ζ^BitRev7(b ± s)` for its block `s` (`ctZ`, `gsZ`), the
twiddles the Rust slices out of `ZETAS[2^l .. 2^(l + 1)]` and `INV_ZETAS`.

The proofs unfold the standard's `for` loops to `List.foldl` and read the folds pointwise, so no
polynomial is evaluated.
-/
import MlKemCrate.Proofs.PolyOps

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate

theorem ntt_vget_set (v : Poly) (i k : Nat) (x : Zq) (hk : k < 256) :
    (v.set! i x)[k]! = if i = k then x else v[k]! := by
  rw [getElem!_pos (v.set! i x) k hk, getElem!_pos v k hk, Vector.getElem_set! hk]

theorem ntt_div_mod_block (L m k : Nat) (_hL : 0 < L) (h1 : L * m ≤ k) (h2 : k < L * m + L) :
    k / L = m ∧ k % L = k - L * m := by
  have hd : k / L = m := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1)
    (by rw [Nat.succ_mul, Nat.mul_comm]; exact h2)
  have := Nat.mod_add_div k L
  rw [hd] at this
  exact ⟨hd, by omega⟩

theorem ntt_ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ntt_ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! The forward transform (Algorithm 9). -/

def ctInner (len : Nat) (zeta : Zq) (f : Poly) (start : Nat) : Poly :=
  (List.range' start len).foldl (fun fHat j =>
    let t := zeta * fHat[j + len]!
    let fHat := fHat.set! (j + len) (fHat[j]! - t)
    fHat.set! j (fHat[j]! + t)) f

def ctMid (l : Nat) (st : Poly × Nat) : Poly × Nat :=
  (List.range' 0 (256 / (2 * (128 / 2 ^ l)))).foldl (fun st s =>
    (ctInner (128 / 2 ^ l) (zetaPow (BitRev7 st.2)) st.1 (2 * (128 / 2 ^ l) * s), st.2 + 1)) st

theorem NTT_fold (f : Poly) :
    NTT f = ((List.range' 0 7).foldl (fun st l => ctMid l st) (f, 1)).1 := by
  unfold NTT
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp
  rfl

theorem ctInner_prefix (len start n : Nat) (zeta : Zq) (f : Poly) (hn : n ≤ len)
    (hs : start + 2 * len ≤ 256) (k : Nat) (hk : k < 256) :
    ((List.range' start n).foldl (fun fHat j =>
      let t := zeta * fHat[j + len]!
      let fHat := fHat.set! (j + len) (fHat[j]! - t)
      fHat.set! j (fHat[j]! + t)) f)[k]! =
    if start ≤ k ∧ k < start + n then f[k]! + zeta * f[k + len]!
    else if start + len ≤ k ∧ k < start + len + n then f[k - len]! - zeta * f[k]!
    else f[k]! := by
  induction n generalizing k with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil]
    rw [ntt_ite_f (by omega), ntt_ite_f (by omega)]
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have e1 := ih (by omega) (start + n) (by omega)
    have e2 := ih (by omega) (start + n + len) (by omega)
    rw [ntt_ite_f (by omega), ntt_ite_f (by omega)] at e1 e2
    rw [ntt_vget_set _ _ _ _ hk, ntt_vget_set _ _ _ _ (by omega), ntt_vget_set _ _ _ _ hk]
    simp only [show ¬ (start + n + len = start + n) by omega, ite_false, e1, e2, ih (by omega) k hk]
    by_cases h1 : start + n = k
    · subst h1; simp
    · simp only [h1, ite_false]
      by_cases h2 : start + n + len = k
      · subst h2
        rw [ntt_ite_t rfl, ntt_ite_f (by omega), ntt_ite_t (by omega),
          show start + n + len - len = start + n by omega]
      · rw [ntt_ite_f h2]
        split_ifs <;> first | rfl | omega

/-- Coefficient `k` after one Cooley-Tukey layer of half-length `len`, block `b` using `z b`. -/
def ctVal (len : Nat) (z : Nat → Zq) (f : Poly) (k : Nat) : Zq :=
  if k % (2 * len) < len then f[k]! + z (k / (2 * len)) * f[k + len]!
  else f[k - len]! - z (k / (2 * len)) * f[k]!

def ctLayer (len : Nat) (z : Nat → Zq) (f : Poly) : Poly :=
  Vector.ofFn fun k => ctVal len z f k.val

theorem ctInner_get (len start : Nat) (zeta : Zq) (f : Poly) (hs : start + 2 * len ≤ 256)
    (k : Nat) (hk : k < 256) :
    (ctInner len zeta f start)[k]! =
    if start ≤ k ∧ k < start + len then f[k]! + zeta * f[k + len]!
    else if start + len ≤ k ∧ k < start + len + len then f[k - len]! - zeta * f[k]!
    else f[k]! :=
  ctInner_prefix len start len zeta f (le_refl _) hs k hk

/-- Twiddles `ζ^BitRev7(b + s)` for the blocks `s` of the layer whose counter starts at `b`. -/
def ctZ (b : Nat) (s : Nat) : Zq := zetaPow (BitRev7 (b + s))

/-- The first `m` blocks of a forward layer, from counter `i`. -/
def ctFold (len i : Nat) (f : Poly) (m : Nat) : Poly × Nat :=
  (List.range' 0 m).foldl (fun st s =>
    (ctInner len (zetaPow (BitRev7 st.2)) st.1 (2 * len * s), st.2 + 1)) (f, i)

theorem ctFold_succ (len i : Nat) (f : Poly) (m : Nat) :
    ctFold len i f (m + 1) = (ctInner len (zetaPow (BitRev7 (ctFold len i f m).2))
      (ctFold len i f m).1 (2 * len * m), (ctFold len i f m).2 + 1) := by
  simp only [ctFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add, Nat.one_mul]

theorem ctFold_spec (len m i : Nat) (f : Poly) (hlen : 0 < len) (hm : 2 * len * m ≤ 256) :
    (ctFold len i f m).2 = i + m ∧ ∀ k < 256, (ctFold len i f m).1[k]! =
      if k < 2 * len * m then ctVal len (ctZ i) f k else f[k]! := by
  induction m with
  | zero => simp [ctFold]
  | succ m ih =>
    have hm' : 2 * len * m + 2 * len ≤ 256 := by rw [Nat.mul_succ] at hm; exact hm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [ctFold_succ]
    refine ⟨by simp only [ih1]; omega, fun k hk => ?_⟩
    simp only
    rw [ctInner_get _ _ _ _ hm' k hk, ih1, Nat.mul_succ]
    by_cases hlo : k < 2 * len * m
    · rw [ntt_ite_f (by omega), ntt_ite_f (by omega), ih2 k hk, ntt_ite_t hlo, ntt_ite_t (by omega)]
    · rw [ih2 k hk, ntt_ite_f hlo]
      by_cases hhi : k < 2 * len * m + 2 * len
      · obtain ⟨hd, hmod⟩ := ntt_div_mod_block (2 * len) m k (by omega) (by omega) hhi
        rw [ntt_ite_t hhi]
        unfold ctVal ctZ
        rw [hd, hmod]
        by_cases ht : k < 2 * len * m + len
        · rw [ntt_ite_t ⟨by omega, ht⟩, ntt_ite_t (by omega), ih2 (k + len) (by omega),
            ntt_ite_f (by omega)]
        · rw [ntt_ite_f (by omega), ntt_ite_t ⟨by omega, by omega⟩, ntt_ite_f (by omega),
            ih2 (k - len) (by omega), ntt_ite_f (by omega)]
      · rw [ntt_ite_f (by omega), ntt_ite_f (by omega), ntt_ite_f hhi]

theorem ntt_cases7 (l : Nat) (hl : l < 7) :
    l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega

theorem ctMid_eq (l : Nat) (hl : l < 7) (st : Poly × Nat) :
    ctMid l st = (ctLayer (128 / 2 ^ l) (ctZ st.2) st.1,
      st.2 + 2 ^ l) := by
  have h1 : 0 < 128 / 2 ^ l := by rcases ntt_cases7 l hl with h|h|h|h|h|h|h <;> subst h <;> decide
  have h2 : 2 * (128 / 2 ^ l) * (256 / (2 * (128 / 2 ^ l))) = 256 := by
    rcases ntt_cases7 l hl with h|h|h|h|h|h|h <;> subst h <;> decide
  have h3 : 256 / (2 * (128 / 2 ^ l)) = 2 ^ l := by
    rcases ntt_cases7 l hl with h|h|h|h|h|h|h <;> subst h <;> decide
  obtain ⟨st1, st2⟩ := st
  obtain ⟨e1, e2⟩ := ctFold_spec (128 / 2 ^ l) (256 / (2 * (128 / 2 ^ l))) st2 st1 h1 (by omega)
  have hm : ctMid l (st1, st2) = ctFold (128 / 2 ^ l) st2 st1 (256 / (2 * (128 / 2 ^ l))) := rfl
  rw [hm]
  refine Prod.ext ?_ (by rw [e1, h3])
  apply Vector.ext
  intro k hk
  rw [← getElem!_pos, e2 k hk, ntt_ite_t (by omega)]
  simp [ctLayer]


theorem NTT_layers (f : Poly) : NTT f =
    ctLayer 2 (ctZ 64) (ctLayer 4 (ctZ 32) (ctLayer 8 (ctZ 16) (ctLayer 16 (ctZ 8)
      (ctLayer 32 (ctZ 4) (ctLayer 64 (ctZ 2) (ctLayer 128 (ctZ 1) f)))))) := by
  rw [NTT_fold]
  have : List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [this]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ctMid_eq 0 (by decide), ctMid_eq 1 (by decide), ctMid_eq 2 (by decide),
    ctMid_eq 3 (by decide), ctMid_eq 4 (by decide), ctMid_eq 5 (by decide),
    ctMid_eq 6 (by decide)]
  simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd]

/-! The inverse transform (Algorithm 10). -/

/-- Algorithm 10's inner loop, reading `f[j + len]` before the write to `f[j]` (the positions differ,
so the value is the same); this is the form `NTTInv`'s loops simplify to. -/
def gsInner (len : Nat) (zeta : Zq) (f : Poly) (start : Nat) : Poly :=
  (List.range' start len).foldl (fun f j =>
    (f.set! j (f[j]! + f[j + len]!)).set! (j + len) (zeta * (f[j + len]! - f[j]!))) f

def gsMid (l : Nat) (st : Poly × Nat) : Poly × Nat :=
  (List.range' 0 (256 / (2 * 2 ^ (l + 1)))).foldl (fun st s =>
    (gsInner (2 ^ (l + 1)) (zetaPow (BitRev7 st.2)) st.1 (2 * 2 ^ (l + 1) * s), st.2 - 1)) st

theorem NTTInv_fold (f : Poly) : NTTInv f =
    ((List.range' 0 7).foldl (fun st l => gsMid l st) (f, 127)).1.map (· * toZq 3303) := by
  unfold NTTInv
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp
  rfl

theorem gsInner_prefix (len start n : Nat) (zeta : Zq) (f : Poly) (hn : n ≤ len)
    (hs : start + 2 * len ≤ 256) (k : Nat) (hk : k < 256) :
    ((List.range' start n).foldl (fun f j =>
      (f.set! j (f[j]! + f[j + len]!)).set! (j + len) (zeta * (f[j + len]! - f[j]!))) f)[k]! =
    if start ≤ k ∧ k < start + n then f[k]! + f[k + len]!
    else if start + len ≤ k ∧ k < start + len + n then zeta * (f[k]! - f[k - len]!)
    else f[k]! := by
  induction n generalizing k with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil]
    rw [ntt_ite_f (by omega), ntt_ite_f (by omega)]
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have e1 := ih (by omega) (start + n) (by omega)
    have e2 := ih (by omega) (start + n + len) (by omega)
    rw [ntt_ite_f (by omega), ntt_ite_f (by omega)] at e1 e2
    rw [ntt_vget_set _ _ _ _ hk, ntt_vget_set _ _ _ _ hk]
    simp only [e1, e2, ih (by omega) k hk]
    by_cases h2 : start + n + len = k
    · subst h2
      rw [ntt_ite_t rfl, ntt_ite_f (by omega), ntt_ite_t (by omega),
        show start + n + len - len = start + n by omega]
    · rw [ntt_ite_f h2]
      by_cases h1 : start + n = k
      · subst h1; simp
      · rw [ntt_ite_f h1]
        split_ifs <;> first | rfl | omega

theorem gsInner_get (len start : Nat) (zeta : Zq) (f : Poly) (hs : start + 2 * len ≤ 256)
    (k : Nat) (hk : k < 256) :
    (gsInner len zeta f start)[k]! =
    if start ≤ k ∧ k < start + len then f[k]! + f[k + len]!
    else if start + len ≤ k ∧ k < start + len + len then zeta * (f[k]! - f[k - len]!)
    else f[k]! :=
  gsInner_prefix len start len zeta f (le_refl _) hs k hk

/-- Coefficient `k` after one Gentleman-Sande layer of half-length `len`, block `b` using `z b`. -/
def gsVal (len : Nat) (z : Nat → Zq) (f : Poly) (k : Nat) : Zq :=
  if k % (2 * len) < len then f[k]! + f[k + len]!
  else z (k / (2 * len)) * (f[k]! - f[k - len]!)

def gsLayer (len : Nat) (z : Nat → Zq) (f : Poly) : Poly :=
  Vector.ofFn fun k => gsVal len z f k.val

/-- Twiddles `ζ^BitRev7(b - s)` for the blocks `s` of the layer whose counter starts at `b`. -/
def gsZ (b : Nat) (s : Nat) : Zq := zetaPow (BitRev7 (b - s))

/-- The first `m` blocks of an inverse layer, from counter `i`. -/
def gsFold (len i : Nat) (f : Poly) (m : Nat) : Poly × Nat :=
  (List.range' 0 m).foldl (fun st s =>
    (gsInner len (zetaPow (BitRev7 st.2)) st.1 (2 * len * s), st.2 - 1)) (f, i)

theorem gsFold_succ (len i : Nat) (f : Poly) (m : Nat) :
    gsFold len i f (m + 1) = (gsInner len (zetaPow (BitRev7 (gsFold len i f m).2))
      (gsFold len i f m).1 (2 * len * m), (gsFold len i f m).2 - 1) := by
  simp only [gsFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add, Nat.one_mul]

theorem gsFold_spec (len m i : Nat) (f : Poly) (hlen : 0 < len) (hm : 2 * len * m ≤ 256) :
    (gsFold len i f m).2 = i - m ∧ ∀ k < 256, (gsFold len i f m).1[k]! =
      if k < 2 * len * m then gsVal len (gsZ i) f k else f[k]! := by
  induction m with
  | zero => simp [gsFold]
  | succ m ih =>
    have hm' : 2 * len * m + 2 * len ≤ 256 := by rw [Nat.mul_succ] at hm; exact hm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [gsFold_succ]
    refine ⟨by simp only [ih1]; omega, fun k hk => ?_⟩
    simp only
    rw [gsInner_get _ _ _ _ hm' k hk, ih1, Nat.mul_succ]
    by_cases hlo : k < 2 * len * m
    · rw [ntt_ite_f (by omega), ntt_ite_f (by omega), ih2 k hk, ntt_ite_t hlo, ntt_ite_t (by omega)]
    · rw [ih2 k hk, ntt_ite_f hlo]
      by_cases hhi : k < 2 * len * m + 2 * len
      · obtain ⟨hd, hmod⟩ := ntt_div_mod_block (2 * len) m k (by omega) (by omega) hhi
        rw [ntt_ite_t hhi]
        unfold gsVal gsZ
        rw [hd, hmod]
        by_cases ht : k < 2 * len * m + len
        · rw [ntt_ite_t ⟨by omega, ht⟩, ntt_ite_t (by omega), ih2 (k + len) (by omega),
            ntt_ite_f (by omega)]
        · rw [ntt_ite_f (by omega), ntt_ite_t ⟨by omega, by omega⟩, ntt_ite_f (by omega),
            ih2 (k - len) (by omega), ntt_ite_f (by omega)]
      · rw [ntt_ite_f (by omega), ntt_ite_f (by omega), ntt_ite_f hhi]

theorem gsMid_eq (l : Nat) (hl : l < 7) (st : Poly × Nat) :
    gsMid l st = (gsLayer (2 ^ (l + 1)) (gsZ st.2) st.1,
      st.2 - 2 ^ (6 - l)) := by
  have h1 : 0 < 2 ^ (l + 1) := Nat.two_pow_pos _
  have h2 : 2 * 2 ^ (l + 1) * (256 / (2 * 2 ^ (l + 1))) = 256 := by
    rcases ntt_cases7 l hl with h|h|h|h|h|h|h <;> subst h <;> decide
  have h3 : 256 / (2 * 2 ^ (l + 1)) = 2 ^ (6 - l) := by
    rcases ntt_cases7 l hl with h|h|h|h|h|h|h <;> subst h <;> decide
  obtain ⟨st1, st2⟩ := st
  obtain ⟨e1, e2⟩ := gsFold_spec (2 ^ (l + 1)) (256 / (2 * 2 ^ (l + 1))) st2 st1 h1 (by omega)
  have hm : gsMid l (st1, st2) = gsFold (2 ^ (l + 1)) st2 st1 (256 / (2 * 2 ^ (l + 1))) := rfl
  rw [hm]
  refine Prod.ext ?_ (by rw [e1, h3])
  apply Vector.ext
  intro k hk
  rw [← getElem!_pos, e2 k hk, ntt_ite_t (by omega)]
  simp [gsLayer]


theorem NTTInv_layers (f : Poly) : NTTInv f =
    (gsLayer 128 (gsZ 1) (gsLayer 64 (gsZ 3) (gsLayer 32 (gsZ 7) (gsLayer 16 (gsZ 15)
      (gsLayer 8 (gsZ 31) (gsLayer 4 (gsZ 63) (gsLayer 2 (gsZ 127) f))))))).map
      (· * toZq 3303) := by
  rw [NTTInv_fold]
  have : List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [this]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [gsMid_eq 0 (by decide), gsMid_eq 1 (by decide), gsMid_eq 2 (by decide),
    gsMid_eq 3 (by decide), gsMid_eq 4 (by decide), gsMid_eq 5 (by decide),
    gsMid_eq 6 (by decide)]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]

end MlKemCrate
