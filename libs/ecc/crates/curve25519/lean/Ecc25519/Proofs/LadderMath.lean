/-
The mathematics of the x25519 crate's ladder: as a function on `ZMod p`, for any prime `p ≥ 3`,
the ladder the Rust runs equals RFC 7748 §5's ladder (`Ecc.Spec.Montgomery.ladder`) at 255 bits,
for every scalar with bit 254 set and bits 2 to 0 clear (every clamped scalar) and every `u`.

The Rust starts after bit 254 from `(x₂, z₂) = double(u, 1)`, `(x₃, z₃) = (u, 1)`, runs the steps
for bits 253 to 3, swaps back by bit 3 and doubles three times for the clear bits 2 to 0. The RFC's
state after bit 254 is the Rust's with pair 3 scaled by `4u`; a ladder step is homogeneous, so the
states stay scaled pairwise by nonzero factors when `u ≠ 0`, and `x · z^(p−2)` ignores a nonzero
factor (Fermat). When `u = 0` every pair has `x = 0` or `z = 0`, so each doubling returns `z = 0`
and both outputs are 0.
-/
import Ecc.Spec.Montgomery
import EccField.Proofs.FpSpec
import Mathlib

namespace Ecc25519.Ladder

open Ecc.Spec Ecc.Spec.Montgomery

section Transfer

variable {p : Nat} [NeZero p]

/-- The specification's element in `ZMod p`. -/
def zOf (a : Fp p) : ZMod p := (a.val : ZMod p)

theorem zOf_add (a b : Fp p) : zOf (a + b) = zOf a + zOf b := by
  simp only [zOf, ecc_field.fp_add_val, ZMod.natCast_mod, Nat.cast_add]

theorem zOf_mul (a b : Fp p) : zOf (a * b) = zOf a * zOf b := by
  simp only [zOf, ecc_field.fp_mul_val, ZMod.natCast_mod, Nat.cast_mul]

theorem zOf_ofNat (n : Nat) : zOf (Fp.ofNat n : Fp p) = (n : ZMod p) := by
  simp only [zOf, Fp.ofNat, ZMod.natCast_mod]

theorem zOf_neg (a : Fp p) : zOf (-a) = -zOf a := by
  show zOf (Fp.ofNat (p - a.val)) = _
  rw [zOf_ofNat, Nat.cast_sub a.isLt.le, ZMod.natCast_self, zero_sub]; rfl

theorem zOf_sub (a b : Fp p) : zOf (a - b) = zOf a - zOf b := by
  show zOf (a + -b) = _
  rw [zOf_add, zOf_neg, sub_eq_add_neg]

theorem zOf_one : zOf (1 : Fp p) = 1 := by
  show zOf (Fp.ofNat 1) = 1
  rw [zOf_ofNat, Nat.cast_one]

theorem zOf_zero : zOf (0 : Fp p) = 0 := by
  show zOf (Fp.ofNat 0) = 0
  rw [zOf_ofNat, Nat.cast_zero]

theorem zOf_pow (a : Fp p) (e : Nat) : zOf (Fp.pow a e) = zOf a ^ e := by
  simp only [zOf, ecc_field.fp_pow_val, ZMod.natCast_mod, Nat.cast_pow]

theorem zOf_injective {a b : Fp p} (h : zOf a = zOf b) : a = b := by
  apply ecc_field.fp_ext
  rw [zOf, zOf, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt] at h
  exact h

end Transfer

section Ladder

variable {p : Nat}

/-- RFC 7748 §5's ladder state in `ZMod p`. -/
structure St (p : Nat) where
  x₂ : ZMod p
  z₂ : ZMod p
  x₃ : ZMod p
  z₃ : ZMod p
  swap : Nat

/-- `cswap` in `ZMod p`. -/
def cs (swap : Nat) (a b : ZMod p) : ZMod p × ZMod p := if swap = 1 then (b, a) else (a, b)

/-- The doubling half of RFC 7748 §5's step: `x₂ = AA · BB`, `z₂ = E (AA + a24 E)`. -/
def dbl (a24 : ZMod p) (x z : ZMod p) : ZMod p × ZMod p :=
  ((x + z) * (x + z) * ((x - z) * (x - z)),
    ((x + z) * (x + z) - (x - z) * (x - z)) *
      ((x + z) * (x + z) + a24 * ((x + z) * (x + z) - (x - z) * (x - z))))

/-- `Montgomery.step` in `ZMod p`. -/
def step (a24 x₁ : ZMod p) (kt : Nat) (st : St p) : St p :=
  let swap := st.swap ^^^ kt
  let x₂ := (cs swap st.x₂ st.x₃).1
  let x₃ := (cs swap st.x₂ st.x₃).2
  let z₂ := (cs swap st.z₂ st.z₃).1
  let z₃ := (cs swap st.z₂ st.z₃).2
  let DA := (x₃ - z₃) * (x₂ + z₂)
  let CB := (x₃ + z₃) * (x₂ - z₂)
  { x₃ := (DA + CB) * (DA + CB)
    z₃ := x₁ * ((DA - CB) * (DA - CB))
    x₂ := (dbl a24 x₂ z₂).1
    z₂ := (dbl a24 x₂ z₂).2
    swap := kt }

/-- Bit `t` of `k`. -/
def bit (k t : Nat) : Nat := k / 2 ^ t % 2

/-- `Montgomery.loop` in `ZMod p`. -/
def loop (a24 x₁ : ZMod p) (k : Nat) : Nat → St p → St p
  | 0, st => st
  | t + 1, st => loop a24 x₁ k t (step a24 x₁ (bit k t) st)

/-- The steps for bits `a + b − 1` down to `a`. -/
def range (a24 x₁ : ZMod p) (k a : Nat) : Nat → St p → St p
  | 0, st => st
  | b + 1, st => range a24 x₁ k a b (step a24 x₁ (bit k (a + b)) st)

theorem loop_add (a24 x₁ : ZMod p) (k a : Nat) :
    ∀ b st, loop a24 x₁ k (a + b) st = loop a24 x₁ k a (range a24 x₁ k a b st) := by
  intro b
  induction b with
  | zero => intro st; rfl
  | succ b ih =>
    intro st
    rw [← Nat.add_assoc, loop, ih]; rfl

/-- The RFC's output from its final state: the final `cswap`, then `x₂ · z₂^(p−2)`. -/
def finish (st : St p) : ZMod p :=
  (cs st.swap st.x₂ st.x₃).1 * (cs st.swap st.z₂ st.z₃).1 ^ (p - 2)

/-- RFC 7748 §5's ladder in `ZMod p`. -/
def rfcLadder (a24 : ZMod p) (bits k : Nat) (u : ZMod p) : ZMod p :=
  finish (loop a24 u k bits { x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 })

/-- The Rust's state after bit 254: `(2P, P)` held swapped, previous bit 1. -/
def rustInit (a24 u : ZMod p) : St p :=
  { x₂ := (dbl a24 u 1).1, z₂ := (dbl a24 u 1).2, x₃ := u, z₃ := 1, swap := 1 }

/-- Three doublings. -/
def dbl3 (a24 : ZMod p) (xz : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let d1 := dbl a24 xz.1 xz.2
  let d2 := dbl a24 d1.1 d1.2
  dbl a24 d2.1 d2.2

/-- The x25519 crate's `ladder` in `ZMod p`: steps 253 to 3 from `rustInit`, the swap back by
the last bit, three doublings; the projective `(x₂, z₂)`. -/
def rustLadder (a24 : ZMod p) (k : Nat) (u : ZMod p) : ZMod p × ZMod p :=
  let st := range a24 u k 3 251 (rustInit a24 u)
  dbl3 a24 ((cs st.swap st.x₂ st.x₃).1, (cs st.swap st.z₂ st.z₃).1)

/-- `x₂ · z₂^(p−2)` of the Rust's ladder. -/
def rustOut (a24 : ZMod p) (k : Nat) (u : ZMod p) : ZMod p :=
  (rustLadder a24 k u).1 * (rustLadder a24 k u).2 ^ (p - 2)

end Ladder

section Map

variable {p : Nat} [NeZero p]

/-- A specification state in `ZMod p`. -/
def mapSt (st : State p) : St p :=
  { x₂ := zOf st.x₂, z₂ := zOf st.z₂, x₃ := zOf st.x₃, z₃ := zOf st.z₃, swap := st.swap }

theorem zOf_cswap (s : Nat) (a b : Fp p) :
    zOf (cswap s a b).1 = (cs s (zOf a) (zOf b)).1 ∧
      zOf (cswap s a b).2 = (cs s (zOf a) (zOf b)).2 := by
  unfold cswap cs; split <;> simp

theorem mapSt_step (a24 x₁ : Fp p) (kt : Nat) (st : State p) :
    mapSt (Montgomery.step a24 x₁ kt st) = step (zOf a24) (zOf x₁) kt (mapSt st) := by
  unfold Montgomery.step step mapSt dbl
  have hx := zOf_cswap (st.swap ^^^ kt) st.x₂ st.x₃
  have hz := zOf_cswap (st.swap ^^^ kt) st.z₂ st.z₃
  simp only [zOf_add, zOf_mul, zOf_sub, hx.1, hx.2, hz.1, hz.2]

theorem mapSt_loop (a24 x₁ : Fp p) (k : Nat) :
    ∀ t st, mapSt (Montgomery.loop a24 x₁ k t st) = loop (zOf a24) (zOf x₁) k t (mapSt st) := by
  intro t
  induction t with
  | zero => intro st; rfl
  | succ t ih => intro st; rw [Montgomery.loop, loop, ih, mapSt_step]; rfl

theorem zOf_ladder (a24 : Fp p) (bits k : Nat) (u : Fp p) :
    zOf (Montgomery.ladder a24 bits k u) = rfcLadder (zOf a24) bits k (zOf u) := by
  unfold Montgomery.ladder rfcLadder finish
  have hl := mapSt_loop a24 u k bits { x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 }
  have hi : mapSt ({ x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 } : State p) =
      { x₂ := 1, z₂ := 0, x₃ := zOf u, z₃ := 1, swap := 0 } := by
    simp only [mapSt, zOf_one, zOf_zero]
  rw [hi] at hl
  rw [← hl]
  generalize Montgomery.loop a24 u k bits _ = st
  have hx := zOf_cswap st.swap st.x₂ st.x₃
  have hz := zOf_cswap st.swap st.z₂ st.z₃
  simp only [mapSt, zOf_mul, zOf_pow, hx.1, hz.1]

end Map

section Scaling

variable {p : Nat}

/-- Two states with the same swap whose pairs agree up to nonzero factors. -/
def Scaled (s t : St p) : Prop :=
  s.swap = t.swap ∧ ∃ l m : ZMod p, l ≠ 0 ∧ m ≠ 0 ∧
    t.x₂ = l * s.x₂ ∧ t.z₂ = l * s.z₂ ∧ t.x₃ = m * s.x₃ ∧ t.z₃ = m * s.z₃

theorem dbl_scale (a24 l x z : ZMod p) :
    dbl a24 (l * x) (l * z) = (l ^ 4 * (dbl a24 x z).1, l ^ 4 * (dbl a24 x z).2) := by
  unfold dbl; ext <;> ring

variable [Fact p.Prime]

theorem step_scaled (a24 x₁ : ZMod p) (kt : Nat) {s t : St p} (h : Scaled s t) :
    Scaled (step a24 x₁ kt s) (step a24 x₁ kt t) := by
  obtain ⟨hsw, l, m, hl, hm, h1, h2, h3, h4⟩ := h
  refine ⟨rfl, ?_⟩
  by_cases hs : t.swap ^^^ kt = 1
  · refine ⟨m ^ 4, m ^ 2 * l ^ 2, pow_ne_zero _ hm,
      mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hl), ?_, ?_, ?_, ?_⟩ <;>
      simp only [step, cs, hsw, hs, ↓reduceIte, h1, h2, h3, h4, dbl] <;> ring
  · refine ⟨l ^ 4, m ^ 2 * l ^ 2, pow_ne_zero _ hl,
      mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hl), ?_, ?_, ?_, ?_⟩ <;>
      simp only [step, cs, hsw, hs, ↓reduceIte, h1, h2, h3, h4, dbl] <;> ring

theorem range_scaled (a24 x₁ : ZMod p) (k a : Nat) :
    ∀ b {s t : St p}, Scaled s t → Scaled (range a24 x₁ k a b s) (range a24 x₁ k a b t) := by
  intro b
  induction b with
  | zero => intro s t h; exact h
  | succ b ih => intro s t h; exact ih (step_scaled a24 x₁ _ h)

/-- `x · z^(p−2)` ignores a nonzero factor (Fermat). -/
theorem out_scale {l : ZMod p} (hl : l ≠ 0) (x z : ZMod p) (hp : 2 ≤ p) :
    (l * x) * (l * z) ^ (p - 2) = x * z ^ (p - 2) := by
  have hf := ZMod.pow_card_sub_one_eq_one hl
  have hs : p - 1 = (p - 2) + 1 := by omega
  rw [hs, pow_succ] at hf
  rw [mul_pow]
  linear_combination (x * z ^ (p - 2)) * hf

end Scaling

section Zero

variable {p : Nat}

/-- Every pair has `x = 0` or `z = 0`, as when `u = 0`. -/
def Degen (s : St p) : Prop := (s.x₂ = 0 ∨ s.z₂ = 0) ∧ (s.x₃ = 0 ∨ s.z₃ = 0)

theorem dbl_degen (a24 x z : ZMod p) (h : x = 0 ∨ z = 0) : (dbl a24 x z).2 = 0 := by
  unfold dbl
  rcases h with h | h <;> subst h <;> ring

theorem step_degen (a24 : ZMod p) (kt : Nat) {s : St p} (h : Degen s) :
    Degen (step a24 0 kt s) := by
  refine ⟨Or.inr ?_, Or.inr (zero_mul _)⟩
  by_cases hs : s.swap ^^^ kt = 1
  · simp only [step, cs, hs, ↓reduceIte]; exact dbl_degen _ _ _ h.2
  · simp only [step, cs, hs, ↓reduceIte]; exact dbl_degen _ _ _ h.1

theorem range_degen (a24 : ZMod p) (k a : Nat) :
    ∀ b {s : St p}, Degen s → Degen (range a24 0 k a b s) := by
  intro b
  induction b with
  | zero => intro s h; exact h
  | succ b ih => intro s h; exact ih (step_degen a24 _ h)

theorem loop_degen (a24 : ZMod p) (k : Nat) :
    ∀ t {s : St p}, Degen s → Degen (loop a24 0 k t s) := by
  intro t
  induction t with
  | zero => intro s h; exact h
  | succ t ih => intro s h; exact ih (step_degen a24 _ h)

theorem dbl3_degen (a24 : ZMod p) {x z : ZMod p} (h : x = 0 ∨ z = 0) :
    (dbl3 a24 (x, z)).2 = 0 := by
  simp only [dbl3]
  exact dbl_degen _ _ _ (Or.inr (dbl_degen _ _ _ (Or.inr (dbl_degen _ _ _ h))))

theorem cs_degen {s : Nat} {x₂ z₂ x₃ z₃ : ZMod p} (h₂ : x₂ = 0 ∨ z₂ = 0)
    (h₃ : x₃ = 0 ∨ z₃ = 0) : (cs s x₂ x₃).1 = 0 ∨ (cs s z₂ z₃).1 = 0 := by
  unfold cs; split <;> assumption

end Zero

section Main

variable {p : Nat}

theorem step_pair2 (a24 x₁ : ZMod p) (kt : Nat) (st : St p) :
    ((step a24 x₁ kt st).x₂, (step a24 x₁ kt st).z₂) =
      dbl a24 (cs (st.swap ^^^ kt) st.x₂ st.x₃).1 (cs (st.swap ^^^ kt) st.z₂ st.z₃).1 := rfl

/-- The RFC's last three steps, for clear bits 2 to 0, are the swap back and three doublings. -/
theorem loop3 (a24 x₁ : ZMod p) (k : Nat) (h0 : bit k 0 = 0) (h1 : bit k 1 = 0)
    (h2 : bit k 2 = 0) (st : St p) :
    finish (loop a24 x₁ k 3 st) =
      (dbl3 a24 ((cs st.swap st.x₂ st.x₃).1, (cs st.swap st.z₂ st.z₃).1)).1 *
      (dbl3 a24 ((cs st.swap st.x₂ st.x₃).1, (cs st.swap st.z₂ st.z₃).1)).2 ^ (p - 2) := by
  simp only [loop, finish, h0, h1, h2, step, dbl3, Nat.xor_zero, cs]
  simp

/-- The RFC's state after bit 254: the Rust's with pair 3 scaled by `4u`. -/
def rfcAfter (a24 u : ZMod p) : St p :=
  { x₂ := (dbl a24 u 1).1, z₂ := (dbl a24 u 1).2, x₃ := 4 * u * u, z₃ := 4 * u, swap := 1 }

theorem rfc_first (a24 u : ZMod p) :
    step a24 u 1 { x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 } = rfcAfter a24 u := by
  simp only [step, cs, dbl, rfcAfter]
  simp only [Nat.zero_xor, ite_true, St.mk.injEq, and_true, true_and]
  constructor <;> ring

/-- `x · z^(p−2)` of three doublings of a pair is unchanged by a nonzero factor on the pair. -/
theorem dbl3_out_scale [Fact p.Prime] (hp : 2 ≤ p) (a24 : ZMod p) {c : ZMod p} (hc : c ≠ 0)
    (x z : ZMod p) :
    (dbl3 a24 (c * x, c * z)).1 * (dbl3 a24 (c * x, c * z)).2 ^ (p - 2) =
      (dbl3 a24 (x, z)).1 * (dbl3 a24 (x, z)).2 ^ (p - 2) := by
  simp only [dbl3, dbl_scale]
  exact out_scale (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hc))) _ _ hp

/-- The x25519 crate's ladder computes RFC 7748 §5's: for a prime `p ≥ 3`, every scalar `k` with
bit 254 set and bits 2 to 0 clear, and every `u`. -/
theorem rustOut_eq [Fact p.Prime] (hp : 3 ≤ p) (a24 : ZMod p) (k : Nat) (u : ZMod p)
    (h254 : bit k 254 = 1) (h0 : bit k 0 = 0) (h1 : bit k 1 = 0) (h2 : bit k 2 = 0) :
    rustOut a24 k u = rfcLadder a24 255 k u := by
  unfold rfcLadder
  rw [show (255 : Nat) = 3 + 252 from rfl, loop_add, range, show 3 + 251 = 254 from rfl, h254,
    rfc_first, loop3 a24 u k h0 h1 h2]
  unfold rustOut rustLadder
  dsimp only
  have hp0 : p - 2 ≠ 0 := by omega
  by_cases hu : u = 0
  · subst hu
    have hR := range_degen a24 k 3 251 (s := rustInit a24 0)
      ⟨Or.inr (dbl_degen _ _ _ (Or.inl rfl)), Or.inl rfl⟩
    have hF := range_degen a24 k 3 251 (s := rfcAfter a24 0)
      ⟨Or.inr (dbl_degen _ _ _ (Or.inl rfl)), Or.inl (by simp [rfcAfter])⟩
    rw [dbl3_degen a24 (cs_degen hR.1 hR.2), dbl3_degen a24 (cs_degen hF.1 hF.2), zero_pow hp0,
      mul_zero, mul_zero]
  · have h4 : (4 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((4 : Nat) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have hd : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (n := 2) (by simpa using h')
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    have hS : Scaled (rustInit a24 u) (rfcAfter a24 u) :=
      ⟨rfl, 1, 4 * u, one_ne_zero, mul_ne_zero h4 hu, by simp [rustInit, rfcAfter],
        by simp [rustInit, rfcAfter], by simp [rustInit, rfcAfter], by simp [rustInit, rfcAfter]⟩
    obtain ⟨hsw, l, m, hl, hm, e1, e2, e3, e4⟩ := range_scaled a24 u k 3 251 hS
    generalize range a24 u k 3 251 (rustInit a24 u) = s at hsw e1 e2 e3 e4
    generalize range a24 u k 3 251 (rfcAfter a24 u) = t at hsw e1 e2 e3 e4
    rw [← hsw]
    by_cases hs : s.swap = 1
    · simp only [cs, hs, ↓reduceIte]
      rw [e3, e4, dbl3_out_scale (by omega) a24 hm]
    · simp only [cs, hs, ↓reduceIte]
      rw [e1, e2, dbl3_out_scale (by omega) a24 hl]

end Main

end Ecc25519.Ladder
