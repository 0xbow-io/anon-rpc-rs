/-
The limb code of `src/field/radix25.rs`, proven on the wasm32 extraction: the masks, the carries
`reduce` and `carry`, the sums and differences, and the products `mul`, `square` and `mul_a24`,
each against `F = ZMod p` through `val25`, with every limb bound radix25.rs states. The statements
are the 64-bit backend's (`Ecc25519.Proofs.Radix51`) for the 32-bit representation.
-/
import Ecc25519.Wasm32.Proofs.Basic
import Mathlib

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32

open Ecc25519

/-! ## Arrays and loops -/

theorem index_getD {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (d : α)
    (h : i.val < n.val) : Array.index_usize a i ⦃ x => x = a.val.getD i.val d ⦄ := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  apply WP.spec_mono (Array.index_usize_spec a i (by simpa using hl))
  intro x hx
  rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl

/-- One pass of a loop that fills an array in order: `P k` holds of every entry written so far. -/
theorem fill_step {α : Type} {n : Std.Usize} (out out' : Array α n) (i i' : Std.Usize) (v d : α)
    (P : Nat → α → Prop) (hi : i.val < n.val) (ho : out' = out.set i v) (hi' : i'.val = i.val + 1)
    (hinv : ∀ k < i.val, P k (out.val.getD k d)) (hv : P i.val v) :
    ∀ k < i'.val, P k (out'.val.getD k d) := by
  intro k hk
  subst ho
  rw [Array.set_val_eq, getD_set _ _ _ _ _ (by rw [out.property]; exact hi)]
  split
  · rename_i h; rw [h]; exact hv
  · exact hinv k (by omega)

theorem limbs_eq : field.radix25.LIMBS = 10#usize := by unfold field.radix25.LIMBS; rfl

theorem u32_lt (x : Std.U32) : x.val < 2 ^ 32 := by scalar_tac

theorem wid_le (i : Nat) : 25 ≤ wid i ∧ wid i ≤ 26 := by unfold wid; split <;> omega

theorem wid_two (i : Nat) : 2 ^ 25 ≤ 2 ^ wid i ∧ 2 ^ wid i ≤ 2 ^ 26 :=
  ⟨Nat.pow_le_pow_right (by norm_num) (wid_le i).1, Nat.pow_le_pow_right (by norm_num) (wid_le i).2⟩

theorem limb_lt (a : Array Std.U32 10#usize) (i : Nat) : limb a i < 2 ^ 32 := u32_lt _

/-! ## Constants -/

theorem widths_spec (i : Std.Usize) (hi : i.val < 10) :
    Array.index_usize field.radix25.WIDTHS i ⦃ w => w.val = wid i.val ⦄ := by
  apply WP.spec_mono (index_getD _ i 0#u32 (by simpa using hi))
  rintro x rfl
  unfold field.radix25.WIDTHS
  generalize i.val = n at hi
  interval_cases n <;> rfl

@[step] theorem mask26_spec : field.radix25.MASK26 ⦃ m => m = 67108863#u32 ⦄ := by
  unfold field.radix25.MASK26
  step*

@[step] theorem mask25_spec : field.radix25.MASK25 ⦃ m => m = 33554431#u32 ⦄ := by
  unfold field.radix25.MASK25
  step*

theorem mask_spec (i : Std.Usize) (hi : i.val < 10) :
    field.radix25.mask i ⦃ m => m.val = 2 ^ wid i.val - 1 ⦄ := by
  unfold field.radix25.mask
  step with widths_spec i hi as ⟨w, hw⟩
  have := wid_le i.val
  step as ⟨m, hm⟩
  have hp : 2 ^ wid i.val ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp1 : 1 ≤ 2 ^ wid i.val := Nat.one_le_two_pow
  have em : m.val = 2 ^ wid i.val := by
    rw [hm, hw, Nat.shiftLeft_eq, one_mul,
      show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨r, hr⟩
  omega

/-- `TWO_P`: `2p` in radix `2^25.5`. -/
theorem two_p_spec : field.radix25.TWO_P ⦃ t => t = Array.make 10#usize
    [134217690#u32, 67108862#u32, 134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32,
      134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32] ⦄ := by
  unfold field.radix25.TWO_P
  step with mask26_spec as ⟨m, rfl⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with mask25_spec as ⟨n, rfl⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  apply Aeneas.Std.Array.ext
  simp only [Array.make_val, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq <;>
    simp_all

/-- Limb `k` of `2p`. -/
def twoP (k : Nat) : Nat := if k = 0 then 2 ^ 27 - 38 else 2 * 2 ^ wid k - 2

theorem two_p_getD (k : Nat) (hk : k < 10) : ((Array.make 10#usize
    [134217690#u32, 67108862#u32, 134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32,
      134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32]).val.getD k 0#u32).val = twoP k := by
  interval_cases k <;> rfl

theorem two_p_room (k : Nat) : 2 * 2 ^ wid k ≤ twoP k + 38 ∧ twoP k ≤ 2 * 2 ^ wid k := by
  have := wid_two k
  unfold twoP
  split
  · rename_i h; subst h; simp [wid]
  · omega

theorem digits_two_p : digits twoP = 2 * p := by
  simp [digits, twoP, wid, p]

/-! ## Value lemmas -/

theorem digits_add (f g h : Nat → Nat) (e : ∀ k < 10, h k = f k + g k) :
    digits h = digits f + digits g := by
  simp only [digits, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
    e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega),
    e 9 (by omega)]
  ring

theorem digits_congr {f g : Nat → Nat} (e : ∀ k < 10, f k = g k) : digits f = digits g := by
  simp only [digits, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
    e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega),
    e 9 (by omega)]

/-! ## `reduce` -/

/-- The carry that enters limb `k` in `reduce`. -/
def into (f : Nat → Nat) (k : Nat) : Nat :=
  if k = 0 then 19 * (f 9 / 2 ^ 25) else f (k - 1) / 2 ^ wid (k - 1)

theorem reduce_loop_spec (l r : Array Std.U32 10#usize) (i : Std.Usize) (h0 : 1 ≤ i.val)
    (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (r.val.getD k 0#u32).val = limb l k % 2 ^ wid k + into (limb l) k) :
    field.radix25.FieldElement.reduce_loop l r i ⦃ r =>
      ∀ k < 10, limb r k = limb l k % 2 ^ wid k + into (limb l) k ⦄ := by
  unfold field.radix25.FieldElement.reduce_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U32 10#usize × Std.Usize) => 10 - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 10 ∧
      ∀ k < x.2.val, (x.1.val.getD k 0#u32).val = limb l k % 2 ^ wid k + into (limb l) k)
  · rintro ⟨r, i⟩ ⟨h0, hi, hinv⟩
    simp only at h0 hi hinv ⊢
    unfold field.radix25.FieldElement.reduce_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD l i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with mask_spec i hi10 as ⟨m, hm⟩
      simp only [lift, bind_ok]
      step as ⟨i4, h4⟩
      step with index_getD l i4 0#u32 (by simp; omega) as ⟨y, hy⟩
      step with widths_spec i4 (by omega) as ⟨w, hw⟩
      have := wid_le i4.val; have := wid_le i.val
      step as ⟨c, hc⟩
      have e3 : (x &&& m).val = limb l i.val % 2 ^ wid i.val := by
        rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, hx]; rfl
      have e7 : c.val = into (limb l) i.val := by
        rw [hc, hy, hw, Nat.shiftRight_eq_div_pow, into, ite_eq_right (by omega), h4]; rfl
      have b3 : (x &&& m).val < 2 ^ 26 := by
        rw [e3]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have b7 : c.val ≤ y.val := by rw [hc, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have b7' : c.val < 2 ^ 7 := by
        rw [hc, hw, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
        calc y.val < 2 ^ 32 := u32_lt y
          _ = 2 ^ 7 * 2 ^ 25 := by norm_num
          _ ≤ 2 ^ 7 * 2 ^ wid i4.val :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      step as ⟨s, hs⟩
      step as ⟨r', hr'⟩
      step as ⟨i9, h9⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      exact fill_step r r' i i9 s 0#u32
        (fun k v => v.val = limb l k % 2 ^ wid k + into (limb l) k) (by simpa using hi10) hr' h9
        hinv (by rw [hs, e3, e7])
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨h0, hi, hinv⟩

theorem reduce_spec (l : Array Std.U32 10#usize) :
    field.radix25.FieldElement.reduce l ⦃ r =>
      ∀ k < 10, limb r k = limb l k % 2 ^ wid k + into (limb l) k ⦄ := by
  unfold field.radix25.FieldElement.reduce
  step with index_getD l 0#usize 0#u32 (by simp) as ⟨x, hx⟩
  step with mask26_spec as ⟨m, hm⟩
  subst hm
  simp only [lift, bind_ok]
  rw [limbs_eq]
  step as ⟨i3, h3⟩
  step with index_getD l i3 0#u32 (by simp; omega) as ⟨y, hy⟩
  step as ⟨c, hc⟩
  have hc' : c.val = y.val / 2 ^ 25 := by rw [hc, Nat.shiftRight_eq_div_pow]
  have := u32_lt y
  step as ⟨d, hd⟩
  have e : (x &&& 67108863#u32).val = limb l 0 % 2 ^ 26 := by
    rw [UScalar.val_and, show (67108863#u32).val = 2 ^ 26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hx]; rfl
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  step with reduce_loop_spec l r 1#usize (by simp) (by simp) (fun k hk => by
    obtain rfl : k = 0 := by simpa using hk
    rw [hr, Array.set_val_eq, getD_set _ _ _ _ _ (by simp)]
    simp only [show (0#usize).val = 0 from rfl, ite_true]
    rw [hs, e, hd, hc', hy, show i3.val = 9 by simpa using h3]
    rfl) as ⟨r, hr⟩
  exact hr

/-! ## Sums and differences -/

theorem carried_lt {a : field.FieldElement} (h : Carried a) (k : Nat) (hk : k < 10) :
    limb a k < 2 ^ wid k + 2 ^ 17 := h k hk

/-- `reduce` on limbs below four widths' powers: a carried element of the same value. -/
theorem reduce_elem (l r : Array Std.U32 10#usize) (hl : ∀ k < 10, limb l k < 4 * 2 ^ wid k)
    (h : ∀ k < 10, limb r k = limb l k % 2 ^ wid k + into (limb l) k) :
    Carried r ∧ (val25 r : F) = val25 l := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  have l0 := hl 0 (by omega); have l1 := hl 1 (by omega); have l2 := hl 2 (by omega)
  have l3 := hl 3 (by omega); have l4 := hl 4 (by omega); have l5 := hl 5 (by omega)
  have l6 := hl 6 (by omega); have l7 := hl 7 (by omega); have l8 := hl 8 (by omega)
  have l9 := hl 9 (by omega)
  simp only [into, wid, Nat.reduceMod, Nat.reduceSub, ite_true, ite_false,
    one_ne_zero, OfNat.ofNat_ne_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9
  refine ⟨fun k hk => ?_, cast_fold _ _ (limb l 9 / 2 ^ 25) ?_⟩
  · clear h hl
    interval_cases k <;> simp only [wid, Nat.reduceMod, ite_true, ite_false, one_ne_zero] <;> omega
  · clear h hl l0 l1 l2 l3 l4 l5 l6 l7 l8 l9
    simp only [val25, digits]; omega

theorem add_loop_spec (a b : field.FieldElement) (hb : ∀ k < 10, limb a k + limb b k < 2 ^ 32)
    (out : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u32).val = limb a k + limb b k) :
    field.radix25.FieldElement.add_loop a b out i ⦃ r =>
      ∀ k < 10, limb r k = limb a k + limb b k ⦄ := by
  unfold field.radix25.FieldElement.add_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U32 10#usize × Std.Usize) =>
      10 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 10 ∧ ∀ k < x.2.2.2.val,
      (x.2.2.1.val.getD k 0#u32).val = limb a k + limb b k)
  · rintro ⟨a', b', out, i⟩ ⟨ha', hb', hi, hinv⟩
    simp only at ha' hb' hi hinv ⊢
    subst ha' hb'
    unfold field.radix25.FieldElement.add_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      have hbi := hb i.val hi10
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      have ex : x.val = limb a' i.val := by rw [hx]; rfl
      have ey : y.val = limb b' i.val := by rw [hy]; rfl
      step as ⟨s, hs⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' s 0#u32 (fun k v => v.val = limb a' k + limb b' k)
        (by simpa using hi10) ho hi' hinv (by rw [hs, ex, ey])
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨rfl, rfl, hi, hinv⟩

theorem add_uncarried_loop_spec (a b : field.FieldElement) (hb : ∀ k < 10, limb a k + limb b k < 2 ^ 32)
    (out : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u32).val = limb a k + limb b k) :
    field.radix25.FieldElement.add_uncarried_loop a b out i ⦃ r =>
      ∀ k < 10, limb r k = limb a k + limb b k ⦄ := by
  unfold field.radix25.FieldElement.add_uncarried_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U32 10#usize × Std.Usize) =>
      10 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 10 ∧ ∀ k < x.2.2.2.val,
      (x.2.2.1.val.getD k 0#u32).val = limb a k + limb b k)
  · rintro ⟨a', b', out, i⟩ ⟨ha', hb', hi, hinv⟩
    simp only at ha' hb' hi hinv ⊢
    subst ha' hb'
    unfold field.radix25.FieldElement.add_uncarried_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      have hbi := hb i.val hi10
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      have ex : x.val = limb a' i.val := by rw [hx]; rfl
      have ey : y.val = limb b' i.val := by rw [hy]; rfl
      step as ⟨s, hs⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' s 0#u32 (fun k v => v.val = limb a' k + limb b' k)
        (by simpa using hi10) ho hi' hinv (by rw [hs, ex, ey])
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨rfl, rfl, hi, hinv⟩

theorem sub_loop_spec (a b : field.FieldElement) (hb : ∀ k < 10, limb a k + twoP k < 2 ^ 32 ∧ limb b k ≤ twoP k)
    (out : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u32).val = limb a k + twoP k - limb b k) :
    field.radix25.FieldElement.sub_loop a b out i ⦃ r =>
      ∀ k < 10, limb r k = limb a k + twoP k - limb b k ⦄ := by
  unfold field.radix25.FieldElement.sub_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U32 10#usize × Std.Usize) =>
      10 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 10 ∧ ∀ k < x.2.2.2.val,
      (x.2.2.1.val.getD k 0#u32).val = limb a k + twoP k - limb b k)
  · rintro ⟨a', b', out, i⟩ ⟨ha', hb', hi, hinv⟩
    simp only at ha' hb' hi hinv ⊢
    subst ha' hb'
    unfold field.radix25.FieldElement.sub_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      have hbi := hb i.val hi10
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with two_p_spec as ⟨T, hT⟩
      step with index_getD T i 0#u32 (by simpa using hi10) as ⟨t, ht⟩
      have ht : t.val = twoP i.val := by rw [ht, hT]; exact two_p_getD i.val hi10
      have ex : x.val = limb a' i.val := by rw [hx]; rfl
      step as ⟨u, hu⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      have ey : y.val = limb b' i.val := by rw [hy]; rfl
      step as ⟨s, hs⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' s 0#u32 (fun k v => v.val = limb a' k + twoP k - limb b' k)
        (by simpa using hi10) ho hi' hinv (by omega)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨rfl, rfl, hi, hinv⟩

theorem sub_uncarried_loop_spec (a b : field.FieldElement) (hb : ∀ k < 10, limb a k + twoP k < 2 ^ 32 ∧ limb b k ≤ twoP k)
    (out : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u32).val = limb a k + twoP k - limb b k) :
    field.radix25.FieldElement.sub_uncarried_loop a b out i ⦃ r =>
      ∀ k < 10, limb r k = limb a k + twoP k - limb b k ⦄ := by
  unfold field.radix25.FieldElement.sub_uncarried_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U32 10#usize × Std.Usize) =>
      10 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 10 ∧ ∀ k < x.2.2.2.val,
      (x.2.2.1.val.getD k 0#u32).val = limb a k + twoP k - limb b k)
  · rintro ⟨a', b', out, i⟩ ⟨ha', hb', hi, hinv⟩
    simp only at ha' hb' hi hinv ⊢
    subst ha' hb'
    unfold field.radix25.FieldElement.sub_uncarried_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      have hbi := hb i.val hi10
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with two_p_spec as ⟨T, hT⟩
      step with index_getD T i 0#u32 (by simpa using hi10) as ⟨t, ht⟩
      have ht : t.val = twoP i.val := by rw [ht, hT]; exact two_p_getD i.val hi10
      have ex : x.val = limb a' i.val := by rw [hx]; rfl
      step as ⟨u, hu⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      have ey : y.val = limb b' i.val := by rw [hy]; rfl
      step as ⟨s, hs⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' s 0#u32 (fun k v => v.val = limb a' k + twoP k - limb b' k)
        (by simpa using hi10) ho hi' hinv (by omega)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨rfl, rfl, hi, hinv⟩

theorem digits_sub (f g h : Nat → Nat) (hle : ∀ k < 10, g k ≤ f k + twoP k)
    (e : ∀ k < 10, h k = f k + twoP k - g k) : digits h + digits g = digits f + 2 * p := by
  rw [← digits_two_p, ← digits_add h g (fun k => h k + g k) (fun _ _ => rfl),
    ← digits_add f twoP (fun k => f k + twoP k) (fun _ _ => rfl)]
  exact digits_congr fun k hk => by have := hle k hk; have := e k hk; omega

theorem sub_room {a b : field.FieldElement} (ha : Carried a) (hb : Carried b) :
    ∀ k < 10, limb a k + twoP k < 2 ^ 32 ∧ limb b k ≤ twoP k := by
  intro k hk
  have := ha k hk; have := hb k hk
  have := wid_two k; have := two_p_room k
  omega

/-- `add`: the carried sum of two carried elements. -/
theorem fe_add_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix25.FieldElement.add a b ⦃ c => Elem c (x + y) ⦄ := by
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  unfold field.radix25.FieldElement.add
  step with add_loop_spec a b (fun k hk => by
    have := hca k hk; have := hcb k hk; have := wid_two k; omega)
    _ 0#usize (by simp) (fun k hk => absurd hk (by simp)) as ⟨s, hs⟩
  apply WP.spec_mono (reduce_spec s)
  intro r hr
  obtain ⟨hc, hv⟩ := reduce_elem s r (fun k hk => by
    have := hca k hk; have := hcb k hk; have := wid_two k
    rw [hs k hk]; omega) hr
  refine ⟨hc, ?_⟩
  unfold Repr at hra hrb ⊢
  rw [hv, ← hra, ← hrb, val25, digits_add _ _ _ hs, Nat.cast_add]; rfl

/-- `sub`: the carried difference of two carried elements, through `a + 2p - b`. -/
theorem fe_sub_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix25.FieldElement.sub a b ⦃ c => Elem c (x - y) ⦄ := by
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  have hroom := sub_room hca hcb
  unfold field.radix25.FieldElement.sub
  step with sub_loop_spec a b hroom _ 0#usize (by simp) (fun k hk => absurd hk (by simp)) as ⟨s, hs⟩
  apply WP.spec_mono (reduce_spec s)
  intro r hr
  obtain ⟨hc, hv⟩ := reduce_elem s r (fun k hk => by
    have := hca k hk; have := hcb k hk; have := wid_two k
    have := two_p_room k
    rw [hs k hk]; omega) hr
  refine ⟨hc, ?_⟩
  unfold Repr at hra hrb ⊢
  rw [hv]
  exact sub_repr (digits_sub (limb a) (limb b) (limb s)
    (fun k hk => by have := hroom k hk; omega) hs) hra hrb

/-- `add_uncarried`: `a + b` within `mul`'s bound. -/
theorem fe_add_uncarried_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x)
    (hb : Elem b y) :
    field.radix25.FieldElement.add_uncarried a b ⦃ c => LooseElem c (x + y) ⦄ := by
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  unfold field.radix25.FieldElement.add_uncarried
  step with add_uncarried_loop_spec a b (fun k hk => by
    have := hca k hk; have := hcb k hk; have := wid_two k; omega)
    _ 0#usize (by simp) (fun k hk => absurd hk (by simp)) as ⟨s, hs⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hca k hk; have := hcb k hk; have := wid_two k
    rw [hs k hk]; omega
  · unfold Repr at hra hrb ⊢
    rw [← hra, ← hrb, val25, digits_add _ _ _ hs, Nat.cast_add]; rfl

/-- `sub_uncarried`: `a + 2p - b` within `mul`'s bound. -/
theorem fe_sub_uncarried_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x)
    (hb : Elem b y) :
    field.radix25.FieldElement.sub_uncarried a b ⦃ c => LooseElem c (x - y) ⦄ := by
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  have hroom := sub_room hca hcb
  unfold field.radix25.FieldElement.sub_uncarried
  step with sub_uncarried_loop_spec a b hroom _ 0#usize (by simp) (fun k hk => absurd hk (by simp)) as ⟨s, hs⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hca k hk; have := hcb k hk; have := wid_two k
    have := two_p_room k
    rw [hs k hk]; omega
  · unfold Repr at hra hrb ⊢
    exact sub_repr (digits_sub (limb a) (limb b) (limb s)
      (fun k hk => by have := hroom k hk; omega) hs) hra hrb

/-! ## Ten-entry arrays -/

theorem arr10_cases {α : Type} (a : Array α 10#usize) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9, a = Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := by
  have hl : a.val.length = 10 := a.property
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, h⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9, a.val = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := by
    rcases hv : a.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, Aeneas.Std.Array.ext _ _ (by simp [h])⟩

section
variable {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v : α)

@[simp] theorem index_make10_0 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 0#usize = ok x0 := rfl
@[simp] theorem index_make10_1 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 1#usize = ok x1 := rfl
@[simp] theorem index_make10_2 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 2#usize = ok x2 := rfl
@[simp] theorem index_make10_3 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 3#usize = ok x3 := rfl
@[simp] theorem index_make10_4 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 4#usize = ok x4 := rfl
@[simp] theorem index_make10_5 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 5#usize = ok x5 := rfl
@[simp] theorem index_make10_6 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 6#usize = ok x6 := rfl
@[simp] theorem index_make10_7 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 7#usize = ok x7 := rfl
@[simp] theorem index_make10_8 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 8#usize = ok x8 := rfl
@[simp] theorem index_make10_9 :
    Array.index_usize (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 9#usize = ok x9 := rfl
@[simp] theorem update_make10_0 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 0#usize v =
      ok (Array.make 10#usize [v, x1, x2, x3, x4, x5, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_1 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 1#usize v =
      ok (Array.make 10#usize [x0, v, x2, x3, x4, x5, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_2 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 2#usize v =
      ok (Array.make 10#usize [x0, x1, v, x3, x4, x5, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_3 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 3#usize v =
      ok (Array.make 10#usize [x0, x1, x2, v, x4, x5, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_4 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 4#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, v, x5, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_5 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 5#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, x4, v, x6, x7, x8, x9]) := rfl
@[simp] theorem update_make10_6 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 6#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, x4, x5, v, x7, x8, x9]) := rfl
@[simp] theorem update_make10_7 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 7#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, v, x8, x9]) := rfl
@[simp] theorem update_make10_8 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 8#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, v, x9]) := rfl
@[simp] theorem update_make10_9 :
    Array.update (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) 9#usize v =
      ok (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, v]) := rfl
end

theorem val25_make (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U32) :
    val25 (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) =
      x0.val + 2 ^ 26 * x1.val + 2 ^ 51 * x2.val + 2 ^ 77 * x3.val + 2 ^ 102 * x4.val + 2 ^ 128
        * x5.val + 2 ^ 153 * x6.val + 2 ^ 179 * x7.val + 2 ^ 204 * x8.val + 2 ^ 230 * x9.val := rfl

theorem digits_limb (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U32) :
    digits (limb (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])) =
      x0.val + 2 ^ 26 * x1.val + 2 ^ 51 * x2.val + 2 ^ 77 * x3.val + 2 ^ 102 * x4.val +
        2 ^ 128 * x5.val + 2 ^ 153 * x6.val + 2 ^ 179 * x7.val + 2 ^ 204 * x8.val +
        2 ^ 230 * x9.val := rfl

theorem digits_col (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U64) :
    digits (col (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])) =
      x0.val + 2 ^ 26 * x1.val + 2 ^ 51 * x2.val + 2 ^ 77 * x3.val + 2 ^ 102 * x4.val + 2 ^ 128
        * x5.val + 2 ^ 153 * x6.val + 2 ^ 179 * x7.val + 2 ^ 204 * x8.val + 2 ^ 230 * x9.val := rfl

theorem carried_make {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U32}
    (h0 : x0.val < 2 ^ 26 + 2 ^ 17) (h1 : x1.val < 2 ^ 25 + 2 ^ 17)
    (h2 : x2.val < 2 ^ 26 + 2 ^ 17) (h3 : x3.val < 2 ^ 25 + 2 ^ 17)
    (h4 : x4.val < 2 ^ 26 + 2 ^ 17) (h5 : x5.val < 2 ^ 25 + 2 ^ 17)
    (h6 : x6.val < 2 ^ 26 + 2 ^ 17) (h7 : x7.val < 2 ^ 25 + 2 ^ 17)
    (h8 : x8.val < 2 ^ 26 + 2 ^ 17) (h9 : x9.val < 2 ^ 25 + 2 ^ 17) :
    Carried (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) := by
  intro k hk
  interval_cases k <;> assumption

/-! ## `carry` -/

@[step] theorem low_spec25 (x : Std.U64) : field.radix25.low x ⦃ y => y.val = x.val % 2 ^ 32 ⦄ := by
  unfold field.radix25.low
  simp [UScalar.cast_val_eq]

theorem order_spec (i : Std.Usize) (hi : i.val < 9) :
    Array.index_usize field.radix25.CARRY_ORDER i ⦃ j => j = i ⦄ := by
  apply WP.spec_mono (index_getD _ i 0#usize (by simpa using hi))
  rintro x rfl
  apply UScalar.eq_of_val_eq
  unfold field.radix25.CARRY_ORDER
  generalize i.val = n at hi
  interval_cases n <;> rfl

/-- One carry moves `f s`'s high bits into digit `s + 1` and keeps the value. -/
theorem digits_carry (f g : Nat → Nat) (s : Nat) (hs : s < 9) (h0 : g s = f s % 2 ^ wid s)
    (h1 : g (s + 1) = f (s + 1) + f s / 2 ^ wid s)
    (h : ∀ k < 10, k ≠ s → k ≠ s + 1 → g k = f k) : digits g = digits f := by
  have e : ∀ k < 10, g k = if k = s then f s % 2 ^ wid s else
      if k = s + 1 then f (s + 1) + f s / 2 ^ wid s else f k := by
    intro k hk
    split
    · rename_i h; rw [h, h0]
    · split
      · rename_i h; rw [h, h1]
      · exact h k hk (by assumption) (by assumption)
  rw [digits_congr e]
  clear h0 h1 h e
  interval_cases s <;> simp [digits, wid] <;> omega

theorem carry_loop_spec (z0 z : Array Std.U64 10#usize) (s : Std.Usize) (hs : s.val ≤ 9)
    (hv : digits (col z) = digits (col z0)) (hlo : ∀ k < s.val, col z k < 2 ^ wid k)
    (hat : col z s.val < 2 ^ 63 + 2 ^ 39) (hhi : ∀ k < 10, s.val < k → col z k < 2 ^ 63) :
    field.radix25.FieldElement.carry_loop z s ⦃ r =>
      digits (col r) = digits (col z0) ∧ (∀ k < 9, col r k < 2 ^ wid k) ∧
        col r 9 < 2 ^ 63 + 2 ^ 39 ⦄ := by
  unfold field.radix25.FieldElement.carry_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 10#usize × Std.Usize) => 9 - x.2.val)
    (fun x => x.2.val ≤ 9 ∧ digits (col x.1) = digits (col z0) ∧
      (∀ k < x.2.val, col x.1 k < 2 ^ wid k) ∧ col x.1 x.2.val < 2 ^ 63 + 2 ^ 39 ∧
      ∀ k < 10, x.2.val < k → col x.1 k < 2 ^ 63)
  · rintro ⟨z, s⟩ ⟨hs, hv, hlo, hat, hhi⟩
    simp only at hs hv hlo hat hhi ⊢
    unfold field.radix25.FieldElement.carry_loop.body
    simp only [lift, bind_ok]
    split
    · rename_i hlt
      have hs9 : s.val < 9 := by simpa using hlt
      step with order_spec s hs9 as ⟨j, hj⟩
      subst hj
      step with index_getD z j 0#u64 (by simp; omega) as ⟨x, hx⟩
      have ex : x.val = col z j.val := by rw [hx]; rfl
      step with widths_spec j (by omega) as ⟨w, hw⟩
      have hwl := wid_le j.val
      have h2 := wid_two j.val
      step as ⟨c, hc⟩
      have ec : c.val = col z j.val / 2 ^ wid j.val := by
        rw [hc, ex, hw, Nat.shiftRight_eq_div_pow]
      have bc : c.val < 2 ^ 39 := by
        rw [ec, Nat.div_lt_iff_lt_mul (by positivity)]
        calc col z j.val < 2 ^ 39 * 2 ^ 25 := by omega
          _ ≤ 2 ^ 39 * 2 ^ wid j.val := Nat.mul_le_mul_left _ h2.1
      step as ⟨j1, hj1⟩
      step with index_getD z j1 0#u64 (by simp; omega) as ⟨y, hy⟩
      have ey : y.val = col z (j.val + 1) := by rw [hy, hj1]; rfl
      have by' := hhi (j.val + 1) (by omega) (by omega)
      step as ⟨t, ht⟩
      step as ⟨z1, hz1⟩
      step with mask_spec j (by omega) as ⟨m, hm⟩
      step with index_getD z1 j 0#u64 (by simp; omega) as ⟨u, hu⟩
      have l1 : j1.val < z.val.length := by rw [z.property]; simp; omega
      have eu : u.val = x.val := by
        rw [hu, hz1, Array.set_val_eq, getD_set _ _ _ _ _ l1, ite_eq_right (by omega), hx]
      have ev : (u &&& UScalar.cast .U64 m).val = col z j.val % 2 ^ wid j.val := by
        rw [UScalar.val_and, show (UScalar.cast .U64 m).val = m.val by
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans (u32_lt m) (by simp)), hm,
          Nat.and_two_pow_sub_one_eq_mod, eu, ex]
      step as ⟨z2, hz2⟩
      step as ⟨s', hs'⟩
      have l0 : j.val < z1.val.length := by rw [z1.property]; simp; omega
      have g : ∀ k, col z2 k = if k = j.val then col z j.val % 2 ^ wid j.val else
          if k = j.val + 1 then col z (j.val + 1) + col z j.val / 2 ^ wid j.val else col z k := by
        intro k
        rw [col, hz2, Array.set_val_eq, getD_set _ _ _ _ _ l0]
        split
        · exact ev
        · rw [hz1, Array.set_val_eq, getD_set _ _ _ _ _ l1, hj1]
          split
          · rw [ht, ey, ec]
          · rfl
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [← hv]
        refine digits_carry _ _ j.val hs9 ?_ ?_ ?_
        · rw [g]; simp
        · rw [g]; simp
        · intro k _ h1 h2; rw [g, ite_eq_right h1, ite_eq_right h2]
      · intro k hk
        rw [g]
        split
        · rename_i h; rw [h]; exact Nat.mod_lt _ (by positivity)
        · rw [ite_eq_right (by omega)]; exact hlo k (by omega)
      · rw [g, hs', ite_eq_right (by omega)]; simp only [ite_true]; omega
      · intro k hk hk'
        rw [g, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi k hk (by omega)
    · rename_i hge
      have h9 : s.val = 9 := by
        have : ¬ s.val < 9 := by simpa using hge
        omega
      simp only [WP.spec_ok]
      rw [h9] at hlo hat
      exact ⟨hv, hlo, hat⟩
  · exact ⟨hs, hv, hlo, hat, hhi⟩

/-- `carry`: column sums below `2^63`, as a carried element of their value. -/
theorem carry_spec25 (z : Array Std.U64 10#usize) (hz : ∀ k < 10, col z k < 2 ^ 63) :
    field.radix25.FieldElement.carry z ⦃ r =>
      Carried r ∧ Repr r ((digits (col z) : Nat) : F) ⦄ := by
  unfold field.radix25.FieldElement.carry
  step with carry_loop_spec z z 0#usize (by simp) rfl (fun k hk => absurd hk (by simp))
    (lt_trans (hz 0 (by norm_num)) (by norm_num)) (fun k hk _ => hz k hk) as ⟨y, hv, hlo, h9⟩
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, rfl⟩ := arr10_cases y
  have b0 := hlo 0 (by norm_num); have b1 := hlo 1 (by norm_num)
  have b2 := hlo 2 (by norm_num); have b3 := hlo 3 (by norm_num)
  have b4 := hlo 4 (by norm_num); have b5 := hlo 5 (by norm_num)
  have b6 := hlo 6 (by norm_num); have b7 := hlo 7 (by norm_num)
  have b8 := hlo 8 (by norm_num)
  clear hlo
  change x0.val < 2 ^ 26 at b0; change x1.val < 2 ^ 25 at b1
  change x2.val < 2 ^ 26 at b2; change x3.val < 2 ^ 25 at b3
  change x4.val < 2 ^ 26 at b4; change x5.val < 2 ^ 25 at b5
  change x6.val < 2 ^ 26 at b6; change x7.val < 2 ^ 25 at b7
  change x8.val < 2 ^ 26 at b8; change x9.val < 2 ^ 63 + 2 ^ 39 at h9
  rw [digits_col] at hv
  rw [limbs_eq]
  step as ⟨i, hi⟩
  obtain rfl : i = 9#usize := UScalar.eq_of_val_eq (by simpa using hi)
  simp only [index_make10_9, index_make10_0, bind_ok]
  step as ⟨c, hc⟩
  have ec : c.val = x9.val / 2 ^ 25 := by rw [hc, Nat.shiftRight_eq_div_pow]
  step as ⟨d, hd⟩
  step as ⟨s0, hs0⟩
  simp only [update_make10_0, bind_ok]
  step with mask25_spec as ⟨m, hm⟩
  subst hm
  simp only [lift, index_make10_9, update_make10_9, index_make10_0, index_make10_1, bind_ok]
  have e9 : (x9 &&& UScalar.cast .U64 33554431#u32).val = x9.val % 2 ^ 25 := by
    rw [UScalar.val_and, show (UScalar.cast .U64 33554431#u32).val = 2 ^ 25 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  generalize (x9 &&& UScalar.cast .U64 33554431#u32) = r9 at e9
  step as ⟨c0, hc0⟩
  have ec0 : c0.val = s0.val / 2 ^ 26 := by rw [hc0, Nat.shiftRight_eq_div_pow]
  step as ⟨s1, hs1⟩
  simp only [update_make10_1, bind_ok]
  step with mask26_spec as ⟨m, hm⟩
  subst hm
  simp only [index_make10_0, update_make10_0, bind_ok]
  have e0 : (s0 &&& UScalar.cast .U64 67108863#u32).val = s0.val % 2 ^ 26 := by
    rw [UScalar.val_and, show (UScalar.cast .U64 67108863#u32).val = 2 ^ 26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  generalize (s0 &&& UScalar.cast .U64 67108863#u32) = r0 at e0
  step as ⟨l0, hl0⟩
  simp only [index_make10_1, bind_ok]
  step as ⟨l1, hl1⟩
  simp only [index_make10_2, bind_ok]
  step as ⟨l2, hl2⟩
  simp only [index_make10_3, bind_ok]
  step as ⟨l3, hl3⟩
  simp only [index_make10_4, bind_ok]
  step as ⟨l4, hl4⟩
  simp only [index_make10_5, bind_ok]
  step as ⟨l5, hl5⟩
  simp only [index_make10_6, bind_ok]
  step as ⟨l6, hl6⟩
  simp only [index_make10_7, bind_ok]
  step as ⟨l7, hl7⟩
  simp only [index_make10_8, bind_ok]
  step as ⟨l8, hl8⟩
  simp only [index_make10_9, bind_ok]
  step as ⟨l9, hl9⟩
  clear hc hc0 hi hz
  refine ⟨carried_make (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), ?_⟩
  unfold Repr
  rw [val25_make, ← hv]
  apply cast_fold _ _ c.val
  omega

end ecc_25519.wasm32
