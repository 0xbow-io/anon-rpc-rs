/-
`src/ntt.rs` on the extracted code: `ntt` is FIPS 204's NTT and `invntt_tomont` is NTT⁻¹ times
the Montgomery factor `2^32`, modulo `q`, with the bounds each documents. The loops follow the
butterflies of `NttSpec` one by one, and each `i32` coefficient stays congruent to the
specification's coefficient at the same point.
-/
import MlDsaVerify.Proofs.Arith
import MlDsaVerify.Proofs.Basic
import MlDsaVerify.Proofs.NttSpec
import MlDsaVerify.Proofs.NttTable
import MlDsaVerify.Proofs.Zq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- A Montgomery product by a twiddle in Montgomery form is the product by the twiddle. -/
theorem mont_zq (t zeta x : Int) (zs : Zq) (h1 : (t * 2^32 - zeta * x) % Q = 0)
    (h2 : (zeta - (zs.val : Int) * 2^32) % Q = 0) : toZq t = zs * toZq x := by
  rw [← toZq_natCast zs, ← toZq_mul, toZq_eq_iff]
  obtain ⟨c1, hc1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨c2, hc2⟩ := Int.dvd_of_emod_eq_zero h2
  apply Int.emod_eq_zero_of_dvd
  refine ⟨8265825 * c1 + 8265825 * x * c2 - 4236238847 * (t - (zs.val : Int) * x), ?_⟩
  simp only [Q] at hc1 hc2 ⊢
  linear_combination 8265825 * hc1 + 8265825 * x * hc2

theorem poly_get_set (v : Poly) (i j : Nat) (x : Zq) (hj : j < 256) :
    (v.set! i x)[j]! = if i = j then x else v[j]! := by
  simp [hj, Vector.getElem_set!]

theorem arr_get_set (a : Array Std.I32 256#usize) (k : Std.Usize) (x : Std.I32) (i : Nat)
    (hk : k.val < 256) (hi : i < 256) :
    (a.set k x).val[i]! = if i = k.val then x else a.val[i]! := by
  have hl : a.val.length = 256 := a.property
  rw [Array.set_val_eq]
  split
  · rename_i h; subst h; exact List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩
  · rename_i h; exact List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)

theorem arr_get_idx {α : Type} [Inhabited α] (a : Array α 256#usize) (k : Std.Usize) (n : Nat)
    (h : k.val = n) (hk : k.val < a.val.length) : a.val[k.val]'hk = a.val[n]! := by
  subst h; exact (getElem!_pos a.val k.val hk).symm

theorem bfly_get (z : Zq) (len j i : Nat) (b : Poly) (hl : 0 < len) (hj : j + len < 256)
    (hi : i < 256) :
    (bfly z len b j)[i]! =
      if i = j then b[j]! + z * b[j + len]!
      else if i = j + len then b[j]! - z * b[j + len]! else b[i]! := by
  unfold bfly
  rw [poly_get_set _ _ _ _ hi, poly_get_set _ _ _ _ (by omega), poly_get_set _ _ _ _ hi]
  by_cases h1 : i = j
  · subst h1
    simp only [show ¬ i + len = i by omega, ite_true, ite_false]
  · by_cases h2 : i = j + len
    · subst h2
      simp only [ite_true, h1, ite_false, show ¬ j = j + len by omega]
    · simp only [show ¬ j = i by omega, show ¬ j + len = i by omega, ite_false, h1, h2]

/-- The coefficients a butterfly loop at `j` of the block at `start` has not written. -/
def fresh (start len j i : Nat) : Prop := (j ≤ i ∧ i < start + len) ∨ j + len ≤ i

theorem ntt_inner_spec (len start : Std.Usize) (zeta : Std.I32) (zs : Zq) (B : Int) (w : Poly)
    (hlen : 0 < len.val) (hblk : start.val + 2 * len.val ≤ 256)
    (hB : B + Q ≤ 2^31)
    (hz : (zeta.val - (zs.val : Int) * 2^32) % Q = 0)
    (hzb : -4190208 ≤ zeta.val ∧ zeta.val ≤ 4190208)
    (a : Array Std.I32 256#usize) (j : Std.Usize) (hj0 : start.val ≤ j.val)
    (hj1 : j.val ≤ start.val + len.val)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' start.val (j.val - start.val)).foldl (bfly zs len.val) w)[i]!)
    (hbnd : ∀ i < 256, -(B + Q) < (a.val[i]!).val ∧ (a.val[i]!).val < B + Q ∧
      (fresh start.val len.val j.val i → -B < (a.val[i]!).val ∧ (a.val[i]!).val < B)) :
    ntt.ntt_loop0_loop0_loop0 a len start zeta j ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val =
        ((List.range' start.val len.val).foldl (bfly zs len.val) w)[i]! ∧
      -(B + Q) < (r.val[i]!).val ∧ (r.val[i]!).val < B + Q ∧
      (start.val + 2 * len.val ≤ i → -B < (r.val[i]!).val ∧ (r.val[i]!).val < B) ⦄ := by
  unfold ntt.ntt_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize) => start.val + len.val - p.2.val)
    (fun p => start.val ≤ p.2.val ∧ p.2.val ≤ start.val + len.val ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' start.val (p.2.val - start.val)).foldl (bfly zs len.val) w)[i]!) ∧
      (∀ i < 256, -(B + Q) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B + Q ∧
        (fresh start.val len.val p.2.val i → -B < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B)))
  · rintro ⟨a, j⟩ ⟨hj0, hj1, hrel, hbnd⟩
    simp only at hj0 hj1 hrel hbnd ⊢
    unfold ntt.ntt_loop0_loop0_loop0.body
    step as ⟨e, he⟩
    split
    · rename_i hlt
      have hjl : j.val < start.val + len.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      have hxb := hbnd (j.val + len.val) (by omega)
      have hxv : x = a.val[j.val + len.val]! := by rw [hx]; exact arr_get_idx _ _ _ hi1 _
      rw [← hxv] at hxb
      have hxf := hxb.2.2 (Or.inr (le_refl _))
      step with mont_mul_spec zeta x (by nlinarith) (by nlinarith) as ⟨t, ht1, ht2, ht3⟩
      step as ⟨y, hy⟩
      have hyv : y = a.val[j.val]! := by rw [hy]; exact arr_get_idx _ _ _ rfl _
      have hyb := hbnd j.val (by omega)
      rw [← hyv] at hyb
      have hyf := hyb.2.2 (Or.inl ⟨le_refl _, hjl⟩)
      step as ⟨d, hd⟩
      step as ⟨a1, ha1⟩
      step as ⟨y', hy'⟩
      have hy'v : y' = y := by
        rw [hy', arr_get_idx _ _ _ rfl, ha1, hyv, arr_get_set a i1 d j.val (by scalar_tac) (by omega)]
        simp only [hi1, show ¬ j.val = j.val + len.val by omega, ite_false]
      step as ⟨s, hs⟩
      step as ⟨a2, ha2⟩
      step as ⟨j1, hj1'⟩
      have hget : ∀ i < 256, a2.val[i]! =
          if i = j.val then s else if i = j.val + len.val then d else a.val[i]! := by
        intro i hi
        rw [ha2, arr_get_set _ _ _ _ (by scalar_tac) hi, ha1,
          arr_get_set _ _ _ _ (by scalar_tac) hi, hi1]
      have hfold : List.range' start.val (j1.val - start.val) =
          List.range' start.val (j.val - start.val) ++ [j.val] := by
        rw [show j1.val - start.val = (j.val - start.val) + 1 by omega, List.range'_concat]
        congr 2; omega
      have htz : toZq t.val = zs * toZq x.val := mont_zq _ _ _ _ ht3 hz
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro i hi
        rw [hfold, List.foldl_append, List.foldl_cons, List.foldl_nil,
          bfly_get _ _ _ _ _ hlen (by omega) hi, hget i hi, ← hrel j.val (by omega),
          ← hrel (j.val + len.val) (by omega), ← hyv, ← hxv, ← htz]
        split
        · rw [hs, hy'v, toZq_add]
        · split
          · rw [hd, toZq_sub]
          · exact hrel i hi
      · intro i hi
        rw [hget i hi]
        split
        · rename_i h; subst h; unfold fresh; rw [hs, hy'v]; omega
        · split
          · rename_i h h'; subst h'; unfold fresh; rw [hd]; omega
          · rename_i h h'
            refine ⟨(hbnd i hi).1, (hbnd i hi).2.1, fun hf => (hbnd i hi).2.2 ?_⟩
            unfold fresh at hf ⊢; omega
    · rename_i hge
      have hje : j.val = start.val + len.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      have hb := hbnd i hi
      refine ⟨by rw [hrel i hi, hje, Nat.add_sub_cancel_left], hb.1, hb.2.1, fun h => hb.2.2 ?_⟩
      unfold fresh; omega
  · exact ⟨hj0, hj1, hrel, hbnd⟩

theorem nttBlock_snd (len : Nat) (st : Poly × Nat) (a n : Nat) :
    ((List.range' a n).foldl (nttBlock len) st).2 = st.2 + n := by
  induction n generalizing a st with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    simp only [nttBlock]; omega

theorem ntt_mid_spec (len : Std.Usize) (nb : Nat) (B : Int) (hlen : 0 < len.val)
    (hnb : 2 * len.val * nb = 256) (hB : B + Q ≤ 2^31) (k0 : Nat) (hk0 : k0 + nb ≤ 255)
    (w : Poly) (a : Array Std.I32 256#usize) (k start : Std.Usize) (s : Nat) (hs : s ≤ nb)
    (hstart : start.val = 2 * len.val * s) (hk : k.val = k0 + s)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' 0 s).foldl (nttBlock len.val) (w, k0)).1[i]!)
    (hbnd : ∀ i < 256, -(B + Q) < (a.val[i]!).val ∧ (a.val[i]!).val < B + Q ∧
      (start.val ≤ i → -B < (a.val[i]!).val ∧ (a.val[i]!).val < B)) :
    ntt.ntt_loop0_loop0 a k len start ⦃ p => p.2.val = k0 + nb ∧ ∀ i < 256,
      toZq (p.1.val[i]!).val = ((List.range' 0 nb).foldl (nttBlock len.val) (w, k0)).1[i]! ∧
      -(B + Q) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B + Q ⦄ := by
  unfold ntt.ntt_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize) => 256 - p.2.2.val)
    (fun p => ∃ s, s ≤ nb ∧ p.2.2.val = 2 * len.val * s ∧ p.2.1.val = k0 + s ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' 0 s).foldl (nttBlock len.val) (w, k0)).1[i]!) ∧
      (∀ i < 256, -(B + Q) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B + Q ∧
        (p.2.2.val ≤ i → -B < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B)))
  · rintro ⟨a, k, start⟩ ⟨s, hs, hstart, hk, hrel, hbnd⟩
    simp only at hs hstart hk hrel hbnd ⊢
    unfold ntt.ntt_loop0_loop0.body
    simp only [params.N]
    split
    · rename_i hlt
      have hsn : s < nb := by
        by_contra hc
        have : 2 * len.val * nb ≤ 2 * len.val * s := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hblk : 2 * len.val * (s + 1) ≤ 256 := hnb ▸ Nat.mul_le_mul_left _ hsn
      step as ⟨k1, hk1⟩
      step as ⟨zeta, hzeta⟩
      have hzt := zetas_table (k0 + s + 1) (by omega) (by omega)
      have hzv : zeta = ntt.ZETAS.val[k0 + s + 1]! := by
        rw [hzeta]; exact arr_get_idx _ _ _ (by omega) _
      rw [← hzv] at hzt
      have hfold0 : ∀ i < 256, toZq (a.val[i]!).val =
          ((List.range' start.val (start.val - start.val)).foldl
            (bfly (zetas (k0 + s + 1)) len.val)
            ((List.range' 0 s).foldl (nttBlock len.val) (w, k0)).1)[i]! := by
        intro i hi; rw [Nat.sub_self]; exact hrel i hi
      step with ntt_inner_spec len start zeta (zetas (k0 + s + 1)) B _ hlen
        (by rw [hstart]; rw [Nat.mul_add, Nat.mul_one] at hblk; exact hblk) hB (by simpa [Q] using hzt.1) hzt.2 a start
        (le_refl _) (by omega) hfold0
        (fun i hi => ⟨(hbnd i hi).1, (hbnd i hi).2.1, fun hf => (hbnd i hi).2.2 (by
          unfold fresh at hf; omega)⟩) as ⟨a1, ha1⟩
      step as ⟨e, he⟩
      step as ⟨start1, hstart1⟩
      have hlt' : start.val < 256 := by scalar_tac
      refine ⟨⟨s + 1, by omega, by rw [hstart1, he, hstart]; ring, by omega, ?_, ?_⟩, by
        rw [hstart1, he]; omega⟩
      · intro i hi
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [(ha1 i hi).1]
        simp only [nttBlock, Nat.zero_add, Nat.one_mul, nttBlock_snd, hstart]
      · intro i hi
        refine ⟨(ha1 i hi).2.1, (ha1 i hi).2.2.1, fun h => (ha1 i hi).2.2.2 ?_⟩
        rw [hstart1, he, hstart] at h; rw [hstart]; linarith
    · rename_i hge
      have hsn : s = nb := by
        by_contra hc
        have : 2 * len.val * (s + 1) ≤ 2 * len.val * nb := Nat.mul_le_mul_left _ (by omega)
        have h256 : 256 ≤ start.val := by scalar_tac
        rw [Nat.mul_add, Nat.mul_one, ← hstart, hnb] at this
        omega
      subst hsn
      simp only [WP.spec_ok]
      exact ⟨hk, fun i hi => ⟨hrel i hi, (hbnd i hi).1, (hbnd i hi).2.1⟩⟩
  · exact ⟨s, hs, hstart, hk, hrel, hbnd⟩

theorem ntt_layer_facts (l : Nat) (h : l < 8) :
    0 < 128 / 2^l ∧ 2 * (128 / 2^l) * 2^l = 256 ∧ 256 / (2 * (128 / 2^l)) = 2^l ∧
      128 / 2^l / 2 = 128 / 2^(l + 1) ∧ 2^l - 1 + 2^l ≤ 255 := by
  interval_cases l <;> decide

theorem nttLayer_snd (w : Poly) (l : Nat) (h : l ≤ 8) :
    ((List.range' 0 l).foldl nttLayer (w, 0)).2 = 2^l - 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [nttLayer, nttBlock_snd, ih (by omega), Nat.zero_add, Nat.one_mul,
      (ntt_layer_facts l (by omega)).2.2.1, Nat.pow_succ]
    have : 1 ≤ 2^l := Nat.one_le_two_pow
    omega

/-- A coefficient array read as a polynomial over `ℤ_q`. -/
def polyOf (a : Array Std.I32 256#usize) : Poly :=
  Vector.ofFn fun i : Fin 256 => toZq (a.val[i.val]!).val

theorem polyOf_get (a : Array Std.I32 256#usize) (i : Nat) (hi : i < 256) :
    (polyOf a)[i]! = toZq (a.val[i]!).val := by
  simp [polyOf, hi]

theorem ntt_outer_spec (B0 : Int) (hB : B0 + 8 * Q ≤ 2^31) (w : Poly)
    (a : Array Std.I32 256#usize) (k len layer : Std.Usize) (hl : layer.val ≤ 8)
    (hlen : len.val = 128 / 2^layer.val) (hk : k.val = 2^layer.val - 1)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' 0 layer.val).foldl nttLayer (w, 0)).1[i]!)
    (hbnd : ∀ i < 256, -(B0 + layer.val * Q) < (a.val[i]!).val ∧
      (a.val[i]!).val < B0 + layer.val * Q) :
    ntt.ntt_loop0 a k len layer ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = (NTT w)[i]! ∧
      -(B0 + 8 * Q) < (r.val[i]!).val ∧ (r.val[i]!).val < B0 + 8 * Q ⦄ := by
  unfold ntt.ntt_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize × Std.Usize) => 8 - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ 8 ∧ p.2.2.1.val = 128 / 2^p.2.2.2.val ∧
      p.2.1.val = 2^p.2.2.2.val - 1 ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' 0 p.2.2.2.val).foldl nttLayer (w, 0)).1[i]!) ∧
      (∀ i < 256, -(B0 + p.2.2.2.val * Q) < (p.1.val[i]!).val ∧
        (p.1.val[i]!).val < B0 + p.2.2.2.val * Q))
  · rintro ⟨a, k, len, layer⟩ ⟨hl, hlen, hk, hrel, hbnd⟩
    simp only at hl hlen hk hrel hbnd ⊢
    unfold ntt.ntt_loop0.body
    simp only [ntt.LAYERS]
    split
    · rename_i hlt
      have hl8 : layer.val < 8 := by scalar_tac
      obtain ⟨f1, f2, f3, f4, f5⟩ := ntt_layer_facts layer.val hl8
      have hsnd := nttLayer_snd w layer.val (by omega)
      have hQ : Q = 8380417 := rfl
      have hlay : (layer.val : Int) + 1 ≤ 8 := by omega
      step with ntt_mid_spec len (2^layer.val) (B0 + layer.val * Q) (by omega)
        (by rw [hlen]; exact f2) (by rw [hQ] at hB ⊢; nlinarith)
        (((List.range' 0 layer.val).foldl nttLayer (w, 0)).2)
        (by rw [hsnd]; exact f5)
        ((List.range' 0 layer.val).foldl nttLayer (w, 0)).1 a k 0#usize 0 (Nat.zero_le _)
        (by simp) (by rw [hk, hsnd]; rfl)
        (fun i hi => by simp only [List.range'_zero, List.foldl_nil]; exact hrel i hi)
        (fun i hi => ⟨by have := hbnd i hi; rw [hQ] at this ⊢; omega,
          by have := hbnd i hi; rw [hQ] at this ⊢; omega, fun _ => hbnd i hi⟩)
        as ⟨p, k1, hk1, ha1⟩
      step as ⟨len1, hlen1⟩
      step as ⟨layer1, hlayer1⟩
      refine ⟨by omega, by rw [hlen1, hlayer1, hlen, f4], ?_, ?_, ?_, by omega⟩
      · rw [hk1, hsnd, hlayer1, Nat.pow_succ]; omega
      · intro i hi
        rw [hlayer1, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
          (ha1 i hi).1]
        simp only [nttLayer, Nat.zero_add, Nat.one_mul, f3, Prod.mk.eta, hlen]
      · intro i hi
        have := ha1 i hi
        rw [hlayer1]; push_cast; rw [hQ] at this ⊢; omega
    · rename_i hge
      have hl8 : layer.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      refine ⟨?_, ?_, ?_⟩
      · rw [hrel i hi, hl8, NTT_eq]
      · have := (hbnd i hi).1; rw [hl8] at this; push_cast at this; linarith
      · have := (hbnd i hi).2; rw [hl8] at this; push_cast at this; linarith
  · exact ⟨hl, hlen, hk, hrel, hbnd⟩

/-- FIPS 204 Algorithm 41: `ntt` computes NTT(a) modulo `q`, and an input bounded by `B` comes
out bounded by `B + 8q`. -/
theorem ntt_spec (a : Array Std.I32 256#usize) (B : Int) (hB : B + 8 * Q ≤ 2^31)
    (hb : ∀ i < 256, -B < (a.val[i]!).val ∧ (a.val[i]!).val < B) :
    ntt.ntt a ⦃ r => ∀ i < 256, toZq (r.val[i]!).val = (NTT (polyOf a))[i]! ∧
      -(B + 8 * Q) < (r.val[i]!).val ∧ (r.val[i]!).val < B + 8 * Q ⦄ := by
  unfold ntt.ntt
  simp only [params.N]
  step as ⟨len, hlen⟩
  exact ntt_outer_spec B hB (polyOf a) a 0#usize len 0#usize (by decide)
    (by rw [hlen]; rfl) (by rfl)
    (fun i hi => by
      rw [show (0#usize : Std.Usize).val = 0 from rfl]; exact (polyOf_get a i hi).symm)
    (fun i hi => by
      have h := hb i hi
      have h0 : ((0#usize : Std.Usize).val : Int) = 0 := rfl
      rw [h0, Int.zero_mul, Int.add_zero]; exact h)

theorem gs_get (z : Zq) (len j i : Nat) (b : Poly) (hl : 0 < len) (hj : j + len < 256)
    (hi : i < 256) :
    (gs z len b j)[i]! =
      if i = j then b[j]! + b[j + len]!
      else if i = j + len then z * (b[j]! - b[j + len]!) else b[i]! := by
  unfold gs
  simp only [poly_get_set _ _ _ _ hi, poly_get_set _ _ _ _ (show j + len < 256 by omega), ite_true,
    show ¬ j = j + len by omega]
  by_cases h1 : i = j
  · subst h1
    simp only [show ¬ i + len = i by omega, ite_true, ite_false]
  · by_cases h2 : i = j + len
    · subst h2
      simp only [ite_true, h1, ite_false, show ¬ j = j + len by omega]
    · simp only [show ¬ j = i by omega, show ¬ j + len = i by omega, ite_false, h1, h2]

theorem invntt_inner_spec (len start : Std.Usize) (zeta : Std.I32) (zs : Zq) (B : Int)
    (w : Poly) (hlen : 0 < len.val) (hblk : start.val + 2 * len.val ≤ 256) (hBQ : Q ≤ B)
    (hB : 2 * B ≤ 2^31)
    (hz : (zeta.val - (zs.val : Int) * 2^32) % Q = 0)
    (hzb : -4190208 ≤ zeta.val ∧ zeta.val ≤ 4190208)
    (a : Array Std.I32 256#usize) (j : Std.Usize) (hj0 : start.val ≤ j.val)
    (hj1 : j.val ≤ start.val + len.val)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' start.val (j.val - start.val)).foldl (gs zs len.val) w)[i]!)
    (hbnd : ∀ i < 256, -(2 * B) < (a.val[i]!).val ∧ (a.val[i]!).val < 2 * B ∧
      (fresh start.val len.val j.val i → -B < (a.val[i]!).val ∧ (a.val[i]!).val < B)) :
    ntt.invntt_tomont_loop0_loop0_loop0 a len start zeta j ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val =
        ((List.range' start.val len.val).foldl (gs zs len.val) w)[i]! ∧
      -(2 * B) < (r.val[i]!).val ∧ (r.val[i]!).val < 2 * B ∧
      (start.val + 2 * len.val ≤ i → -B < (r.val[i]!).val ∧ (r.val[i]!).val < B) ⦄ := by
  unfold ntt.invntt_tomont_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize) => start.val + len.val - p.2.val)
    (fun p => start.val ≤ p.2.val ∧ p.2.val ≤ start.val + len.val ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' start.val (p.2.val - start.val)).foldl (gs zs len.val) w)[i]!) ∧
      (∀ i < 256, -(2 * B) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < 2 * B ∧
        (fresh start.val len.val p.2.val i → -B < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B)))
  · rintro ⟨a, j⟩ ⟨hj0, hj1, hrel, hbnd⟩
    simp only at hj0 hj1 hrel hbnd ⊢
    unfold ntt.invntt_tomont_loop0_loop0_loop0.body
    step as ⟨e, he⟩
    split
    · rename_i hlt
      have hjl : j.val < start.val + len.val := by scalar_tac
      step as ⟨y, hy⟩
      have hyv : y = a.val[j.val]! := by rw [hy]; exact arr_get_idx _ _ _ rfl _
      have hyb := hbnd j.val (by omega)
      rw [← hyv] at hyb
      have hyf := hyb.2.2 (Or.inl ⟨le_refl _, hjl⟩)
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      have hxv : x = a.val[j.val + len.val]! := by rw [hx]; exact arr_get_idx _ _ _ hi1 _
      have hxb := hbnd (j.val + len.val) (by omega)
      rw [← hxv] at hxb
      have hxf := hxb.2.2 (Or.inr (le_refl _))
      step as ⟨s, hs⟩
      step as ⟨a1, ha1⟩
      step as ⟨x', hx'⟩
      have hx'v : x' = x := by
        rw [hx', arr_get_idx _ _ _ hi1, ha1, hxv,
          arr_get_set a j s (j.val + len.val) (by scalar_tac) (by omega)]
        simp only [show ¬ j.val + len.val = j.val by omega, ite_false]
      step as ⟨d, hd⟩
      rw [hx'v] at hd
      have hQ : Q = 8380417 := rfl
      step with mont_mul_spec zeta d (by rw [hQ] at *; nlinarith) (by rw [hQ] at *; nlinarith)
        as ⟨t, ht1, ht2, ht3⟩
      step as ⟨a2, ha2⟩
      step as ⟨j1, hj1'⟩
      have hget : ∀ i < 256, a2.val[i]! =
          if i = j.val then s else if i = j.val + len.val then t else a.val[i]! := by
        intro i hi
        rw [ha2, arr_get_set _ _ _ _ (by scalar_tac) hi, ha1,
          arr_get_set _ _ _ _ (by scalar_tac) hi, hi1]
        by_cases h1 : i = j.val + len.val
        · simp only [h1, ite_true, show ¬ j.val + len.val = j.val by omega, ite_false]
        · by_cases h2 : i = j.val
          · simp only [h2, ite_true, ite_false, show ¬ j.val = j.val + len.val by omega]
          · simp only [h1, h2, ite_false]
      have hfold : List.range' start.val (j1.val - start.val) =
          List.range' start.val (j.val - start.val) ++ [j.val] := by
        rw [show j1.val - start.val = (j.val - start.val) + 1 by omega, List.range'_concat]
        congr 2; omega
      have htz : toZq t.val = zs * toZq d.val := mont_zq _ _ _ _ ht3 hz
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro i hi
        rw [hfold, List.foldl_append, List.foldl_cons, List.foldl_nil,
          gs_get _ _ _ _ _ hlen (by omega) hi, hget i hi, ← hrel j.val (by omega),
          ← hrel (j.val + len.val) (by omega), ← hyv, ← hxv]
        split
        · rw [hs, toZq_add]
        · split
          · rw [htz, hd, toZq_sub]
          · exact hrel i hi
      · intro i hi
        rw [hget i hi]
        split
        · rename_i h; subst h; unfold fresh; rw [hs]; omega
        · split
          · rename_i h h'; subst h'; unfold fresh; omega
          · rename_i h h'
            refine ⟨(hbnd i hi).1, (hbnd i hi).2.1, fun hf => (hbnd i hi).2.2 ?_⟩
            unfold fresh at hf ⊢; omega
    · rename_i hge
      have hje : j.val = start.val + len.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      have hb := hbnd i hi
      refine ⟨by rw [hrel i hi, hje, Nat.add_sub_cancel_left], hb.1, hb.2.1, fun h => hb.2.2 ?_⟩
      unfold fresh; omega
  · exact ⟨hj0, hj1, hrel, hbnd⟩

theorem invBlock_snd (len : Nat) (st : Poly × Nat) (a n : Nat) :
    ((List.range' a n).foldl (invBlock len) st).2 = st.2 - n := by
  induction n generalizing a st with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    simp only [invBlock]; omega

/-- The negated twiddle in Montgomery form, against the specification's `0 - zetas k`. -/
theorem neg_zeta_rel (Z : Int) (z : Zq) (h : (Z - (z.val : Int) * 4294967296) % 8380417 = 0) :
    (-Z - (((0 : Zq) - z).val : Int) * 2^32) % Q = 0 := by
  have hz := z.isLt
  simp only [q] at hz
  rw [Fin.val_sub]
  simp only [Fin.val_zero, Nat.add_zero, q, Q]
  omega

theorem invntt_mid_spec (len : Std.Usize) (nb : Nat) (B : Int) (hlen : 0 < len.val)
    (hnb : 2 * len.val * nb = 256) (hBQ : Q ≤ B) (hB : 2 * B ≤ 2^31) (k0 : Nat)
    (hk0 : nb + 1 ≤ k0) (hk0' : k0 ≤ 256)
    (w : Poly) (a : Array Std.I32 256#usize) (k start : Std.Usize) (s : Nat) (hs : s ≤ nb)
    (hstart : start.val = 2 * len.val * s) (hk : k.val = k0 - s)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' 0 s).foldl (invBlock len.val) (w, k0)).1[i]!)
    (hbnd : ∀ i < 256, -(2 * B) < (a.val[i]!).val ∧ (a.val[i]!).val < 2 * B ∧
      (start.val ≤ i → -B < (a.val[i]!).val ∧ (a.val[i]!).val < B)) :
    ntt.invntt_tomont_loop0_loop0 a k len start ⦃ p => p.2.val = k0 - nb ∧ ∀ i < 256,
      toZq (p.1.val[i]!).val = ((List.range' 0 nb).foldl (invBlock len.val) (w, k0)).1[i]! ∧
      -(2 * B) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < 2 * B ⦄ := by
  unfold ntt.invntt_tomont_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize) => 256 - p.2.2.val)
    (fun p => ∃ s, s ≤ nb ∧ p.2.2.val = 2 * len.val * s ∧ p.2.1.val = k0 - s ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' 0 s).foldl (invBlock len.val) (w, k0)).1[i]!) ∧
      (∀ i < 256, -(2 * B) < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < 2 * B ∧
        (p.2.2.val ≤ i → -B < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < B)))
  · rintro ⟨a, k, start⟩ ⟨s, hs, hstart, hk, hrel, hbnd⟩
    simp only at hs hstart hk hrel hbnd ⊢
    unfold ntt.invntt_tomont_loop0_loop0.body
    simp only [params.N]
    split
    · rename_i hlt
      have hsn : s < nb := by
        by_contra hc
        have : 2 * len.val * nb ≤ 2 * len.val * s := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hblk : 2 * len.val * (s + 1) ≤ 256 := hnb ▸ Nat.mul_le_mul_left _ hsn
      step as ⟨k1, hk1⟩
      step as ⟨zi, hzi⟩
      have hzt := zetas_table (k0 - s - 1) (by omega) (by omega)
      have hzv : zi = ntt.ZETAS.val[k0 - s - 1]! := by
        rw [hzi]; exact arr_get_idx _ _ _ (by omega) _
      rw [← hzv] at hzt
      step as ⟨zeta, hzeta⟩
      have hfold0 : ∀ i < 256, toZq (a.val[i]!).val =
          ((List.range' start.val (start.val - start.val)).foldl
            (gs (0 - zetas (k0 - s - 1)) len.val)
            ((List.range' 0 s).foldl (invBlock len.val) (w, k0)).1)[i]! := by
        intro i hi; rw [Nat.sub_self]; exact hrel i hi
      step with invntt_inner_spec len start zeta (0 - zetas (k0 - s - 1)) B _ hlen
        (by rw [hstart]; rw [Nat.mul_add, Nat.mul_one] at hblk; exact hblk) hBQ hB
        (by rw [hzeta]; exact neg_zeta_rel _ _ hzt.1) (by rw [hzeta]; omega) a start
        (le_refl _) (by omega) hfold0
        (fun i hi => ⟨(hbnd i hi).1, (hbnd i hi).2.1, fun hf => (hbnd i hi).2.2 (by
          unfold fresh at hf; omega)⟩) as ⟨a1, ha1⟩
      step as ⟨e, he⟩
      step as ⟨start1, hstart1⟩
      have hlt' : start.val < 256 := by scalar_tac
      refine ⟨⟨s + 1, by omega, by rw [hstart1, he, hstart]; ring, by omega, ?_, ?_⟩, by
        rw [hstart1, he]; omega⟩
      · intro i hi
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [(ha1 i hi).1]
        simp only [invBlock, Nat.zero_add, Nat.one_mul, invBlock_snd, hstart]
      · intro i hi
        refine ⟨(ha1 i hi).2.1, (ha1 i hi).2.2.1, fun h => (ha1 i hi).2.2.2 ?_⟩
        rw [hstart1, he, hstart] at h; rw [hstart]; linarith
    · rename_i hge
      have hsn : s = nb := by
        by_contra hc
        have : 2 * len.val * (s + 1) ≤ 2 * len.val * nb := Nat.mul_le_mul_left _ (by omega)
        have h256 : 256 ≤ start.val := by scalar_tac
        rw [Nat.mul_add, Nat.mul_one, ← hstart, hnb] at this
        omega
      subst hsn
      simp only [WP.spec_ok]
      exact ⟨hk, fun i hi => ⟨hrel i hi, (hbnd i hi).1, (hbnd i hi).2.1⟩⟩
  · exact ⟨s, hs, hstart, hk, hrel, hbnd⟩

theorem inv_layer_facts (l : Nat) (h : l < 8) :
    0 < 2^l ∧ 2 * 2^l * (128 / 2^l) = 256 ∧ 256 / (2 * 2^l) = 128 / 2^l ∧
      128 / 2^l + 1 ≤ 256 / 2^l ∧ 256 / 2^l ≤ 256 ∧
      256 / 2^l - 128 / 2^l = 256 / 2^(l + 1) ∧ 2^l ≤ 128 := by
  interval_cases l <;> decide

theorem invLayer_snd (w : Poly) (l : Nat) (h : l ≤ 8) :
    ((List.range' 0 l).foldl invLayer (w, 256)).2 = 256 / 2^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨_, _, f3, _, _, f6, _⟩ := inv_layer_facts l (by omega)
    simp only [invLayer, invBlock_snd, ih (by omega), Nat.zero_add, Nat.one_mul, f3, f6]

theorem invntt_outer_spec (w : Poly)
    (a : Array Std.I32 256#usize) (k len layer : Std.Usize) (hl : layer.val ≤ 8)
    (hlen : len.val = 2^layer.val) (hk : k.val = 256 / 2^layer.val)
    (hrel : ∀ i < 256, toZq (a.val[i]!).val =
      ((List.range' 0 layer.val).foldl invLayer (w, 256)).1[i]!)
    (hbnd : ∀ i < 256, -(((2^layer.val : Nat) : Int) * Q) < (a.val[i]!).val ∧
      (a.val[i]!).val < ((2^layer.val : Nat) : Int) * Q) :
    ntt.invntt_tomont_loop0 a k len layer ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = ((List.range' 0 8).foldl invLayer (w, 256)).1[i]! ∧
      -(256 * Q) < (r.val[i]!).val ∧ (r.val[i]!).val < 256 * Q ⦄ := by
  unfold ntt.invntt_tomont_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize × Std.Usize) => 8 - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ 8 ∧ p.2.2.1.val = 2^p.2.2.2.val ∧
      p.2.1.val = 256 / 2^p.2.2.2.val ∧
      (∀ i < 256, toZq (p.1.val[i]!).val =
        ((List.range' 0 p.2.2.2.val).foldl invLayer (w, 256)).1[i]!) ∧
      (∀ i < 256, -(((2^p.2.2.2.val : Nat) : Int) * Q) < (p.1.val[i]!).val ∧
        (p.1.val[i]!).val < ((2^p.2.2.2.val : Nat) : Int) * Q))
  · rintro ⟨a, k, len, layer⟩ ⟨hl, hlen, hk, hrel, hbnd⟩
    simp only at hl hlen hk hrel hbnd ⊢
    unfold ntt.invntt_tomont_loop0.body
    simp only [ntt.LAYERS]
    have hQ : Q = 8380417 := rfl
    split
    · rename_i hlt
      have hl8 : layer.val < 8 := by scalar_tac
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := inv_layer_facts layer.val hl8
      have hsnd := invLayer_snd w layer.val (by omega)
      have hP : (((2^layer.val : Nat) : Int)) ≤ 128 := by exact_mod_cast f7
      have hP1 : 1 ≤ (((2^layer.val : Nat) : Int)) := by exact_mod_cast f1
      step with invntt_mid_spec len (128 / 2^layer.val) (((2^layer.val : Nat) : Int) * Q)
        (by omega) (by rw [hlen]; exact f2) (by rw [hQ]; nlinarith) (by rw [hQ]; nlinarith)
        (((List.range' 0 layer.val).foldl invLayer (w, 256)).2)
        (by rw [hsnd]; exact f4) (by rw [hsnd]; exact f5)
        ((List.range' 0 layer.val).foldl invLayer (w, 256)).1 a k 0#usize 0 (Nat.zero_le _)
        (by simp) (by rw [hk, hsnd]; rfl)
        (fun i hi => by simp only [List.range'_zero, List.foldl_nil]; exact hrel i hi)
        (fun i hi => ⟨by have := hbnd i hi; rw [hQ] at this ⊢; omega,
          by have := hbnd i hi; rw [hQ] at this ⊢; omega, fun _ => hbnd i hi⟩)
        as ⟨p, k1, hk1, ha1⟩
      step as ⟨len1, hlen1⟩
      step as ⟨layer1, hlayer1⟩
      refine ⟨by omega, by rw [hlen1, hlayer1, hlen, Nat.pow_succ], ?_, ?_, ?_, by omega⟩
      · rw [hk1, hsnd, hlayer1, f6]
      · intro i hi
        rw [hlayer1, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
          (ha1 i hi).1]
        simp only [invLayer, Nat.zero_add, Nat.one_mul, f3, Prod.mk.eta, hlen]
      · intro i hi
        have := ha1 i hi
        rw [hlayer1, Nat.pow_succ, Nat.cast_mul]; rw [hQ] at this ⊢
        constructor <;> push_cast at this ⊢ <;> linarith
    · rename_i hge
      have hl8 : layer.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      refine ⟨by rw [hrel i hi, hl8], ?_, ?_⟩
      · have := (hbnd i hi).1
        rw [hl8, show ((2^8 : Nat) : Int) = 256 by rfl] at this; exact this
      · have := (hbnd i hi).2
        rw [hl8, show ((2^8 : Nat) : Int) = 256 by rfl] at this; exact this
  · exact ⟨hl, hlen, hk, hrel, hbnd⟩

/-- FIPS 204 Algorithm 42: `invntt_tomont` computes `2^32 · NTT⁻¹(a)` modulo `q` on inputs in
`(-q, q)`, and its outputs lie in `(-q, q)`. -/
theorem invntt_tomont_spec (a : Array Std.I32 256#usize)
    (hb : ∀ i < 256, -Q < (a.val[i]!).val ∧ (a.val[i]!).val < Q) :
    ntt.invntt_tomont a ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = (4193792 : Zq) * (NTTInv (polyOf a))[i]! ∧
      -Q < (r.val[i]!).val ∧ (r.val[i]!).val < Q ⦄ := by
  unfold ntt.invntt_tomont
  simp only [params.N]
  have hQ : Q = 8380417 := rfl
  step with invntt_outer_spec (polyOf a) a 256#usize 1#usize 0#usize (by decide) (by rfl)
    (by rfl)
    (fun i hi => by
      rw [show (0#usize : Std.Usize).val = 0 from rfl]; exact (polyOf_get a i hi).symm)
    (fun i hi => by
      have h := hb i hi
      rw [show (0#usize : Std.Usize).val = 0 from rfl]; simpa using h) as ⟨a1, ha1⟩
  unfold ntt.invntt_tomont_loop1
  apply WP.spec_mono (map_loop_rel_spec (arith.mont_mul ntt.INVERSE_SCALE)
    (fun x y => -Q < y.val ∧ y.val < Q ∧ toZq y.val = 16382 * toZq x.val)
    (fun x => -(256 * Q) < x.val ∧ x.val < 256 * Q) ?_ ?_ a1 (fun i hi => (ha1 i hi).2))
  · intro r hr i hi
    obtain ⟨h1, h2, h3⟩ := hr i hi
    refine ⟨?_, h1, h2⟩
    rw [h3, (ha1 i hi).1, NTTInv_eq]
    simp only [hi, getElem!_pos, Vector.getElem_map]
    rw [← mul_assoc]; rfl
  · intro x hx
    have hs : ntt.INVERSE_SCALE.val = 41978 := by simp [ntt.INVERSE_SCALE]
    apply WP.spec_mono (mont_mul_spec ntt.INVERSE_SCALE x (by rw [hs, hQ] at *; omega)
      (by rw [hs, hQ] at *; omega))
    rintro y ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [hs] at h3
    have := mont_zq y.val 41978 x.val 16382 h3 (by decide)
    exact this
  · intro b i; simp only [ntt.invntt_tomont_loop1.body, params.N]

/-- A Montgomery reduction `t` of `m` is `m · 2^-32` in `ℤ_q`, with `2^-32 = 8265825`. -/
theorem mont_inv (t m : Int) (h : (t * 2^32 - m) % Q = 0) :
    toZq t = (8265825 : Zq) * toZq m := by
  rw [show (8265825 : Zq) = toZq 8265825 by decide, ← toZq_mul, toZq_eq_iff]
  obtain ⟨c1, hc1⟩ := Int.dvd_of_emod_eq_zero h
  apply Int.emod_eq_zero_of_dvd
  refine ⟨8265825 * c1 - 4236238847 * t, ?_⟩
  simp only [Q] at hc1 ⊢
  linear_combination 8265825 * hc1

/-- The pointwise loops: `acc[i] ± mont_mul(a[i], b[i])` for every `i`, with the operand bounds
`mont_mul` and the `i32` sum need. -/
theorem pointwise_loop_spec (sub : Bool)
    {body : Array Std.I32 256#usize × Std.Usize →
      Result (ControlFlow (Array Std.I32 256#usize × Std.Usize) (Array Std.I32 256#usize))}
    (acc a b : Array Std.I32 256#usize)
    (hbody : ∀ c i, body (c, i) = if i < 256#usize then (do
        let i1 ← Array.index_usize a i
        let i2 ← Array.index_usize b i
        let i3 ← arith.mont_mul i1 i2
        let i4 ← Array.index_usize c i
        let i5 ← if sub then i4 - i3 else i4 + i3
        let a1 ← Array.update c i i5
        let i6 ← i + 1#usize
        ok (ControlFlow.cont (a1, i6))) else ok (ControlFlow.done c))
    (hab : ∀ i < 256, -(2^31 * Q) < (a.val[i]!).val * (b.val[i]!).val ∧
      (a.val[i]!).val * (b.val[i]!).val < 2^31 * Q)
    (hacc : ∀ i < 256, -(2^31) + Q ≤ (acc.val[i]!).val ∧ (acc.val[i]!).val ≤ 2^31 - Q) :
    loop body (acc, 0#usize) ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = (if sub then (· - ·) else (· + ·)) (toZq (acc.val[i]!).val)
        ((8265825 : Zq) * (toZq (a.val[i]!).val * toZq (b.val[i]!).val)) ∧
      (acc.val[i]!).val - Q < (r.val[i]!).val ∧ (r.val[i]!).val < (acc.val[i]!).val + Q ⦄ := by
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧
      (∀ i < p.2.val,
        toZq (p.1.val[i]!).val = (if sub then (· - ·) else (· + ·)) (toZq (acc.val[i]!).val)
          ((8265825 : Zq) * (toZq (a.val[i]!).val * toZq (b.val[i]!).val)) ∧
        (acc.val[i]!).val - Q < (p.1.val[i]!).val ∧ (p.1.val[i]!).val < (acc.val[i]!).val + Q) ∧
      (∀ i, p.2.val ≤ i → i < 256 → p.1.val[i]! = acc.val[i]!))
  · rintro ⟨c, j⟩ ⟨hj, hdone, hrest⟩
    simp only at hj hdone hrest ⊢
    rw [hbody]
    split
    · rename_i hlt
      have hj' : j.val < 256 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hxv : x = a.val[j.val]! := by rw [hx]; exact arr_get_idx _ _ _ rfl _
      have hyv : y = b.val[j.val]! := by rw [hy]; exact arr_get_idx _ _ _ rfl _
      have hm := hab j.val hj'
      rw [← hxv, ← hyv] at hm
      step with mont_mul_spec x y hm.1 hm.2 as ⟨t, ht1, ht2, ht3⟩
      step as ⟨u, hu⟩
      have huv : u = acc.val[j.val]! := by
        rw [hu, arr_get_idx _ _ _ rfl, hrest j.val (le_refl _) hj']
      have hab' := hacc j.val hj'
      rw [← huv] at hab'
      have htz := mont_inv t.val (x.val * y.val) ht3
      rw [toZq_mul] at htz
      cases sub
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨v, hv⟩
        step as ⟨c1, hc1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro i hi
          rw [hc1, arr_get_set _ _ _ _ hj' (by omega)]
          split
          · rename_i h; subst h
            rw [hv, toZq_add, htz, hxv, hyv, huv]
            simp only [true_and]
            constructor <;> rw [← huv] <;> omega
          · exact hdone i (by omega)
        · intro i hi hi'
          rw [hc1, arr_get_set _ _ _ _ hj' hi', ite_eq_right_of_eq_false _ _ (by simp; omega)]
          exact hrest i (by omega) hi'
      · simp only [ite_true]
        step as ⟨v, hv⟩
        step as ⟨c1, hc1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro i hi
          rw [hc1, arr_get_set _ _ _ _ hj' (by omega)]
          split
          · rename_i h; subst h
            rw [hv, toZq_sub, htz, hxv, hyv, huv]
            simp only [true_and]
            constructor <;> rw [← huv] <;> omega
          · exact hdone i (by omega)
        · intro i hi hi'
          rw [hc1, arr_get_set _ _ _ _ hj' hi', ite_eq_right_of_eq_false _ _ (by simp; omega)]
          exact hrest i (by omega) hi'
    · rename_i hge
      have hj' : j.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi; exact hdone i (by omega)
  · exact ⟨by simp, fun i hi => by simp at hi, fun i _ _ => rfl⟩

/-- `pointwise_acc`: `acc + a ∘ b · 2^-32` in `ℤ_q`, each coefficient moving by less than `q`. -/
theorem pointwise_acc_spec (acc a b : Array Std.I32 256#usize)
    (hab : ∀ i < 256, -(2^31 * Q) < (a.val[i]!).val * (b.val[i]!).val ∧
      (a.val[i]!).val * (b.val[i]!).val < 2^31 * Q)
    (hacc : ∀ i < 256, -(2^31) + Q ≤ (acc.val[i]!).val ∧ (acc.val[i]!).val ≤ 2^31 - Q) :
    ntt.pointwise_acc acc a b ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = toZq (acc.val[i]!).val +
        (8265825 : Zq) * (toZq (a.val[i]!).val * toZq (b.val[i]!).val) ∧
      (acc.val[i]!).val - Q < (r.val[i]!).val ∧ (r.val[i]!).val < (acc.val[i]!).val + Q ⦄ := by
  unfold ntt.pointwise_acc ntt.pointwise_acc_loop
  exact pointwise_loop_spec false acc a b
    (fun c i => by simp only [ntt.pointwise_acc_loop.body, params.N, Bool.false_eq_true,
      ite_false]) hab hacc

/-- `pointwise_sub`: `acc - a ∘ b · 2^-32` in `ℤ_q`, each coefficient moving by less than `q`. -/
theorem pointwise_sub_spec (acc a b : Array Std.I32 256#usize)
    (hab : ∀ i < 256, -(2^31 * Q) < (a.val[i]!).val * (b.val[i]!).val ∧
      (a.val[i]!).val * (b.val[i]!).val < 2^31 * Q)
    (hacc : ∀ i < 256, -(2^31) + Q ≤ (acc.val[i]!).val ∧ (acc.val[i]!).val ≤ 2^31 - Q) :
    ntt.pointwise_sub acc a b ⦃ r => ∀ i < 256,
      toZq (r.val[i]!).val = toZq (acc.val[i]!).val -
        (8265825 : Zq) * (toZq (a.val[i]!).val * toZq (b.val[i]!).val) ∧
      (acc.val[i]!).val - Q < (r.val[i]!).val ∧ (r.val[i]!).val < (acc.val[i]!).val + Q ⦄ := by
  unfold ntt.pointwise_sub ntt.pointwise_sub_loop
  exact pointwise_loop_spec true acc a b
    (fun c i => by simp only [ntt.pointwise_sub_loop.body, params.N, ite_true]) hab hacc
