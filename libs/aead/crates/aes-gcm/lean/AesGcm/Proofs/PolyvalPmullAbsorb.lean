import AesGcm.Proofs.PolyvalPmullPowers
import AesGcm.Proofs.CtrXor

/-!
# The PMULL POLYVAL kernel's absorption

`product(terms)` adds `m · c` for each term `(m, p, q)` whose factors have multiplier `c`, then
reduces (`product_spec`). `group(factors, y, blocks)` multiplies `blocks[0] + y` by `κ^4` and the
next three blocks by `κ^3`, `κ^2` and `κ`, so it runs four steps of Horner's fold
(`group_spec`). `absorb` folds whole groups of four, then the one to three blocks left over, with
`N = 8` factors, and one block at a time with `N = 2` (`absorb_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Into)

namespace AesGcm.PolyvalPmull

open ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128 Aead.Spec

/-- A loaded block's field value. -/
noncomputable def bf (b : Std.Array Std.U8 16#usize) : F := fv (GhashHash.blk b)

theorem rv_ld1 (b : Std.Array Std.U8 16#usize) : rv (ld1Octets b.val 0) = bf b := rv_load b

/-- The registers `fs` hold the factors of `H` to `H^n`. -/
def FactorsArr (fs : List (BitVec 128)) (H : Vector UInt8 16) (n : Nat) : Prop :=
  ∀ j < n, FactorsOf fs[2 * j]! fs[2 * j + 1]! (κ H ^ (j + 1))

/-! ## `product` -/

/-- The sum of `m_k · c_k` over the first `n` terms. -/
noncomputable def psum (terms : List (BitVec 128 × BitVec 128 × BitVec 128)) (cs : List F)
    (n : Nat) : F :=
  ∑ k ∈ Finset.range n, rv (terms[k]!).1 * cs[k]!

theorem next_spec {T : Type} [Inhabited T] (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ r =>
      r = if it.i < it.slice.val.length then (some it.slice.val[it.i]!, { it with i := it.i + 1 })
        else (none, it) ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i h
    have h' : it.i < it.slice.val.length := by scalar_tac
    simp only [WP.spec_ok, h', ↓reduceIte, getElem!_pos it.slice.val it.i h']
    rfl
  · rename_i h
    have h' : ¬ it.i < it.slice.val.length := by scalar_tac
    simp only [WP.spec_ok, h', ↓reduceIte]

theorem product_loop_spec (terms : Slice (BitVec 128 × BitVec 128 × BitVec 128)) (cs : List F)
    (hc : ∀ k < terms.val.length, FactorsOf (terms.val[k]!).2.1 (terms.val[k]!).2.2 cs[k]!)
    (it : core.slice.iter.Iter (BitVec 128 × BitVec 128 × BitVec 128))
    (s : BitVec 128 × BitVec 128)
    (hs : it.slice = terms) (hi : it.i ≤ terms.val.length) (hv : sv s = psum terms.val cs it.i) :
    polyval.pmull.product_loop it s ⦃ r => sv r = psum terms.val cs terms.val.length ⦄ := by
  unfold polyval.pmull.product_loop
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter (BitVec 128 × BitVec 128 × BitVec 128) ×
      (BitVec 128 × BitVec 128)) => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧ sv x.2 = psum terms.val cs x.1.i)
  · clear hs hi hv
    rintro ⟨it, ⟨s1, s2⟩⟩ ⟨hs, hi, hv⟩
    simp only at hs hi hv ⊢
    subst hs
    unfold polyval.pmull.product_loop.body
    step with next_spec it as ⟨o, it1, hoi⟩
    by_cases hlt : it.i < it.slice.val.length
    · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hoi
      obtain ⟨rfl, rfl⟩ := hoi
      have hc' := hc it.i hlt
      generalize ht : it.slice.val[it.i]! = t at hc'
      obtain ⟨m, p, q⟩ := t
      simp only
      step with accumulate_spec (s1, s2) m p q (cs[it.i]!) hc' as ⟨r, hr⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hr, hv, psum, psum, Finset.sum_range_succ, ht]
    · simp only [hlt, ↓reduceIte] at hoi
      simp only [Prod.mk.injEq] at hoi
      obtain ⟨rfl, rfl⟩ := hoi
      simp only [WP.spec_ok]
      rw [hv]
      congr 1
      omega
  · exact ⟨hs, hi, hv⟩

theorem product_spec (terms : Slice (BitVec 128 × BitVec 128 × BitVec 128)) (cs : List F)
    (hc : ∀ k < terms.val.length, FactorsOf (terms.val[k]!).2.1 (terms.val[k]!).2.2 cs[k]!) :
    polyval.pmull.product terms ⦃ r => rv r = psum terms.val cs terms.val.length ⦄ := by
  unfold polyval.pmull.product
  step with zero_reg_spec as ⟨z, hz⟩
  subst hz
  step as ⟨it, hit1, hit2⟩
  step with product_loop_spec terms cs hc it (0, 0) hit1 (by omega)
    (by rw [hit2, sv_zero]; simp [psum]) as ⟨s1, s2, hs⟩
  step with reduce_spec (s1, s2) as ⟨r, hr⟩
  rw [hr, hs]

theorem product1_spec (m p q : BitVec 128) (c : F) (hf : FactorsOf p q c)
    (hl : [(m, p, q)].length = (1#usize : Std.Usize).val) :
    polyval.pmull.product (Std.Array.to_slice (Std.Array.make 1#usize [(m, p, q)] hl)) ⦃ r =>
      rv r = rv m * c ⦄ := by
  apply WP.spec_mono (product_spec _ [c] ?_)
  · intro r hr
    rw [hr]
    simp [psum, Std.Array.to_slice]
  · intro k hk
    simp only [Std.Array.to_slice, Slice.from_val, Std.Array.make_val, List.length_cons,
      List.length_nil] at hk ⊢
    interval_cases k
    simpa using hf

theorem product2_spec (m1 p1 q1 m2 p2 q2 : BitVec 128) (c1 c2 : F) (h1 : FactorsOf p1 q1 c1)
    (h2 : FactorsOf p2 q2 c2)
    (hl : [(m1, p1, q1), (m2, p2, q2)].length = (2#usize : Std.Usize).val) :
    polyval.pmull.product (Std.Array.to_slice (Std.Array.make 2#usize
      [(m1, p1, q1), (m2, p2, q2)] hl)) ⦃ r => rv r = rv m1 * c1 + rv m2 * c2 ⦄ := by
  apply WP.spec_mono (product_spec _ [c1, c2] ?_)
  · intro r hr
    rw [hr]
    simp [psum, Std.Array.to_slice, Finset.sum_range_succ]
  · intro k hk
    simp only [Std.Array.to_slice, Slice.from_val, Std.Array.make_val, List.length_cons,
      List.length_nil] at hk ⊢
    interval_cases k
    · simpa using h1
    · simpa using h2

theorem product3_spec (m1 p1 q1 m2 p2 q2 m3 p3 q3 : BitVec 128) (c1 c2 c3 : F)
    (h1 : FactorsOf p1 q1 c1) (h2 : FactorsOf p2 q2 c2) (h3 : FactorsOf p3 q3 c3)
    (hl : [(m1, p1, q1), (m2, p2, q2), (m3, p3, q3)].length = (3#usize : Std.Usize).val) :
    polyval.pmull.product (Std.Array.to_slice (Std.Array.make 3#usize
      [(m1, p1, q1), (m2, p2, q2), (m3, p3, q3)] hl)) ⦃ r =>
        rv r = rv m1 * c1 + rv m2 * c2 + rv m3 * c3 ⦄ := by
  apply WP.spec_mono (product_spec _ [c1, c2, c3] ?_)
  · intro r hr
    rw [hr]
    simp [psum, Std.Array.to_slice, Finset.sum_range_succ]
  · intro k hk
    simp only [Std.Array.to_slice, Slice.from_val, Std.Array.make_val, List.length_cons,
      List.length_nil] at hk ⊢
    interval_cases k
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-! ## `group` -/

theorem list4 {α : Type} (l : List α) (h : l.length = 4) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega), l[3]'(by omega)] := by
  apply List.ext_getElem
  · simp [h]
  · intro n h1 h2
    have : n < 4 := by omega
    interval_cases n <;> rfl

theorem factorsArr_at (fs : List (BitVec 128)) (H : Vector UInt8 16) (n : Nat)
    (hf : FactorsArr fs H n) (j : Nat) (hj : j < n) (hl : 2 * j + 1 < fs.length) :
    FactorsOf (fs[2 * j]'(by omega)) (fs[2 * j + 1]'hl) (κ H ^ (j + 1)) := by
  have := hf j hj
  rwa [getElem!_pos fs (2 * j) (by omega), getElem!_pos fs (2 * j + 1) hl] at this

theorem group_spec (all : Std.Array (BitVec 128) 8#usize) (H : Vector UInt8 16)
    (hall : FactorsArr all.val H 4) (y : BitVec 128)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    polyval.pmull.group all y blocks ⦃ r =>
      rv r = horner (κ H) (rv y) (blocks.val.map bf) ⦄ := by
  have hal : all.val.length = 8 := by simp
  have hbl : blocks.val.length = 4 := by simp
  have f1 := factorsArr_at _ _ _ hall 0 (by norm_num) (by omega)
  have f2 := factorsArr_at _ _ _ hall 1 (by norm_num) (by omega)
  have f3 := factorsArr_at _ _ _ hall 2 (by norm_num) (by omega)
  have f4 := factorsArr_at _ _ _ hall 3 (by norm_num) (by omega)
  unfold polyval.pmull.group
  step with zero_reg_spec as ⟨z, hz⟩
  subst hz
  step as ⟨p1, hp1⟩
  step as ⟨q1, hq1⟩
  step as ⟨p2, hp2⟩
  step as ⟨q2, hq2⟩
  step as ⟨p3, hp3⟩
  step as ⟨q3, hq3⟩
  step as ⟨p4, hp4⟩
  step as ⟨q4, hq4⟩
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩
  step as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  step with accumulate_spec (0, 0) u1 p4 q4 _ (by rw [hp4, hq4]; exact f4) as ⟨s, hs⟩
  step as ⟨u2, hu2⟩
  step with accumulate_spec s u2 p3 q3 _ (by rw [hp3, hq3]; exact f3) as ⟨s1, hs1⟩
  step as ⟨u3, hu3⟩
  step with accumulate_spec s1 u3 p2 q2 _ (by rw [hp2, hq2]; exact f2) as ⟨s2, hs2⟩
  step as ⟨u4, hu4⟩
  step with accumulate_spec s2 u4 p1 q1 _ (by rw [hp1, hq1]; exact f1) as ⟨s3, hs3⟩
  step with reduce_spec s3 as ⟨r, hr⟩
  rw [hr, hs3, hs2, hs1, hs, sv_zero, hu4, hu3, hu2, hu1, rv_xor, hu, rv_ld1, rv_ld1, rv_ld1,
    rv_ld1, hb1, hb2, hb3, hb4]
  conv_rhs => rw [list4 blocks.val hbl]
  simp only [List.map_cons, List.map_nil, horner, List.foldl_cons, List.foldl_nil]
  ring

/-! ## `absorb` -/

theorem take_succ_flat {T : Type} {M : Std.Usize} (l : List (Std.Array T M)) (i : Nat)
    (hi : i < l.length) :
    (l.take (i + 1)).flatMap (fun a => a.val) =
      (l.take i).flatMap (fun a => a.val) ++ (l[i]'hi).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem absorb_loop0_spec (all : Std.Array (BitVec 128) 8#usize) (H : Vector UInt8 16)
    (hall : FactorsArr all.val H 4) (groups : Slice (Std.Array (Std.Array Std.U8 16#usize) 4#usize))
    (y0 y : BitVec 128) (i : Std.Usize) (hi : i.val ≤ groups.length)
    (hy : rv y = horner (κ H) (rv y0) (((groups.val.take i.val).flatMap (fun a => a.val)).map bf)) :
    polyval.pmull.absorb_loop0 y all groups i ⦃ r =>
      rv r = horner (κ H) (rv y0) ((groups.val.flatMap (fun a => a.val)).map bf) ⦄ := by
  unfold polyval.pmull.absorb_loop0
  apply loop.spec_decr_nat
    (fun (x : BitVec 128 × Std.Usize) => groups.length - x.2.val)
    (fun x => x.2.val ≤ groups.length ∧
      rv x.1 = horner (κ H) (rv y0) (((groups.val.take x.2.val).flatMap (fun a => a.val)).map bf))
  · clear hi hy
    rintro ⟨y, i⟩ ⟨hi, hy⟩
    simp only at hi hy ⊢
    unfold polyval.pmull.absorb_loop0.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < groups.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step with group_spec all H hall y a as ⟨y1, hy1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hy1, hi2, take_succ_flat _ _ hlt', List.map_append, horner_append, ← hy, ha]
    · rename_i hge
      have hge' : ¬ i.val < groups.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hy, List.take_of_length_le (by omega)]
  · exact ⟨hi, hy⟩

theorem absorb_loop1_spec (blocks : Slice (Std.Array Std.U8 16#usize)) (p1 q1 : BitVec 128)
    (H : Vector UInt8 16) (hpq : FactorsOf p1 q1 (κ H)) (y0 y : BitVec 128) (i : Std.Usize)
    (hi : i.val ≤ blocks.length)
    (hy : rv y = horner (κ H) (rv y0) ((blocks.val.take i.val).map bf)) :
    polyval.pmull.absorb_loop1 y blocks p1 q1 i ⦃ r =>
      rv r = horner (κ H) (rv y0) (blocks.val.map bf) ⦄ := by
  unfold polyval.pmull.absorb_loop1
  apply loop.spec_decr_nat
    (fun (x : BitVec 128 × Std.Usize) => blocks.length - x.2.val)
    (fun x => x.2.val ≤ blocks.length ∧
      rv x.1 = horner (κ H) (rv y0) ((blocks.val.take x.2.val).map bf))
  · clear hi hy
    rintro ⟨y, i⟩ ⟨hi, hy⟩
    simp only at hi hy ⊢
    unfold polyval.pmull.absorb_loop1.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < blocks.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      simp only [lift, bind_ok]
      step with product1_spec u1 p1 q1 _ hpq as ⟨y1, hy1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hy1, hi2, List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        List.map_append, horner_append, ← hy, hu1, rv_xor, hu, ha, rv_ld1]
      simp only [List.map_cons, List.map_nil, horner, List.foldl_cons, List.foldl_nil]
      ring
    · rename_i hge
      have hge' : ¬ i.val < blocks.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hy, List.take_of_length_le (by omega)]
  · exact ⟨hi, hy⟩

theorem flat_take {T : Type} [Inhabited T] (M : Std.Usize) (s : Slice T) (hM : 0 < M.val) :
    (chunksOf M s).val.flatMap (fun a => a.val) = s.val.take (s.length / M.val * M.val) := by
  have hle : s.length / M.val * M.val ≤ s.val.length := Nat.div_mul_le_self _ _
  apply List.ext_getElem
  · rw [CtrXor.flat_length, CtrXor.chunksOf_val_length, List.length_take]
    omega
  · intro j h1 h2
    have hj : j < s.length / M.val * M.val := by
      rw [CtrXor.flat_length, CtrXor.chunksOf_val_length] at h1; exact h1
    have := CtrXor.flat_chunks M s j hj hM
    rw [getElem!_pos ((chunksOf M s).val.flatMap (fun a => a.val)) j h1,
      getElem!_pos s.val j (by omega)] at this
    rw [this, List.getElem_take]

theorem chunks_split {T : Type} [Inhabited T] (M : Std.Usize) (s : Slice T) (hM : 0 < M.val) :
    s.val = (chunksOf M s).val.flatMap (fun a => a.val) ++ (chunksRest M s).val := by
  rw [flat_take M s hM]
  simp only [chunksRest, Slice.from_val]
  exact (List.take_append_drop _ _).symm

theorem list1 {α : Type} (l : List α) (h : l.length = 1) : l = [l[0]'(by omega)] := by
  apply List.ext_getElem
  · simp [h]
  · intro n h1 h2
    have : n < 1 := by omega
    interval_cases n; rfl

theorem list2 {α : Type} (l : List α) (h : l.length = 2) :
    l = [l[0]'(by omega), l[1]'(by omega)] := by
  apply List.ext_getElem
  · simp [h]
  · intro n h1 h2
    have : n < 2 := by omega
    interval_cases n <;> rfl

theorem list3 {α : Type} (l : List α) (h : l.length = 3) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega)] := by
  apply List.ext_getElem
  · simp [h]
  · intro n h1 h2
    have : n < 3 := by omega
    interval_cases n <;> rfl

/-- `absorb(factors, y, blocks)` with the factors of `H` to `H^(N/2)`: Horner's fold of the blocks
from `y`. -/
theorem absorb_spec {N : Std.Usize} (hN : N.val = 2 ∨ N.val = 8)
    (fs : Std.Array (BitVec 128) N) (H : Vector UInt8 16) (hf : FactorsArr fs.val H (N.val / 2))
    (y : BitVec 128) (blocks : Slice (Std.Array Std.U8 16#usize)) :
    polyval.pmull.absorb fs y blocks ⦃ r =>
      rv r = horner (κ H) (rv y) (blocks.val.map bf) ⦄ := by
  have hfl : fs.val.length = N.val := by simp
  have hN0 : N ≥ 2#usize := by scalar_tac
  unfold polyval.pmull.absorb
  step with massert_spec _ hN0
  simp only [lift, bind_ok, core.array.TryFromSharedArraySlice.try_from]
  split
  · rename_i h8
    have hN8 : N.val = 8 := by
      have : (Std.Array.to_slice fs).len.val = 8 := by rw [h8]; rfl
      simpa [Std.Array.to_slice] using this
    simp only [core.slice.Slice.as_chunks, show ¬ (4#usize : Std.Usize).val = 0 by decide,
      ↓reduceIte, bind_ok]
    set all : Std.Array (BitVec 128) 8#usize := Std.Array.from (Std.Array.to_slice fs).val _
      with hall_def
    have hav : all.val = fs.val := by simp [hall_def, Std.Array.to_slice]
    have hall : FactorsArr all.val H 4 := by rw [hav]; rw [hN8] at hf; exact hf
    have hal : all.val.length = 8 := by simp
    have f1 := factorsArr_at _ _ _ hall 0 (by norm_num) (by omega)
    have f2 := factorsArr_at _ _ _ hall 1 (by norm_num) (by omega)
    have f3 := factorsArr_at _ _ _ hall 2 (by norm_num) (by omega)
    step with absorb_loop0_spec all H hall (chunksOf 4#usize blocks) y y 0#usize (by simp)
      (by simp [horner]) as ⟨y1, hy1⟩
    have hsplit := chunks_split 4#usize blocks (by decide)
    have hgoal : horner (κ H) (rv y) (blocks.val.map bf) =
        horner (κ H) (rv y1) ((chunksRest 4#usize blocks).val.map bf) := by
      conv_lhs => rw [hsplit]
      rw [List.map_append, horner_append, ← hy1]
    rw [hgoal]
    have hrl : (chunksRest 4#usize blocks).val.length < 4 := by
      simp only [chunksRest, Slice.from_val, List.length_drop]
      have : (4#usize : Std.Usize).val = 4 := rfl
      rw [this]
      omega
    generalize chunksRest 4#usize blocks = rest at hrl ⊢
    step as ⟨p1, hp1⟩
    step as ⟨q1, hq1⟩
    step as ⟨p2, hp2⟩
    step as ⟨q2, hq2⟩
    step as ⟨p3, hp3⟩
    step as ⟨q3, hq3⟩
    simp only [Slice.len_val]
    split
    · rename_i h1
      have hr := list1 rest.val h1
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      try simp only [lift, bind_ok]
      apply WP.spec_mono (product1_spec u1 p1 q1 _ (by rw [hp1, hq1]; exact f1) _)
      intro r hr'
      rw [hr', hu1, rv_xor, hu, rv_ld1, ha]
      conv_rhs => rw [hr]
      simp only [List.map_cons, List.map_nil, horner, List.foldl_cons, List.foldl_nil]
      ring
    · rename_i h2
      have hr := list2 rest.val h2
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      step as ⟨a1, ha1⟩
      step as ⟨u2, hu2⟩
      try simp only [lift, bind_ok]
      apply WP.spec_mono (product2_spec u1 p2 q2 u2 p1 q1 _ _ (by rw [hp2, hq2]; exact f2)
        (by rw [hp1, hq1]; exact f1) _)
      intro r hr'
      rw [hr', hu1, rv_xor, hu, rv_ld1, ha, hu2, rv_ld1, ha1]
      conv_rhs => rw [hr]
      simp only [List.map_cons, List.map_nil, horner, List.foldl_cons, List.foldl_nil]
      ring
    · rename_i h3
      have hr := list3 rest.val h3
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      step as ⟨a1, ha1⟩
      step as ⟨u2, hu2⟩
      step as ⟨a2, ha2⟩
      step as ⟨u3, hu3⟩
      try simp only [lift, bind_ok]
      apply WP.spec_mono (product3_spec u1 p3 q3 u2 p2 q2 u3 p1 q1 _ _ _
        (by rw [hp3, hq3]; exact f3) (by rw [hp2, hq2]; exact f2) (by rw [hp1, hq1]; exact f1) _)
      intro r hr'
      rw [hr', hu1, rv_xor, hu, rv_ld1, ha, hu2, rv_ld1, ha1, hu3, rv_ld1, ha2]
      conv_rhs => rw [hr]
      simp only [List.map_cons, List.map_nil, horner, List.foldl_cons, List.foldl_nil]
      ring
    · rename_i hn1 hn2 hn3
      have h0 : rest.val = [] := by
        apply List.eq_nil_of_length_eq_zero
        have e1 : rest.val.length ≠ 1 := fun h => hn1 h
        have e2 : rest.val.length ≠ 2 := fun h => hn2 h
        have e3 : rest.val.length ≠ 3 := fun h => hn3 h
        omega
      simp only [WP.spec_ok, h0, List.map_nil, horner_nil]
  · rename_i h8
    have hN2 : N.val = 2 := by
      rcases hN with h | h
      · exact h
      · exfalso; apply h8
        apply UScalar.eq_of_val_eq
        simp [Std.Array.to_slice, h]
    have f1 := factorsArr_at _ _ _ hf 0 (by omega) (by omega)
    step as ⟨p1, hp1⟩
    step as ⟨q1, hq1⟩
    apply WP.spec_mono (absorb_loop1_spec blocks p1 q1 H (by rw [hp1, hq1]; simpa using f1) y y
      0#usize (by simp) (by simp [horner]))
    intro r hr
    exact hr

end AesGcm.PolyvalPmull
