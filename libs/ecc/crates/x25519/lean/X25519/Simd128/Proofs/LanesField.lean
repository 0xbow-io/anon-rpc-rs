/-
The remaining field operations of `src/lanes.rs`, lane by lane against `F = ZMod p`:
`add`, `sub`, `mul_a24`, `splat`, `swap` and the moves between four elements and the lanes.
-/
import X25519.Simd128.Proofs.LanesMul

open Aeneas Aeneas.Std Result

namespace x25519.wasm32.simd128

open _root_.ecc_25519.wasm32
open _root_.ecc_25519 (arr_eq_of_getD getD_set sub_repr)

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open core.core_arch.wasm32.simd128

theorem lanes_limbs_eq : lanes.LIMBS = 10#usize := by unfold lanes.LIMBS; rfl

/-- The `v128` of zeros, the default entry of an array of lanes. -/
def zeros : v128 := fun _ => 0

/-- `fill_step`, for a loop that updates an array in place: the entries from `i` up still are
`Q`. -/
theorem update_step {α : Type} {n : Std.Usize} (out out' : Array α n) (i i' : Std.Usize) (v d : α)
    (P Q : Nat → α → Prop) (hi : i.val < n.val) (ho : out' = out.set i v) (hi' : i'.val = i.val + 1)
    (hinv : ∀ k < n.val, if k < i.val then P k (out.val.getD k d) else Q k (out.val.getD k d))
    (hv : P i.val v) :
    ∀ k < n.val, if k < i'.val then P k (out'.val.getD k d) else Q k (out'.val.getD k d) := by
  intro k hk
  have h := hinv k hk
  subst ho
  rw [Array.set_val_eq, getD_set _ _ _ _ _ (by rw [out.property]; exact hi)]
  by_cases e : k = i.val
  · subst e; simpa [hi'] using hv
  · simp only [e, ite_false]
    simpa only [show (k < i'.val) = (k < i.val) from propext (by omega)] using h

/-! ## `add` and `sub` -/

theorem lanes_add_loop_spec (a b : lanes.Lanes4) :
    lanes.Lanes4.add_loop b a 0#usize ⦃ r => ∀ j < 10, ∀ k,
      word k (r.val.getD j zeros) =
        (word k (a.val.getD j zeros) + word k (b.val.getD j zeros)) % 2 ^ 32 ⦄ := by
  unfold lanes.Lanes4.add_loop
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × Array v128 10#usize × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.1 = b ∧ x.2.2.val ≤ 10 ∧ ∀ j < 10, if j < x.2.2.val then
      (∀ k, word k (x.2.1.val.getD j zeros) =
        (word k (a.val.getD j zeros) + word k (b.val.getD j zeros)) % 2 ^ 32)
      else x.2.1.val.getD j zeros = a.val.getD j zeros)
  · rintro ⟨b', out, i⟩ ⟨hb', hi, hinv⟩
    simp only at hb' hi hinv ⊢
    subst hb'
    unfold lanes.Lanes4.add_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD out i zeros (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i zeros (by simpa using hi10) as ⟨y, hy⟩
      obtain ⟨s, es, hs⟩ := i32x4_add_eq x y
      rw [es, bind_ok]
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      have hx' : x = a.val.getD i.val zeros := by
        have := hinv i.val hi10; rw [hx]; simpa using this
      refine ⟨by omega, ?_, by omega⟩
      exact update_step out out' i i' s zeros (fun j v => ∀ k, word k v =
        (word k (a.val.getD j zeros) + word k (b'.val.getD j zeros)) % 2 ^ 32)
        (fun j v => v = a.val.getD j zeros) (by simpa using hi10) ho hi' hinv
        (fun k => by rw [hs k, hx', hy])
    · rw [WP.spec_ok]
      intro j hj
      simpa only [show j < i.val by scalar_tac, ite_true] using hinv j hj
  · exact ⟨rfl, by simp, fun j hj => by simp⟩

theorem lanes_two_p_spec : lanes.TWO_P ⦃ t => t = Array.make 10#usize
    [134217690#u32, 67108862#u32, 134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32,
      134217726#u32, 67108862#u32, 134217726#u32, 67108862#u32] ⦄ := by
  unfold lanes.TWO_P
  rw [mask26_eq, bind_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  rw [mask25_eq, bind_ok]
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

theorem lanes_sub_loop_spec (a b : lanes.Lanes4) :
    lanes.Lanes4.sub_loop b a 0#usize ⦃ r => ∀ j < 10, ∀ k,
      word k (r.val.getD j zeros) = (2 ^ 32 - word k (b.val.getD j zeros) +
        (word k (a.val.getD j zeros) + twoP j) % 2 ^ 32) % 2 ^ 32 ⦄ := by
  unfold lanes.Lanes4.sub_loop
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × Array v128 10#usize × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.1 = b ∧ x.2.2.val ≤ 10 ∧ ∀ j < 10, if j < x.2.2.val then
      (∀ k, word k (x.2.1.val.getD j zeros) = (2 ^ 32 - word k (b.val.getD j zeros) +
        (word k (a.val.getD j zeros) + twoP j) % 2 ^ 32) % 2 ^ 32)
      else x.2.1.val.getD j zeros = a.val.getD j zeros)
  · rintro ⟨b', out, i⟩ ⟨hb', hi, hinv⟩
    simp only at hb' hi hinv ⊢
    subst hb'
    unfold lanes.Lanes4.sub_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD out i zeros (by simpa using hi10) as ⟨x, hx⟩
      step with lanes_two_p_spec as ⟨T, hT⟩
      step with index_getD T i 0#u32 (by simpa using hi10) as ⟨t, ht⟩
      have ht : t.val = twoP i.val := by rw [ht, hT]; exact two_p_getD i.val hi10
      obtain ⟨t4, e1, h1⟩ := splat_eq t
      rw [e1, bind_ok]
      obtain ⟨u, e2, h2⟩ := i32x4_add_eq x t4
      rw [e2, bind_ok]
      step with index_getD b' i zeros (by simpa using hi10) as ⟨y, hy⟩
      obtain ⟨s, es, hs⟩ := i32x4_sub_eq u y
      rw [es, bind_ok]
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      have hx' : x = a.val.getD i.val zeros := by
        have := hinv i.val hi10; rw [hx]; simpa using this
      refine ⟨by omega, ?_, by omega⟩
      exact update_step out out' i i' s zeros (fun j v => ∀ k, word k v =
        (2 ^ 32 - word k (b'.val.getD j zeros) +
          (word k (a.val.getD j zeros) + twoP j) % 2 ^ 32) % 2 ^ 32)
        (fun j v => v = a.val.getD j zeros) (by simpa using hi10) ho hi' hinv
        (fun k => by rw [hs k, h2 k, h1 k, ht, hx', hy])
    · rw [WP.spec_ok]
      intro j hj
      simpa only [show j < i.val by scalar_tac, ite_true] using hinv j hj
  · exact ⟨rfl, by simp, fun j hj => by simp⟩

/-- `add`, in every lane: `a + b` within the bound of `mul`. -/
theorem lanes_add_spec (a b : lanes.Lanes4) :
    lanes.Lanes4.add a b ⦃ c => ∀ k x y, Elem (lane k a) x → Elem (lane k b) y →
      LooseElem (lane k c) (x + y) ⦄ := by
  unfold lanes.Lanes4.add
  step with lanes_add_loop_spec a b as ⟨s, hs⟩
  rintro k x y ⟨hca, hra⟩ ⟨hcb, hrb⟩
  have e : ∀ j < 10, limb (lane k s) j = limb (lane k a) j + limb (lane k b) j := by
    intro j hj
    have := hca j hj; have := hcb j hj; have := wid_two j; have := hs j hj k
    rw [← limb_lane k s j hj zeros, ← limb_lane k a j hj zeros, ← limb_lane k b j hj zeros] at this
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · have := hca j hj; have := hcb j hj; have := wid_two j
    rw [e j hj]; omega
  · unfold ecc_25519.wasm32.Repr at hra hrb ⊢
    rw [← hra, ← hrb, val25, digits_add _ _ _ e, Nat.cast_add]; rfl

/-- `sub`, in every lane: `a + 2p - b` within the bound of `mul`. -/
theorem lanes_sub_spec (a b : lanes.Lanes4) :
    lanes.Lanes4.sub a b ⦃ c => ∀ k x y, Elem (lane k a) x → Elem (lane k b) y →
      LooseElem (lane k c) (x - y) ⦄ := by
  unfold lanes.Lanes4.sub
  step with lanes_sub_loop_spec a b as ⟨s, hs⟩
  rintro k x y ⟨hca, hra⟩ ⟨hcb, hrb⟩
  have hroom := sub_room hca hcb
  have e : ∀ j < 10, limb (lane k s) j = limb (lane k a) j + twoP j - limb (lane k b) j := by
    intro j hj
    have := hroom j hj; have := limb_lt (lane k b) j; have := hs j hj k
    rw [← limb_lane k s j hj zeros, ← limb_lane k a j hj zeros, ← limb_lane k b j hj zeros] at this
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · have := hca j hj; have := hcb j hj; have := wid_two j
    have := two_p_room j
    rw [e j hj]; omega
  · unfold ecc_25519.wasm32.Repr at hra hrb ⊢
    exact sub_repr (digits_sub (limb (lane k a)) (limb (lane k b)) (limb (lane k s))
      (fun j hj => by have := hroom j hj; omega) e) hra hrb

/-! ## `mul_a24` -/

/-- The `Wide` of zeros, the default entry of an array of columns. -/
def wideZeros : lanes.Wide := (zeros, zeros)

theorem lanes_mul_a24_loop_spec (a : lanes.Lanes4) (a24 : v128)
    (h24 : ∀ k, word k a24 = 121665) (z : Array lanes.Wide 10#usize) :
    lanes.Lanes4.mul_a24_loop a a24 z 0#usize ⦃ z => ∀ j < 10, ∀ k,
      wide k (z.val.getD j wideZeros) = limb (lane k a) j * 121665 ⦄ := by
  unfold lanes.Lanes4.mul_a24_loop
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × Array lanes.Wide 10#usize × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.1 = a ∧ x.2.2.val ≤ 10 ∧ ∀ j < x.2.2.val, ∀ k,
      wide k (x.2.1.val.getD j wideZeros) = limb (lane k a) j * 121665)
  · rintro ⟨a', z, i⟩ ⟨ha', hi, hinv⟩
    simp only at ha' hi hinv ⊢
    subst ha'
    unfold lanes.Lanes4.mul_a24_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i zeros (by simpa using hi10) as ⟨x, hx⟩
      obtain ⟨s, es, hs⟩ := product_eq4 x a24
      rw [es, bind_ok]
      step as ⟨z', hz⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step z z' i i' s wideZeros
        (fun j v => ∀ k, wide k v = limb (lane k a') j * 121665)
        (by simpa using hi10) hz hi' hinv
        (fun k => by rw [hs k, h24 k, limb_lane k a' i.val hi10 zeros, hx])
    · rw [WP.spec_ok]
      intro j hj
      exact hinv j (by scalar_tac)
  · exact ⟨rfl, by simp, fun j hj => absurd hj (by simp)⟩

/-- `mul_a24`, in every lane: the carried product by `a24 = 121665` of an element within `3.1`
widths. -/
theorem lanes_mul_a24_spec (a : lanes.Lanes4) :
    lanes.Lanes4.mul_a24 a ⦃ c => ∀ k x, LooseElem (lane k a) x →
      Elem (lane k c) (121665 * x) ⦄ := by
  unfold lanes.Lanes4.mul_a24
  obtain ⟨a24, e1, h24⟩ := splat_eq 121665#u32
  obtain ⟨z, e2, -⟩ := splat_eq 0#u32
  rw [e1, bind_ok, e2, bind_ok]
  obtain ⟨z, e, hz⟩ := spec_eq_ok
    (lanes_mul_a24_loop_spec a a24 h24 (Array.repeat 10#usize (z, z)))
  refine Eq.mpr (congrArg (fun m => WP.spec (Std.bind m lanes.Lanes4.carry) _) e) ?_
  rw [bind_ok]
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, rfl⟩ := arr10_cases z
  apply WP.spec_mono (carry_spec4 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9)
  rintro r hr k x ⟨hla, hra⟩
  have b : ∀ j < 10, limb (lane k a) j * 121665 < 2 ^ 63 := by
    intro j hj
    have := hla j hj; have := wid_two j
    omega
  have g0 : wide k z0 = _ := hz 0 (by omega) k
  have g1 : wide k z1 = _ := hz 1 (by omega) k
  have g2 : wide k z2 = _ := hz 2 (by omega) k
  have g3 : wide k z3 = _ := hz 3 (by omega) k
  have g4 : wide k z4 = _ := hz 4 (by omega) k
  have g5 : wide k z5 = _ := hz 5 (by omega) k
  have g6 : wide k z6 = _ := hz 6 (by omega) k
  have g7 : wide k z7 = _ := hz 7 (by omega) k
  have g8 : wide k z8 = _ := hz 8 (by omega) k
  have g9 : wide k z9 = _ := hz 9 (by omega) k
  replace hr := hr k
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] at hr
  obtain ⟨hr, hv⟩ := hr (b 0 (by omega)) (b 1 (by omega)) (b 2 (by omega)) (b 3 (by omega))
    (b 4 (by omega)) (b 5 (by omega)) (b 6 (by omega)) (b 7 (by omega)) (b 8 (by omega))
    (b 9 (by omega))
  refine ⟨hr, ?_⟩
  unfold ecc_25519.wasm32.Repr at hra ⊢
  rw [hv, ← hra, show (121665 : F) = ((121665 : Nat) : F) from rfl, ← Nat.cast_mul]
  refine congrArg _ ?_
  exact digits_mul (limb (lane k a)) (fun j => limb (lane k a) j * 121665) 121665
    (fun _ _ => rfl)

/-! ## `splat` and `wipe` -/

theorem elem_ext {a b : field.FieldElement} (h : ∀ j < 10, limb a j = limb b j) : a = b :=
  arr_eq_of_getD _ _ 0#u32 fun j hj => UScalar.eq_of_val_eq (h j hj)

theorem splat_loop_spec (a : Array Std.U32 10#usize) (out : Array v128 10#usize) :
    lanes.Lanes4.splat_loop a out 0#usize ⦃ r => ∀ j < 10, ∀ k,
      word k (r.val.getD j zeros) = limb a j ⦄ := by
  unfold lanes.Lanes4.splat_loop
  apply loop.spec_decr_nat
    (fun (x : Array v128 10#usize × Std.Usize) => 10 - x.2.val)
    (fun x => x.2.val ≤ 10 ∧ ∀ j < x.2.val, ∀ k, word k (x.1.val.getD j zeros) = limb a j)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold lanes.Lanes4.splat_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      obtain ⟨s, es, hs⟩ := splat_eq x
      rw [es, bind_ok]
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' s zeros (fun j v => ∀ k, word k v = limb a j)
        (by simpa using hi10) ho hi' hinv (fun k => by rw [hs k, hx]; rfl)
    · rw [WP.spec_ok]
      intro j hj
      exact hinv j (by scalar_tac)
  · exact ⟨by simp, fun j hj => absurd hj (by simp)⟩

/-- `splat`: the element in every lane. -/
theorem splat_spec (a : Array Std.U32 10#usize) :
    lanes.Lanes4.splat a ⦃ r => ∀ k, lane k r = a ⦄ := by
  unfold lanes.Lanes4.splat
  obtain ⟨z, e, -⟩ := splat_eq 0#u32
  rw [e, bind_ok]
  step with splat_loop_spec a _ as ⟨s, hs⟩
  intro k
  exact elem_ext fun j hj => by rw [limb_lane k _ j hj zeros, hs j hj k]

/-- `wipe` returns. -/
theorem lanes_wipe_spec (a : lanes.Lanes4) :
    lanes.Lanes4.wipe a ⦃ _ => True ⦄ := by
  unfold lanes.Lanes4.wipe ct_wipe.barrier.barrier
  step with splat_spec _ as ⟨s, hs⟩

/-! ## `swap` -/

theorem swap_zero (a b : v128) : v128_xor a (WasmSimd128.v128_and (WasmSimd128.v128_xor a b)
    (WasmSimd128.u32x4_splat 0)) = ok a := by
  unfold v128_xor
  refine congrArg _ (funext fun i => ?_)
  show a i ^^^ ((a i ^^^ b i) &&& (WasmSimd128.u32x4_splat 0) i) = a i
  rw [show (WasmSimd128.u32x4_splat 0) i = 0#64 by revert i; decide]
  simp

theorem swap_ones (a b : v128) : v128_xor a (WasmSimd128.v128_and (WasmSimd128.v128_xor a b)
    (WasmSimd128.u32x4_splat (BitVec.allOnes 32))) = ok b := by
  unfold v128_xor
  refine congrArg _ (funext fun i => ?_)
  show a i ^^^ ((a i ^^^ b i) &&& (WasmSimd128.u32x4_splat (BitVec.allOnes 32)) i) = b i
  rw [show (WasmSimd128.u32x4_splat (BitVec.allOnes 32)) i = BitVec.allOnes 64 by revert i; decide,
    BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem v128_xor_comm (a b : v128) : WasmSimd128.v128_xor a b = WasmSimd128.v128_xor b a :=
  funext fun i => BitVec.xor_comm (a i) (b i)

theorem lanes_swap_loop_spec (a b : lanes.Lanes4) (mask : v128) (s : Bool)
    (hm : mask = WasmSimd128.u32x4_splat (if s then BitVec.allOnes 32 else 0)) :
    lanes.Lanes4.swap_loop a b mask 0#usize ⦃ r => r = if s then (b, a) else (a, b) ⦄ := by
  have sel : ∀ x y : v128, v128_xor x (WasmSimd128.v128_and (WasmSimd128.v128_xor x y) mask) =
      ok (if s then y else x) := by
    intro x y; subst hm; cases s
    · exact swap_zero x y
    · exact swap_ones x y
  unfold lanes.Lanes4.swap_loop
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × lanes.Lanes4 × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.2.2.val ≤ 10 ∧
      (∀ j < 10, if j < x.2.2.val then
        x.1.val.getD j zeros = (if s then b else a).val.getD j zeros
        else x.1.val.getD j zeros = a.val.getD j zeros) ∧
      (∀ j < 10, if j < x.2.2.val then
        x.2.1.val.getD j zeros = (if s then a else b).val.getD j zeros
        else x.2.1.val.getD j zeros = b.val.getD j zeros))
  · rintro ⟨a', b', i⟩ ⟨hi, ha, hb⟩
    simp only at hi ha hb ⊢
    unfold lanes.Lanes4.swap_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i zeros (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i zeros (by simpa using hi10) as ⟨y, hy⟩
      have gx : x = a.val.getD i.val zeros := by
        have := ha i.val hi10; rw [hx]; simpa using this
      have gy : y = b.val.getD i.val zeros := by
        have := hb i.val hi10; rw [hy]; simpa using this
      rw [show v128_xor x y = ok (WasmSimd128.v128_xor x y) from rfl, bind_ok,
        show v128_and (WasmSimd128.v128_xor x y) mask =
          ok (WasmSimd128.v128_and (WasmSimd128.v128_xor x y) mask) from rfl, bind_ok,
        sel x y, bind_ok]
      step as ⟨a1, h1⟩
      rw [v128_xor_comm x y, sel y x, bind_ok]
      step as ⟨b1, h2⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · exact update_step a' a1 i i' _ zeros
          (fun j v => v = (if s then b else a).val.getD j zeros)
          (fun j v => v = a.val.getD j zeros) (by simpa using hi10) h1 hi' ha
          (by rw [gx, gy]; cases s <;> rfl)
      · exact update_step b' b1 i i' _ zeros
          (fun j v => v = (if s then a else b).val.getD j zeros)
          (fun j v => v = b.val.getD j zeros) (by simpa using hi10) h2 hi' hb
          (by rw [gx, gy]; cases s <;> rfl)
    · rw [WP.spec_ok]
      have e1 : a' = if s then b else a := arr_eq_of_getD _ _ zeros fun j hj => by
        have h := ha j hj
        rwa [ite_eq_left (show j < i.val by scalar_tac)] at h
      have e2 : b' = if s then a else b := arr_eq_of_getD _ _ zeros fun j hj => by
        have h := hb j hj
        rwa [ite_eq_left (show j < i.val by scalar_tac)] at h
      rw [e1, e2]; cases s <;> rfl
  · exact ⟨by simp, fun j hj => by simp, fun j hj => by simp⟩

/-- `swap`: every lane exchanged for bit 1 and left for bit 0. -/
theorem lanes_swap_spec (a b : lanes.Lanes4) (bit : Std.U32) (hbit : bit.val ≤ 1) :
    lanes.Lanes4.swap a b bit ⦃ r => r = if bit.val = 0 then (a, b) else (b, a) ⦄ := by
  have key : ∀ t : Bool, (core.num.U32.wrapping_sub 0#u32 bit).bv =
      (if t then BitVec.allOnes 32 else 0) →
      lanes.Lanes4.swap a b bit ⦃ r => r = if t then (b, a) else (a, b) ⦄ := by
    intro t ht
    unfold lanes.Lanes4.swap u32x4_splat
    simp only [lift, bind_ok]
    exact lanes_swap_loop_spec a b _ t (by rw [ht])
  rcases (by omega : bit.val = 0 ∨ bit.val = 1) with h | h
  · obtain rfl : bit = 0#u32 := UScalar.eq_of_val_eq h
    exact key false (by decide)
  · obtain rfl : bit = 1#u32 := UScalar.eq_of_val_eq h
    exact key true (by decide)

/-! ## Four elements and the lanes -/

theorem word_u32x4 (a0 a1 a2 a3 : Std.U32) (k : Fin 4) :
    word k (WasmSimd128.u32x4 a0.bv a1.bv a2.bv a3.bv) =
      ([a0, a1, a2, a3].getD k.val 0#u32).val := by
  unfold word WasmSimd128.u32x4
  rw [WasmSimd128.lane32_ofLanes32]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- The element of zeros, the default entry of an array of elements. -/
def zeroElement : field.FieldElement := Array.repeat 10#usize 0#u32

theorem arr4_cases {α : Type} (a : Array α 4#usize) :
    ∃ x0 x1 x2 x3, a = Array.make 4#usize [x0, x1, x2, x3] := by
  have hl : a.val.length = 4 := a.property
  obtain ⟨x0, x1, x2, x3, h⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    rcases hv : a.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l⟩⟩⟩⟩⟩ <;> simp_all
  exact ⟨x0, x1, x2, x3, Aeneas.Std.Array.ext _ _ (by simp [h])⟩

theorem from_elements_loop_spec (e0 e1 e2 e3 : field.FieldElement) (out : Array v128 10#usize) :
    lanes.Lanes4.from_elements_loop (Array.make 4#usize [e0, e1, e2, e3]) out 0#usize
      ⦃ r => ∀ j < 10, ∀ k : Fin 4,
        word k (r.val.getD j zeros) = limb ([e0, e1, e2, e3].getD k.val zeroElement) j ⦄ := by
  unfold lanes.Lanes4.from_elements_loop
  apply loop.spec_decr_nat
    (fun (x : Array v128 10#usize × Std.Usize) => 10 - x.2.val)
    (fun x => x.2.val ≤ 10 ∧ ∀ j < x.2.val, ∀ k : Fin 4,
      word k (x.1.val.getD j zeros) = limb ([e0, e1, e2, e3].getD k.val zeroElement) j)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold lanes.Lanes4.from_elements_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      rw [show Array.index_usize (Array.make 4#usize [e0, e1, e2, e3]) 0#usize = ok e0 from rfl,
        bind_ok]
      step with index_getD e0 i 0#u32 (by simpa using hi10) as ⟨x0, h0⟩
      rw [show Array.index_usize (Array.make 4#usize [e0, e1, e2, e3]) 1#usize = ok e1 from rfl,
        bind_ok]
      step with index_getD e1 i 0#u32 (by simpa using hi10) as ⟨x1, h1⟩
      rw [show Array.index_usize (Array.make 4#usize [e0, e1, e2, e3]) 2#usize = ok e2 from rfl,
        bind_ok]
      step with index_getD e2 i 0#u32 (by simpa using hi10) as ⟨x2, h2⟩
      rw [show Array.index_usize (Array.make 4#usize [e0, e1, e2, e3]) 3#usize = ok e3 from rfl,
        bind_ok]
      step with index_getD e3 i 0#u32 (by simpa using hi10) as ⟨x3, h3⟩
      unfold u32x4
      rw [bind_ok]
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      refine fill_step out out' i i' _ zeros (fun j v => ∀ k : Fin 4,
        word k v = limb ([e0, e1, e2, e3].getD k.val zeroElement) j)
        (by simpa using hi10) ho hi' hinv (fun k => ?_)
      rw [word_u32x4, h0, h1, h2, h3]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    · rw [WP.spec_ok]
      intro j hj
      exact hinv j (by scalar_tac)
  · exact ⟨by simp, fun j hj => absurd hj (by simp)⟩

/-- `from_elements`: element `k` in lane `k`. -/
theorem from_elements_spec (a : Array field.FieldElement 4#usize) :
    lanes.Lanes4.from_elements a ⦃ r => ∀ k : Fin 4,
      lane k r = a.val.getD k.val zeroElement ⦄ := by
  obtain ⟨e0, e1, e2, e3, rfl⟩ := arr4_cases a
  unfold lanes.Lanes4.from_elements
  obtain ⟨z, e, -⟩ := splat_eq 0#u32
  rw [e, bind_ok]
  step with from_elements_loop_spec e0 e1 e2 e3 _ as ⟨s, hs⟩
  intro k
  exact elem_ext fun j hj => by rw [limb_lane k _ j hj zeros, hs j hj k]; rfl

theorem extract_spec (n : Std.Usize) (k : Fin 4) (h : n.val = k.val) (v : v128) :
    u32x4_extract_lane n v = ok ⟨WasmSimd128.V128.lane32 v k⟩ := by
  unfold u32x4_extract_lane
  rw [dite_eq_left (show n.val < 4 by omega), show (⟨n.val, by omega⟩ : Fin 4) = k from Fin.ext h]
  rfl

/-- An element of an array borrowed, and written back. -/
theorem borrow_eq {α : Type} {n : Std.Usize} (a b : Array α n) (i : Std.Usize) (x y : α)
    (hx : Array.index_usize a i = ok x) (hb : a.val.set i.val y = b.val) :
    ∃ back, Array.index_mut_usize a i = ok (x, back) ∧ back y = b :=
  ⟨a.set i, by simp only [Array.index_mut_usize, hx, bind_tc_ok],
    Aeneas.Std.Array.ext _ _ (by rw [Array.set_val_eq]; exact hb)⟩

theorem to_elements_loop_spec (a : lanes.Lanes4) (o0 o1 o2 o3 : field.FieldElement) :
    lanes.Lanes4.to_elements_loop a (Array.make 4#usize [o0, o1, o2, o3]) 0#usize
      ⦃ r => r = Array.make 4#usize [lane 0 a, lane 1 a, lane 2 a, lane 3 a] ⦄ := by
  unfold lanes.Lanes4.to_elements_loop
  apply loop.spec_decr_nat
    (fun (x : lanes.Lanes4 × Array field.FieldElement 4#usize × Std.Usize) =>
      10 - x.2.2.val)
    (fun x => x.1 = a ∧ x.2.2.val ≤ 10 ∧ ∃ o0 o1 o2 o3,
      x.2.1 = Array.make 4#usize [o0, o1, o2, o3] ∧
      (∀ j < x.2.2.val, o0.val.getD j 0#u32 = (lane 0 a).val.getD j 0#u32) ∧
      (∀ j < x.2.2.val, o1.val.getD j 0#u32 = (lane 1 a).val.getD j 0#u32) ∧
      (∀ j < x.2.2.val, o2.val.getD j 0#u32 = (lane 2 a).val.getD j 0#u32) ∧
      (∀ j < x.2.2.val, o3.val.getD j 0#u32 = (lane 3 a).val.getD j 0#u32))
  · rintro ⟨a', out, i⟩ ⟨ha', hi, o0, o1, o2, o3, ho, g0, g1, g2, g3⟩
    simp only at ha' hi ho g0 g1 g2 g3 ⊢
    subst ha' ho
    unfold lanes.Lanes4.to_elements_loop.body
    rw [lanes_limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i zeros (by simpa using hi10) as ⟨x, hx⟩
      have hlane : ∀ k : Fin 4,
          (⟨WasmSimd128.V128.lane32 x k⟩ : Std.U32) = (lane k a').val.getD i.val 0#u32 := by
        intro k
        refine UScalar.eq_of_val_eq ?_
        have := limb_lane k a' i.val hi10 zeros
        rw [← hx] at this
        exact this.symm
      rw [extract_spec 0#usize 0 rfl, bind_ok]
      obtain ⟨p0, q0⟩ : ∃ p, p = o0.set i ⟨WasmSimd128.V128.lane32 x 0⟩ := ⟨_, rfl⟩
      obtain ⟨back, eb, hb⟩ := borrow_eq (Array.make 4#usize [o0, o1, o2, o3])
        (Array.make 4#usize [p0, o1, o2, o3]) 0#usize o0 p0 rfl rfl
      rw [eb, bind_ok, uncurry_apply_pair]
      step as ⟨p', hp'⟩
      obtain rfl : p0 = p' := q0.trans hp'.symm
      simp only [hb]
      rw [extract_spec 1#usize 1 rfl, bind_ok]
      obtain ⟨p1, q1⟩ : ∃ p, p = o1.set i ⟨WasmSimd128.V128.lane32 x 1⟩ := ⟨_, rfl⟩
      obtain ⟨back, eb, hb⟩ := borrow_eq (Array.make 4#usize [p0, o1, o2, o3])
        (Array.make 4#usize [p0, p1, o2, o3]) 1#usize o1 p1 rfl rfl
      rw [eb, bind_ok, uncurry_apply_pair]
      step as ⟨p', hp'⟩
      obtain rfl : p1 = p' := q1.trans hp'.symm
      simp only [hb]
      rw [extract_spec 2#usize 2 rfl, bind_ok]
      obtain ⟨p2, q2⟩ : ∃ p, p = o2.set i ⟨WasmSimd128.V128.lane32 x 2⟩ := ⟨_, rfl⟩
      obtain ⟨back, eb, hb⟩ := borrow_eq (Array.make 4#usize [p0, p1, o2, o3])
        (Array.make 4#usize [p0, p1, p2, o3]) 2#usize o2 p2 rfl rfl
      rw [eb, bind_ok, uncurry_apply_pair]
      step as ⟨p', hp'⟩
      obtain rfl : p2 = p' := q2.trans hp'.symm
      simp only [hb]
      rw [extract_spec 3#usize 3 rfl, bind_ok]
      obtain ⟨p3, q3⟩ : ∃ p, p = o3.set i ⟨WasmSimd128.V128.lane32 x 3⟩ := ⟨_, rfl⟩
      obtain ⟨back, eb, hb⟩ := borrow_eq (Array.make 4#usize [p0, p1, p2, o3])
        (Array.make 4#usize [p0, p1, p2, p3]) 3#usize o3 p3 rfl rfl
      rw [eb, bind_ok, uncurry_apply_pair]
      step as ⟨p', hp'⟩
      obtain rfl : p3 = p' := q3.trans hp'.symm
      step as ⟨i', hi'⟩
      refine ⟨by omega, ⟨p0, p1, p2, p3, hb, ?_, ?_, ?_, ?_⟩, by omega⟩
      · exact fill_step o0 p0 i i' _ 0#u32 (fun j v => v = (lane 0 a').val.getD j 0#u32)
          (by simpa using hi10) q0 hi' g0 (hlane 0)
      · exact fill_step o1 p1 i i' _ 0#u32 (fun j v => v = (lane 1 a').val.getD j 0#u32)
          (by simpa using hi10) q1 hi' g1 (hlane 1)
      · exact fill_step o2 p2 i i' _ 0#u32 (fun j v => v = (lane 2 a').val.getD j 0#u32)
          (by simpa using hi10) q2 hi' g2 (hlane 2)
      · exact fill_step o3 p3 i i' _ 0#u32 (fun j v => v = (lane 3 a').val.getD j 0#u32)
          (by simpa using hi10) q3 hi' g3 (hlane 3)
    · rw [WP.spec_ok]
      have h10 : i.val = 10 := by scalar_tac
      rw [h10] at g0 g1 g2 g3
      rw [arr_eq_of_getD o0 _ 0#u32 g0, arr_eq_of_getD o1 _ 0#u32 g1,
        arr_eq_of_getD o2 _ 0#u32 g2, arr_eq_of_getD o3 _ 0#u32 g3]
  · exact ⟨rfl, by simp, o0, o1, o2, o3, rfl, fun j hj => absurd hj (by simp),
      fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp),
      fun j hj => absurd hj (by simp)⟩

/-- `to_elements`: lane `k` as element `k`. -/
theorem to_elements_spec (a : lanes.Lanes4) :
    lanes.Lanes4.to_elements a ⦃ r =>
      r = Array.make 4#usize [lane 0 a, lane 1 a, lane 2 a, lane 3 a] ⦄ := by
  unfold lanes.Lanes4.to_elements ecc_25519.field.radix25.FieldElement.ZERO
  rw [bind_ok]
  exact to_elements_loop_spec a _ _ _ _

end x25519.wasm32.simd128
