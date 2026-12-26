/-
# The wasm32 simd128 Adler-32 kernel

`arch::wasm32::adler32` (src/arch/wasm32.rs) sums whole 32-byte blocks in simd128 vectors, runs of
at most 173 blocks between reductions modulo 65521, as the aarch64 kernel does in NEON registers.
Through the lane theorems of `WasmSimd128.Lanes16`, `wrun_spec` gives a run's two sums in the
closed form `run_spec` gives the NEON kernel's: lane `i` of the pairwise sums is `runE`, of the sums
before each block `runA`, and the columns `runC`. `Inflate.Proofs.Targets` turns that into the
equality of the two kernels.
-/
import Inflate.Wasm32.Funs
import Inflate.Proofs.Adler32Kernel
import WasmSimd128.Lanes16
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder.wasm32
open WasmSimd128

/-- Bits `8j` to `8j + 7` of a little-endian word are its byte `j`. -/
theorem fromLE_octet (l : List Std.U8) (n : Nat) (h : 8 * (l.map (·.bv)).length = n) (j : Nat)
    (hj : j < l.length) (_hn : 8 * j + 8 ≤ n) :
    ((BitVec.fromLEBytes (l.map (·.bv))).cast h).extractLsb' (8 * j) 8 = (l[j]'hj).bv := by
  ext i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_eq_getElem (by simp; omega), BitVec.fromLEBytes_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, show (8 * j + i) / 8 = j by omega,
    show (8 * j + i) % 8 = i by omega]
  rfl

theorem load_ok (a : Std.Array Std.U8 16#usize) :
    ∃ v, arch.wasm32.load a = ok v ∧ ∀ e : Fin 16, (v.octet e).toNat = (a.val.getD e.val 0#u8).val := by
  have hl : a.val.length = 16 := by simp
  unfold arch.wasm32.load arch.wasm32.load.closure.Insts.CoreOpsFunctionFnTupleShared0SliceU8U64.call
  simp only [Array.to_slice, lift, bind_ok, arch.wasm32.VECTOR_BYTES]
  simp only [show (16#usize : Std.Usize) / 2#usize = ok 8#usize by rfl, bind_ok]
  simp only [core.slice.Slice.split_at, Slice.length, Slice.from_val, hl, show (8#usize : Std.Usize).val = 8 by rfl,
    show (8 : Nat) ≤ 16 by omega, ↓reduceDIte, bind_ok, core.array.TryFromArrayCopySlice.try_from]
  have h1 : (List.splitAt 8 a.val).1.length = 8 := by simp [hl]
  have h2 : (List.splitAt 8 a.val).2.length = 8 := by simp [hl]
  simp only [uncurry]
  simp only [Slice.from_val, h1, h2, ↓reduceDIte, bind_ok, core.result.Result.unwrap_or_default,
    core.core_arch.wasm32.simd128.u64x2]
  refine ⟨_, rfl, fun e => ?_⟩
  rw [octet_u64x2]
  by_cases he : e.val < 8
  · simp only [he, ↓reduceIte, core.num.U64.from_le_bytes]
    rw [fromLE_octet _ 64 _ (e.val % 8) (by simp; omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt he]
  · simp only [he, ↓reduceIte, core.num.U64.from_le_bytes]
    rw [fromLE_octet _ 64 _ (e.val % 8) (by simp; omega) (by omega)]
    simp [List.getD_eq_getElem?_getD]
    congr 2; omega

theorem vector_u16_ok (lanes : Std.Array Std.U16 8#usize) :
    ∃ v, arch.wasm32.vector_u16 lanes = ok v ∧
      ∀ e : Fin 8, (v.lane16 e).toNat = (lanes.val.getD e.val 0#u16).val := by
  apply ok_of_spec
  unfold arch.wasm32.vector_u16
  step*
  simp only [core.core_arch.wasm32.simd128.u16x8, WP.spec_ok]
  have hl : lanes.val.length = 8 := by simp
  intro e
  unfold u16x8
  rw [lane16_ofLanes16]
  rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, he⟩
  rotate_left 8
  · omega
  all_goals
    simp only [List.getD_eq_getElem?_getD, *]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl

/-- Cell `(c, e)` of the weights, `0` past the end. -/
def wcell (w : Std.Array (Std.Array Std.U16 8#usize) 4#usize) (c e : Nat) : Nat :=
  ((w.val.getD c (Std.Array.repeat 8#usize 0#u16)).val.getD e 0#u16).val

theorem wcell_set (w : Std.Array (Std.Array Std.U16 8#usize) 4#usize) (i j : Std.Usize)
    (x : Std.U16) (hi : i.val < 4) (hj : j.val < 8) (c e : Nat) :
    wcell (w.set i ((w.val[i.val]'(by simp; omega)).set j x)) c e =
      if c = i.val ∧ e = j.val then x.val else wcell w c e := by
  unfold wcell
  simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hc : c = i.val
  · subst hc
    simp only [show i.val < w.val.length by simp; omega, ↓reduceIte, Option.getD_some,
      Std.Array.set_val_eq, List.getElem?_set, List.getElem?_eq_getElem (show i.val < w.val.length by simp; omega)]
    by_cases he : e = j.val
    · subst he; simp [hj]
    · simp [he, Ne.symm he]
  · simp [hc, Ne.symm hc]

theorem weights_spec :
    arch.wasm32.WEIGHTS ⦃ w => ∀ c < 4, ∀ e < 8, wcell w c e = 32 - (8 * c + e) ⦄ := by
  unfold arch.wasm32.WEIGHTS arch.wasm32.weights arch.wasm32.weights_loop
  have key := loop_run
    (fun x : Std.Array (Std.Array Std.U16 8#usize) 4#usize × Std.Usize × Std.U16 =>
      arch.wasm32.weights_loop.body x.1 x.2.1 x.2.2)
    (fun x => 32 - x.2.1.val)
    (fun x => x.2.1.val ≤ 32 ∧ x.2.2.val = 32 - x.2.1.val ∧
      ∀ c < 4, ∀ e < 8, wcell x.1 c e = if 8 * c + e < x.2.1.val then 32 - (8 * c + e) else 0)
    (fun _ w => ∀ c < 4, ∀ e < 8, wcell w c e = 32 - (8 * c + e))
  have hbody : (fun (x : Std.Array (Std.Array Std.U16 8#usize) 4#usize × Std.Usize × Std.U16) =>
      match x with
      | (weights1, at1, weight1) => arch.wasm32.weights_loop.body weights1 at1 weight1) =
      (fun x => arch.wasm32.weights_loop.body x.1 x.2.1 x.2.2) := by
    funext ⟨a, b, c⟩; rfl
  simp only [arch.wasm32.BLOCK_WEIGHT_MAX]
  rw [hbody]
  refine key ?_ _ ⟨by simp, by simp, fun c hc e he => ?_⟩
  · rintro ⟨w, at', weight⟩ ⟨hat, hw, hcell⟩
    dsimp only at hat hw hcell ⊢
    unfold arch.wasm32.weights_loop.body
    simp only [arch.wasm32.BLOCK_BYTES, arch.wasm32.COLUMN_LANES]
    split
    · rename_i hlt
      have hlt' : at'.val < 32 := by scalar_tac
      step*
      simp only [Steps]
      refine ⟨⟨by scalar_tac, by scalar_tac, fun c hc e he => ?_⟩, by scalar_tac, fun _ h => h⟩
      rw [index_mut_back_post, a1_post, a_post]
      rw [wcell_set _ _ _ _ (by scalar_tac) (by scalar_tac)]
      rw [hcell c hc e he]
      by_cases hce : c = i.val ∧ e = i1.val
      · rw [if_pos hce, if_pos (by omega)]
        scalar_tac
      · rw [if_neg hce]
        have : 8 * c + e ≠ at'.val := by
          intro h; apply hce; constructor <;> scalar_tac
        by_cases h8 : 8 * c + e < at'.val
        · rw [if_pos h8, if_pos (by scalar_tac)]
        · rw [if_neg h8, if_neg (by scalar_tac)]
    · rename_i hge
      simp only [WP.spec_ok, Steps]
      intro c hc e he
      rw [hcell c hc e he, if_pos (by scalar_tac)]
  · simp only [wcell, Std.Array.repeat]
    simp only [List.getD_eq_getElem?_getD, Array.from_val, List.getElem?_replicate,
      show c < (4#usize : Std.Usize).val by simp; omega, show e < (8#usize : Std.Usize).val by simp; omega,
      ↓reduceIte, Option.getD_some]
    simp

section Block
variable (x : Nat → Nat → Nat) (hx : ∀ j p, x j p ≤ 255)

/-- The vectors of `run_sums` after `k` blocks. -/
def WRegs (k : Nat) (E A C0 C1 C2 C3 : V128) : Prop :=
  (∀ i (hi : i < 4), (E.lane32 ⟨i, hi⟩).toNat = runE x i k) ∧
  (∀ i (hi : i < 4), (A.lane32 ⟨i, hi⟩).toNat = runA x i k) ∧
  (∀ e (he : e < 8), (C0.lane16 ⟨e, he⟩).toNat = runC x e k) ∧
  (∀ e (he : e < 8), (C1.lane16 ⟨e, he⟩).toNat = runC x (8 + e) k) ∧
  (∀ e (he : e < 8), (C2.lane16 ⟨e, he⟩).toNat = runC x (16 + e) k) ∧
  (∀ e (he : e < 8), (C3.lane16 ⟨e, he⟩).toNat = runC x (24 + e) k)

theorem add32_toNat (a b : V128) (i : Fin 4) :
    ((i32x4_add a b).lane32 i).toNat = ((a.lane32 i).toNat + (b.lane32 i).toNat) % 2 ^ 32 := by
  rw [lane32_add, BitVec.toNat_add]

theorem add16_toNat (a b : V128) (e : Fin 8) :
    ((i16x8_add a b).lane16 e).toNat = ((a.lane16 e).toNat + (b.lane16 e).toNat) % 2 ^ 16 := by
  rw [lane16_add, BitVec.toNat_add]

include hx in
/-- One block: the loop body's instructions on block `k`'s two halves. -/
theorem wblock (k : Nat) (hk : k < 173) (E A C0 C1 C2 C3 a b : V128)
    (h : WRegs x k E A C0 C1 C2 C3) (ha : ∀ e (he : e < 16), (a.octet ⟨e, he⟩).toNat = x k e)
    (hb : ∀ e (he : e < 16), (b.octet ⟨e, he⟩).toNat = x k (16 + e)) :
    WRegs x (k + 1)
      (i32x4_add E (i32x4_extadd_pairwise_u16x8
        (i16x8_add (i16x8_extadd_pairwise_u8x16 a) (i16x8_extadd_pairwise_u8x16 b))))
      (i32x4_add A E) (i16x8_add C0 (i16x8_extend_low_u8x16 a))
      (i16x8_add C1 (i16x8_extend_high_u8x16 a)) (i16x8_add C2 (i16x8_extend_low_u8x16 b))
      (i16x8_add C3 (i16x8_extend_high_u8x16 b)) := by
  obtain ⟨hE, hA, h0, h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_⟩
  · rw [add32_toNat, lane32_extadd_pairwise, add16_toNat, add16_toNat, lane16_extadd_pairwise,
      lane16_extadd_pairwise, lane16_extadd_pairwise, lane16_extadd_pairwise, hE i hi]
    simp only []
    rw [ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega), hb _ (by omega),
      hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    have hle := runE_le x hx i (k + 1)
    have := runE_le x hx i k
    have e1 : runE x i (k + 1) = runE x i k + egain x i k := rfl
    simp only [egain, sumTo, Nat.add_zero, Nat.zero_add] at e1
    have := hx k (2 * (2 * i)); have := hx k (2 * (2 * i) + 1); have := hx k (2 * (2 * i + 1))
    have := hx k (2 * (2 * i + 1) + 1); have := hx k (16 + 2 * (2 * i))
    have := hx k (16 + (2 * (2 * i) + 1)); have := hx k (16 + 2 * (2 * i + 1))
    have := hx k (16 + (2 * (2 * i + 1) + 1))
    rw [e1] at hle ⊢
    simp only [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega,
      show 4 * i + 2 + 1 = 4 * i + 3 by omega] at *
    omega
  · rw [add32_toNat, hA i hi, hE i hi]
    have hle := runA_le x hx i (k + 1)
    have : 1020 * (k + 1) * (k + 1) ≤ 1020 * 173 * 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have : runA x i (k + 1) = runA x i k + runE x i k := rfl
    omega
  · rw [add16_toNat, lane16_extend_low, h0 e he, ha e (by omega)]
    have := runC_le x hx e (k + 1)
    have : runC x e (k + 1) = runC x e k + x k e := rfl
    omega
  · rw [add16_toNat, lane16_extend_high, h1 e he, ha _ (by omega)]
    have := runC_le x hx (8 + e) (k + 1)
    have : runC x (8 + e) (k + 1) = runC x (8 + e) k + x k (8 + e) := rfl
    rw [show e + 8 = 8 + e by omega]
    omega
  · rw [add16_toNat, lane16_extend_low, h2 e he, hb e (by omega)]
    have := runC_le x hx (16 + e) (k + 1)
    have : runC x (16 + e) (k + 1) = runC x (16 + e) k + x k (16 + e) := rfl
    omega
  · rw [add16_toNat, lane16_extend_high, h3 e he, hb _ (by omega)]
    have := runC_le x hx (24 + e) (k + 1)
    have : runC x (24 + e) (k + 1) = runC x (24 + e) k + x k (24 + e) := rfl
    rw [show 16 + (e + 8) = 24 + e by omega]
    omega

end Block

abbrev WState :=
  core.slice.iter.Iter (Std.Array Std.U8 32#usize) × V128 × V128 × V128 × V128 × V128 × V128

theorem load_half (a : Std.Array Std.U8 16#usize) (v : V128)
    (hv : ∀ e : Fin 16, (v.octet e).toNat = (a.val.getD e.val 0#u8).val) (l : List Std.U8)
    (hl : a.val = l) (e : Nat) (he : e < 16) : (v.octet ⟨e, he⟩).toNat = (l.getD e 0#u8).val := by
  rw [hv, hl]

/-- The loop over a run's blocks keeps `WRegs`. -/
theorem wrun_loop_spec (run : Slice (Std.Array Std.U8 32#usize)) (hn : run.length ≤ 173)
    (it : core.slice.iter.Iter (Std.Array Std.U8 32#usize)) (hs : it.slice = run) (hi0 : it.i = 0)
    (E A C0 C1 C2 C3 : V128) (h : WRegs (rbyte run.val) 0 E A C0 C1 C2 C3) :
    arch.wasm32.run_sums_loop it E A C0 C1 C2 C3 ⦃ r =>
      WRegs (rbyte run.val) run.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1
        r.2.2.2.2.2 ⦄ := by
  have h' : WRegs (rbyte run.val) it.i E A C0 C1 C2 C3 := by rw [hi0]; exact h
  have hk0 : it.i ≤ run.length := by omega
  unfold arch.wasm32.run_sums_loop
  have key := loop_run (α := WState) (β := V128 × V128 × V128 × V128 × V128 × V128)
    (fun x => arch.wasm32.run_sums_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.slice.length - x.1.i)
    (fun x => x.1.slice = run ∧ x.1.i ≤ run.length ∧
      WRegs (rbyte run.val) x.1.i x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2)
    (fun _ r =>
      WRegs (rbyte run.val) run.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
  have hbody : (fun (x : WState) => match x with
      | (iter1, earlier1, ahead1, column01, column11, column21, column31) =>
        arch.wasm32.run_sums_loop.body iter1 earlier1 ahead1 column01 column11 column21
          column31) = (fun x => arch.wasm32.run_sums_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1
            x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
    funext ⟨a, b, c, d, e, f, g⟩; rfl
  rw [hbody]
  refine key ?_ (it, E, A, C0, C1, C2, C3) ⟨hs, hk0, h'⟩
  rintro ⟨⟨sl, k⟩, E, A, C0, C1, C2, C3⟩ ⟨hs, hk, hr⟩
  dsimp only at hs hk hr ⊢
  subst hs
  unfold arch.wasm32.run_sums_loop.body
  rw [iter_next_eq]
  split
  · rename_i hlt
    have h16 : 0 < (16#usize : Std.Usize).val := by simp
    simp only [bind_ok]
    step*
    rw [s_post]
    simp only [Array.to_slice, core.slice.Slice.as_chunks, dite_eq_left h16, bind_ok,
      Slice.from_val, halves_eq _ h16]
    step*
    obtain ⟨va, hva, hla⟩ := load_ok a
    simp only [hva, bind_ok]
    step*
    obtain ⟨vb, hvb, hlb⟩ := load_ok a2
    simp only [hvb, bind_ok, core.core_arch.wasm32.simd128.i32x4_add,
      core.core_arch.wasm32.simd128.i16x8_extadd_pairwise_u8x16,
      core.core_arch.wasm32.simd128.i16x8_add,
      core.core_arch.wasm32.simd128.i32x4_extadd_pairwise_u16x8,
      core.core_arch.wasm32.simd128.i16x8_extend_low_u8x16,
      core.core_arch.wasm32.simd128.i16x8_extend_high_u8x16, WP.spec_ok, Steps]
    have hx : ∀ p, rbyte sl.val k p = ((sl.val[k]'hlt).val.getD p 0#u8).val := by
      intro p; simp only [rbyte, List.getElem?_eq_getElem hlt, nats_getD]
    refine ⟨⟨trivial, by simp only [Slice.length] at hk hlt ⊢; omega,
      wblock (rbyte sl.val) (rbyte_le _) k (by simp only [Slice.length] at hn hlt; omega)
        _ _ _ _ _ _ _ _ hr (fun e he => ?_) (fun e he => ?_)⟩,
      by simp only [Slice.length] at hk hlt ⊢; omega, fun _ h => h⟩
    · rw [load_half a va hla (List.take 16 (sl.val[k]'hlt).val) (by rw [a_post]; simp) e he, hx]
      simp [List.getD_eq_getElem?_getD, he]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    · rw [load_half a2 vb hlb (List.take 16 (List.drop 16 (sl.val[k]'hlt).val))
        (by rw [a2_post]; simp) e he, hx]
      simp [List.getD_eq_getElem?_getD, he]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  · rename_i hge
    have : k = sl.length := by simp [Slice.length] at hk hge ⊢; omega
    simpa [Steps, ← this] using hr

theorem lanes_sum_ok (v : V128) : ∃ r, arch.wasm32.lanes_sum v = ok r ∧
    r.val = ((v.lane32 0).toNat + (v.lane32 1).toNat + (v.lane32 2).toNat + (v.lane32 3).toNat) %
      2 ^ 32 := by
  have e0 : ((0#usize : Std.Usize).val) = 0 := rfl
  have e1 : ((1#usize : Std.Usize).val) = 1 := rfl
  have e2 : ((2#usize : Std.Usize).val) = 2 := rfl
  have e3 : ((3#usize : Std.Usize).val) = 3 := rfl
  unfold arch.wasm32.lanes_sum
  simp only [core.core_arch.wasm32.simd128.u32x4_extract_lane, lift, bind_ok, e0, e1, e2, e3,
    show (0 : Nat) < 4 by omega, show (1 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega,
    show (3 : Nat) < 4 by omega, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  simp only [core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add,
    u32x4_extract_lane, UScalarTy.numBits]
  have f0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have f1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have f2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have f3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  simp only [f0, f1, f2, f3]
  omega

theorem block_shift_ok : arch.wasm32.BLOCK_SHIFT = ok 5#u32 := by
  unfold arch.wasm32.BLOCK_SHIFT arch.wasm32.BLOCK_BYTES core.num.Usize.trailing_zeros
  have h32 : ((32#usize : Std.Usize).val) = 32 := rfl
  simp only [h32]
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [Usize.numBits, UScalarTy.numBits, h] <;> rfl

theorem wrun_blocks_ok : arch.wasm32.RUN_BLOCKS = ok 173#usize := by
  unfold arch.wasm32.RUN_BLOCKS adler32.RUN_BYTES arch.wasm32.BLOCK_BYTES
  rfl

theorem wregs_zero (x : Nat → Nat → Nat) :
    WRegs x 0 (u32x4_splat 0#32) (u32x4_splat 0#32) (u16x8_splat 0#16) (u16x8_splat 0#16)
      (u16x8_splat 0#16) (u16x8_splat 0#16) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_⟩ <;>
  first
    | rw [lane32_splat]; rfl
    | rw [lane16_splat]; rfl

/-- `weigh`: the weighted sums plus a column's lanes times their weights. -/
def wweigh (v c w : V128) : V128 :=
  i32x4_add (i32x4_add v (i32x4_extmul_low_u16x8 c w)) (i32x4_extmul_high_u16x8 c w)

theorem weigh_ok (v c w : V128) : arch.wasm32.weigh v c w = ok (wweigh v c w) := by
  simp only [arch.wasm32.weigh, core.core_arch.wasm32.simd128.i32x4_extmul_low_u16x8,
    core.core_arch.wasm32.simd128.i32x4_add, core.core_arch.wasm32.simd128.i32x4_extmul_high_u16x8,
    bind_ok, wweigh]

theorem wweigh_lane (v c w : V128) (i : Nat) (hi : i < 4) :
    ((wweigh v c w).lane32 ⟨i, hi⟩).toNat =
      (((v.lane32 ⟨i, hi⟩).toNat + (c.lane16 ⟨i, by omega⟩).toNat * (w.lane16 ⟨i, by omega⟩).toNat)
        % 2 ^ 32 + (c.lane16 ⟨i + 4, by omega⟩).toNat * (w.lane16 ⟨i + 4, by omega⟩).toNat) % 2 ^ 32 := by
  rw [wweigh, add32_toNat, add32_toNat, lane32_extmul_low16, lane32_extmul_high16]

theorem shl5_lane (a : V128) (i : Nat) (hi : i < 4) :
    ((i32x4_shl a 5#32).lane32 ⟨i, hi⟩).toNat = (a.lane32 ⟨i, hi⟩).toNat * 32 % 2 ^ 32 := by
  rw [lane32_shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

theorem wweighed_lane (x : Nat → Nat → Nat) (hx : ∀ j p, x j p ≤ 255) (n : Nat) (hn : n ≤ 173) (E A C0 C1 C2 C3 W0 W1 W2 W3 : V128)
    (h : WRegs x n E A C0 C1 C2 C3)
    (h0 : ∀ e (he : e < 8), (W0.lane16 ⟨e, he⟩).toNat = 32 - e)
    (h1 : ∀ e (he : e < 8), (W1.lane16 ⟨e, he⟩).toNat = 24 - e)
    (h2 : ∀ e (he : e < 8), (W2.lane16 ⟨e, he⟩).toNat = 16 - e)
    (h3 : ∀ e (he : e < 8), (W3.lane16 ⟨e, he⟩).toNat = 8 - e) (i : Nat) (hi : i < 4) :
    ((wweigh (wweigh (wweigh (wweigh (i32x4_shl A 5#32) C0 W0) C1 W1) C2 W2) C3 W3).lane32
        ⟨i, hi⟩).toNat =
      32 * runA x i n + (32 - i) * runC x i n + (28 - i) * runC x (4 + i) n +
        (24 - i) * runC x (8 + i) n + (20 - i) * runC x (12 + i) n +
        (16 - i) * runC x (16 + i) n + (12 - i) * runC x (20 + i) n +
        (8 - i) * runC x (24 + i) n + (4 - i) * runC x (28 + i) n := by
  obtain ⟨_, hA, c0, c1, c2, c3⟩ := h
  rw [wweigh_lane, wweigh_lane, wweigh_lane, wweigh_lane, shl5_lane, hA i hi,
    c0 i (by omega), c0 (i + 4) (by omega), c1 i (by omega), c1 (i + 4) (by omega),
    c2 i (by omega), c2 (i + 4) (by omega), c3 i (by omega), c3 (i + 4) (by omega),
    h0 i (by omega), h0 (i + 4) (by omega), h1 i (by omega), h1 (i + 4) (by omega),
    h2 i (by omega), h2 (i + 4) (by omega), h3 i (by omega), h3 (i + 4) (by omega)]
  simp only [show i + 4 = 4 + i by omega, show 8 + (4 + i) = 12 + i by omega,
    show 16 + (4 + i) = 20 + i by omega, show 24 + (4 + i) = 28 + i by omega]
  have hA' := runA_le x hx i n
  have hn2 : 1020 * n * n ≤ 1020 * 173 * 173 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
  have hc : ∀ p, runC x p n ≤ 255 * 173 := fun p =>
    le_trans (runC_le x hx p n) (Nat.mul_le_mul_left _ hn)
  have c0 := hc i; have c1 := hc (4 + i); have c2 := hc (8 + i); have c3 := hc (12 + i)
  have c4 := hc (16 + i); have c5 := hc (20 + i); have c6 := hc (24 + i); have c7 := hc (28 + i)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceAdd] at * <;> omega

theorem wcell_get (w : Std.Array (Std.Array Std.U16 8#usize) 4#usize) (c : Nat)
    (hc : c < w.val.length) (e : Nat) : wcell w c e = ((w.val[c]'hc).val.getD e 0#u16).val := by
  simp only [wcell, List.getD_eq_getElem?_getD (l := w.val), List.getElem?_eq_getElem hc,
    Option.getD_some]

theorem weight_lanes (w : Std.Array (Std.Array Std.U16 8#usize) 4#usize)
    (hw : ∀ c < 4, ∀ e < 8, wcell w c e = 32 - (8 * c + e)) (c : Nat) (hc : c < 4)
    (a : Std.Array Std.U16 8#usize) (ha : a = w.val[c]'(by simp; omega)) (v : V128)
    (hv : ∀ e : Fin 8, (v.lane16 e).toNat = (a.val.getD e.val 0#u16).val) :
    ∀ e (he : e < 8), (v.lane16 ⟨e, he⟩).toNat = 32 - 8 * c - e := by
  intro e he
  rw [hv, ha, ← wcell_get, hw c hc e he]
  omega

theorem wrun_spec (run : Slice (Std.Array Std.U8 32#usize)) (hn : run.length ≤ 173) :
    arch.wasm32.run_sums run ⦃ r =>
      r.1.val = runS (rbyte run.val) run.length ∧
        r.2.val = 32 * sumTo (fun i => runA (rbyte run.val) i run.length) 4 +
          runW (rbyte run.val) run.length ⦄ := by
  unfold arch.wasm32.run_sums
  simp only [wrun_blocks_ok, bind_ok, core.core_arch.wasm32.simd128.u32x4_splat,
    core.core_arch.wasm32.simd128.u16x8_splat,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have hm : Slice.len run ≤ 173#usize := by scalar_tac
  simp only [massert, hm, ↓reduceIte, bind_ok]
  have hz32 : (0#u32 : Std.U32).bv = 0#32 := rfl
  have hz16 : (0#u16 : Std.U16).bv = 0#16 := rfl
  simp only [hz32, hz16]
  apply WP.spec_bind (wrun_loop_spec run hn _ rfl rfl _ _ _ _ _ _ (wregs_zero _))
  rintro ⟨E, A, C0, C1, C2, C3⟩ hr
  dsimp only at hr ⊢
  simp only [block_shift_ok, bind_ok, core.core_arch.wasm32.simd128.i32x4_shl,
    show (5#u32 : Std.U32).bv = 5#32 from rfl]
  apply WP.spec_bind weights_spec
  intro w hw
  step*
  obtain ⟨v0, hv0, hl0⟩ := vector_u16_ok a1
  simp only [hv0, weigh_ok, bind_ok]
  step*
  obtain ⟨v1, hv1, hl1⟩ := vector_u16_ok a2
  simp only [hv1, bind_ok]
  step*
  obtain ⟨v2, hv2, hl2⟩ := vector_u16_ok a3
  simp only [hv2, bind_ok]
  step*
  obtain ⟨v3, hv3, hl3⟩ := vector_u16_ok a4
  simp only [hv3, bind_ok]
  obtain ⟨t, ht, htv⟩ := lanes_sum_ok E
  obtain ⟨u, hu, huv⟩ := lanes_sum_ok
    (wweigh (wweigh (wweigh (wweigh (i32x4_shl A 5#32) C0 v0) C1 v1) C2 v2) C3 v3)
  simp only [ht, hu, bind_ok, WP.spec_ok]
  have hx := rbyte_le run.val
  have w0 := weight_lanes w hw 0 (by omega) a1 a1_post v0 hl0
  have w1 := weight_lanes w hw 1 (by omega) a2 a2_post v1 hl1
  have w2 := weight_lanes w hw 2 (by omega) a3 a3_post v2 hl2
  have w3 := weight_lanes w hw 3 (by omega) a4 a4_post v3 hl3
  simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.reduceMul, Nat.reduceSub] at w0 w1 w2 w3
  constructor
  · rw [htv]
    have f0 : (0 : Fin 4) = ⟨0, by omega⟩ := rfl
    have f1 : (1 : Fin 4) = ⟨1, by omega⟩ := rfl
    have f2 : (2 : Fin 4) = ⟨2, by omega⟩ := rfl
    have f3 : (3 : Fin 4) = ⟨3, by omega⟩ := rfl
    rw [f0, f1, f2, f3, hr.1 0 (by omega), hr.1 1 (by omega), hr.1 2 (by omega),
      hr.1 3 (by omega), ← runE_sum]
    have := runE_le _ hx 0 run.length; have := runE_le _ hx 1 run.length
    have := runE_le _ hx 2 run.length; have := runE_le _ hx 3 run.length
    simp only [sumTo]; omega
  · rw [huv]
    have f0 : (0 : Fin 4) = ⟨0, by omega⟩ := rfl
    have f1 : (1 : Fin 4) = ⟨1, by omega⟩ := rfl
    have f2 : (2 : Fin 4) = ⟨2, by omega⟩ := rfl
    have f3 : (3 : Fin 4) = ⟨3, by omega⟩ := rfl
    have hw := wweighed_lane _ hx run.length hn E A C0 C1 C2 C3 v0 v1 v2 v3 hr w0 w1 w2 w3
    rw [f0, f1, f2, f3, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]
    have hA := fun i => runA_le _ hx i run.length
    have hn2 : 1020 * run.length * run.length ≤ 1020 * 173 * 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
    have hc : ∀ p, runC (rbyte run.val) p run.length ≤ 255 * 173 := fun p =>
      le_trans (runC_le _ hx p run.length) (Nat.mul_le_mul_left _ hn)
    have := hA 0; have := hA 1; have := hA 2; have := hA 3
    have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
    have := hc 6; have := hc 7; have := hc 8; have := hc 9; have := hc 10; have := hc 11
    have := hc 12; have := hc 13; have := hc 14; have := hc 15; have := hc 16; have := hc 17
    have := hc 18; have := hc 19; have := hc 20; have := hc 21; have := hc 22; have := hc 23
    have := hc 24; have := hc 25; have := hc 26; have := hc 27; have := hc 28; have := hc 29
    have := hc 30; have := hc 31
    simp only [runW, sumTo, Nat.reduceSub, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
    omega

end inflate_decoder.wasm32
