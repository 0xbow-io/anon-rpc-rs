/-
`quad`: four registers decoded in lockstep, `S` symbols each, every one a `Run` as in
`decode_chunk_spec`.
-/
module
public import ZstdDecoder.Proofs.Four
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- An output cell. -/
abbrev MU := core.mem.maybe_uninit.MaybeUninit Std.U8

/-- One lane of `quad` after `i` symbols: a `Run` from the reader at frame bit `q` whose register
holds a marker at bit `s`, each symbol at least one bit, and the lane's chunk holds the symbols
and then the rest of the chunk it started from. -/
def Lane (full : List Nat) (B F lo q s i R : Nat) (A A0 : List MU) (c : Nat) (l : List Nat) : Prop :=
  Run full B F lo q s (63 - s) i c R l ∧ i ≤ c ∧ written A = l.map some ++ written (A0.drop i)

theorem lane_zero (full : List Nat) (B F lo q s R : Nat) (A0 : List MU) (hR : R % 2 ^ (s + 1) = 2 ^ s)
    (hreg : Reg F q (63 - s) R) : Lane full B F lo q s 0 R A0 A0 0 [] :=
  ⟨run_zero full B F lo q s (63 - s) R hR (fun _ => hreg), le_refl _, by simp⟩

theorem lane_step (full : List Nat) (B F lo q s i R : Nat) (A A0 : List MU) (c : Nat) (l : List Nat)
    (h : Lane full B F lo q s i R A A0 c l) (hs : s ≤ 63) (S : Nat) (hi : i < S) (hSB : S * B ≤ 63 - s)
    (hA0 : A0.length = S) (y : Std.U8) (n : Nat)
    (hd : decodeWindow full B (R / 2 ^ (64 - B)) = some (y.val, n)) (h1 : 1 ≤ n) (hn : n ≤ B)
    (R' : Nat) (hR' : R' = R * 2 ^ n % 2 ^ 64) :
    Lane full B F lo q s (i + 1) R' (A.set i (some y)) A0 (c + n) (l ++ [y.val]) := by
  subst hR'
  obtain ⟨hrun, hic, hw⟩ := h
  have hiB : (i + 1) * B ≤ 63 - s := le_trans (Nat.mul_le_mul_right B (by omega)) hSB
  exact ⟨run_step full B F lo q s (63 - s) i c R y.val n l hrun hiB (by omega) hd hn, by omega,
    written_set l A0 i y A hrun.1 (by omega) hw⟩

/-- Some lane state. -/
def LaneE (full : List Nat) (B F lo q s i R : Nat) (A A0 : List MU) : Prop :=
  ∃ c l, Lane full B F lo q s i R A A0 c l

theorem quad_loop_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    {S : Std.Usize} (F : Nat) (lo q s : Nat → Nat) (hs : ∀ j, s j ≤ 7) (hSB : ∀ j, S.val * B ≤ 63 - s j)
    (A0 B0 C0 D0 : Std.Array MU S) (M : Std.Array Std.U64 4#usize)
    (a b c d : Std.Array MU S) (i : Std.Usize) (hi : i.val ≤ S.val)
    (h0 : LaneE full B F (lo 0) (q 0) (s 0) i.val (M.val[0]!).val a.val A0.val)
    (h1 : LaneE full B F (lo 1) (q 1) (s 1) i.val (M.val[1]!).val b.val B0.val)
    (h2 : LaneE full B F (lo 2) (q 2) (s 2) i.val (M.val[2]!).val c.val C0.val)
    (h3 : LaneE full B F (lo 3) (q 3) (s 3) i.val (M.val[3]!).val d.val D0.val) :
    quad_loop self M a b c d i ⦃ r =>
      LaneE full B F (lo 0) (q 0) (s 0) S.val (r.1.val[0]!).val r.2.1.val A0.val ∧
      LaneE full B F (lo 1) (q 1) (s 1) S.val (r.1.val[1]!).val r.2.2.1.val B0.val ∧
      LaneE full B F (lo 2) (q 2) (s 2) S.val (r.1.val[2]!).val r.2.2.2.1.val C0.val ∧
      LaneE full B F (lo 3) (q 3) (s 3) S.val (r.1.val[3]!).val r.2.2.2.2.val D0.val ⦄ := by
  unfold quad_loop
  let T := Std.Array MU S
  refine loop_run _ (fun x : Std.Array Std.U64 4#usize × T × T × T × T × Std.Usize => S.val - x.2.2.2.2.2.val)
    (fun x => x.2.2.2.2.2.val ≤ S.val ∧
      LaneE full B F (lo 0) (q 0) (s 0) x.2.2.2.2.2.val (x.1.val[0]!).val x.2.1.val A0.val ∧
      LaneE full B F (lo 1) (q 1) (s 1) x.2.2.2.2.2.val (x.1.val[1]!).val x.2.2.1.val B0.val ∧
      LaneE full B F (lo 2) (q 2) (s 2) x.2.2.2.2.2.val (x.1.val[2]!).val x.2.2.2.1.val C0.val ∧
      LaneE full B F (lo 3) (q 3) (s 3) x.2.2.2.2.2.val (x.1.val[3]!).val x.2.2.2.2.1.val D0.val)
    (fun _ (r : Std.Array Std.U64 4#usize × T × T × T × T) =>
      LaneE full B F (lo 0) (q 0) (s 0) S.val (r.1.val[0]!).val r.2.1.val A0.val ∧
      LaneE full B F (lo 1) (q 1) (s 1) S.val (r.1.val[1]!).val r.2.2.1.val B0.val ∧
      LaneE full B F (lo 2) (q 2) (s 2) S.val (r.1.val[2]!).val r.2.2.2.1.val C0.val ∧
      LaneE full B F (lo 3) (q 3) (s 3) S.val (r.1.val[3]!).val r.2.2.2.2.val D0.val)
    ?_ (M, a, b, c, d, i) ⟨hi, h0, h1, h2, h3⟩
  rintro ⟨M1, a1, b1, c1, d1, k⟩ ⟨hk, ⟨c0, l0, e0⟩, ⟨c1', l1, e1⟩, ⟨c2, l2, e2⟩, ⟨c3, l3, e3⟩⟩
  dsimp only at hk e0 e1 e2 e3 ⊢
  unfold quad_loop.body
  split
  · rename_i hlt
    have hlt' : k.val < S.val := by scalar_tac
    simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
    have hl4 : M1.val.length = 4 := by have := M1.property; simpa using this
    have hM : ∀ j : Nat, (hj : j < 4) → (M1.val[j]!) = M1.val[j]'(by omega) := by
      intro j hj
      rw [getElem!_pos M1.val j (by omega)]
    have hA0 : A0.val.length = S.val := by simpa using A0.property
    have hB0 : B0.val.length = S.val := by simpa using B0.property
    have hC0 : C0.val.length = S.val := by simpa using C0.property
    have hD0 : D0.val.length = S.val := by simpa using D0.property
    have hsl := fun j => (show s j ≤ 63 by have := hs j; omega)
    step
    step with symbol_spec self full B ht
    have L0 := lane_step _ _ _ _ _ _ _ _ _ _ _ _ e0 (hsl 0) S.val hlt' (hSB 0) hA0 i1 n
      (by rw [hM 0 (by omega), ← i_post]; exact i1_post) n_post n_post1 i2.val
      (by rw [i1_post1, i_post, hM 0 (by omega)])
    step
    step
    step with symbol_spec self full B ht
    have L1 := lane_step _ _ _ _ _ _ _ _ _ _ _ _ e1 (hsl 1) S.val hlt' (hSB 1) hB0 i4 n
      (by rw [hM 1 (by omega)]; simp only [i3_post, index_mut_back_post] at i4_post; simpa using i4_post)
      n_post n_post1 i5.val (by rw [i4_post1, i3_post, hM 1 (by omega), index_mut_back_post]; simp)
    step
    step
    step with symbol_spec self full B ht
    have L2 := lane_step _ _ _ _ _ _ _ _ _ _ _ _ e2 (hsl 2) S.val hlt' (hSB 2) hC0 i7 n
      (by rw [hM 2 (by omega)]; simp only [i6_post, index_mut_back1_post, index_mut_back_post] at i7_post;
          simpa using i7_post)
      n_post n_post1 i8.val
      (by rw [i7_post1, i6_post, hM 2 (by omega), index_mut_back1_post, index_mut_back_post]; simp)
    step
    step
    step with symbol_spec self full B ht
    have L3 := lane_step _ _ _ _ _ _ _ _ _ _ _ _ e3 (hsl 3) S.val hlt' (hSB 3) hD0 i10 n
      (by rw [hM 3 (by omega)]; simp only [i9_post, index_mut_back2_post, index_mut_back1_post,
            index_mut_back_post] at i10_post; simpa using i10_post)
      n_post n_post1 i11.val
      (by rw [i10_post1, i9_post, hM 3 (by omega), index_mut_back2_post, index_mut_back1_post,
            index_mut_back_post]; simp)
    step
    step
    simp only [Steps]
    have hfin : ∀ j : Nat, (index_mut_back3 i11).val[j]! = ([i2, i5, i8, i11] : List Std.U64)[j]! := by
      intro j
      rw [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post]
      simp only [Std.Array.set_val_eq]
      obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, M1.val = [x0, x1, x2, x3] := by
        match h : M1.val, hl4 with
        | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      rw [hx]
      simp
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega, fun _ h => h⟩
    · rw [hfin 0, at1_post, a1_post, Std.Array.set_val_eq]; exact ⟨_, _, L0⟩
    · rw [hfin 1, at1_post, a2_post, Std.Array.set_val_eq]; exact ⟨_, _, L1⟩
    · rw [hfin 2, at1_post, a3_post, Std.Array.set_val_eq]; exact ⟨_, _, L2⟩
    · rw [hfin 3, at1_post, a4_post, Std.Array.set_val_eq]; exact ⟨_, _, L3⟩
  · rename_i hge
    have hk' : k.val = S.val := by scalar_tac
    simp only [Steps, WP.spec_ok]
    rw [hk'] at e0 e1 e2 e3
    exact ⟨⟨_, _, e0⟩, ⟨_, _, e1⟩, ⟨_, _, e2⟩, ⟨_, _, e3⟩⟩

end zstd_decoder
