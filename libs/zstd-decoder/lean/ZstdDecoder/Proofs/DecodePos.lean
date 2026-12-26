/-
`Huffman::decode` against RFC 8878 sections 4.1 and 4.2.2 from a reader part way down a stream:
the decoding goes on from where the paired rounds left it.
-/
module
public import ZstdDecoder.Proofs.FourStreams
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- `decode_by`'s outer loop, from a reader where the decoding from `a0` stood after `t0`
symbols `L0`. -/
theorem decode_loop_pos_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8) (lo a0 t0 q0 : Nat) (L0 : List Nat)
    (hlo : 0 < lo) (rd : Reader) (hrd : RdOk rd q0) (hP0 : Pos full B (spec.le (nats frame.val)) lo a0 t0 q0 L0)
    (chunks : Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)) :
    Huffman.decode_by_loop0 self.entries self.pairs self.paired self.longest self.lengths frame rd chunks
      0#usize ⦃ r => ∃ q L As, RdOk r.1 q ∧ r.2.2.val ≤ chunks.length ∧
        Pos full B (spec.le (nats frame.val)) lo a0 (t0 + S.val * r.2.2.val) q (L0 ++ L) ∧
        r.2.1.val = As ++ chunks.val.drop r.2.2.val ∧ As.length = r.2.2.val ∧
        written (As.flatMap (·.val)) = L.map some ⦄ := by
  have hc := ht.2.1
  set F := spec.le (nats frame.val)
  unfold Huffman.decode_by_loop0
  let C := Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)
  refine loop_run _ (fun x : Reader × C × Std.Usize => chunks.length - x.2.2.val)
    (fun x => x.2.2.val ≤ chunks.length ∧ ∃ q L As, RdOk x.1 q ∧
      Pos full B F lo a0 (t0 + S.val * x.2.2.val) q (L0 ++ L) ∧
      x.2.1.val = As ++ chunks.val.drop x.2.2.val ∧ As.length = x.2.2.val ∧
      written (As.flatMap (·.val)) = L.map some)
    (fun _ (r : Reader × C × Std.Usize) => ∃ q L As, RdOk r.1 q ∧ r.2.2.val ≤ chunks.length ∧
      Pos full B F lo a0 (t0 + S.val * r.2.2.val) q (L0 ++ L) ∧
      r.2.1.val = As ++ chunks.val.drop r.2.2.val ∧ As.length = r.2.2.val ∧
      written (As.flatMap (·.val)) = L.map some)
    ?_ (rd, chunks, 0#usize)
    ⟨by simp, q0, [], [], hrd, by simpa using hP0, by simp, rfl, by simp⟩
  rintro ⟨r0, cur, k⟩ ⟨hk, q, L, As, hr0, hP, hcur, hAs, hw⟩
  dsimp only at hk hr0 hP hcur hAs hw ⊢
  unfold Huffman.decode_by_loop0.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hcl0 : chunks.length = chunks.val.length := rfl
    have hcl : cur.val.length = chunks.val.length := by
      rw [hcur, List.length_append, List.length_drop, hAs]; omega
    have hlt' : k.val < chunks.length := by simp only [Slice.length] at hlt ⊢; scalar_tac
    apply WP.spec_bind (reader_load_spec r0 frame q hr0)
    rintro o ho
    cases o with
    | none =>
      simp only [Steps, WP.spec_ok]
      exact ⟨q, L, As, hr0, hk, hP, hcur, hAs, hw⟩
    | some R =>
      obtain ⟨hmk, hreg, hfit⟩ := ho
      dsimp only
      have hs := hr0.1
      have hpq : (r0.pos.val + 8) * 8 = q + r0.shift.val := by
        have h2 := hr0.2.1
        have := frame.property; have := w_eq_max
        rwa [Nat.mod_eq_of_lt (show r0.pos.val + 8 < W by simp only [Slice.length] at hfit; omega)] at h2
      have hrun0 := run_zero full B F lo q r0.shift.val (63 - r0.shift.val) R.val hmk (fun _ => hreg)
      step with decode_chunk_spec self full B F lo q ht S cur k (by simp only [Slice.length]; omega)
        r0.shift.val (63 - r0.shift.val) (by omega) (by omega) R hrun0
      have hrun := chunks1_post
      have hc56 : c ≤ 56 := by have := hrun.2.1; nlinarith
      step with reader_advance_spec r0 q c hr0 marked1 (by simpa using hrun.2.2.1) (by omega) (by omega)
      step*
      simp only [Steps]
      refine ⟨⟨by omega, q - c, L ++ l, As ++ [A], reader1_post, ?_, ?_, by simp [hAs, done2_post], ?_⟩,
        by omega, fun _ h => h⟩
      · rw [done2_post, show t0 + S.val * (k.val + 1) = t0 + S.val * k.val + S.val by ring,
          ← List.append_assoc]
        exact pos_run full B F lo a0 _ _ _ _ _ c _ (L0 ++ L) l hc hlo hP hrun
      · rw [done2_post, chunks1_post1, hcur, List.set_append_right _ _ (by omega), hAs, Nat.sub_self]
        rw [set_zero_drop _ _ _ (by omega)]
        simp
      · rw [List.flatMap_append, written_append, hw]
        simp [chunks1_post2]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    exact ⟨q, L, As, hr0, hk, hP, hcur, hAs, hw⟩

/-- `Huffman::decode_by` from a reader where the decoding from `a0` stood after `t` symbols `L0`:
the `out.len()` symbols more are the frame decoding's, and the verdict is its. -/
theorem decode_by_pos_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (b : Bits) (hb : InFrame b)
    (a0 t : Nat) (L0 : List Nat) (ha0 : b.start.val ≤ a0) (ha8 : a0 ≤ 8 * b.frame.length)
    (hP0 : Pos full B (spec.le (nats b.frame.val)) b.start.val a0 t b.at.val L0)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode_by S self b out ⦃ r =>
      match frameFrom full B (spec.le (nats b.frame.val)) b.start.val (t + out.length) a0 with
      | none => r.1 = .Err (Error.Invalid PAST_START)
      | some (L', q) => if q = b.start.val then r.1 = .Ok () ∧ L0.map some ++ written r.2.val = L'.map some
        else r.1 = .Err (Error.Invalid BITS_LEFT) ⦄ := by
  have hc := ht.2.1
  have hlong : self.longest.val = B := ht.1
  set F := spec.le (nats b.frame.val)
  set lo := b.start.val
  obtain ⟨h64, hat, hm⟩ := hb
  unfold Huffman.decode_by
  step
  simp only [massert, WINDOW_BITS]
  rw [if_pos (by scalar_tac), bind_ok]
  step with reader_new_spec b.at (by omega)
  simp only [core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks, dif_pos hS, bind_ok]
  apply WP.spec_bind (decode_loop_pos_spec self full B ht S hSB b.frame lo a0 t b.at.val L0 (by omega)
    reader reader_post hP0 _)
  rintro ⟨rd1, ch1, done⟩ ⟨q, L, As, hrd1, hdone, hP, hch, hAs, hw⟩
  dsimp only at hrd1 hdone hP hch hAs hw ⊢
  step with reader_at_spec rd1 q hrd1
  have hn := chunksOf_length S hS out.val
  have hol : out.length = out.val.length := rfl
  set n := out.val.length / S.val
  have hdone' : done.val ≤ n := by simpa [Slice.length, hn] using hdone
  have hch1 : ch1.val.length = n := by
    have := congrArg List.length hch
    simp [hAs, hn, Slice.length] at this hdone; omega
  have hnS : n * S.val ≤ out.val.length := Nat.div_mul_le_self _ _
  have hlen : (List.flatMap (fun x => x.val) ch1.val ++ (Slice.from (List.drop (out.val.length / S.val * S.val) out.val)
      (by have := out.property; simp; omega)).val).length = out.val.length := by
    have hnd : out.val.length / S.val * S.val = n * S.val := rfl
    simp only [List.length_append, flatMap_length, hch1, hnd]; simp; omega
  have hmax := out.property
  have hdS : done.val * S.val ≤ n * S.val := Nat.mul_le_mul_right _ hdone'
  rw [dif_pos (by rw [hlen]; exact hmax)]
  step
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
  set O1 := (Slice.from (List.flatMap (fun x => x.val) ch1.val ++ (Slice.from (List.drop (out.val.length / S.val *
      S.val) out.val) (by have := out.property; simp; omega)).val) (by rw [hlen]; exact hmax) :
      Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) with hO1
  have hO1l : O1.val.length = out.val.length := by rw [hO1, Slice.from_val]; simpa only [Slice.from_val] using hlen
  have hi2 : i2.val = done.val * S.val := i2_post
  rw [if_pos (by simp only [Slice.length]; rw [hO1l, hi2]; omega), bind_ok]
  have hq : q ≤ a0 := hP.2.1
  have hP' : Pos full B F lo a0 (t + S.val * done.val) r.val (L0 ++ L) := by rw [q_post]; exact hP
  apply WP.spec_bind (finish_spec self full B ht { frame := b.frame, start := b.start, «at» := r }
    ⟨h64, show r.val ≤ 8 * b.frame.length by rw [q_post]; omega, hm⟩ a0 (t + S.val * done.val) (L0 ++ L)
    ha0 hP' (O1.drop i2))
  rintro ⟨res, s1⟩ hfin
  dsimp only at hfin ⊢
  show (ok _ : Result _) ⦃ _ ⦄
  simp only [WP.spec_ok]
  have hdl : (O1.drop i2).length = out.val.length - done.val * S.val := by
    simp only [Slice.length, Slice.drop, Slice.from_val, List.length_drop]; rw [hO1l, hi2]
  have hcount : t + S.val * done.val + (O1.drop i2).length = t + out.length := by
    rw [hdl, hol, Nat.mul_comm]; omega
  rw [hcount] at hfin
  revert hfin
  cases e : frameFrom full B F lo (t + out.length) a0 with
  | none => intro h; exact h
  | some p =>
    obtain ⟨L', q'⟩ := p
    intro hfin
    dsimp only at hfin ⊢
    split
    · rename_i hq'
      rw [if_pos hq'] at hfin
      obtain ⟨hres, hwr⟩ := hfin
      refine ⟨hres, ?_⟩
      have hL' := frameFrom_length full B F lo _ _ _ _ e
      have hP0l := hP0.1
      have hs1 : s1.val.length = O1.val.length - i2.val := by
        have := congrArg List.length hwr
        simp only [List.length_append, List.length_map, written_length, hL', hP.1] at this
        rw [hO1l, hi2]; omega
      rw [Slice.from_val, setSlice_full _ _ _ hs1]
      have htake : O1.val.take i2.val = List.flatMap (fun x => x.val) As := by
        rw [hO1, Slice.from_val, hch, List.flatMap_append, List.append_assoc, hi2]
        rw [List.take_left' (by rw [flatMap_length, hAs])]
      rw [htake, written_append, hw, ← List.append_assoc, ← List.map_append]
      exact hwr
    · rename_i hq'
      rw [if_neg hq'] at hfin
      exact hfin

/-- `Huffman::decode` from a reader where the decoding from `a0` stood after `t` symbols `L0`. -/
theorem decode_pos_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (b : Bits) (hb : InFrame b) (a0 t : Nat) (L0 : List Nat) (ha0 : b.start.val ≤ a0)
    (ha8 : a0 ≤ 8 * b.frame.length) (hP0 : Pos full B (spec.le (nats b.frame.val)) b.start.val a0 t b.at.val L0)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode self b out ⦃ r =>
      match frameFrom full B (spec.le (nats b.frame.val)) b.start.val (t + out.length) a0 with
      | none => r.1 = .Err (Error.Invalid PAST_START)
      | some (L', q) => if q = b.start.val then r.1 = .Ok () ∧ L0.map some ++ written r.2.val = L'.map some
        else r.1 = .Err (Error.Invalid BITS_LEFT) ⦄ := by
  have hlong : self.longest.val = B := ht.1
  have hB := ht.2.1.2.1
  unfold Huffman.decode
  split
  · rename_i h
    have : self.longest.val ≤ 8 := by scalar_tac
    exact decode_by_pos_spec self full B ht 7#usize (by decide) (by simp; omega) b hb a0 t L0 ha0 ha8 hP0 out
  · rename_i h
    have : 8 < self.longest.val := by scalar_tac
    split
    · exact decode_by_pos_spec self full B ht 6#usize (by decide) (by simp; omega) b hb a0 t L0 ha0 ha8 hP0 out
    · exact decode_by_pos_spec self full B ht 5#usize (by decide) (by simp; omega) b hb a0 t L0 ha0 ha8 hP0 out

end zstd_decoder
