/-
`Huffman::decode_by`'s fast path: a `Reader` loads eight frame bytes at a time below its
position, marked past the low end, and the chunk loop decodes `S` symbols from each load before
`finish` decodes the rest.
-/
module
public import ZstdDecoder.Proofs.Finish
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- `2^usize::BITS`. -/
abbrev W : Nat := 2 ^ UScalarTy.Usize.numBits

theorem w_ge : 2 ^ 32 ≤ W := usize_bits_ge32

theorem usize_lt_w (x : Std.Usize) : x.val < W := x.hBounds

theorem w_eq_max : W = Usize.max + 1 := by
  have := usize_size_max; simp only [UScalar.size_def] at this; exact this.1

/-- A reader at frame bit `q`: its window of eight bytes ends at byte `pos + 8`, counted modulo
`2^usize::BITS`, and its shift aligns `q` to that byte. -/
def RdOk (rd : Reader) (q : Nat) : Prop :=
  rd.shift.val ≤ 7 ∧ (rd.pos.val + 8) % W * 8 = q + rd.shift.val ∧ q < W

theorem neg_mod8 (x : Std.Usize) : ((⟨-x.bv⟩ : Std.Usize).val) % 8 = align x.val := by
  by_cases h : x.val = 0
  · have : x.bv = 0 := BitVec.eq_of_toNat_eq (by rw [show x.bv.toNat = x.val from rfl, h]; rfl)
    simp [UScalar.val, this, align]
  · exact wrapping_neg_mod8 x (by omega)

theorem wsub8 (x : Std.Usize) :
    ((core.num.Usize.wrapping_sub x 8#usize).val + 8) % W = x.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have hxw := usize_lt_w x
  have hw := w_ge
  have hs : UScalar.size .Usize = W := by simp [UScalar.size_def]
  rw [hs, show (8#usize : Std.Usize).val = 8 from rfl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show x.val + (W - 8) + 8 = x.val + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hxw]

theorem low_cast_small (s : Std.Usize) (h : s.val < 8) :
    low (UScalar.cast .U64 s) ⦃ v => v.val = s.val ⦄ := by
  apply WP.spec_mono (low_val _)
  intro v hv
  rw [hv, UScalar.cast_val_eq]
  simp only [UScalarTy.U64_numBits_eq]
  omega

theorem reader_new_spec (a : Std.Usize) (h : a.val + 7 ≤ Usize.max) :
    Reader.new a ⦃ rd => RdOk rd a.val ⦄ := by
  unfold Reader.new
  have hw := w_eq_max
  simp only [core.num.Usize.wrapping_neg, bind_ok, lift]
  step*
  have hs : shift.val = align a.val := by rw [shift_post, neg_mod8]
  have hal : align a.val ≤ 7 := by simp only [align]; omega
  step with low_cast_small shift (by omega)
  simp only [WP.spec_ok, RdOk]
  refine ⟨by omega, ?_, by have := usize_lt_w a; omega⟩
  rw [wsub8 i2, i2_post, i1_post, hs, i5_post, hs]
  have : (a.val + align a.val) % 8 = 0 := by simp only [align]; omega
  omega

theorem reader_at_spec (rd : Reader) (q : Nat) (h : RdOk rd q) : Reader.at rd ⦃ v => v.val = q ⦄ := by
  obtain ⟨hs, hp, hq⟩ := h
  unfold Reader.at
  have hw := w_ge
  have hsz : UScalar.size .Usize = W := by simp [UScalar.size_def]
  have hpw := usize_lt_w rd.pos
  simp only [lift, bind_ok]
  have hcs : (UScalar.cast .Usize rd.shift).val = rd.shift.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show rd.shift.val < W by omega)
  step*
  simp only [core.num.Usize.wrapping_add_val_eq, core.num.Usize.wrapping_mul_val_eq, hsz,
    i2_post, hcs, show (8#usize : Std.Usize).val = 8 from rfl]
  rw [Nat.mod_add_mod]
  -- `pos + 8` wraps at most once.
  by_cases hwr : rd.pos.val + 8 < W
  · rw [Nat.mod_eq_of_lt hwr] at hp
    rw [show rd.pos.val * 8 + (64 - rd.shift.val) = q by omega, Nat.mod_eq_of_lt hq]
  · rw [show (rd.pos.val + 8) % W = rd.pos.val + 8 - W by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hp
    rw [show rd.pos.val * 8 + (64 - rd.shift.val) = q + W * 8 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hq]

theorem shl_top (Y k : Nat) (hk : k ≤ 7) : (Y * 2 ^ k % 2 ^ 64) / 2 ^ (k + 1) = Y / 2 % 2 ^ (63 - k) := by
  rw [show (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity),
    show (2 : Nat) ^ (64 - k) = 2 * 2 ^ (63 - k) by rw [← Nat.pow_succ']; congr 1; omega,
    Nat.mod_mul_right_div_self]

theorem shl_marker (Y k : Nat) (hk : k ≤ 7) (hY : Y % 2 = 1) : (Y * 2 ^ k % 2 ^ 64) % 2 ^ (k + 1) = 2 ^ k := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.pow_succ, Nat.mul_comm (2 ^ k) 2,
    Nat.mul_mod_mul_right, hY, Nat.one_mul]

/-- `Reader::load`: with eight bytes ending at the window, the register holds the 63 frame bits
below `q + shift` over a marker at bit `shift`; with fewer it stops. -/
theorem reader_load_spec (rd : Reader) (frame : Slice Std.U8) (q : Nat) (h : RdOk rd q) :
    Reader.load rd frame ⦃ o => match o with
      | none => True
      | some R => R.val % 2 ^ (rd.shift.val + 1) = 2 ^ rd.shift.val ∧
          Reg (spec.le (nats frame.val)) q (63 - rd.shift.val) R.val ∧ rd.pos.val + 8 ≤ frame.length ⦄ := by
  obtain ⟨hs, hp, hq⟩ := h
  unfold Reader.load
  have hfl : frame.length = frame.val.length := rfl
  simp only [lift, bind_ok]
  have hcs := Usize.checked_sub_bv_spec (Slice.len frame) 8#usize
  revert hcs
  cases Usize.checked_sub (Slice.len frame) 8#usize with
  | none =>
    intro _
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
  | some v =>
    intro hcs
    obtain ⟨h8, hv, -⟩ := hcs
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    split
    · simp only [WP.spec_ok]
    · rename_i hle
      have hle' : rd.pos.val ≤ v.val := by scalar_tac
      simp only [Slice.len_val] at hv h8
      have hpw := usize_lt_w rd.pos
      have h8v : (8#usize : Std.Usize).val = 8 := rfl
      rw [h8v] at hv h8
      have hnw : rd.pos.val + 8 < W := by have := frame.property; have := w_eq_max; omega
      rw [Nat.mod_eq_of_lt hnw] at hp
      step
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
      rw [if_pos ⟨by scalar_tac, by omega⟩, bind_ok, core.slice.Slice.first_chunk,
        dif_pos (by simp [List.slice, h8v]; omega)]
      simp only [bind_ok, core.option.Option.expect, Result.ofOption]
      have hX := from_le_bytes_val (Array.make 8#usize (List.take 8
        (Slice.from (List.slice rd.pos.val i1.val frame.val) (by simp [List.slice]; scalar_tac)).val)
        (by simp [List.slice, h8v]; omega))
      have hv8 : (Array.make 8#usize (List.take 8
          (Slice.from (List.slice rd.pos.val i1.val frame.val) (by simp [List.slice]; scalar_tac)).val)
          (by simp [List.slice, h8v]; omega)).val = (frame.val.drop rd.pos.val).take 8 := by
        simp [Array.make, List.slice, i1_post]
      rw [hv8, le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul] at hX
      step with U64.ShiftLeft_spec _ rd.shift (by scalar_tac)
      rw [i4_post, UScalar.val_or, hX, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
      set X := spec.le (nats frame.val) / 2 ^ (8 * rd.pos.val) % 2 ^ (8 * 8)
      have hY := or_one_mod X
      refine ⟨shl_marker _ _ hs hY, ⟨by omega, by omega, ?_⟩, by omega⟩
      rw [show 64 - (63 - rd.shift.val) = rd.shift.val + 1 by omega, shl_top _ _ hs,
        show (1#u64 : Std.U64).val = 1 from rfl, ← Nat.pow_one 2, or_one_div _ 1 (by norm_num), Nat.pow_one,
        show q - (63 - rd.shift.val) = 8 * rd.pos.val + 1 by omega]
      simp only [X, show 8 * 8 = 64 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      rw [show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
        (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, ← Nat.pow_succ]

theorem wrap_down (p i W : Nat) (hp : p < W) (hi : i ≤ (p + 8) % W) (hW : 16 ≤ W) :
    ((p + (W - i)) % W + 8) % W = (p + 8) % W - i := by
  rw [Nat.mod_add_mod]
  by_cases h : p + 8 < W
  · rw [Nat.mod_eq_of_lt h] at hi ⊢
    rw [show p + (W - i) + 8 = (p + 8 - i) + W * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · have e : (p + 8) % W = p + 8 - W := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at hi ⊢
    rw [show p + (W - i) + 8 = (p + 8 - W - i) + W * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

/-- `Reader::advance`: the register's marker sits `c` bits above the shift, so the reader moves
down `c` bits. -/
theorem reader_advance_spec (rd : Reader) (q c : Nat) (h : RdOk rd q) (R : Std.U64)
    (hR : R.val % 2 ^ (rd.shift.val + c + 1) = 2 ^ (rd.shift.val + c)) (hc : rd.shift.val + c < 64)
    (hcq : c ≤ q) :
    Reader.advance rd R ⦃ rd' => RdOk rd' (q - c) ⦄ := by
  obtain ⟨hs, hp, hq⟩ := h
  unfold Reader.advance
  have hw := w_ge
  have hsz : UScalar.size .Usize = W := by simp [UScalar.size_def]
  step with tz_spec R (rd.shift.val + c) hc hR
  simp only [lift, bind_ok]
  step*
  simp only [RdOk]
  have hcs : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show i.val < W by omega)
  refine ⟨by omega, ?_, by omega⟩
  rw [core.num.Usize.wrapping_sub_val_eq, hsz, hcs, i_post, i3_post, read_post]
  have hpw := usize_lt_w rd.pos
  set P := (rd.pos.val + 8) % W
  set r := rd.shift.val + c
  have hPW : P < W := Nat.mod_lt _ (by omega)
  have hle : r / 8 ≤ P := by omega
  have hmod : ((rd.pos.val + (W - r / 8)) % W + 8) % W = P - r / 8 := wrap_down _ _ _ hpw hle (by omega)
  rw [hmod]
  omega

/-- `decode_by`'s inner loop: `S` symbols into chunk `k` from one register whose marker sits at
bit `k0` under `m0` valid bits. -/
theorem decode_chunk_spec (self : Huffman) (full : List Nat) (B F lo a0 : Nat) (ht : Table self full B)
    (S : Std.Usize) (chunks : Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)) (k : Std.Usize)
    (hk : k.val < chunks.length) (k0 m0 : Nat) (hSB : S.val * B ≤ m0) (hkm : k0 + m0 ≤ 63)
    (R0 : Std.U64) (hrun : Run full B F lo a0 k0 m0 0 0 R0.val []) :
    Huffman.decode_by_loop0_loop0 self.entries self.pairs self.paired self.longest self.lengths chunks k R0
      0#usize ⦃ r => ∃ c l A,
      Run full B F lo a0 k0 m0 S.val c r.2.val l ∧ r.1.val = chunks.val.set k.val A ∧
      written A.val = l.map some ⦄ := by
  unfold Huffman.decode_by_loop0_loop0
  let T := Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)
  refine loop_run _ (fun x : T × Std.U64 × Std.Usize => S.val - x.2.2.val)
    (fun x => x.2.2.val ≤ S.val ∧ ∃ c l A, Run full B F lo a0 k0 m0 x.2.2.val c x.2.1.val l ∧
      x.1.val = chunks.val.set k.val A ∧
      written A.val = l.map some ++ written ((chunks.val[k.val]).val.drop x.2.2.val))
    (fun _ (r : T × Std.U64) => ∃ c l A, Run full B F lo a0 k0 m0 S.val c r.2.val l ∧
      r.1.val = chunks.val.set k.val A ∧ written A.val = l.map some)
    ?_ (chunks, R0, 0#usize) ⟨by simp, 0, [], chunks.val[k.val], hrun, by simp, by simp⟩
  rintro ⟨cur, R, i⟩ ⟨hi, c, l, A, hrn, hcur, hw⟩
  dsimp only at hi hrn hcur hw ⊢
  unfold Huffman.decode_by_loop0_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < S.val := by scalar_tac
    step with symbol_spec self full B ht R
    simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
    have hkc : k.val < cur.length := by
      simp only [Slice.length] at hk ⊢; rw [hcur]; simpa using hk
    step
    have hak : a2 = A := by
      rw [a2_post]; simp only [hcur]; simp [List.getElem_set_self]
    step
    step*
    simp only [Steps]
    refine ⟨⟨by omega, c + n, l ++ [i2.val], a3, ?_, ?_, ?_⟩, by omega, fun _ h => h⟩
    · rw [i3_post, i2_post1]
      exact run_step full B F lo a0 k0 m0 i.val c R.val _ n l hrn (by nlinarith) hkm i2_post n_post1
    · rw [index_mut_back_post, Slice.set_val_eq, hcur, List.set_set]
    · rw [a3_post, Array.set_val_eq, i3_post, hak]
      exact written_set l (chunks.val[k.val]).val i.val i2 A.val hrn.1 (by simp; omega) hw
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hi' : i.val = S.val := by scalar_tac
    refine ⟨c, l, A, hi' ▸ hrn, hcur, ?_⟩
    rw [hw, hi']
    simp

/-- `decode_by`'s outer loop: while a whole load fits below the end of the frame, `S` symbols per
load; it stops at the last chunk or the first load that does not fit. -/
theorem decode_loop_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8) (lo a0 : Nat) (hlo : 0 < lo)
    (rd : Reader) (hrd : RdOk rd a0)
    (chunks : Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)) :
    Huffman.decode_by_loop0 self.entries self.pairs self.paired self.longest self.lengths frame rd chunks
      0#usize ⦃ r => ∃ q L As, RdOk r.1 q ∧ r.2.2.val ≤ chunks.length ∧
        Pos full B (spec.le (nats frame.val)) lo a0 (S.val * r.2.2.val) q L ∧
        r.2.1.val = As ++ chunks.val.drop r.2.2.val ∧ As.length = r.2.2.val ∧
        written (As.flatMap (·.val)) = L.map some ⦄ := by
  have hc := ht.2.1
  set F := spec.le (nats frame.val)
  unfold Huffman.decode_by_loop0
  let C := Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) S)
  refine loop_run _ (fun x : Reader × C × Std.Usize => chunks.length - x.2.2.val)
    (fun x => x.2.2.val ≤ chunks.length ∧ ∃ q L As, RdOk x.1 q ∧
      Pos full B F lo a0 (S.val * x.2.2.val) q L ∧
      x.2.1.val = As ++ chunks.val.drop x.2.2.val ∧ As.length = x.2.2.val ∧
      written (As.flatMap (·.val)) = L.map some)
    (fun _ (r : Reader × C × Std.Usize) => ∃ q L As, RdOk r.1 q ∧ r.2.2.val ≤ chunks.length ∧
      Pos full B F lo a0 (S.val * r.2.2.val) q L ∧
      r.2.1.val = As ++ chunks.val.drop r.2.2.val ∧ As.length = r.2.2.val ∧
      written (As.flatMap (·.val)) = L.map some)
    ?_ (rd, chunks, 0#usize)
    ⟨by simp, a0, [], [], hrd, by simpa using pos_zero full B F lo a0, by simp, rfl, by simp⟩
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
      · rw [done2_post, show S.val * (k.val + 1) = S.val * k.val + S.val by ring]
        exact pos_run full B F lo a0 _ _ _ _ _ c _ L l hc hlo hP hrun
      · rw [done2_post, chunks1_post1, hcur, List.set_append_right _ _ (by omega), hAs, Nat.sub_self]
        rw [set_zero_drop _ _ _ (by omega)]
        simp
      · rw [List.flatMap_append, written_append, hw]
        simp [chunks1_post2]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    exact ⟨q, L, As, hr0, hk, hP, hcur, hAs, hw⟩

theorem frameFrom_length (full : List Nat) (B F lo : Nat) (t : Nat) : ∀ q0 L q,
    frameFrom full B F lo t q0 = some (L, q) → L.length = t := by
  induction t with
  | zero => intro q0 L q e; simp only [frameFrom, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; rfl
  | succ t ih =>
    intro q0 L q e
    simp only [frameFrom] at e
    split at e
    · split at e
      · rename_i s n _ hfit
        cases hr : frameFrom full B F lo t (q0 - n) with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
          rw [← e.1, List.length_cons, ih (q0 - n) r.1 r.2 (by rw [hr])]
      · cases e
    · cases e

theorem flatMap_length {α : Type _} {S : Std.Usize} (l : List (Std.Array α S)) :
    (l.flatMap (·.val)).length = l.length * S.val := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, a.property]; ring

theorem written_length (l : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) : (written l).length = l.length := by
  simp [written]

theorem setSlice_full {α : Type _} (s s' : List α) (i : Nat) (h : s'.length = s.length - i) :
    s.setSlice! i s' = s.take i ++ s' := by
  unfold List.setSlice!
  simp only
  rw [h, Nat.min_self, List.take_of_length_le (l := s') (by omega), List.drop_of_length_le (l := s) (by omega),
    List.append_nil]

/-- `Huffman::decode_by`: the fast path and `finish` together decode `out.len()` symbols from the
reader's position, and the verdict is the frame decoding's. -/
theorem decode_by_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (b : Bits) (hb : InFrame b)
    (ha : b.start.val ≤ b.at.val) (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode_by S self b out ⦃ r =>
      match frameFrom full B (spec.le (nats b.frame.val)) b.start.val out.length b.at.val with
      | none => r.1 = .Err (Error.Invalid PAST_START)
      | some (L', q) => if q = b.start.val then r.1 = .Ok () ∧ written r.2.val = L'.map some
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
  apply WP.spec_bind (decode_loop_spec self full B ht S hSB b.frame lo b.at.val (by omega) reader reader_post _)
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
  have hq : q ≤ b.at.val := hP.2.1
  have hP' : Pos full B F lo b.at.val (S.val * done.val) r.val L := by rw [q_post]; exact hP
  apply WP.spec_bind (finish_spec self full B ht { frame := b.frame, start := b.start, «at» := r }
    ⟨h64, show r.val ≤ 8 * b.frame.length by omega, hm⟩ b.at.val (S.val * done.val) L ha hP' (O1.drop i2))
  rintro ⟨res, s1⟩ hfin
  dsimp only at hfin ⊢
  show (ok _ : Result _) ⦃ _ ⦄
  simp only [WP.spec_ok]
  have hdl : (O1.drop i2).length = out.val.length - done.val * S.val := by
    simp only [Slice.length, Slice.drop, Slice.from_val, List.length_drop]; rw [hO1l, hi2]
  have hcount : S.val * done.val + (O1.drop i2).length = out.length := by
    rw [hdl, hol, Nat.mul_comm]; omega
  rw [hcount] at hfin
  revert hfin
  cases e : frameFrom full B F lo out.length b.at.val with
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
      have hs1 : s1.val.length = O1.val.length - i2.val := by
        have := congrArg List.length hwr
        simp only [List.length_append, List.length_map, written_length, hL', hP.1] at this
        rw [hO1l, hi2]; omega
      rw [Slice.from_val, setSlice_full _ _ _ hs1]
      have htake : O1.val.take i2.val = List.flatMap (fun x => x.val) As := by
        rw [hO1, Slice.from_val, hch, List.flatMap_append, List.append_assoc, hi2]
        rw [List.take_left' (by rw [flatMap_length, hAs])]
      rw [htake, written_append, hw]
      exact hwr
    · rename_i hq'
      rw [if_neg hq'] at hfin
      exact hfin

end zstd_decoder
