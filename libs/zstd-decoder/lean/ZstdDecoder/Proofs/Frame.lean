/-
A frame against RFC 8878 section 3.1.1: `decode_frame` (`decode_frame_spec`) and the public
entry points `decode`, `decode_up_to`, `Decoder::decode` and `Decoder::decode_up_to`, whose
results are the RFC's `decodeFrame` (`ExactPost`, `UpToPost`). None of them panics.
-/
module
public import ZstdDecoder.Proofs.Blocks
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder
open spec

theorem holds_take_all (spare : List MU) (S : List Nat) (h : Holds spare S) :
    (spare.take S.length).all Option.isSome = true ∧ nats ((spare.take S.length).map (·.getD 0#u8)) = S := by
  obtain ⟨hl, hs⟩ := h
  constructor
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi
    have := hs i (by omega)
    rw [getElem!_pos _ i (by omega)] at this
    rw [List.getElem_take]
    cases h' : spare[i] with
    | none => rw [h'] at this; cases this
    | some _ => rfl
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    have := hs i h2
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i h2] at this
    simp only [nats, List.getElem_map, List.getElem_take]
    cases h' : spare[i] with
    | none => rw [h'] at this; cases this
    | some x => rw [h'] at this; simp at this; simp [this]

/-- `Blocks::finish`: the output is the bytes written, and a frame that must fill its room
(a declared Frame_Content_Size, or `decode`'s exact length) and does not is refused. -/
theorem blocks_finish_spec (self : Blocks) (S : List Nat) (hb : BlocksOk self S) (exact : Bool) :
    Blocks.finish self exact ⦃ r => if exact = true ∧ S.length < self.len.val then ∀ v, r ≠ .Ok v
      else ∃ v, r = .Ok v ∧ nats v.val = S ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hsp : self.out.spare.length = self.out.spare.val.length := rfl
  have hT := holds_take_all _ _ hH
  rw [← hat] at hT
  have hhold : output.Out.hold self.out self.at = ok (alloc.vec.Vec.from
      ((self.out.spare.val.take self.at.val).map (·.getD 0#u8)) (by
        have := self.out.spare.property; simp only [List.length_map, List.length_take]; omega)) := by
    unfold output.Out.hold
    rw [if_pos (by omega), if_pos hT.1]
  have hv : nats (alloc.vec.Vec.from ((self.out.spare.val.take self.at.val).map (·.getD 0#u8)) (by
        have := self.out.spare.property; simp only [List.length_map, List.length_take]; omega)).val = S := by
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
    exact hT.2
  unfold Blocks.finish
  have h1 : ((¬exact) || ((self.at < self.len) || (self.at <= self.len))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; right; right; scalar_tac
  have h2 : (exact || (self.at <= self.len)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; right; scalar_tac
  simp only [massert, h1, h2, if_true, bind_ok]
  cases exact with
  | true =>
    simp only [if_true]
    by_cases hlt : self.at.val < self.len.val
    · rw [if_pos (by scalar_tac)]
      step*
    · rw [if_neg (by scalar_tac), hhold, bind_ok, WP.spec_ok, if_neg (by omega)]
      exact ⟨_, rfl, hv⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [hhold, bind_ok, WP.spec_ok, if_neg (by simp)]
    exact ⟨_, rfl, hv⟩

/-- Output room for `n` bytes and the copies' slack that the allocator grants. -/
def RoomOk (n : Nat) : Prop := n + 2 * wild.SLACK < wild.apart ∧ output.grants (n + 2 * wild.SLACK) = true

theorem apart_le_isize : wild.apart ≤ Isize.max := by
  simp only [wild.apart, Usize.max_def, Isize.max_def, Usize.numBits, Isize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem block_max_spec : BLOCK_MAX ⦃ k => k.val = wild.BLOCK_MAX ⦄ := by
  unfold BLOCK_MAX
  have : ((10#i32 : Std.I32).val : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨k, hk, _⟩
  rw [hk]
  simp only [Usize.size, Usize.numBits, Nat.shiftLeft_eq, wild.BLOCK_MAX]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- `Blocks::new`: a frame's state before its first block, with output room for `len` bytes, or
`NoMemory` when that room cannot be allocated. -/
theorem blocks_new_spec (frame : Slice Std.U8) (len : Std.Usize) (header : Header) :
    Blocks.new frame len header ⦃ r => match r with
      | .Ok b => BlocksOk b [] ∧ (∀ scratch, StateOk b scratch frameStart) ∧ b.input = frame ∧ b.len = len ∧
          b.block_max.val = min header.window.val wild.BLOCK_MAX ∧ RoomOk len.val
      | .Err e => e = Error.NoMemory ∧ ¬ RoomOk len.val ⦄ := by
  have hS : wild.SLACK = 64 := rfl
  have hA := apart_le_isize
  have hA2 : 2 * wild.apart ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.apart := by
    obtain ⟨h1, h2⟩ := usize_size_max
    simp only [wild.apart]; omega
  unfold Blocks.new
  step with slack_spec as ⟨k, hk⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hc := Usize.checked_add_bv_spec len i1
  revert hc
  cases Usize.checked_add len i1 with
  | none =>
    intro hc
    simp only [core.option.Option.ok_or, bind_ok]
    err_branch
    refine ⟨trivial, fun ⟨h, _⟩ => ?_⟩
    simp only at hc
    have := hc; scalar_tac
  | some val =>
    intro hc
    simp only at hc
    obtain ⟨hv0, hv, -⟩ := hc
    simp only [core.option.Option.ok_or, bind_ok, branch_ok_eq, wild.APART]
    have hval : val.val = len.val + 2 * wild.SLACK := by rw [hS]; scalar_tac
    have hAP : (⟨BitVec.ofNat UScalarTy.Usize.numBits (Usize.max / 2)⟩ : Std.Usize).val = wild.apart := by
      simp only [UScalar.val, BitVec.toNat_ofNat, wild.apart]
      apply Nat.mod_eq_of_lt
      have := usize_size_max
      simp only [UScalar.size_def] at this
      omega
    split
    · rename_i hge
      rw [WP.spec_ok]
      have : wild.apart ≤ val.val := by rw [← hAP]; exact hge
      refine ⟨rfl, fun ⟨h, _⟩ => ?_⟩
      omega
    rename_i hlt
    have hlt' : val.val < wild.apart := by rw [← hAP]; simpa using hlt
    unfold output.Out.new
    by_cases hgr : val.val ≤ Isize.max ∧ output.grants val.val = true
    swap
    · rw [if_neg hgr]
      simp only [bind_ok]
      err_branch
      refine ⟨trivial, fun ⟨h1, h2⟩ => hgr ⟨by have := hA; scalar_tac, by rw [hval]; exact h2⟩⟩
    rw [if_pos hgr]
    simp only [bind_ok, branch_ok_eq, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      core.num.tryFromUScalar]
    have hbm : ∀ (r : core.result.Result Std.Usize core.num.error.TryFromIntError) (i3 : Std.Usize),
        i3.val = wild.BLOCK_MAX →
        (r = .Ok (UScalar.cast .Usize header.window) ∧ header.window.val ≤ Usize.max) ∨
          (r = .Err () ∧ Usize.max < header.window.val) →
        core.result.Result.map_or Blocks.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize r i3 () ⦃
          m => m.val = min header.window.val wild.BLOCK_MAX ⦄ := by
      intro r i3 hi3 hr
      have hB : wild.BLOCK_MAX = 131072 := rfl
      rcases hr with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
      · simp only [core.result.Result.map_or, Blocks.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once]
        apply WP.spec_bind block_max_spec
        intro i4 hi4
        rw [WP.spec_ok]
        have hcv : (UScalar.cast .Usize header.window).val = header.window.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          have := usize_size_max
          simp only [UScalar.size_def] at this
          omega
        simp only [core.cmp.impls.OrdUsize.min]
        split <;> rename_i h
        · have : i4.val < (UScalar.cast .Usize header.window).val := h
          omega
        · have : ¬ i4.val < (UScalar.cast .Usize header.window).val := h
          omega
      · simp only [core.result.Result.map_or]
        rw [WP.spec_ok, hi3]
        have := usize_size_max
        simp only [UScalar.size_def] at this
        omega
    have hmx : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max_def, Usize.numBits]
    have hw2 : ∃ r, (if header.window.val ≤ UScalar.max .Usize then ok (core.result.Result.Ok (UScalar.cast .Usize header.window))
        else ok (core.result.Result.Err ()) : Result (core.result.Result Std.Usize core.num.error.TryFromIntError)) = ok r ∧
        ((r = .Ok (UScalar.cast .Usize header.window) ∧ header.window.val ≤ Usize.max) ∨
          (r = .Err () ∧ Usize.max < header.window.val)) := by
      rw [hmx]
      by_cases hw : header.window.val ≤ Usize.max
      · exact ⟨_, if_pos hw, Or.inl ⟨rfl, hw⟩⟩
      · exact ⟨_, if_neg hw, Or.inr ⟨rfl, by omega⟩⟩
    obtain ⟨r, hr, hrr⟩ := hw2
    rw [hr, bind_ok]
    apply WP.spec_bind block_max_spec
    intro i3 hi3
    apply WP.spec_bind (hbm r i3 hi3 hrr)
    intro m hm
    rw [WP.spec_ok]
    have hsl : (List.replicate (min (val.val + output.extra val.val) Isize.max.toNat) (none : MU)).length ≥ val.val := by
      simp only [List.length_replicate]
      have : val.val ≤ Isize.max.toNat := by have := hgr.1; omega
      omega
    have hsl' : (Slice.from (List.replicate (min (val.val + output.extra val.val) Isize.max.toNat) (none : MU))
        (output.room_le val.val)).length ≥ val.val := by
      simpa [Slice.length] using hsl
    have hlv : len.val + 2 * wild.SLACK < wild.apart := by omega
    refine ⟨⟨⟨by simp, by simp⟩, by simp, by simp, ?_, ?_, ?_, by simp [Nonzero, Array.make]⟩,
      fun scratch => ⟨⟨by simp [frameStart], by simp [frameStart]⟩, by simp [frameStart], by simp [triple, frameStart, Array.make],
        by simp [Nonzero, Array.make], by simp [TablesOk, PrevE, frameStart, Array.repeat], by simp [HuffOk, frameStart]⟩,
      rfl, rfl, hm, hlv, by rw [← hval]; exact hgr.2⟩
    · show len.val + 2 * wild.SLACK ≤ (Slice.from _ (output.room_le val.val)).length; omega
    · exact hlv
    · show m.val ≤ _; rw [hm]; exact Nat.min_le_right _ _

/-- `Header::check`: a declared Frame_Content_Size must be `len`, and the window at most `limit`. -/
theorem header_check_spec (h : Header) (len : Std.Usize) (limit : Std.U64) :
    Header.check h len limit ⦃ r => if (h.content = none ∨ h.content.map (·.val) = some len.val) ∧
        h.window.val ≤ limit.val then r = .Ok () else ∃ e, r = .Err e ⦄ := by
  have hu := usize_max_lt64
  unfold Header.check
  cases hc : h.content with
  | none =>
    simp only [true_or, true_and]
    split <;> rename_i hw
    · rw [WP.spec_ok, if_neg (by scalar_tac)]; exact ⟨_, rfl⟩
    · rw [WP.spec_ok, if_pos (by scalar_tac)]
  | some c =>
    simp only [lift, bind_ok, reduceCtorEq, false_or, Option.map_some, Option.some.injEq]
    have hcv : (UScalar.cast .U64 len).val = len.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have := len.hBounds; simp only [UScalarTy.numBits]; scalar_tac
    split <;> rename_i h1
    · rw [WP.spec_ok, if_neg (by intro ⟨h2, _⟩; have : (UScalar.cast .U64 len).val < c.val := h1; omega)]
      exact ⟨_, rfl⟩
    split <;> rename_i h2
    · rw [WP.spec_ok, if_neg (by intro ⟨h3, _⟩; have : c.val < (UScalar.cast .U64 len).val := h2; omega)]
      exact ⟨_, rfl⟩
    have e : c.val = len.val := by
      have : ¬ (UScalar.cast .U64 len).val < c.val := h1
      have : ¬ c.val < (UScalar.cast .U64 len).val := h2
      omega
    split <;> rename_i hw
    · rw [WP.spec_ok, if_neg (by scalar_tac)]; exact ⟨_, rfl⟩
    · rw [WP.spec_ok, if_pos ⟨e, by scalar_tac⟩]

/-- `Header::room` for `decode`: the room is `len`, exactly. -/
theorem header_room_exact (h : Header) (len : Std.Usize) (limit : Std.U64) :
    Header.room h (.Exact len) limit ⦃ r => if (h.content = none ∨ h.content.map (·.val) = some len.val) ∧
        h.window.val ≤ limit.val then r = .Ok (len, true) else ∃ e, r = .Err e ⦄ := by
  unfold Header.room
  apply WP.spec_bind (header_check_spec h len limit)
  intro r hr
  split_ifs at hr ⊢
  · subst hr
    simp [core.result.Result.map, Header.room.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePairUsizeBool.call_once]
  · obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.map]

/-- `Header::room` for `decode_up_to`: the room is the declared Frame_Content_Size, exactly,
when it is at most `len_max`, and `len_max` otherwise. -/
theorem header_room_up_to (h : Header) (len_max : Std.Usize) (limit : Std.U64) :
    Header.room h (.UpTo len_max) limit ⦃ r => match h.content with
      | none => if h.window.val ≤ limit.val then r = .Ok (len_max, false) else ∃ e, r = .Err e
      | some c => if c.val ≤ len_max.val ∧ h.window.val ≤ limit.val then
          ∃ cu : Std.Usize, cu.val = c.val ∧ r = .Ok (cu, true) else ∃ e, r = .Err e ⦄ := by
  unfold Header.room
  cases hc : h.content with
  | none =>
    simp only
    apply WP.spec_bind (header_check_spec h len_max limit)
    intro r hr
    rw [hc] at hr
    simp only [true_or, true_and] at hr
    split_ifs at hr ⊢
    · subst hr
      simp [core.result.Result.map, Header.room.closure_3.Insts.CoreOpsFunctionFnOnceTupleTuplePairUsizeBool.call_once]
    · obtain ⟨e, rfl⟩ := hr
      simp [core.result.Result.map]
  | some c =>
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
    have hmx : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max_def, Usize.numBits]
    rw [hmx]
    by_cases hcm : c.val ≤ Usize.max
    swap
    · rw [if_neg hcm]
      simp only [bind_ok, core.result.Result.ok, core.option.Option.filter, core.option.Option.ok_or, branch_err_eq,
        residual_err_eq]
      rw [WP.spec_ok, if_neg (by have := len_max.hBounds; scalar_tac)]
      exact ⟨_, rfl⟩
    rw [if_pos hcm]
    have hcv : (UScalar.cast .Usize c).val = c.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have := usize_size_max
      simp only [UScalar.size_def] at this
      omega
    simp only [bind_ok, core.result.Result.ok, core.option.Option.filter,
      Header.room.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once]
    by_cases hle : UScalar.cast .Usize c ≤ len_max
    · simp only [decide_eq_true hle, if_true, core.option.Option.ok_or, bind_ok, branch_ok_eq]
      apply WP.spec_bind (header_check_spec h _ limit)
      intro r hr
      rw [hc] at hr
      simp only [reduceCtorEq, false_or, Option.map_some, hcv, true_and] at hr
      have hle' : c.val ≤ len_max.val := by rw [← hcv]; exact hle
      split_ifs at hr with hw
      · subst hr
        simp only [core.result.Result.map,
          Header.room.closure_2.Insts.CoreOpsFunctionFnOnceTupleTuplePairUsizeBool.call_once, bind_ok, bind_tc_ok]
        rw [WP.spec_ok, if_pos ⟨hle', hw⟩]
        exact ⟨_, hcv, rfl⟩
      · obtain ⟨e, rfl⟩ := hr
        simp only [core.result.Result.map]
        rw [WP.spec_ok, if_neg (fun h' => hw h'.2)]
        exact ⟨_, rfl⟩
    · simp only [decide_eq_false hle, Bool.false_eq_true, if_false, core.option.Option.ok_or, bind_ok,
        branch_err_eq, residual_err_eq]
      have hnle : ¬ c.val ≤ len_max.val := by
        intro h'; apply hle; show (UScalar.cast .Usize c).val ≤ len_max.val; rw [hcv]; exact h'
      rw [WP.spec_ok, if_neg (fun h' => hnle h'.1)]
      exact ⟨_, rfl⟩

/-- The room `Header::room` gives a frame of Window_Size `w` and Frame_Content_Size `c`: `decode`'s
exact length, which a declared size must equal; `decode_up_to`'s limit, or the declared size when
it fits; none when the window passes `limit`. The room and whether the frame must fill it. -/
def roomOut (w : Nat) (c : Option Nat) (room : Room) (limit : Nat) : Option (Nat × Bool) :=
  match room with
  | .Exact len => if (c = none ∨ c = some len.val) ∧ w ≤ limit then some (len.val, true) else none
  | .UpTo m =>
    match c with
    | none => if w ≤ limit then some (m.val, false) else none
    | some c => if c ≤ m.val ∧ w ≤ limit then some (c, true) else none

theorem header_room_spec (h : Header) (room : Room) (limit : Std.U64) :
    Header.room h room limit ⦃ r => match roomOut h.window.val (h.content.map (·.val)) room limit.val with
      | none => ∃ e, r = .Err e
      | some (n, ex) => ∃ len : Std.Usize, len.val = n ∧ r = .Ok (len, ex) ⦄ := by
  cases room with
  | Exact len =>
    apply WP.spec_mono (header_room_exact h len limit)
    intro r hr
    simp only [roomOut, Option.map_eq_none_iff]
    by_cases hc : (h.content = none ∨ h.content.map (·.val) = some len.val) ∧ h.window.val ≤ limit.val
    · rw [if_pos hc] at hr; rw [if_pos hc]; exact ⟨len, rfl, hr⟩
    · rw [if_neg hc] at hr; rw [if_neg hc]; exact hr
  | UpTo m =>
    apply WP.spec_mono (header_room_up_to h m limit)
    intro r hr
    simp only [roomOut]
    cases hc : h.content with
    | none =>
      simp only [hc] at hr
      simp only [Option.map_none]
      by_cases hq : h.window.val ≤ limit.val
      · rw [if_pos hq] at hr; rw [if_pos hq]; exact ⟨m, rfl, hr⟩
      · rw [if_neg hq] at hr; rw [if_neg hq]; exact hr
    | some c =>
      simp only [hc] at hr
      simp only [Option.map_some]
      by_cases hq : c.val ≤ m.val ∧ h.window.val ≤ limit.val
      · rw [if_pos hq] at hr; rw [if_pos hq]; exact hr
      · rw [if_neg hq] at hr; rw [if_neg hq]; exact hr

theorem verdict_size (b : List Nat) (w : Nat) (c : Option Nat) (k : Bool) (n : Nat)
    (h : verdict b = .header w c k n) : 6 ≤ n ∧ n ≤ b.length := by
  unfold verdict at h
  cases hres : reserved (b.getD 4 0) <;> simp only [hres, Bool.false_eq_true, if_false, if_true] at h
  swap
  · split_ifs at h
  split_ifs at h <;> simp only [reduceCtorEq, Verdict.header.injEq] at h
  all_goals obtain ⟨-, -, -, rfl⟩ := h
  all_goals constructor
  all_goals first | omega | (simp only [windowDescriptorSize, contentSizeSize]; (repeat' split) <;> omega)

theorem blocks_out_le (bm room : Nat) : ∀ (fuel : Nat) (st st' : spec.Blocks) (bytes : List Nat) (u : Nat),
    blocks bm room fuel st bytes = some (st', u) → st'.out.length ≤ room := by
  intro fuel
  induction fuel with
  | zero => intro st st' bytes u h; simp [blocks] at h
  | succ f ih =>
    intro st st' bytes u h
    simp only [blocks] at h
    split at h
    · cases h
    rename_i st1 last used hs
    have h1 : st1.out.length ≤ room := by
      simp only [blockStep] at hs
      repeat' (first | (split at hs) | (split_ifs at hs))
      all_goals (try simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at hs)
      all_goals first
        | (obtain ⟨rfl, -, -⟩ := hs; simp only [List.length_append, List.length_take, List.length_replicate]; omega)
        | (obtain ⟨b, hb, he⟩ := hs; (try simp only [Prod.mk.injEq] at he); obtain ⟨rfl, -, -⟩ := he;
           exact compressedBlock_size _ _ _ _ _ hb)
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact h1
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a, b⟩, hb, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ih _ _ _ _ hb

/-- `Blocks::run`, the loop over the blocks. -/
theorem blocks_run_spec (self : Blocks) (bytes : Bytes) (scratch : Decoder) (st : spec.Blocks)
    (fuel : Nat) (hf : bytes.length < fuel) (hb : BlocksOk self st.out) (hst : StateOk self scratch st)
    (hin : ReaderIn self bytes) (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Blocks.run self bytes scratch ⦃ r =>
      BlocksRunPost self bytes (blocks self.block_max.val self.len.val fuel st (nats bytes.val)) r ⦄ := by
  unfold Blocks.run
  apply WP.spec_bind (blocks_run_loop_spec self bytes scratch st fuel hf hb hst hin hg)
  rintro ⟨r, self1, bytes1, scratch1⟩ h
  show (ok _) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact h

theorem usize_max_mod8 : Usize.max % 8 = 7 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max_def, Usize.numBits, h]

/-- What `decode_frame` returns, from the RFC's view of the frame: a frame past `usize::MAX / 8`
bytes is refused; otherwise the header (`verdict`), the room (`roomOut`), the allocation of that
room (`RoomOk`), the blocks (`blocks`) and the Content_Checksum's 4 bytes decide it. -/
def FramePost (frame : Slice Std.U8) (room : Room) (limit : Nat)
    (res : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error) : Prop :=
  if Usize.max / 8 < frame.length then ∃ e, res = .Err e else
  match verdict (nats frame.val) with
  | .header w c k n =>
    match roomOut w c room limit with
    | none => ∃ e, res = .Err e
    | some (len, exact) =>
      (¬ RoomOk len → res = .Err .NoMemory) ∧ (RoomOk len →
        match blocks (min w wild.BLOCK_MAX) len frame.length frameStart ((nats frame.val).drop n) with
        | none => ∃ e, res = .Err e
        | some (st, used) =>
          if frame.length < n + used + (if k then 4 else 0) ∨ (exact = true ∧ st.out.length < len) then
            ∃ e, res = .Err e
          else ∃ v rest, res = .Ok (v, rest) ∧ nats v.val = st.out ∧
            rest.val = frame.val.drop (n + used + (if k then 4 else 0)))
  | _ => ∃ e, res = .Err e

theorem usize_max_div8 : (core.num.Usize.MAX / 8#usize) ⦃ q => q.val = Usize.max / 8 ⦄ := by
  step as ⟨q, hq⟩
  rw [hq]

/-- `decode_frame` against `FramePost`: it never panics, from any `Decoder`. The allocator
premise covers the one infallible allocation, the literals buffer of at most 32 KiB. -/
theorem decode_frame_spec (scratch : Decoder) (frame : Slice Std.U8) (room : Room) (limit : Std.U64)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    decode_frame scratch frame room limit ⦃ r => FramePost frame room limit.val r.1 ⦄ := by
  unfold decode_frame
  simp only
  apply WP.spec_bind usize_max_div8
  intro i1 hi1
  unfold FramePost
  split
  · rename_i hbig
    rw [WP.spec_ok, if_pos (by have : i1.val < frame.length := hbig; omega)]
    exact ⟨_, rfl⟩
  rename_i hsmall
  have hsm : frame.length ≤ Usize.max / 8 := by have : ¬ i1.val < frame.length := hsmall; omega
  have hnb : ¬ (Usize.max / 8 < frame.length) := by omega
  try simp only [hnb, if_false]
  apply WP.spec_bind (read_spec frame)
  rintro ⟨r, bytes⟩ hag
  revert hag
  cases hv : verdict (nats frame.val) with
  | short => rintro rfl; err_branch; exact ⟨_, rfl⟩
  | notZstd => rintro rfl; err_branch; exact ⟨_, rfl⟩
  | reservedBit => rintro rfl; err_branch; exact ⟨_, rfl⟩
  | dictionary => rintro rfl; err_branch; exact ⟨_, rfl⟩
  | reservedContent => rintro rfl; err_branch; exact ⟨_, rfl⟩
  | header w c k n =>
  rintro ⟨h, rfl, hw, hc, hk, hrest⟩
  obtain ⟨hn6, hnl⟩ := verdict_size _ _ _ _ _ hv
  simp only [nats, List.length_map] at hnl
  show_branch
  simp only [branch_ok_eq, bind_ok]
  apply WP.spec_bind (header_room_spec h room limit)
  intro r1 hr1
  rw [hw, hc] at hr1
  revert hr1
  cases hro : roomOut w c room limit.val with
  | none => rintro ⟨e, rfl⟩; err_branch; exact ⟨_, rfl⟩
  | some x =>
  obtain ⟨len, exact⟩ := x
  rintro ⟨lenU, hlen, rfl⟩
  show_branch
  simp only [branch_ok_eq, bind_ok]
  apply WP.spec_bind (blocks_new_spec frame lenU h)
  rintro (b | e) hb
  rotate_left
  · obtain ⟨rfl, hno⟩ := hb
    err_branch
    rw [← hlen]
    first | exact ⟨fun _ => trivial, fun h' => absurd h' hno⟩ | exact ⟨fun _ => rfl, fun h' => absurd h' hno⟩
  obtain ⟨hB, hS, hin, hlen', hbm, hro'⟩ := hb
  rw [hlen] at hro'
  show_branch
  simp only [branch_ok_eq, bind_ok]
  have hfl : frame.length = frame.val.length := rfl
  have hbl : bytes.length = frame.length - n := by
    show bytes.val.length = frame.val.length - n; rw [hrest]; simp
  have hmax : 8 * frame.length + 7 ≤ Usize.max := by
    have := usize_max_mod8; omega
  have hrd : ReaderIn b bytes := by
    refine ⟨?_, by rw [hin]; omega, by rw [hin]; exact hmax⟩
    rw [hin, hrest, hbl]; congr 1; show n = frame.val.length - (frame.val.length - n); omega
  apply WP.spec_bind (blocks_run_spec b bytes scratch frameStart frame.length (by omega) hB (hS scratch) hrd hg)
  rintro ⟨r3, blk, bytes1, scratch1⟩ hR
  have hnb' : nats bytes.val = (nats frame.val).drop n := by rw [hrest]; simp [nats, List.map_drop]
  rw [hbm, hlen', hlen, hnb', hw] at hR
  try simp only [bind_ok]
  show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch _) _) ⦃ _ ⦄
  revert hR
  cases hbk : blocks (min w wild.BLOCK_MAX) len frame.length frameStart ((nats frame.val).drop n) with
  | none =>
    intro hR
    simp only [BlocksRunPost] at hR
    cases r3 with
    | Ok u => exact absurd rfl (hR u)
    | Err e =>
      rw [branch_err_eq, bind_ok]
      simp only [residual_err_eq, bind_ok]
      rw [WP.spec_ok]
      exact ⟨fun h' => absurd hro' h', fun _ => ⟨_, rfl⟩⟩
  | some y =>
  obtain ⟨st, used⟩ := y
  intro hR
  obtain ⟨rfl, hb1, hu, hB1, ein, el, ebm⟩ := hR
  rw [branch_ok_eq, bind_ok]
  have hbf : bytes1.val = frame.val.drop (n + used) := by rw [hb1, hrest, List.drop_drop]
  have hb1l : bytes1.val.length = frame.val.length - (n + used) := by rw [hbf]; simp
  have hBl : blk.len.val = len := by rw [el, hlen', hlen]
  rw [hk]
  cases k with
  | true =>
    simp only [if_true]
    apply WP.spec_bind (take_spec bytes1 4#usize)
    rintro ⟨r4, bytes2⟩ ⟨htake, hcut⟩
    by_cases h4 : 4 ≤ bytes1.val.length
    swap
    · obtain ⟨rfl, rfl⟩ := hcut (by simp; omega)
      err_branch
      refine ⟨fun h' => absurd hro' h', fun _ => ?_⟩
      rw [if_pos (Or.inl (by simp; omega))]
      exact ⟨_, rfl⟩
    obtain ⟨t, rfl, -, hb2⟩ := htake (by simpa using h4)
    show_branch
    simp only [branch_ok_eq, bind_ok]
    apply WP.spec_bind (blocks_finish_spec blk st.out hB1 exact)
    intro r5 hr5
    rw [hBl] at hr5
    by_cases hex : exact = true ∧ st.out.length < len
    · rw [if_pos hex] at hr5
      cases r5 with
      | Ok v => exact absurd rfl (hr5 v)
      | Err e =>
        err_branch
        refine ⟨fun h' => absurd hro' h', fun _ => ?_⟩
        rw [if_pos (Or.inr hex)]
        exact ⟨_, rfl⟩
    · rw [if_neg hex] at hr5
      obtain ⟨v, rfl, hv⟩ := hr5
      show_branch
      simp only [branch_ok_eq, bind_ok]
      rw [WP.spec_ok]
      refine ⟨fun h' => absurd hro' h', fun _ => ?_⟩
      rw [if_neg (not_or.mpr ⟨by simp; omega, hex⟩)]
      refine ⟨v, bytes2, rfl, hv, ?_⟩
      rw [hb2, hbf, List.drop_drop]
      simp
  | false =>
    simp only [Bool.false_eq_true, if_false]
    apply WP.spec_bind (blocks_finish_spec blk st.out hB1 exact)
    intro r5 hr5
    rw [hBl] at hr5
    by_cases hex : exact = true ∧ st.out.length < len
    · rw [if_pos hex] at hr5
      cases r5 with
      | Ok v => exact absurd rfl (hr5 v)
      | Err e =>
        err_branch
        refine ⟨fun h' => absurd hro' h', fun _ => ?_⟩
        rw [if_pos (Or.inr hex)]
        exact ⟨_, rfl⟩
    · rw [if_neg hex] at hr5
      obtain ⟨v, rfl, hv⟩ := hr5
      show_branch
      simp only [branch_ok_eq, bind_ok]
      rw [WP.spec_ok]
      refine ⟨fun h' => absurd hro' h', fun _ => ?_⟩
      rw [if_neg (not_or.mpr ⟨by simp; omega, hex⟩)]
      refine ⟨v, bytes1, rfl, hv, ?_⟩
      rw [hbf]
      simp

/-- `touch` writes a default value every `step` entries: it returns for every slice. -/
theorem touch_loop_spec {T : Type} (inst : core.default.Default T) (d : T) (hd : inst.default = ok d)
    (memory : Slice T) (step first : Std.Usize) (hs : 1 ≤ step.val ∧ step.val ≤ 4096)
    (hl : memory.length ≤ 4096) : touch_loop inst memory step first ⦃ _ => True ⦄ := by
  unfold touch_loop
  refine loop_run _ (fun x : Slice T × Std.Usize => x.1.length - x.2.val) (fun x => x.1.length ≤ 4096)
    (fun _ _ => True) ?_ (memory, first) hl
  rintro ⟨m, f⟩ hm
  unfold touch_loop.body
  simp only
  split
  · rename_i hlt
    have hlt' : f.val < m.length := hlt
    rw [hd, bind_ok]
    simp only [core.hint.black_box, bind_ok]
    have := usize_size_max
    step as ⟨m1, hm1⟩
    step as ⟨f1, hf1⟩
    have hl1 : m1.length = m.length := by rw [hm1]; simp
    have hm' : m.length ≤ 4096 := hm
    refine ⟨by show m1.length ≤ 4096; omega, by show m1.length - f1.val < m.length - f.val; omega,
      fun _ _ => trivial⟩
  · rw [WP.spec_ok]
    trivial

theorem touch_spec {T : Type} (cp : core.marker.Copy T) (inst : core.default.Default T) (d : T)
    (hd : inst.default = ok d) (memory : Slice T) (hl : memory.length ≤ 4096) :
    touch cp inst memory ⦃ _ => True ⦄ := by
  unfold touch
  simp only [core.mem.size_of, bind_ok]
  have := usize_size_max
  have hsz : (⟨BitVec.ofNat _ (max 1 (min (core.mem.size_of.bytes T) 4096))⟩ : Std.Usize).val =
      max 1 (min (core.mem.size_of.bytes T) 4096) := by
    simp only [UScalar.val, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    simp only [UScalar.size_def] at this
    omega
  step as ⟨q, hq⟩
  simp only [lift, bind_ok]
  apply touch_loop_spec inst d hd memory _ 0#usize _ hl
  have hq4 : q.val ≤ 4096 := by rw [hq]; exact Nat.div_le_self _ _
  have hm := core.cmp.impls.OrdUsize.max_val q 1#usize
  simp only [Max.max] at hm
  constructor <;> scalar_tac

theorem to_slice_le {T : Type} (a : Std.Array T 2048#usize) : a.to_slice.length ≤ 4096 := by
  have := a.property
  simp only [Array.to_slice, Slice.length]
  simp at this ⊢

theorem huffman_new_spec : Huffman.new ⦃ _ => True ⦄ := by
  unfold Huffman.new
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_ok, bind_tc_ok]
  apply WP.spec_bind (touch_spec _ _ 0#u16 rfl _ (to_slice_le _))
  intro _ _
  step*

theorem tables_new_spec : Tables.new ⦃ _ => True ⦄ := by
  unfold Tables.new
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_ok, bind_tc_ok]
  apply WP.spec_bind (touch_spec _ _ 0#u64 rfl _ (to_slice_le _))
  intro _ _
  step*

/-- `Decoder::new` returns: its tables are arrays, touched once. -/
theorem decoder_new_spec : Decoder.new ⦃ _ => True ⦄ := by
  unfold Decoder.new
  apply WP.spec_bind huffman_new_spec
  intro _ _
  apply WP.spec_bind tables_new_spec
  intro _ _
  rw [WP.spec_ok]; trivial

end zstd_decoder

namespace zstd_decoder
open spec

theorem nats_length (l : List Std.U8) : (nats l).length = l.length := by simp

/-- What `Decoder::decode` returns, against `decodeFrame` with the room `len`: an output is the
RFC's frame of exactly `len` bytes, and a frame of `len` bytes is decoded unless the decoder
refuses it for one of its interface's reasons. -/
def ExactPost (frame : Slice Std.U8) (len : Nat) (limit : Nat)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error) : Prop :=
  (∀ v rest, r = .Ok (v, rest) → ∃ w taken, decodeFrame (nats frame.val) len = some (w, nats v.val, taken) ∧
    (nats v.val).length = len ∧ w ≤ limit ∧ rest.val = frame.val.drop taken) ∧
  (∀ w out taken, decodeFrame (nats frame.val) len = some (w, out, taken) → out.length = len →
    (∃ v rest, r = .Ok (v, rest) ∧ nats v.val = out ∧ rest.val = frame.val.drop taken) ∨
      Usize.max / 8 < frame.length ∨ limit < w ∨ (r = .Err .NoMemory ∧ ¬ RoomOk len))

theorem exact_of_frame (frame : Slice Std.U8) (len : Std.Usize) (limit : Nat)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error)
    (hF : FramePost frame (.Exact len) limit r) : ExactPost frame len.val limit r := by
  have hfl : (nats frame.val).length = frame.length := nats_length _
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  unfold FramePost at hF
  constructor
  · intro v rest hr
    subst hr
    split_ifs at hF with hbig
    · obtain ⟨e, he⟩ := hF; cases he
    revert hF
    cases hv : verdict (nats frame.val) with
    | header w c k n =>
      obtain ⟨t4, ht4⟩ : ∃ t4, (if k = true then 4 else 0) = t4 := ⟨_, rfl⟩
      simp only [ht4]
      cases hro : roomOut w c (.Exact len) limit with
      | none => rintro ⟨e, he⟩; cases he
      | some x =>
        obtain ⟨L, ex⟩ := x
        simp only [roomOut] at hro
        split_ifs at hro with hcw
        simp only [Option.some.injEq, Prod.mk.injEq] at hro
        obtain ⟨rfl, rfl⟩ := hro
        rintro ⟨hno, hyes⟩
        by_cases hR : RoomOk len.val
        swap
        · cases hno hR
        have hY := hyes hR
        revert hY
        cases hbk : blocks (min w wild.BLOCK_MAX) len.val frame.length frameStart ((nats frame.val).drop n) with
        | none => rintro ⟨e, he⟩; cases he
        | some y =>
          obtain ⟨st, used⟩ := y
          dsimp only
          split_ifs with hcond
          · rintro ⟨e, he⟩; cases he
          rintro ⟨v', rest', he, hv', hrest'⟩
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hle := blocks_out_le _ _ _ _ _ _ _ hbk
          have hst : st.out.length = len.val := by
            simp only [not_or, true_and, not_lt] at hcond; omega
          refine ⟨w, n + used + t4, ?_, by rw [hv', hst], hcw.2, hrest'⟩
          unfold decodeFrame
          rw [hv]
          simp only [ht4]
          have hgd : c.getD len.val = len.val := by
            rcases hcw.1 with rfl | hc
            · rfl
            · cases c with
              | none => rfl
              | some c' => simp at hc; simp [hc]
          rw [if_neg (by
            rintro ⟨c', rfl, hlt⟩
            rcases hcw.1 with h | h
            · cases h
            · simp at h; omega)]
          rw [hgd, hfl, ← hBM, hbk]
          try simp only
          rw [if_neg (by simp only [not_or] at hcond; omega), if_neg (by
            rintro ⟨c', rfl, hne⟩
            rcases hcw.1 with h | h
            · cases h
            · simp at h; omega), hv']
    | _ => rintro ⟨e, he⟩; cases he
  · intro w out taken hd hlen
    by_cases hbig : Usize.max / 8 < frame.length
    · exact Or.inr (Or.inl hbig)
    rw [if_neg hbig] at hF
    unfold decodeFrame at hd
    revert hF
    cases hv : verdict (nats frame.val) with
    | header w' c k n =>
      rw [hv] at hd
      obtain ⟨t4, ht4⟩ : ∃ t4, (if k = true then 4 else 0) = t4 := ⟨_, rfl⟩
      simp only [ht4] at hd ⊢
      by_cases hroom : ∃ c', c = some c' ∧ len.val < c'
      · rw [if_pos hroom] at hd; cases hd
      rw [if_neg hroom] at hd
      revert hd
      cases hbk : blocks (min w' 131072) (c.getD len.val) (nats frame.val).length frameStart
          ((nats frame.val).drop n) with
      | none => intro hd; cases hd
      | some y =>
        obtain ⟨st, used⟩ := y
        try simp only
        intro hd
        by_cases htk : (nats frame.val).length < n + used + t4
        · rw [if_pos htk] at hd; cases hd
        rw [if_neg htk] at hd
        by_cases hct : ∃ c', c = some c' ∧ st.out.length ≠ c'
        · rw [if_pos hct] at hd; cases hd
        rw [if_neg hct] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        have hc : c = none ∨ c = some len.val := by
          cases c with
          | none => exact Or.inl rfl
          | some c' =>
            right
            have : ¬ (st.out.length ≠ c') := fun h => hct ⟨c', rfl, h⟩
            simp at this ⊢; omega
        have hgd : c.getD len.val = len.val := by
          rcases hc with rfl | rfl <;> rfl
        rw [hgd, hfl, ← hBM] at hbk
        by_cases hw : w' ≤ limit
        swap
        · intro _; exact Or.inr (Or.inr (Or.inl (by omega)))
        have hro : roomOut w' c (.Exact len) limit = some (len.val, true) := by
          simp only [roomOut]; rw [if_pos ⟨hc, hw⟩]
        try simp only
        rw [hro]
        rintro ⟨hno, hyes⟩
        by_cases hR : RoomOk len.val
        swap
        · exact Or.inr (Or.inr (Or.inr ⟨hno hR, hR⟩))
        have hY := hyes hR
        rw [hbk] at hY
        try simp only at hY
        rw [if_neg (by rw [hfl] at htk; simp only [true_and, not_or, not_lt]; omega)] at hY
        obtain ⟨v, rest, he, hv', hr'⟩ := hY
        exact Or.inl ⟨v, rest, he, hv', hr'⟩
    | _ => rw [hv] at hd; cases hd

/-- What `Decoder::decode_up_to` returns, against `decodeFrame` with the room `m`: an output is
the RFC's frame, and a frame that fits in `m` bytes is decoded unless the decoder refuses it for
one of its interface's reasons. -/
def UpToPost (frame : Slice Std.U8) (m : Nat) (limit : Nat)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error) : Prop :=
  (∀ v rest, r = .Ok (v, rest) → ∃ w taken, decodeFrame (nats frame.val) m = some (w, nats v.val, taken) ∧
    (nats v.val).length ≤ m ∧ w ≤ limit ∧ rest.val = frame.val.drop taken) ∧
  (∀ w out taken, decodeFrame (nats frame.val) m = some (w, out, taken) →
    (∃ v rest, r = .Ok (v, rest) ∧ nats v.val = out ∧ rest.val = frame.val.drop taken) ∨
      Usize.max / 8 < frame.length ∨ limit < w ∨
      (r = .Err .NoMemory ∧ (¬ RoomOk m ∨ ¬ RoomOk out.length)))

theorem upTo_of_frame (frame : Slice Std.U8) (m : Std.Usize) (limit : Nat)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error)
    (hF : FramePost frame (.UpTo m) limit r) : UpToPost frame m.val limit r := by
  have hfl : (nats frame.val).length = frame.length := nats_length _
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  unfold FramePost at hF
  constructor
  · intro v rest hr
    subst hr
    split_ifs at hF with hbig
    · obtain ⟨e, he⟩ := hF; cases he
    revert hF
    cases hv : verdict (nats frame.val) with
    | header w c k n =>
      obtain ⟨t4, ht4⟩ : ∃ t4, (if k = true then 4 else 0) = t4 := ⟨_, rfl⟩
      simp only [ht4]
      cases hro : roomOut w c (.UpTo m) limit with
      | none => rintro ⟨e, he⟩; cases he
      | some x =>
        obtain ⟨L, ex⟩ := x
        have hcase : (c = none ∧ L = m.val ∧ ex = false ∧ w ≤ limit) ∨
            (∃ c', c = some c' ∧ c' ≤ m.val ∧ L = c' ∧ ex = true ∧ w ≤ limit) := by
          simp only [roomOut] at hro
          cases c with
          | none =>
            simp only at hro; split_ifs at hro with h1
            simp only [Option.some.injEq, Prod.mk.injEq] at hro
            exact Or.inl ⟨rfl, hro.1.symm, hro.2.symm, h1⟩
          | some c' =>
            simp only at hro; split_ifs at hro with h1
            simp only [Option.some.injEq, Prod.mk.injEq] at hro
            exact Or.inr ⟨c', rfl, h1.1, hro.1.symm, hro.2.symm, h1.2⟩
        rintro ⟨hno, hyes⟩
        by_cases hR : RoomOk L
        swap
        · cases hno hR
        have hY := hyes hR
        revert hY
        cases hbk : blocks (min w wild.BLOCK_MAX) L frame.length frameStart ((nats frame.val).drop n) with
        | none => rintro ⟨e, he⟩; cases he
        | some y =>
          obtain ⟨st, used⟩ := y
          dsimp only
          split_ifs with hcond
          · rintro ⟨e, he⟩; cases he
          rintro ⟨v', rest', he, hv', hrest'⟩
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hle := blocks_out_le _ _ _ _ _ _ _ hbk
          simp only [not_or, not_lt, not_and] at hcond
          try rw [hfl] at hcond
          refine ⟨w, n + used + t4, ?_, ?_, ?_, hrest'⟩
          · unfold decodeFrame
            rw [hv]
            simp only [ht4]
            rcases hcase with ⟨rfl, rfl, rfl, hw⟩ | ⟨c', rfl, hc', rfl, rfl, hw⟩
            · simp only [Option.getD_none, reduceCtorEq, false_and, exists_false, if_false]
              rw [hfl, ← hBM, hbk]
              dsimp only
              rw [if_neg (by omega), hv']
            · rw [if_neg (by rintro ⟨c'', h1, h2⟩; simp at h1; omega)]
              simp only [Option.getD_some]
              rw [hfl, ← hBM, hbk]
              dsimp only
              have := hcond.2 rfl
              rw [if_neg (by omega), if_neg (by rintro ⟨c'', h1, h2⟩; simp at h1; omega), hv']
          · rw [hv']; rcases hcase with ⟨_, rfl, _⟩ | ⟨c', _, hc', rfl, _⟩ <;> omega
          · rcases hcase with ⟨_, _, _, hw⟩ | ⟨_, _, _, _, _, hw⟩ <;> exact hw
    | _ => rintro ⟨e, he⟩; cases he
  · intro w out taken hd
    by_cases hbig : Usize.max / 8 < frame.length
    · exact Or.inr (Or.inl hbig)
    rw [if_neg hbig] at hF
    unfold decodeFrame at hd
    revert hF
    cases hv : verdict (nats frame.val) with
    | header w' c k n =>
      rw [hv] at hd
      obtain ⟨t4, ht4⟩ : ∃ t4, (if k = true then 4 else 0) = t4 := ⟨_, rfl⟩
      simp only [ht4] at hd ⊢
      by_cases hroom : ∃ c', c = some c' ∧ m.val < c'
      · rw [if_pos hroom] at hd; cases hd
      rw [if_neg hroom] at hd
      revert hd
      cases hbk : blocks (min w' 131072) (c.getD m.val) (nats frame.val).length frameStart
          ((nats frame.val).drop n) with
      | none => intro hd; cases hd
      | some y =>
        obtain ⟨st, used⟩ := y
        try simp only
        intro hd
        by_cases htk : (nats frame.val).length < n + used + t4
        · rw [if_pos htk] at hd; cases hd
        rw [if_neg htk] at hd
        by_cases hct : ∃ c', c = some c' ∧ st.out.length ≠ c'
        · rw [if_pos hct] at hd; cases hd
        rw [if_neg hct] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        rw [hfl, ← hBM] at hbk
        rw [hfl] at htk
        by_cases hw : w' ≤ limit
        swap
        · intro _; exact Or.inr (Or.inr (Or.inl (by omega)))
        cases c with
        | none =>
          have hro : roomOut w' none (.UpTo m) limit = some (m.val, false) := by
            simp only [roomOut]; rw [if_pos hw]
          simp only [Option.getD_none] at hbk
          rw [hro]
          rintro ⟨hno, hyes⟩
          by_cases hR : RoomOk m.val
          swap
          · exact Or.inr (Or.inr (Or.inr ⟨hno hR, Or.inl hR⟩))
          have hY := hyes hR
          rw [hbk] at hY
          dsimp only at hY
          rw [if_neg (by simp only [Bool.false_eq_true, false_and, or_false]; omega)] at hY
          obtain ⟨v, rest, he, hv', hr'⟩ := hY
          exact Or.inl ⟨v, rest, he, hv', hr'⟩
        | some c' =>
          have hc' : c' ≤ m.val := by
            by_contra h; exact hroom ⟨c', rfl, by omega⟩
          have hlc : st.out.length = c' := by
            by_contra h; exact hct ⟨c', rfl, h⟩
          have hro : roomOut w' (some c') (.UpTo m) limit = some (c', true) := by
            simp only [roomOut]; rw [if_pos ⟨hc', hw⟩]
          simp only [Option.getD_some] at hbk
          rw [hro]
          rintro ⟨hno, hyes⟩
          by_cases hR : RoomOk c'
          swap
          · exact Or.inr (Or.inr (Or.inr ⟨hno hR, Or.inr (by rw [hlc]; exact hR)⟩))
          have hY := hyes hR
          rw [hbk] at hY
          dsimp only at hY
          rw [if_neg (by simp only [true_and, not_or, not_lt]; omega)] at hY
          obtain ⟨v, rest, he, hv', hr'⟩ := hY
          exact Or.inl ⟨v, rest, he, hv', hr'⟩
    | _ => rw [hv] at hd; cases hd

/-- `Decoder::decode`, from any `Decoder`, one left over from a failed frame included: it never
panics, at either pointer width, and its result is the RFC 8878 frame of exactly `len` bytes
(`ExactPost`). The allocator premise covers only the infallible allocation, the literals buffer
of at most 32 KiB; the tables are arrays inside the `Decoder`, and the output's room is fallible
and refused with `NoMemory`. -/
theorem decoder_decode_spec (d : Decoder) (frame : Slice Std.U8) (len : Std.Usize) (limit : Std.U64)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Decoder.decode d frame len limit ⦃ r => ExactPost frame len.val limit.val r.1 ⦄ := by
  unfold Decoder.decode
  exact WP.spec_mono (decode_frame_spec d frame (.Exact len) limit hg)
    (fun r h => exact_of_frame frame len limit.val r.1 h)

/-- `Decoder::decode_up_to`, from any `Decoder`: it never panics, and its result is the RFC 8878
frame of at most `len_max` bytes (`UpToPost`). The allocator premise is as for
`decoder_decode_spec`. -/
theorem decoder_decode_up_to_spec (d : Decoder) (frame : Slice Std.U8) (m : Std.Usize) (limit : Std.U64)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Decoder.decode_up_to d frame m limit ⦃ r => UpToPost frame m.val limit.val r.1 ⦄ := by
  unfold Decoder.decode_up_to
  exact WP.spec_mono (decode_frame_spec d frame (.UpTo m) limit hg)
    (fun r h => upTo_of_frame frame m limit.val r.1 h)

/-- `decode`: a fresh `Decoder` and then `Decoder::decode`. It never panics; the allocator
premise is as for `decoder_decode_spec`. -/
theorem decode_spec (frame : Slice Std.U8) (len : Std.Usize) (limit : Std.U64)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    decode frame len limit ⦃ r => ExactPost frame len.val limit.val r ⦄ := by
  unfold decode
  apply WP.spec_bind decoder_new_spec
  intro d _
  apply WP.spec_bind (decoder_decode_spec d frame len limit hg)
  rintro ⟨r, d'⟩ h
  show (ok r) ⦃ _ ⦄
  rw [WP.spec_ok]; exact h

/-- `decode_up_to`: a fresh `Decoder` and then `Decoder::decode_up_to`. -/
theorem decode_up_to_spec (frame : Slice Std.U8) (m : Std.Usize) (limit : Std.U64)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    decode_up_to frame m limit ⦃ r => UpToPost frame m.val limit.val r ⦄ := by
  unfold decode_up_to
  apply WP.spec_bind decoder_new_spec
  intro d _
  apply WP.spec_bind (decoder_decode_up_to_spec d frame m limit hg)
  rintro ⟨r, d'⟩ h
  show (ok r) ⦃ _ ⦄
  rw [WP.spec_ok]; exact h

end zstd_decoder
