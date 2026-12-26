/-
The output room of a block and where its literals go: `Blocks::room`, `literals_at`, `place`,
`to` and `Literals::new`, then `Blocks::plain_literals` against the Raw and RLE literals of RFC
8878 section 3.1.1.3.1 (`plain_literals_spec`). The `output` models used here (`Out::room`,
`resize`) are those in FunsExternal.lean.
-/
module
public import ZstdDecoder.Proofs.Section
public import ZstdDecoder.Spec.Block
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder
open spec

theorem held_spec : HELD ⦃ k => k.val = 32768 ⦄ := by
  unfold HELD
  have : ((10#i32 : Std.I32).val : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨k, hk, _⟩
  rw [hk]
  simp only [Usize.size, Usize.numBits, Nat.shiftLeft_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem longer_spec (len : Std.Usize) (h : len.val < wild.apart) : longer len ⦃ _ => True ⦄ := by
  unfold longer
  simp only [lift, bind_ok]
  have := usize_max_lt64
  have : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
  have : len.val + 1 ≤ U64.max := by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
  step as ⟨u, hu⟩

theorem overflow_spec (limit len : Std.Usize) (h : len.val < wild.apart) : overflow limit len ⦃ _ => True ⦄ := by
  unfold overflow
  split
  · exact longer_spec len h
  · simp only [WP.spec_ok]

/-- `Blocks::room`: the end of `n` more bytes, when they fit below `len`. -/
theorem blocks_room_spec (self : Blocks) (n : Std.Usize) (hn : self.at.val + n.val ≤ Usize.max)
    (hl : self.len.val < wild.apart) :
    Blocks.room self n ⦃ r => match r with
      | .Ok e => e.val = self.at.val + n.val ∧ e.val ≤ self.len.val
      | .Err _ => self.len.val < self.at.val + n.val ⦄ := by
  unfold Blocks.room
  step as ⟨e, he⟩
  split
  · rename_i hbig
    apply WP.spec_bind (longer_spec _ hl)
    intro _ _
    simp only [WP.spec_ok]
    have : self.len.val < e.val := hbig
    omega
  · rename_i hle
    simp only [WP.spec_ok]
    have : e.val ≤ self.len.val := Nat.not_lt.mp hle
    exact ⟨he, this⟩

/-- `Blocks::literals_at`: literals placed in the output end `SLACK` past the block's limit. -/
theorem literals_at_spec (self : Blocks) (size : Std.Usize)
    (hab : self.at.val + self.block_max.val ≤ Usize.max) (hal : self.at.val ≤ self.len.val)
    (hl : self.len.val + 2 * wild.SLACK < wild.apart) :
    Blocks.literals_at self size ⦃ r => match r with
      | .Ok st => st.val + size.val = limitOf self + wild.SLACK ∧ self.at.val + size.val ≤ limitOf self
      | .Err _ => limitOf self < self.at.val + size.val ⦄ := by
  have hS : wild.SLACK = 64 := rfl
  have : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
  unfold Blocks.literals_at
  step as ⟨i, hi⟩
  simp only [lift]
  have hlim : (core.cmp.impls.OrdUsize.min self.len i).val = limitOf self := by
    rw [core.cmp.impls.OrdUsize.min_val, hi]; rfl
  generalize core.cmp.impls.OrdUsize.min self.len i = e at hlim
  have hae : self.at.val ≤ e.val := by rw [hlim]; simp only [limitOf]; omega
  have hel : e.val ≤ self.len.val := by rw [hlim]; simp only [limitOf]; omega
  step as ⟨i1, hi1⟩
  split
  · rename_i hbig
    apply WP.spec_bind (overflow_spec _ _ (by omega))
    intro _ _
    simp only [WP.spec_ok]
    have : i1.val < size.val := hbig
    omega
  · rename_i hle
    have : size.val ≤ i1.val := Nat.not_lt.mp hle
    step with slack_spec as ⟨k, hk⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    omega

/-- Where `Blocks::place` puts `size` literals: `none` for the held buffer when they and
`SLACK` more fit in `HELD`, and otherwise in the output, ending `SLACK` past the block's limit. -/
def PlacePost (self : Blocks) (size : Nat) (r : core.result.Result (Option Std.Usize) Error) : Prop :=
  match r with
  | .Ok none => size + wild.SLACK ≤ 32768
  | .Ok (some st) => 32768 < size + wild.SLACK ∧ st.val + size = limitOf self + wild.SLACK ∧
      self.at.val + size ≤ limitOf self
  | .Err _ => 32768 < size + wild.SLACK ∧ limitOf self < self.at.val + size

theorem blocks_place_spec (self : Blocks) (size : Std.Usize) (hs : size.val ≤ wild.BLOCK_MAX)
    (hab : self.at.val + self.block_max.val ≤ Usize.max) (hal : self.at.val ≤ self.len.val)
    (hl : self.len.val + 2 * wild.SLACK < wild.apart) :
    Blocks.place self size ⦃ r => PlacePost self size.val r ⦄ := by
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have := usize_size_max
  unfold Blocks.place
  step with slack_spec as ⟨k, hk⟩
  have : size.val + k.val ≤ Usize.max := by rw [hk]; simp only [UScalar.size_def] at *; omega
  step as ⟨i1, hi1⟩
  step with held_spec as ⟨h, hh⟩
  split
  · rename_i hle
    simp only [WP.spec_ok, PlacePost]
    have : i1.val ≤ h.val := hle
    omega
  · rename_i hgt
    have : h.val < i1.val := Nat.not_le.mp hgt
    apply WP.spec_bind (literals_at_spec self size hab hal hl)
    rintro r hr
    cases r with
    | Ok st =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, PlacePost]
      exact ⟨by omega, hr⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, PlacePost]
      exact ⟨by omega, hr⟩

theorem isize_max_ge : (2 : Int) ^ 31 - 1 ≤ Isize.max := by
  rw [Isize.max_def, Isize.numBits_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem apart_le : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _

/-- `to`, then `Literals::new` once the slice is written: in the held buffer, sized for the
literals and `SLACK` more, or in the output at the place `place` chose, past the bytes held. -/
theorem to_spec (self : Blocks) (S : List Nat) (held : alloc.vec.Vec MU) (place : Option Std.Usize)
    (size : Std.Usize) (hb : BlocksOk self S) (hp : PlacePost self size.val (.Ok place))
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    «to» self.out held place size ⦃ r => r.1.length = size.val ∧ ∀ (s' : Slice MU) (lits : List Nat),
      written s'.val = lits.map some → s'.length = size.val →
      Literals.new (alloc.vec.Vec.deref (r.2 s').2) place size ⦃ lit =>
        LitsOk lit (r.2 s').1.spare.val self.at.val (limitOf self) lits ∧
        Holds (r.2 s').1.spare.val S ∧ (r.2 s').1.spare.length = self.out.spare.length ⦄ ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hA := apart_le
  have hI := isize_max_ge
  have hsp : self.out.spare.length = self.out.spare.val.length := rfl
  unfold «to»
  cases place with
  | none =>
    simp only [PlacePost] at hp
    simp only
    step with slack_spec as ⟨k, hk⟩
    have := usize_size_max
    step as ⟨i1, hi1⟩
    have hres : output.resize held i1 = ok (alloc.vec.Vec.from (List.replicate i1.val none) (by simp; scalar_tac)) := by
      unfold output.resize
      rw [if_neg (by intro h; have := h.2; omega), if_neg (by intro h; rw [hi1, hk, ← hS, hg _ (by omega)] at h; simp at h)]
    rw [hres]
    simp only [bind_ok]
    have hle : size.val ≤ (alloc.vec.Vec.from (List.replicate i1.val (none : MU)) (by simp; scalar_tac)).length := by
      simp [alloc.vec.Vec.length, alloc.vec.Vec.from, alloc.vec.Vec.val]; omega
    step with alloc.vec.Vec.index_mut_RangeTo_spec _ { «end» := size } hle as ⟨s1, back, hs1, hs1l, hback⟩
    refine ⟨hs1l, fun s' lits hw hl => ?_⟩
    have hlits : lits.length = size.val := by
      have := congrArg List.length hw; simp at this; rw [← this]; exact hl
    unfold Literals.new
    simp only
    step with slack_spec as ⟨k2, hk2⟩
    step as ⟨i2, hi2⟩
    have hsl : s'.val.length = size.val := hl
    have hbv : (back s').val = s'.val ++ List.replicate wild.SLACK none := by
      rw [hback]
      simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
      rw [setSlice_fits _ _ _ (by simp; omega)]
      simp only [List.take_zero, List.nil_append, List.drop_replicate, Nat.zero_add, hsl]
      congr 2; omega
    have hdv : (alloc.vec.Vec.deref (back s')).val = (back s').val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    have hdl : (alloc.vec.Vec.deref (back s')).length = size.val + wild.SLACK := by
      show (alloc.vec.Vec.deref (back s')).val.length = _
      rw [hdv, hbv]; simp; omega
    step as ⟨b, hb1, hb2⟩
    have hbval : b.val = s'.val ++ List.replicate wild.SLACK none := by
      rw [hb1, hdv, hbv, List.slice, Nat.sub_zero, List.drop_zero, List.take_of_length_le]
      simp; omega
    have hbl : b.length = size.val + wild.SLACK := by
      show b.val.length = _; rw [hbval]; simp; omega
    refine ⟨?_, hH⟩
    refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
    have hj' : j < s'.val.length := by omega
    rw [hbval, getElem!_pos _ j (by simp; omega), List.getElem_append_left hj']
    have := congrArg (fun l => l[j]!) hw
    try simp only at this
    rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by simp; omega)] at this
    simp only [List.getElem_map] at this
    rw [this, getElem!_pos _ j (by omega)]
  | some st =>
    simp only [PlacePost] at hp
    obtain ⟨hbig, hst, hfit⟩ := hp
    have hlim : limitOf self ≤ self.len.val := by simp only [limitOf]; omega
    have hlim2 : limitOf self ≤ self.at.val + self.block_max.val := by simp only [limitOf]; omega
    simp only [output.Out.room]
    step as ⟨i, hi⟩
    have hil : i.val ≤ self.out.spare.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := st, «end» := i }
      self.out.spare (by show st.val ≤ i.val; omega) hil as ⟨s1, back, hs1, hs1l, hback⟩
    refine ⟨by rw [hs1l]; show i.val - st.val = _; omega, fun s' lits hw hl => ?_⟩
    have hlits : lits.length = size.val := by
      have := congrArg List.length hw; simp at this; rw [← this]; exact hl
    unfold Literals.new
    simp only [WP.spec_ok]
    have hsl : s'.val.length = size.val := hl
    have hov : (back s').val = self.out.spare.val.setSlice! st.val s'.val := by
      rw [hback]; simp [Slice.setSlice!, Slice.from_val]
    have hS1 : S.length ≤ self.out.spare.val.length := hH.1
    have hovl : (back s').val.length = self.out.spare.val.length := by
      rw [hov]; simp [List.length_setSlice!]
    refine ⟨⟨by omega, by omega, by omega, by omega, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩, hovl⟩
    · show ((back s').val[st.val + j]!).map (·.val) = _
      rw [hov, setSlice_get!, if_pos ⟨by omega, by omega, by omega⟩]
      have := congrArg (fun l => l[j]!) hw
      try simp only at this
      rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by simp; omega)] at this
      simp only [List.getElem_map] at this
      rw [show st.val + j - st.val = j by omega, getElem!_pos _ j (by omega), this,
        getElem!_pos _ j (by omega)]
    · show ((back s').val[j]!).map (·.val) = _
      rw [hov, setSlice_get!, if_neg (by omega)]
      exact hH.2 j hj

end zstd_decoder
