/-
A block's literals section against RFC 8878 section 3.1.1.3.1: `Blocks::plain_literals` for Raw
and RLE literals (`plain_literals_spec`) and `Blocks::huffman_literals` for Compressed and
Treeless literals (`huffman_literals_spec`). The literals land where `place` says, as `LitsOk`
states, the reader stands after the section, and the Huffman table is the one the RFC carries to
the next block (`HuffOk`).
-/
module
public import ZstdDecoder.Proofs.Plain
public import ZstdDecoder.Proofs.Paired
public import ZstdDecoder.Proofs.DecodePaired
public import ZstdDecoder.Proofs.Pairs
public import ZstdDecoder.Proofs.FseWeights
public import ZstdDecoder.Proofs.Stream
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder
open spec

/-- What a block's literals leave once read: the literals as `LitsOk`, the output held below the
cursor, the blocks unchanged but for the output and the Huffman flag, and the bytes after the
section. -/
def LitsDone (self : Blocks) (S : List Nat) (block : Bytes) (lits rest : List Nat) (lit : Literals)
    (self1 : Blocks) (block1 : Bytes) : Prop :=
  LitsOk lit self1.out.spare.val self.at.val (limitOf self) lits ∧ lits.length ≤ self.block_max.val ∧
  Holds self1.out.spare.val S ∧ self1.out.spare.length = self.out.spare.length ∧
  self1 = { self with out := self1.out, huffman := self1.huffman } ∧
  nats block1.val = rest ∧ block1.val = block.val.drop (block.length - block1.length)

/-- The literals section `P` the RFC reads against what the decoder returns: no literals when the
RFC refuses, and when it accepts, the literals (`LitsDone`, with `D` on the rest), or a refusal
because the literals do not fit in the block's output room. -/
def LitPost (self : Blocks) (P : Option (List Nat × List Nat × Option HuffTable))
    (ok : core.result.Result Literals Error) (D : List Nat → List Nat → Option HuffTable → Literals → Prop) : Prop :=
  match P with
  | none => ∀ l, ok ≠ .Ok l
  | some (lits, rest, T) => (∃ lit, ok = .Ok lit ∧ D lits rest T lit) ∨
      ((∀ l, ok ≠ .Ok l) ∧ limitOf self < self.at.val + lits.length)

/-- Where a block sits in the frame: `frame` is the block's content with the 8 bytes before it,
from `base` in the input, and `block` is its suffix. -/
def BlockIn (self : Blocks) (block : Bytes) : Prop :=
  self.base.val + self.frame.length ≤ self.input.length ∧
  self.frame.val = (self.input.val.drop self.base.val).take self.frame.length ∧
  self.frame.val.drop (self.frame.length - block.length) = block.val ∧
  8 * self.input.length + 7 ≤ Usize.max

theorem suffix_in (input frame block : List α) (base : Nat)
    (hfr : frame = (input.drop base).take frame.length) (hb : base + frame.length ≤ input.length)
    (hsuf : frame.drop (frame.length - block.length) = block) :
    (input.drop (base + frame.length - block.length)).take block.length = block := by
  have hbl : block.length ≤ frame.length := by
    have := congrArg List.length hsuf; simp at this; omega
  apply List.ext_getElem?
  intro n
  have h1 : block[n]? = frame[frame.length - block.length + n]? := by
    conv_lhs => rw [← hsuf]
    rw [List.getElem?_drop]
  have h2 : ∀ j, frame[j]? = if j < frame.length then input[base + j]? else none := by
    intro j
    conv_lhs => rw [hfr]
    rw [List.getElem?_take, List.getElem?_drop]
  rw [h1, h2, List.getElem?_take, List.getElem?_drop]
  by_cases hn : n < block.length
  · rw [if_pos hn, if_pos (by omega)]; congr 1; omega
  · rw [if_neg hn]
    have : frame.length ≤ frame.length - block.length + n := by omega
    rw [if_neg (by omega)]

theorem suffix_drop' (frame block : List α) (k : Nat)
    (hsuf : frame.drop (frame.length - block.length) = block) :
    frame.drop (frame.length - (block.drop k).length) = block.drop k := by
  have hbl : block.length ≤ frame.length := by
    have := congrArg List.length hsuf; simp at this; omega
  conv_rhs => rw [← hsuf]
  rw [List.drop_drop, List.length_drop]
  by_cases hk : k ≤ block.length
  · congr 1; omega
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

theorem branch_err_eq {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem branch_ok_eq {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem residual_err_eq (T : Type) (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame Error) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

macro "show_branch" : tactic => `(tactic| show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch _) _) ⦃ _ ⦄)

macro "err_branch" : tactic => `(tactic| (show_branch; simp only [branch_err_eq, branch_ok_eq, residual_err_eq, bind_ok,
  WP.spec_ok]))

theorem u8v0 : (0#uscalar : Std.U8).val = 0 := rfl
theorem u8v1 : (1#uscalar : Std.U8).val = 1 := rfl
theorem u8v2 : (2#uscalar : Std.U8).val = 2 := rfl
theorem u8v3 : (3#uscalar : Std.U8).val = 3 := rfl

theorem plain_literals_spec (self : Blocks) (S : List Nat) (block : Bytes)
    (held : alloc.vec.Vec MU) (kind format b0 : Std.U8) (tl : List Std.U8) (prev : Option HuffTable)
    (hblk : block.val = b0 :: tl) (hk : kind.val = b0.val % 4) (hf : format.val = b0.val / 4 % 4)
    (hk2 : kind.val < 2) (hb : BlocksOk self S) (hfr : BlockIn self block)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Blocks.plain_literals self block held kind format ⦃ r =>
      LitPost self (literalsSection prev self.block_max.val (nats block.val)) r.1
        fun lits rest T lit => T = prev ∧ LitsDone self S block lits rest lit r.2.2.1 r.2.2.2 ∧
          r.2.2.1.huffman = self.huffman ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hA := apart_le
  have hfmt : format.val < 4 := by omega
  unfold Blocks.plain_literals
  apply WP.spec_bind (Pₘ := fun p : Std.Usize × Std.I32 =>
    p.1.val = (if format.val % 2 = 0 then 1 else if format.val = 1 then 2 else 3) ∧
    p.2.val = (if format.val % 2 = 0 then 3 else 4))
  · split
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · rename_i h0 h2 h1
      have e0 : format.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e1 : format.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e2 : format.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e3 : format.val = 3 := by omega
      simp [WP.spec_ok, e3]
  rintro ⟨n, sh⟩ ⟨hn, hsh⟩
  simp only at hn hsh
  have hn3 : n.val ≤ 3 := by rw [hn]; split_ifs <;> omega
  simp only
  apply WP.spec_bind (integer_spec block n (by omega))
  rintro ⟨r, block1⟩ ⟨hok, hcut⟩
  have hbn : nats block.val = b0.val :: nats tl := by simp [hblk]
  have hkd : b0.val % 4 < 2 := by omega
  have hfm : b0.val / 4 % 4 = format.val := hf.symm
  by_cases hL : n.val ≤ block.val.length
  swap
  · obtain ⟨rfl, -⟩ := hcut (by omega)
    err_branch
    have hP : literalsSection prev self.block_max.val (nats block.val) = none := by
      rw [hbn]
      simp only [literalsSection, if_pos hkd, plainHeader, List.getD_cons_zero, hfm]
      have hl2 : (b0.val :: nats tl).length = block.val.length := by rw [← hbn]; simp
      have hL' : (b0.val :: nats tl).length < n.val := by rw [hl2]; omega
      rw [if_pos (by rw [← hn]; exact hL')]
    rw [hP]; intro l h; cases h
  obtain ⟨v, rfl, hv, hrest⟩ := hok hL
  show_branch
  simp only [branch_ok_eq, bind_ok]
  have hsh' : sh.val.toNat < 64 := by rw [hsh]; split_ifs <;> simp
  have hsh0 : (0 : Int) ≤ sh.val := by rw [hsh]; split_ifs <;> simp
  step as ⟨i, hi, hib⟩
  apply WP.spec_bind (zstd_decoder.low_val i)
  intro i1 hi1
  simp only [lift, bind_tc_ok]
  have hblen : (block.val.take n.val).length = n.val := by simp; omega
  have hle3 : le (nats (block.val.take n.val)) < 2 ^ 24 :=
    lt_of_lt_of_le (le_lt _) (Nat.pow_le_pow_right (by omega) (by rw [hblen]; omega))
  have hfield : spec.field (nats block.val) 0 n.val = le (nats (block.val.take n.val)) := by
    simp [spec.field, nats, List.map_take]
  have hdiv : (if format.val % 2 = 0 then 8 else 16) = 2 ^ sh.val.toNat := by
    rw [hsh]; split_ifs <;> rfl
  have hsz : (UScalar.cast .Usize i1).val = spec.field (nats block.val) 0 n.val / (if format.val % 2 = 0 then 8 else 16) := by
    have hi32 : le (nats (block.val.take n.val)) / 2 ^ sh.val.toNat < 2 ^ 32 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hle3 (by norm_num))
    rw [UScalar.cast_val_eq, hi1, hi, hv, hfield, hdiv, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hi32,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi32 (by have h := usize_size_max.2; rwa [UScalar.size_def] at h))]
  generalize UScalar.cast .Usize i1 = size at hsz ⊢
  clear hdiv hsh' hsh0 hi hib hi1 hle3 hsh
  have hPH : plainHeader (b0.val :: nats tl) = some (n.val, size.val) := by
    have hl2 : (b0.val :: nats tl).length = block.val.length := by rw [← hbn]; simp
    simp only [plainHeader, List.getD_cons_zero, hfm]
    rw [if_neg (by rw [hl2, ← hn]; omega), ← hn, hsz, ← hbn]
  have hdr : (b0.val :: nats tl).drop n.val = nats block1.val := by
    rw [← hbn, hrest]; simp [nats, List.map_drop]
  have hP : literalsSection prev self.block_max.val (nats block.val) =
      if self.block_max.val < size.val then none
      else if b0.val % 4 = 0 then
        (if (nats block1.val).length < size.val then none
          else some ((nats block1.val).take size.val, (nats block1.val).drop size.val, prev))
      else match nats block1.val with
        | [] => none
        | x :: r => some (List.replicate size.val x, r, prev) := by
    rw [hbn]
    simp only [literalsSection, if_pos hkd, hPH, hdr]
    rfl
  rw [hP]
  have hb1s : block1.val = block.val.drop (block.length - block1.length) := by
    show block1.val = block.val.drop (block.val.length - block1.val.length)
    rw [hrest]; exact (suffix_drop' block.val block.val n.val (by simp)).symm
  simp only [bind_ok]
  by_cases hbig : self.block_max.val < size.val
  · rw [if_pos (show size > self.block_max from hbig)]
    simp only [WP.spec_ok, if_pos hbig]
    intro l h; cases h
  rw [if_neg (show ¬ size > self.block_max from hbig)]
  simp only [if_neg hbig]
  have hsbm : size.val ≤ self.block_max.val := Nat.not_lt.mp hbig
  have hUS := usize_size_max
  have hsu : UScalar.size .Usize = Usize.max + 1 := hUS.1
  have hU32 : 2 ^ 32 ≤ Usize.max + 1 := hsu ▸ hUS.2
  have hapU : 2 * wild.apart ≤ Usize.max := by simp only [wild.apart]; omega
  have hab : self.at.val + self.block_max.val ≤ Usize.max := by omega
  have hbOk : BlocksOk self S := ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩
  have hsBM : size.val ≤ wild.BLOCK_MAX := by omega
  obtain ⟨hfin, hfrv, hsuf, hin8⟩ := hfr
  have hsuf1 : self.frame.val.drop (self.frame.val.length - block1.val.length) = block1.val := by
    rw [hrest]; exact suffix_drop' _ _ _ hsuf
  have hb1f : block1.val.length ≤ self.frame.val.length := by
    have := congrArg List.length hsuf1; simp at this; omega
  have hfl : self.frame.length = self.frame.val.length := rfl
  have hfl' : (Slice.len self.frame).val = self.frame.val.length := rfl
  have hil : self.input.length = self.input.val.length := rfl
  have hsl1 : Slice.len block1 = block1.length := rfl
  have hsl1' : Slice.length block1 = block1.val.length := rfl
  have hin1 := suffix_in self.input.val self.frame.val block1.val self.base.val hfrv (by omega) hsuf1
  -- the bytes after the literals, as a suffix of the block
  have hdrop : ∀ k, (block1.val.drop k) = block.val.drop (block.val.length - (block1.val.drop k).length) := by
    intro k; rw [hrest, List.drop_drop]
    exact (suffix_drop' block.val block.val (n.val + k) (by simp)).symm
  by_cases hk0 : kind = 0#u8
  · have hb0 : b0.val % 4 = 0 := by rw [← hk, hk0]; rfl
    rw [if_pos hk0]
    simp only [if_pos hb0]
    step as ⟨i3, hi3⟩
    step as ⟨start, hst⟩
    rw [hsl1] at hst
    apply WP.spec_bind (take_spec block1 size)
    rintro ⟨r1, block2⟩ ⟨htk, hcut1⟩
    by_cases hsz : size.val ≤ block1.val.length
    swap
    · obtain ⟨rfl, -⟩ := hcut1 (by omega)
      err_branch
      rw [if_pos (by simp [nats]; omega)]
      intro l h; cases h
    obtain ⟨a, rfl, ha, hb2⟩ := htk hsz
    rw [if_neg (by simp [nats]; omega)]
    show_branch
    simp only [branch_ok_eq, bind_ok]
    step as ⟨i5, hi5⟩
    step with slack_spec as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have htk1 : (self.input.val.drop start.val).take size.val = block1.val.take size.val := by
      have : start.val = self.base.val + self.frame.val.length - block1.val.length := by
        rw [hst, hi3]; rfl
      rw [this]
      conv_rhs => rw [← hin1]
      rw [List.take_take, Nat.min_eq_left hsz]
    have hnb2 : nats block2.val = (nats block1.val).drop size.val := by simp [hb2, nats, List.map_drop]
    have hlits : (nats block1.val).take size.val = nats a.val := by simp [ha, nats, List.map_take]
    have hbl2 : block2.val = block.val.drop (block.length - block2.length) := by
      show block2.val = block.val.drop (block.val.length - block2.val.length)
      rw [hb2]; exact hdrop _
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    split
    · rename_i hin
      simp only [bind_ok]
      rw [WP.spec_ok]
      left
      have hslen : (self.input.val.slice start.val i7.val).length = size.val + wild.SLACK := by
        simp [List.slice]; omega
      have hll : ((nats block1.val).take size.val).length = size.val := by simp [nats]; omega
      refine ⟨_, rfl, rfl, ⟨⟨by omega, ?_, ?_⟩, by omega, hH, rfl, rfl, hnb2, hbl2⟩, rfl⟩
      · show wild.SLACK ≤ (Slice.from _ _ : Slice Std.U8).val.length
        simp only [Slice.from_val]; omega
      show _ = nats ((Slice.from _ _ : Slice Std.U8).val.take ((Slice.from _ _ : Slice Std.U8).val.length - wild.SLACK))
      simp only [Slice.from_val, hslen, Nat.add_sub_cancel, List.slice]
      have h7 : i7.val - start.val = size.val + wild.SLACK := by omega
      have hl7 : ((self.input.val.drop start.val).take (size.val + wild.SLACK)).length = size.val + wild.SLACK := by
        simp; omega
      rw [h7, hl7, Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (by omega), htk1]
      simp [nats, List.map_take]
    · simp only [bind_ok]
      apply WP.spec_bind (blocks_place_spec self size hsBM hab hal hap)
      rintro r2 hr2
      cases r2 with
      | Err e =>
        simp only [PlacePost] at hr2
        err_branch
        right
        refine ⟨fun l h => (by cases h), ?_⟩
        simp [nats]; omega
      | Ok place =>
        show_branch
        simp only [branch_ok_eq, bind_ok]
        apply WP.spec_bind (to_spec self S held place size hbOk hr2 hg)
        rintro ⟨to1, to_back⟩ ⟨hto1, hnew⟩
        try simp only
        simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
        rw [if_pos ⟨show start.val ≤ i5.val by omega, show i5.val ≤ self.input.val.length by omega⟩]
        simp only [bind_ok]
        have hslen : (self.input.val.slice start.val i5.val).length = size.val := by
          simp [List.slice]; omega
        have hsv : self.input.val.slice start.val i5.val = a.val := by
          simp only [List.slice]
          rw [show i5.val - start.val = size.val by omega, htk1, ha]
        apply WP.spec_bind (write_copy_spec to1 _ (by
          show to1.length = (Slice.from _ _ : Slice Std.U8).val.length
          simp only [Slice.from_val, hslen]; exact hto1))
        intro to2 hto2
        simp only [Slice.from_val, hsv] at hto2
        have hw : written to2.val = (nats a.val).map some := by
          simp [written, hto2, nats]
        have hl2 : to2.length = size.val := by
          show to2.val.length = _; rw [hto2]; simp; rw [ha]; simp; omega
        apply WP.spec_bind (hnew to2 (nats a.val) hw hl2)
        rintro lit ⟨hlo, hHo, hlo2⟩
        rw [WP.spec_ok]
        left
        rw [← hlits] at hlo
        have hll : ((nats block1.val).take size.val).length = size.val := by simp [nats]; omega
        exact ⟨_, rfl, rfl, ⟨hlo, by omega, hHo, hlo2, rfl, hnb2, hbl2⟩, rfl⟩
  · have hb0 : b0.val % 4 ≠ 0 := by
      intro h; apply hk0; apply UScalar.eq_of_val_eq; rw [hk, h]; rfl
    rw [if_neg hk0]
    simp only [if_neg hb0]
    rcases hcb : block1.val with _ | ⟨x, r⟩
    · rw [byte_nil block1 hcb]
      simp only [bind_ok]
      err_branch
      simp only [nats, List.map_nil]
      intro l h; cases h
    · rw [byte_cons block1 x r hcb]
      simp only [bind_ok]
      show_branch
      simp only [branch_ok_eq, bind_ok]
      have hnr : nats block1.val = x.val :: nats r := by simp [hcb, nats]
      try simp only [hnr, nats, List.map_cons]
      have hbl2 : r = block.val.drop (block.val.length - r.length) := by
        have := hdrop 1; rw [hcb] at this; simpa using this
      apply WP.spec_bind (blocks_place_spec self size hsBM hab hal hap)
      rintro r2 hr2
      cases r2 with
      | Err e =>
        simp only [PlacePost] at hr2
        err_branch
        right
        refine ⟨fun l h => (by cases h), ?_⟩
        simp; omega
      | Ok place =>
        show_branch
        simp only [branch_ok_eq, bind_ok]
        apply WP.spec_bind (to_spec self S held place size hbOk hr2 hg)
        rintro ⟨s1, to_back⟩ ⟨hs1, hnew⟩
        simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
        apply WP.spec_bind (core.slice.Slice.fill.spec _ s1 (some x) (by
          simp [core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone,
            core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone.clone]))
        rintro s2 ⟨hs2l, hs2v⟩
        have hw : written s2.val = (List.replicate size.val x.val).map some := by
          simp [written, hs2v, hs1]
        apply WP.spec_bind (hnew s2 (List.replicate size.val x.val) hw (by rw [hs2l, hs1]))
        rintro lit ⟨hlo, hHo, hlo2⟩
        rw [WP.spec_ok]
        left
        have hll : (List.replicate size.val x.val).length = size.val := by simp
        refine ⟨_, rfl, rfl, ⟨hlo, by omega, hHo, hlo2, rfl, ?_, ?_⟩, rfl⟩
        · simp [Slice.from_val, nats]
        show (Slice.from r _ : Slice Std.U8).val = block.val.drop (block.val.length - (Slice.from r _ : Slice Std.U8).val.length)
        simp only [Slice.from_val]; exact hbl2


theorem literals_size_spec (sizes : Std.U64) (bits : Std.U32) (hb : bits.val ≤ 18) :
    literals_size sizes bits ⦃ r => r.val = sizes.val % 2 ^ bits.val ⦄ := by
  unfold literals_size
  have hp : 2 ^ bits.val ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) hb
  step as ⟨i, hi, _⟩
  have hiv : i.val = 2 ^ bits.val := by
    have h64 : (2 : Nat) ^ 18 < U64.size := by simp [U64.size, U64.numBits]
    rw [hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have h1i : (1#u64).val ≤ i.val := by rw [hiv]; exact Nat.one_le_two_pow
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (low_val _)
  intro i3 hi3
  rw [WP.spec_ok]
  have hand : (sizes &&& i1).val = sizes.val % 2 ^ bits.val := by
    rw [UScalar.val_and, hi1, hiv, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : sizes.val % 2 ^ bits.val < 2 ^ 32 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by
    calc 2 ^ bits.val ≤ 2 ^ 18 := hp
      _ ≤ 2 ^ 32 := by norm_num)
  have := usize_size_max
  rw [UScalar.cast_val_eq, hi3, hand, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by
    simp only [UScalar.size_def] at this; omega)]

/-- `Huffman::read` against the Huffman_Tree_Description of RFC 8878 section 4.2.1.1: a
description the RFC refuses is refused, and one it reads leaves the bytes after it and `of`'s
table for its weights. -/
theorem read_tree_spec (self : Huffman) (bytes : Bytes) (frame : Slice Std.U8)
    (hsuf : frame.val.drop (frame.length - bytes.length) = bytes.val)
    (h7 : 7 + bytes.length ≤ frame.length) (hm : 8 * frame.length + 7 ≤ Usize.max) :
    Huffman.read self bytes frame ⦃ r =>
      match treeDescription (nats bytes.val) with
      | none => r.1 ≠ .Ok ()
      | some (ws, used) => r.2.1.val = bytes.val.drop used ∧ OfRfc ws self r.1 r.2.2 ⦄ := by
  rcases hb : bytes.val with _ | ⟨hd, rest⟩
  · rw [read_nil self bytes frame hb, WP.spec_ok]
    simp [treeDescription]
  · have hn : nats (hd :: rest) = hd.val :: nats rest := rfl
    rw [hn]
    by_cases hh : 128 ≤ hd.val
    · apply WP.spec_mono (read_direct self bytes frame hd rest hb hh)
      rintro r hr
      simp only [treeDescription, if_pos hh, List.length_map]
      split_ifs at hr ⊢ with hl
      · rw [hr.1]; intro h; cases h
      · refine ⟨by rw [hr.1, Nat.add_comm 1, List.drop_succ_cons], ?_⟩
        have : (rest.take ((hd.val - 127 + 1) / 2)).map (·.val) = (nats rest).take ((hd.val - 127 + 1) / 2) := by
          simp [nats, List.map_take]
        rw [← this]; exact hr.2
    · apply WP.spec_mono (read_fse self bytes frame hd rest hb (by omega) hsuf h7 hm)
      rintro r hr
      simp only [treeDescription, if_neg hh]
      rcases hF : fseWeights (nats rest) hd.val with ws | _ | _ | _ | _ <;> rw [hF] at hr <;>
        simp only at hr ⊢
      · refine ⟨by rw [hr.1, Nat.add_comm 1, List.drop_succ_cons], hr.2⟩
      all_goals (rw [hr]; intro h; cases h)

theorem decodeFrom_length (full : List Nat) (B : Nat) (bytes : List Nat) :
    ∀ c p l q, decodeFrom full B bytes c p = some (l, q) → l.length = c := by
  intro c
  induction c with
  | zero => intro p l q h; simp [decodeFrom] at h; simp [← h.1]
  | succ c ih =>
    intro p l q h
    simp only [decodeFrom] at h
    split at h
    · split_ifs at h
      cases hd : decodeFrom full B bytes c (p - _) with
      | none => rw [hd] at h; cases h
      | some r =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih _ r.1 r.2 hd]
    · cases h

theorem decodeStream_length (full : List Nat) (B : Nat) (bytes : List Nat) (c : Nat) (l : List Nat)
    (h : decodeStream full B bytes c = .ok l) : l.length = c := by
  unfold decodeStream at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd; cases h; exact decodeFrom_length _ _ _ _ _ _ _ hd
    · cases h

theorem fourFrom_length (full : List Nat) (B n : Nat) :
    ∀ (streams : List (List Nat)) (k : Nat) (acc l : List Nat), k + streams.length = 4 →
      fourFrom full B n k streams acc = .ok l → l.length = acc.length + (List.range streams.length).foldr
        (fun j s => quarterCount n (k + j) + s) 0 := by
  intro streams
  induction streams with
  | nil => intro k acc l _ h; simp [fourFrom] at h; subst h; simp
  | cons b rest ih =>
    intro k acc l hk h
    simp only [fourFrom] at h
    split at h
    · rename_i l1 hd
      have h1 := decodeStream_length _ _ _ _ _ hd
      have := ih (k + 1) (acc ++ l1) l (by simp at hk; omega) h
      rw [this, List.length_append, h1, List.length_cons, List.range_succ_eq_map]
      simp only [List.foldr_cons, List.foldr_map, Nat.add_zero]
      rw [Nat.add_assoc]
      congr 2
      apply congrArg (fun f => List.foldr f 0 (List.range rest.length))
      funext j s; congr 2; omega
    · cases h

theorem decodeFour_length (full : List Nat) (B n : Nat) (b0 b1 b2 b3 : List Nat) (l : List Nat)
    (h : decodeFour full B [b0, b1, b2, b3] n = .ok l) : l.length = n := by
  unfold decodeFour at h
  split_ifs at h with hq
  have := fourFrom_length full B n [b0, b1, b2, b3] 0 [] l rfl h
  rw [this]
  simp [List.range_succ, quarterCount]
  omega

theorem huffmanStreams_length (T : HuffTable) (one : Bool) (streams : List Nat) (size : Nat) (l : List Nat)
    (h : huffmanStreams T one streams size = some l) : l.length = size := by
  unfold huffmanStreams at h
  split_ifs at h
  · split at h
    · rename_i l' hd; cases h; exact decodeStream_length _ _ _ _ _ hd
    · cases h
  · simp only at h
    split_ifs at h
    split at h
    · rename_i l' hd; cases h; exact decodeFour_length _ _ _ _ _ _ _ _ hd
    · cases h

/-- What a block's Huffman tables are once read: `flag`, the blocks' Huffman flag, says whether
the frame has described a table, and the decoder's `Huffman` holds `T`'s table, its code-length
counts and, when paired, its paired table. -/
def HuffOk (flag : Bool) (T : Option HuffTable) (h : Huffman) : Prop :=
  match T with
  | none => flag = false
  | some T => flag = true ∧ Table h T.full T.maxBits ∧
      (∀ c < 12, (h.lengths.val[c]?).map (·.val) = some (lengthsOf T.full T.maxBits c)) ∧
      (h.paired = true → ∃ p, h.pairs = some p ∧ PairTable p T.full T.maxBits)

/-- `Bytes::stream` of `n` bytes the reader holds: the reader after them, and the stream they
hold, as `StreamAt` places it in the frame. -/
theorem stream_at_spec (self : Bytes) (n : Std.Usize) (frame : Slice Std.U8)
    (hsuf : frame.val.drop (frame.length - self.length) = self.val)
    (h8 : 8 + self.length ≤ frame.length) (hm : 8 * frame.length + 7 ≤ Usize.max) (hn : n.val ≤ self.length) :
    Bytes.stream self n frame ⦃ r rest => rest.val = self.val.drop n.val ∧
      match spec.streamTop (nats (self.val.take n.val)) with
      | none => ∀ b, r ≠ .Ok b
      | some t => ∃ b, r = .Ok b ∧ b.frame = frame ∧
          b.start.val = 8 * (frame.length - self.length) ∧ b.at.val = 8 * (frame.length - self.length) + t ∧
          StreamAt frame ⟨b.start, b.at⟩ (nats (self.val.take n.val)) ⦄ := by
  apply WP.spec_mono (stream_spec self n frame hsuf h8 (by omega))
  rintro ⟨r, rest⟩ h
  simp only [WP.uncurry'] at h ⊢
  rw [if_neg (by omega)] at h
  refine ⟨h.1, ?_⟩
  have hsl : self.length = self.val.length := rfl
  have hfl : frame.length = frame.val.length := rfl
  rcases ht : spec.streamTop (nats (self.val.take n.val)) with _ | t <;> rw [ht] at h <;> try simp only at h ⊢
  · rw [h.2]; intro b hb; cases hb
  · obtain ⟨-, b, rfl, hbf, hbs, hba⟩ := h
    refine ⟨b, rfl, hbf, hbs, hba, frame.length - self.length, frame.length - self.length + n.val, t,
      by omega, by omega, by omega, ?_, ?_, hbs, hba⟩
    · rw [show frame.length - self.length + n.val - (frame.length - self.length) = n.val by omega, hsuf]
    · exact ht

macro "err_tail" : tactic => `(tactic| (
  err_branch
  show (ok _) ⦃ _ ⦄
  rw [WP.spec_ok]))

-- The end of a literals section whose streams decoded to `l` (`hwr`): `Literals::new` on the
-- slice written, and the post.
set_option hygiene false in
macro "lit_leaf" : tactic => `(tactic| (
  show_branch
  simp only [branch_ok_eq, bind_ok]
  have hl1 : out1.length = size.val := by
    have := congrArg List.length hwr; simp only [written, List.length_map] at this
    show out1.val.length = _; rw [this, hll]
  show (Std.bind (Literals.new _ _ _) _) ⦃ _ ⦄
  apply WP.spec_bind (hnew out1 _ hwr hl1)
  rintro lit ⟨hlo, hHo, hlo2⟩
  rw [WP.spec_ok]
  left
  exact ⟨_, rfl, ⟨hlo, by omega, hHo, hlo2, rfl, hrest2.symm ▸ rfl, hbl2⟩,
    by first | exact hHO | (show HuffOk self.huffman _ _; rw [hsh]; exact hHO)⟩))

-- Four streams' verdict `hdp` on the literals: the RFC's symbols, or a refusal of both.
set_option hygiene false in
macro "four_leaf" : tactic => `(tactic| (
  rintro ⟨r5, out1⟩ hdp
  try simp only [FourPost] at hdp
  rw [hout] at hdp
  rcases hds : decodeFour full B [bs0, bs1, bs2, bs3] size.val with l | _ | ⟨k, _ | _ | _ | _⟩ <;>
    rw [hds] at hdp <;> try simp only at hdp
  · obtain ⟨rfl, hwr⟩ := hdp
    have hll := decodeFour_length _ _ _ _ _ _ _ _ hds
    lit_leaf
  all_goals (first | exact hdp.elim | (subst hdp; err_tail; intro l h; cases h))))

-- A stream's verdict `hdp` on the literals: the RFC's symbols, or a refusal of both.
set_option hygiene false in
macro "one_leaf" : tactic => `(tactic| (
  rintro ⟨r5, out1⟩ hdp
  try simp only at hdp
  rw [hout] at hdp
  rcases hds : decodeStream full B (nats streams.val) size.val with l | _ | _ | _ <;> rw [hds] at hdp <;>
    try simp only at hdp
  · obtain ⟨rfl, hwr⟩ := hdp
    have hll := decodeStream_length _ _ _ _ _ hds
    lit_leaf
  all_goals (first | exact hdp.elim | (subst hdp; err_tail; intro l h; cases h))))

/-- `Huffman::decode` on a stream `StreamAt` places: the RFC's symbols, or its refusal. -/
theorem decode_stream_at (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 7 ≤ Usize.max) (sp : Span) (bytes : List Nat)
    (hs : StreamAt frame sp bytes) (b : Bits) (hbf : b.frame = frame) (hbs : b.start = sp.start)
    (hba : b.at = sp.at) (out : Slice MU) :
    Huffman.decode self b out ⦃ r =>
      match spec.decodeStream full B bytes out.length with
      | .ok l => r.1 = .Ok () ∧ written r.2.val = l.map some
      | .pastStart => r.1 = .Err (Error.Invalid PAST_START)
      | .bitsLeft => r.1 = .Err (Error.Invalid BITS_LEFT)
      | .noMark => False ⦄ := by
  have hsp := streamAt_span frame sp bytes hs
  have hfv := fv_stream full B ht.2.1 frame sp bytes hs out.length
  apply WP.spec_mono (huffman_decode_frame self full B ht b
    ⟨by rw [hbs]; exact hsp.1, by rw [hba, hbf]; exact hsp.2.2, by rw [hbf]; exact hm⟩
    (by rw [hbs, hba]; exact hsp.2.1) out)
  intro r hr
  rw [hbf, hbs, hba] at hr
  rw [← hfv]
  revert hr
  cases frameFrom full B (spec.le (nats frame.val)) sp.start.val out.length sp.at.val with
  | none => intro hr; exact hr
  | some p =>
    obtain ⟨l, q⟩ := p
    intro hr
    simp only [fv] at hr ⊢
    split_ifs at hr ⊢ <;> exact hr

theorem decodeStream_top (full : List Nat) (B : Nat) (bytes : List Nat) (c : Nat) (l : List Nat)
    (h : decodeStream full B bytes c = .ok l) : (streamTop bytes).isSome := by
  unfold decodeStream at h
  split at h <;> simp_all

theorem decodeFour_tops (full : List Nat) (B n : Nat) (b0 b1 b2 b3 : List Nat) (l : List Nat)
    (h : decodeFour full B [b0, b1, b2, b3] n = .ok l) :
    (streamTop b0).isSome ∧ (streamTop b1).isSome ∧ (streamTop b2).isSome ∧ (streamTop b3).isSome := by
  unfold decodeFour at h
  split_ifs at h
  simp only [fourFrom] at h
  split at h
  · rename_i l0 h0
    split at h
    · rename_i l1 h1
      split at h
      · rename_i l2 h2
        split at h
        · rename_i l3 h3
          exact ⟨decodeStream_top _ _ _ _ _ h0, decodeStream_top _ _ _ _ _ h1, decodeStream_top _ _ _ _ _ h2,
            decodeStream_top _ _ _ _ _ h3⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- `Bytes::stream`, short or not. -/
theorem stream_or_cut (self : Bytes) (n : Std.Usize) (frame : Slice Std.U8)
    (hsuf : frame.val.drop (frame.length - self.length) = self.val)
    (h8 : 8 + self.length ≤ frame.length) (hm : 8 * frame.length + 7 ≤ Usize.max) :
    Bytes.stream self n frame ⦃ r rest => (self.length < n.val → r = .Err CUT) ∧ (n.val ≤ self.length →
      rest.val = self.val.drop n.val ∧
      match spec.streamTop (nats (self.val.take n.val)) with
      | none => ∀ b, r ≠ .Ok b
      | some t => ∃ b, r = .Ok b ∧ b.frame = frame ∧
          b.start.val = 8 * (frame.length - self.length) ∧ b.at.val = 8 * (frame.length - self.length) + t ∧
          StreamAt frame ⟨b.start, b.at⟩ (nats (self.val.take n.val))) ⦄ := by
  by_cases hn : n.val ≤ self.length
  · apply WP.spec_mono (stream_at_spec self n frame hsuf h8 hm hn)
    rintro ⟨r, rest⟩ h
    exact ⟨fun h' => absurd hn (by omega), fun _ => h⟩
  · apply WP.spec_mono (stream_spec self n frame hsuf h8 (by omega))
    rintro ⟨r, rest⟩ h
    simp only [WP.uncurry'] at h ⊢
    rw [if_pos (by omega)] at h
    exact ⟨fun _ => h.1, fun h' => absurd h' hn⟩

theorem four_none (full : List Nat) (B n : Nat) (b0 b1 b2 b3 : List Nat)
    (h : ¬ ((streamTop b0).isSome ∧ (streamTop b1).isSome ∧ (streamTop b2).isSome ∧ (streamTop b3).isSome)) :
    (match decodeFour full B [b0, b1, b2, b3] n with | .ok l => some l | _ => none) = none := by
  split
  · rename_i l hd; exact absurd (decodeFour_tops _ _ _ _ _ _ _ _ hd) h
  · rfl

theorem low_cast_val (v : Std.U64) (i : Std.U32) (hi : i.val = v.val % 2 ^ 32) (hv : v.val < 2 ^ 16) :
    (UScalar.cast .Usize i).val = v.val := by
  have := usize_size_max
  rw [UScalar.cast_val_eq, hi, Nat.mod_eq_of_lt (a := v.val) (b := 2 ^ 32) (by omega),
    Nat.mod_eq_of_lt (by simp only [UScalar.size_def] at this; omega)]

-- The literals once placed: `to`, `pair`, then one stream or four, decoded paired or not.
set_option hygiene false in
macro "huff_tail" : tactic => `(tactic| (
  apply WP.spec_bind (to_spec self S held val1 size hbOk hr3 hg)
  rintro ⟨out, to_back⟩ ⟨hout, hnew⟩
  apply WP.spec_bind (pair_spec _ full B ht hlen hinv size compressed (by omega) (by omega))
  rintro ⟨paired, h2⟩ ⟨hpr, hent, hlong, hlens, hpt, hpinv⟩
  try simp only at hpr hent hlong hlens hpt hpinv hout
  have ht2 : Table h2 full B := by
    obtain ⟨a, b, c⟩ := ht; exact ⟨by rw [hlong]; exact a, b, by rw [hent]; exact c⟩
  have hlen2 : ∀ c < 12, (h2.lengths.val[c]?).map (·.val) = some (lengthsOf full B c) := by
    rw [hlens]; exact hlen
  have hHO : HuffOk true (some ⟨full, B⟩) h2 := ⟨rfl, ht2, hlen2, hpinv⟩
  by_cases hf0 : format = 0#u8
  · have hb00 : b0.val / 4 % 4 = 0 := by rw [hfm, hf0]; rfl
    show (ite _ _ _) ⦃ _ ⦄
    rw [if_pos hf0]
    simp only [hb00, decide_true, huffmanStreams, if_true]
    apply WP.spec_bind (stream_at_spec streams (Slice.len streams) frame hsufS h8S hmF (le_refl _))
    rintro ⟨r4, rr⟩ ⟨-, hr4⟩
    have htk : streams.val.take (Slice.len streams).val = streams.val := List.take_of_length_le (le_refl _)
    rw [htk] at hr4
    rcases htop : streamTop (nats streams.val) with _ | t <;> rw [htop] at hr4 <;> try simp only at hr4
    · obtain ⟨e, rfl⟩ : ∃ e, r4 = .Err e := by
        cases r4 with
        | Ok b => exact absurd rfl (hr4 b)
        | Err e => exact ⟨e, rfl⟩
      err_tail
      have : decodeStream full B (nats streams.val) size.val = .noMark := by simp [decodeStream, htop]
      rw [this]; intro l h; cases h
    obtain ⟨b, rfl, hbf, hbs, hba, hsa⟩ := hr4
    show_branch
    simp only [branch_ok_eq, bind_ok]
    by_cases hp : paired = true
    · rw [if_pos hp]
      obtain ⟨p, hps, hpt'⟩ := hpinv (hpt hp)
      simp only [Bits.span, bind_ok]
      have hsa1 : StreamAt frame ((Array.make 1#usize [({ start := b.start, «at» := b.at } : Span)]
          (by simp)).val[0]!) (nats streams.val) := by simpa using hsa
      apply WP.spec_bind (decode_paired_one h2 full B ht2 p (hpt hp) hps hpt' frame hmF _
        (nats streams.val) hsa1 out out.len rfl)
      one_leaf
    · rw [if_neg hp]
      apply WP.spec_bind (decode_stream_at h2 full B ht2 frame hmF ⟨b.start, b.at⟩ (nats streams.val)
        hsa b hbf rfl rfl out)
      one_leaf
  · have hb00 : b0.val / 4 % 4 ≠ 0 := by
      rw [hfm]; intro h; apply hf0; apply UScalar.eq_of_val_eq; rw [h]; rfl
    show (ite _ _ _) ⦃ _ ⦄
    rw [if_neg hf0]
    simp only [hb00, decide_false, huffmanStreams, Bool.false_eq_true, if_false]
    have hSl' : streams.length = streams.val.length := rfl
    apply WP.spec_bind (integer_spec streams 2#usize (by decide))
    rintro ⟨r4, st1⟩ ⟨hok4, hcut4⟩
    by_cases hj1 : 2 ≤ streams.val.length
    swap
    · obtain ⟨rfl, -⟩ := hcut4 (by simp; omega)
      err_tail
      rw [if_pos (by simp [nats]; omega)]; intro l h; cases h
    obtain ⟨v1, rfl, hv1, hst1⟩ := hok4 (by simpa using hj1)
    show_branch
    simp only [branch_ok_eq, bind_ok]
    apply WP.spec_bind (low_val v1)
    intro i4 hi4
    simp only [lift, bind_ok]
    apply WP.spec_bind (integer_spec st1 2#usize (by decide))
    rintro ⟨r5, st2⟩ ⟨hok5, hcut5⟩
    by_cases hj2 : 4 ≤ streams.val.length
    swap
    · obtain ⟨rfl, -⟩ := hcut5 (by simp [hst1]; omega)
      err_tail
      rw [if_pos (by simp [nats]; omega)]; intro l h; cases h
    obtain ⟨v2, rfl, hv2, hst2⟩ := hok5 (by simp [hst1]; omega)
    show_branch
    simp only [branch_ok_eq, bind_ok]
    apply WP.spec_bind (low_val v2)
    intro i6 hi6
    try simp only [lift, bind_ok]
    apply WP.spec_bind (integer_spec st2 2#usize (by decide))
    rintro ⟨r6, st3⟩ ⟨hok6, hcut6⟩
    by_cases hj3 : 6 ≤ streams.val.length
    swap
    · obtain ⟨rfl, -⟩ := hcut6 (by simp [hst1, hst2]; omega)
      err_tail
      rw [if_pos (by simp [nats]; omega)]; intro l h; cases h
    obtain ⟨v3, rfl, hv3, hst3⟩ := hok6 (by simp [hst1, hst2]; omega)
    show_branch
    simp only [branch_ok_eq, bind_ok]
    apply WP.spec_bind (low_val v3)
    intro i8 hi8
    try simp only [lift, bind_ok]
    rw [if_neg (by simp [nats]; omega)]
    have hst3' : st3.val = streams.val.drop 6 := by rw [hst3, hst2, hst1, List.drop_drop, List.drop_drop]; rfl
    have hv1' : v1.val = spec.field (nats streams.val) 0 2 := by
      rw [hv1]; simp [spec.field, nats, List.map_take]
    have hv2' : v2.val = spec.field (nats streams.val) 2 2 := by
      rw [hv2, hst1]; simp [spec.field, nats, List.map_take, List.map_drop]
    have hv3' : v3.val = spec.field (nats streams.val) 4 2 := by
      rw [hv3, hst2, hst1, List.drop_drop]; simp [spec.field, nats, List.map_take, List.map_drop]
    have hlt2 : ∀ (l : List Std.U8), l.length ≤ 2 → spec.le (nats l) < 2 ^ 16 := fun l hl =>
      lt_of_lt_of_le (le_lt l) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc1 := low_cast_val v1 i4 hi4 (by rw [hv1]; exact hlt2 _ (by simp))
    have hc2 := low_cast_val v2 i6 hi6 (by rw [hv2]; exact hlt2 _ (by simp))
    have hc3 := low_cast_val v3 i8 hi8 (by rw [hv3]; exact hlt2 _ (by simp))
    generalize UScalar.cast .Usize i4 = j1 at hc1 ⊢
    generalize UScalar.cast .Usize i6 = j2 at hc2 ⊢
    generalize UScalar.cast .Usize i8 = j3 at hc3 ⊢
    rw [hv1'] at hc1; rw [hv2'] at hc2; rw [hv3'] at hc3
    rw [← hc1, ← hc2, ← hc3]
    have hbody : List.drop 6 (nats streams.val) = nats st3.val := by rw [hst3']; simp [nats, List.map_drop]
    rw [hbody]
    generalize hB0 : List.take j1.val (nats st3.val) = bs0
    generalize hB1 : List.take j2.val (List.drop j1.val (nats st3.val)) = bs1
    generalize hB2 : List.take j3.val (List.drop (j1.val + j2.val) (nats st3.val)) = bs2
    generalize hB3 : List.drop (j1.val + j2.val + j3.val) (nats st3.val) = bs3
    have hS3l : st3.val.length + 6 = streams.val.length := by rw [hst3']; simp; omega
    have hsuf3 : frame.val.drop (frame.length - st3.length) = st3.val := by
      show frame.val.drop (frame.val.length - st3.val.length) = st3.val
      rw [hst3']; exact suffix_drop' _ _ _ hsufS
    have h83 : 8 + st3.length ≤ frame.length := by
      show 8 + st3.val.length ≤ frame.val.length; omega
    have hs3l : st3.length = st3.val.length := rfl
    have hnl : ∀ (l : List Std.U8), (nats l).length = l.length := fun l => by simp [nats]
    -- the first stream
    step as ⟨i10, hi10⟩
    have hi10' : i10 = j1 := by simpa using hi10
    subst hi10'
    apply WP.spec_bind (stream_or_cut st3 i10 frame hsuf3 h83 hmF)
    rintro ⟨r7, st4⟩ ⟨hc7, hk7⟩
    by_cases hs7 : i10.val ≤ st3.length
    swap
    · rw [hc7 (by omega)]; err_tail
      rw [if_pos (by rw [hnl]; omega)]; intro l h; cases h
    obtain ⟨hr7, hm7⟩ := hk7 hs7
    have hn0 : nats (st3.val.take i10.val) = bs0 := by rw [← hB0]; simp [nats, List.map_take]
    rw [hn0] at hm7
    rcases htp1 : streamTop bs0 with _ | t1 <;> rw [htp1] at hm7 <;> try simp only at hm7
    · obtain ⟨e, rfl⟩ : ∃ e, r7 = .Err e := by
        cases r7 with
        | Ok b => exact absurd rfl (hm7 b)
        | Err e => exact ⟨e, rfl⟩
      err_tail
      split_ifs
      · intro l h; cases h
      · split
        · rename_i l hd; exact absurd (decodeFour_tops _ _ _ _ _ _ _ _ hd) (by simp [htp1])
        · intro l h; cases h
    obtain ⟨c1, rfl, hcf1, hcs1, hca1, hsa1⟩ := hm7
    show_branch
    simp only [branch_ok_eq, bind_ok, Bits.span]
    -- the second stream
    have hsuf4 : frame.val.drop (frame.length - st4.length) = st4.val := by
      show frame.val.drop (frame.val.length - st4.val.length) = st4.val
      rw [hr7]; exact suffix_drop' _ _ _ hsuf3
    have hs4l : st4.val.length = st3.val.length - i10.val := by rw [hr7]; simp
    have h84 : 8 + st4.length ≤ frame.length := by
      show 8 + st4.val.length ≤ frame.val.length; omega
    step as ⟨i11, hi11⟩
    have hi11' : i11 = j2 := by simpa using hi11
    subst hi11'
    apply WP.spec_bind (stream_or_cut st4 i11 frame hsuf4 h84 hmF)
    rintro ⟨r8, st5⟩ ⟨hc8, hk8⟩
    by_cases hs8 : i11.val ≤ st4.length
    swap
    · rw [hc8 (by omega)]; err_tail
      rw [if_pos (by rw [hnl]; show _ < _; have : st4.length = st4.val.length := rfl; omega)]
      intro l h; cases h
    obtain ⟨hr8, hm8⟩ := hk8 hs8
    have hn1 : nats (st4.val.take i11.val) = bs1 := by rw [← hB1, hr7]; simp [nats, List.map_take, List.map_drop]
    rw [hn1] at hm8
    rcases htp2 : streamTop bs1 with _ | t2 <;> rw [htp2] at hm8 <;> try simp only at hm8
    · obtain ⟨e, rfl⟩ : ∃ e, r8 = .Err e := by
        cases r8 with
        | Ok b => exact absurd rfl (hm8 b)
        | Err e => exact ⟨e, rfl⟩
      err_tail
      split_ifs
      · intro l h; cases h
      · split
        · rename_i l hd; exact absurd (decodeFour_tops _ _ _ _ _ _ _ _ hd) (by simp [htp2])
        · intro l h; cases h
    obtain ⟨c2, rfl, hcf2, hcs2, hca2, hsa2⟩ := hm8
    show_branch
    simp only [branch_ok_eq, bind_ok, Bits.span]
    -- the third stream
    have hsuf5 : frame.val.drop (frame.length - st5.length) = st5.val := by
      show frame.val.drop (frame.val.length - st5.val.length) = st5.val
      rw [hr8]; exact suffix_drop' _ _ _ hsuf4
    have hs5l : st5.val.length = st4.val.length - i11.val := by rw [hr8]; simp
    have h85 : 8 + st5.length ≤ frame.length := by
      show 8 + st5.val.length ≤ frame.val.length; omega
    step as ⟨i12, hi12⟩
    have hi12' : i12 = j3 := by simpa using hi12
    subst hi12'
    apply WP.spec_bind (stream_or_cut st5 i12 frame hsuf5 h85 hmF)
    rintro ⟨r9, st6⟩ ⟨hc9, hk9⟩
    by_cases hs9 : i12.val ≤ st5.length
    swap
    · rw [hc9 (by omega)]; err_tail
      rw [if_pos (by rw [hnl]; have : st5.length = st5.val.length := rfl; have : st4.length = st4.val.length := rfl; omega)]
      intro l h; cases h
    obtain ⟨hr9, hm9⟩ := hk9 hs9
    have hn2 : nats (st5.val.take i12.val) = bs2 := by
      rw [← hB2, hr8, hr7, List.drop_drop]; simp [nats, List.map_take, List.map_drop]
    rw [hn2] at hm9
    rcases htp3 : streamTop bs2 with _ | t3 <;> rw [htp3] at hm9 <;> try simp only at hm9
    · obtain ⟨e, rfl⟩ : ∃ e, r9 = .Err e := by
        cases r9 with
        | Ok b => exact absurd rfl (hm9 b)
        | Err e => exact ⟨e, rfl⟩
      err_tail
      split_ifs
      · intro l h; cases h
      · split
        · rename_i l hd; exact absurd (decodeFour_tops _ _ _ _ _ _ _ _ hd) (by simp [htp3])
        · intro l h; cases h
    obtain ⟨c3, rfl, hcf3, hcs3, hca3, hsa3⟩ := hm9
    show_branch
    simp only [branch_ok_eq, bind_ok, Bits.span]
    have hfit : ¬ (nats st3.val).length < i10.val + i11.val + i12.val := by
      rw [hnl]; have : st5.length = st5.val.length := rfl; have : st4.length = st4.val.length := rfl; omega
    rw [if_neg hfit]
    -- the fourth stream
    have hsuf6 : frame.val.drop (frame.length - st6.length) = st6.val := by
      show frame.val.drop (frame.val.length - st6.val.length) = st6.val
      rw [hr9]; exact suffix_drop' _ _ _ hsuf5
    have hs6l : st6.val.length = st5.val.length - i12.val := by rw [hr9]; simp
    have h86 : 8 + st6.length ≤ frame.length := by
      show 8 + st6.val.length ≤ frame.val.length; omega
    apply WP.spec_bind (stream_or_cut st6 (Slice.len st6) frame hsuf6 h86 hmF)
    rintro ⟨r10, st7⟩ ⟨-, hk10⟩
    obtain ⟨-, hm10⟩ := hk10 (le_refl _)
    have hn3 : nats (st6.val.take (Slice.len st6).val) = bs3 := by
      rw [List.take_of_length_le (show st6.val.length ≤ (Slice.len st6).val from le_refl _), ← hB3, hr9, hr8, hr7, List.drop_drop, List.drop_drop]
      simp [nats, List.map_drop, Nat.add_assoc]
    rw [hn3] at hm10
    rcases htp4 : streamTop bs3 with _ | t4 <;> rw [htp4] at hm10 <;> try simp only at hm10
    · obtain ⟨e, rfl⟩ : ∃ e, r10 = .Err e := by
        cases r10 with
        | Ok b => exact absurd rfl (hm10 b)
        | Err e => exact ⟨e, rfl⟩
      err_tail
      split
      · rename_i l hd; exact absurd (decodeFour_tops _ _ _ _ _ _ _ _ hd) (by simp [htp4])
      · intro l h; cases h
    obtain ⟨c4, rfl, hcf4, hcs4, hca4, hsa4⟩ := hm10
    show_branch
    simp only [branch_ok_eq, bind_ok, Bits.span]
    have hsp : ∀ k : Nat, k < 4 → StreamAt frame
        ((Array.make 4#usize [({ start := c1.start, «at» := c1.at } : Span), { start := c2.start, «at» := c2.at },
          { start := c3.start, «at» := c3.at }, { start := c4.start, «at» := c4.at }] (by simp)).val[k]!)
        ([bs0, bs1, bs2, bs3][k]!) := by
      intro k hk
      rcases k with _ | _ | _ | _ | k
      · simpa using hsa1
      · simpa using hsa2
      · simpa using hsa3
      · simpa using hsa4
      · omega
    by_cases hp : paired = true
    · rw [if_pos hp]
      obtain ⟨p, hps, hpt'⟩ := hpinv (hpt hp)
      apply WP.spec_bind (quarter_spec out.len)
      intro r11 hq
      have hol : out.len.val = size.val := hout
      have hout'' : out.val.length = size.val := hout
      rw [hol] at hq
      split_ifs at hq with hqq
      · subst hq
        err_tail
        split
        · rename_i l hd
          have : decodeFour full B [bs0, bs1, bs2, bs3] size.val = .quarters := by
            simp [decodeFour, hqq]
          rw [this] at hd; cases hd
        · intro l h; cases h
      · obtain ⟨q, rfl, hqv⟩ := hq
        show_branch
        simp only [branch_ok_eq, bind_ok]
        apply WP.spec_bind (decode_paired_four h2 full B ht2 p (hpt hp) hps hpt' frame hmF _ bs0 bs1 bs2 bs3
          (hsp 0 (by omega)) (hsp 1 (by omega)) (hsp 2 (by omega)) (hsp 3 (by omega)) out q
          (by rw [hqv]; show _ = (out.val.length + 3) / 4; rw [hout'']) (by
            show ¬ (out.val.length < 6 ∨ out.val.length < 3 * ((out.val.length + 3) / 4))
            rw [hout'']; exact hqq) (by
            show out.val.length + 3 ≤ _; rw [hout'']; omega))
        four_leaf
    · rw [if_neg hp]
      apply WP.spec_bind (decode_four_spec h2 full B ht2 frame hmF _ bs0 bs1 bs2 bs3
        (hsp 0 (by omega)) (hsp 1 (by omega)) (hsp 2 (by omega)) (hsp 3 (by omega)) out)
      four_leaf))

set_option maxHeartbeats 4000000 in
theorem huffman_literals_spec (self : Blocks) (S : List Nat) (block : Bytes)
    (held : alloc.vec.Vec MU) (huffman : Huffman) (kind format b0 : Std.U8) (tl : List Std.U8)
    (prev : Option HuffTable)
    (hblk : block.val = b0 :: tl) (hk : kind.val = b0.val % 4) (hf : format.val = b0.val / 4 % 4)
    (hk2 : 2 ≤ kind.val) (hb : BlocksOk self S) (hfr : BlockIn self block)
    (h8 : block.length + 8 ≤ self.frame.length)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) (hh : HuffOk self.huffman prev huffman) :
    Blocks.huffman_literals self block held huffman (kind, format) ⦃ r =>
      LitPost self (literalsSection prev self.block_max.val (nats block.val)) r.1
        fun lits rest T lit => LitsDone self S block lits rest lit r.2.2.1 r.2.2.2.1 ∧
          HuffOk r.2.2.1.huffman T r.2.2.2.2 ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hA := apart_le
  have hfmt : format.val < 4 := by omega
  have hk4 : kind.val < 4 := by omega
  unfold Blocks.huffman_literals
  simp only
  apply WP.spec_bind (Pₘ := fun p : Std.Usize × Std.U32 =>
    p.1.val = (if format.val < 2 then 3 else if format.val = 2 then 4 else 5) ∧
    p.2.val = (if format.val < 2 then 10 else if format.val = 2 then 14 else 18))
  · split
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl⟩
    · rename_i h0 h1 h2
      have e0 : format.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e1 : format.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e2 : format.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e3 : format.val = 3 := by omega
      simp [WP.spec_ok, e3]
  rintro ⟨n, bits⟩ ⟨hn, hbits⟩
  simp only at hn hbits
  have hn5 : n.val ≤ 5 := by rw [hn]; split_ifs <;> omega
  have hb18 : bits.val ≤ 18 := by rw [hbits]; split_ifs <;> omega
  apply WP.spec_bind (integer_spec block n (by omega))
  rintro ⟨r, block1⟩ ⟨hok, hcut⟩
  have hbn : nats block.val = b0.val :: nats tl := by simp [hblk]
  have hkd : ¬ b0.val % 4 < 2 := by omega
  have hfm : b0.val / 4 % 4 = format.val := hf.symm
  have hl2 : (b0.val :: nats tl).length = block.val.length := by rw [← hbn]; simp
  by_cases hL : n.val ≤ block.val.length
  swap
  · obtain ⟨rfl, -⟩ := hcut (by omega)
    err_branch
    have hP : literalsSection prev self.block_max.val (nats block.val) = none := by
      rw [hbn]
      simp only [literalsSection, if_neg hkd, huffmanHeader, List.getD_cons_zero, hfm]
      have hL' : (b0.val :: nats tl).length < n.val := by rw [hl2]; omega
      rw [if_pos (by rw [← hn]; exact hL')]
    rw [hP]; intro l h; cases h
  obtain ⟨v, rfl, hv, hrest⟩ := hok hL
  show_branch
  simp only [branch_ok_eq, bind_ok]
  step as ⟨sizes, hsizes, _⟩
  apply WP.spec_bind (literals_size_spec sizes bits hb18)
  intro size hsize
  step as ⟨i, hi, _⟩
  apply WP.spec_bind (literals_size_spec i bits hb18)
  intro compressed hcomp
  have hsz4 : sizes.val = v.val / 16 := by rw [hsizes, Nat.shiftRight_eq_div_pow]
  have hiv : i.val = sizes.val / 2 ^ bits.val := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hfield : spec.field (nats block.val) 0 n.val = le (nats (block.val.take n.val)) := by
    simp [spec.field, nats, List.map_take]
  have hHH : huffmanHeader (b0.val :: nats tl) = some (n.val, size.val, compressed.val) := by
    simp only [huffmanHeader, List.getD_cons_zero, hfm]
    rw [if_neg (by rw [hl2, ← hn]; omega), ← hn, ← hbits, ← hbn, hfield, ← hv, ← hsz4, ← hsize, ← hiv, ← hcomp]
  have hdr : (b0.val :: nats tl).drop n.val = nats block1.val := by
    rw [← hbn, hrest]; simp [nats, List.map_drop]
  have hP : literalsSection prev self.block_max.val (nats block.val) =
      if self.block_max.val < size.val then none
      else if (nats block1.val).length < compressed.val then none
      else
        let c := (nats block1.val).take compressed.val
        let table : Option (HuffTable × List Nat) :=
          if b0.val % 4 = 2 then
            match treeDescription c with
            | none => none
            | some (ws, used) =>
              match weights ws with
              | .tree full B => some (⟨full, B⟩, c.drop used)
              | _ => none
          else prev.map (·, c)
        match table with
        | none => none
        | some (T, streams) =>
          (huffmanStreams T (b0.val / 4 % 4 = 0) streams size.val).map
            fun l => (l, (nats block1.val).drop compressed.val, some T) := by
    rw [hbn]
    simp only [literalsSection, if_neg hkd, hHH, hdr]
    rfl
  rw [hP]
  by_cases hbig : self.block_max.val < size.val
  · rw [if_pos (show size > self.block_max from hbig)]
    simp only [WP.spec_ok, if_pos hbig]
    intro l h; cases h
  rw [if_neg (show ¬ size > self.block_max from hbig)]
  simp only [if_neg hbig]
  have hsbm : size.val ≤ self.block_max.val := Nat.not_lt.mp hbig
  have hUS := usize_size_max
  have hsu : UScalar.size .Usize = Usize.max + 1 := hUS.1
  have hU32 : 2 ^ 32 ≤ Usize.max + 1 := hsu ▸ hUS.2
  have hapU : 2 * wild.apart ≤ Usize.max := by simp only [wild.apart]; omega
  have hab : self.at.val + self.block_max.val ≤ Usize.max := by omega
  have hbOk : BlocksOk self S := ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩
  have hsBM : size.val ≤ wild.BLOCK_MAX := by omega
  have hcb : compressed.val < 2 ^ 18 := by
    rw [hcomp]; exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) hb18)
  obtain ⟨hfin, hfrv, hsuf, hin8⟩ := hfr
  have hsuf1 : self.frame.val.drop (self.frame.val.length - block1.val.length) = block1.val := by
    rw [hrest]; exact suffix_drop' _ _ _ hsuf
  have hb1f : block1.val.length + 8 + n.val ≤ self.frame.val.length := by
    have : block1.val.length = block.val.length - n.val := by rw [hrest]; simp
    have : block.length = block.val.length := rfl
    have : self.frame.length = self.frame.val.length := rfl
    omega
  have hfl : self.frame.length = self.frame.val.length := rfl
  have hfl' : (Slice.len self.frame).val = self.frame.val.length := rfl
  have hil : self.input.length = self.input.val.length := rfl
  have hsl1 : (Slice.len block1).val = block1.val.length := rfl
  have hsl1' : Slice.length block1 = block1.val.length := rfl
  have hdrop : ∀ k, (block1.val.drop k) = block.val.drop (block.val.length - (block1.val.drop k).length) := by
    intro k; rw [hrest, List.drop_drop]
    exact (suffix_drop' block.val block.val (n.val + k) (by simp)).symm
  step as ⟨start, hst⟩
  rw [hsl1, hfl'] at hst
  apply WP.spec_bind (take_spec block1 compressed)
  rintro ⟨r1, block2⟩ ⟨htk, hcut1⟩
  by_cases hcs : compressed.val ≤ block1.val.length
  swap
  · obtain ⟨rfl, -⟩ := hcut1 (by omega)
    err_branch
    rw [if_pos (by simp [nats]; omega)]
    intro l h; cases h
  obtain ⟨cb, rfl, hcbv, hb2⟩ := htk hcs
  rw [if_neg (by simp [nats]; omega)]
  show_branch
  simp only [branch_ok_eq, bind_ok]
  step as ⟨i3, hi3⟩
  apply WP.spec_bind (slice_to_spec self.frame i3 (by rw [hfl]; omega))
  intro frame hframe
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  have hfrl : frame.val.length = i3.val := by rw [hframe]; simp; omega
  rw [if_pos (show start.val ≤ frame.length by show start.val ≤ frame.val.length; omega)]
  simp only [bind_ok]
  generalize hC : frame.drop start = C
  have hCv : C.val = block1.val.take compressed.val := by
    rw [← hC]; simp only [Slice.drop, Slice.from_val, hframe, hi3]
    rw [List.drop_take, show start.val + compressed.val - start.val = compressed.val by omega, hst, hsuf1]
  have hCl : C.val.length = compressed.val := by rw [hCv]; simp; omega
  have hsufC : frame.val.drop (frame.length - C.length) = C.val := by
    show frame.val.drop (frame.val.length - C.val.length) = C.val
    rw [← hC]; simp only [Slice.drop, Slice.from_val]; congr 1; simp; omega
  have hfi : self.frame.val.length ≤ self.input.val.length := by omega
  have hmF : 8 * frame.length + 7 ≤ Usize.max := by
    show 8 * frame.val.length + 7 ≤ Usize.max
    omega
  have hst8 : 8 + n.val ≤ start.val := by omega
  have hnC : nats C.val = (nats block1.val).take compressed.val := by rw [hCv]; simp [nats, List.map_take]
  have hrest2 : (nats block1.val).drop compressed.val = nats block2.val := by rw [hb2]; simp [nats, List.map_drop]
  have hbl2 : block2.val = block.val.drop (block.length - block2.length) := by
    show block2.val = block.val.drop (block.val.length - block2.val.length)
    rw [hb2]; exact hdrop _
  rw [← hnC, hrest2]
  by_cases hk2' : kind = 2#u8
  · have hb02 : b0.val % 4 = 2 := by rw [← hk, hk2']; rfl
    rw [if_pos hk2']
    simp only [if_pos hb02]
    apply WP.spec_bind (read_tree_spec huffman C frame hsufC (by
      show 7 + C.val.length ≤ frame.val.length; omega) hmF)
    rintro ⟨r2, streams, h1⟩ hrd
    simp only at hrd
    rcases htd : treeDescription (nats C.val) with _ | ⟨ws, used⟩ <;> rw [htd] at hrd <;>
      try simp only
    · obtain ⟨e, rfl⟩ : ∃ e, r2 = .Err e := by
        cases r2 with
        | Ok u => exact absurd rfl hrd
        | Err e => exact ⟨e, rfl⟩
      err_branch
      intro l h; cases h
    obtain ⟨hsv, hof⟩ := hrd
    obtain ⟨⟨hpf, hpp, hag⟩, -⟩ := hof
    rcases hw : weights ws with ⟨full, B⟩ | _ | _ | _ | _ | _ <;> rw [hw] at hag <;> try simp only
    · -- the tree
      obtain ⟨rfl, hlong1, hent1, hlen⟩ := hag
      have ht : Table h1 full B := table_of_agrees ws huffman (.Ok ()) h1 full B
        ⟨hpf, hpp, by rw [hw]; exact ⟨rfl, hlong1, hent1, hlen⟩⟩ hw
      have hinv : h1.paired = true → ∃ p, h1.pairs = some p ∧ PairTable p full B := by
        rw [hpf]; intro h; cases h
      have hsS : nats streams.val = (nats C.val).drop used := by rw [hsv]; simp [nats, List.map_drop]
      rw [← hsS]
      have hsufS : frame.val.drop (frame.length - streams.length) = streams.val := by
        show frame.val.drop (frame.val.length - streams.val.length) = streams.val
        rw [hsv]; exact suffix_drop' _ _ _ hsufC
      have hSl : streams.val.length ≤ C.val.length := by rw [hsv]; simp
      have h8S : 8 + streams.length ≤ frame.length := by
        show 8 + streams.val.length ≤ frame.val.length; omega
      show_branch
      simp only [branch_ok_eq, bind_ok]
      apply WP.spec_bind (blocks_place_spec { self with huffman := true } size hsBM hab hal hap)
      rintro r3 hr3
      cases r3 with
      | Err e =>
        simp only [PlacePost] at hr3
        err_branch
        rcases hHS : huffmanStreams ⟨full, B⟩ (decide (b0.val / 4 % 4 = 0)) (nats streams.val) size.val with _ | l
        · intro l h; cases h
        · right
          refine ⟨fun l h => (by cases h), ?_⟩
          have := huffmanStreams_length _ _ _ _ _ hHS
          show limitOf self < self.at.val + l.length
          rw [this]; exact hr3.2
      | Ok val1 =>
        show_branch
        simp only [branch_ok_eq, bind_ok]
        huff_tail
    all_goals (subst hag; err_branch; intro l h; cases h)
  · have hb03 : b0.val % 4 ≠ 2 := by
      intro h; apply hk2'; apply UScalar.eq_of_val_eq; rw [hk, h]; rfl
    rw [if_neg hk2']
    simp only [if_neg hb03]
    apply WP.spec_bind (blocks_place_spec self size hsBM hab hal hap)
    rintro r3 hr3
    have hsC : C.length = C.val.length := rfl
    cases r3 with
    | Err e =>
      simp only [PlacePost] at hr3
      err_branch
      rcases prev with _ | ⟨full, B⟩
      · intro l h; cases h
      · simp only [Option.map_some]
        rcases hHS : huffmanStreams ⟨full, B⟩ (decide (b0.val / 4 % 4 = 0)) (nats C.val) size.val with _ | l
        · intro l h; cases h
        · right
          refine ⟨fun l h => (by cases h), ?_⟩
          have := huffmanStreams_length _ _ _ _ _ hHS
          show limitOf self < self.at.val + l.length
          rw [this]; exact hr3.2
    | Ok val1 =>
      show_branch
      simp only [branch_ok_eq, bind_ok]
      by_cases hsh : self.huffman = true
      · rw [if_pos hsh]
        rcases prev with _ | ⟨full, B⟩
        · exact absurd hh (by simp [HuffOk, hsh])
        obtain ⟨-, ht, hlen, hinv⟩ := hh
        simp only [Option.map_some]
        have hsufS : frame.val.drop (frame.length - C.length) = C.val := hsufC
        have h8S : 8 + C.length ≤ frame.length := by
          show 8 + C.val.length ≤ frame.val.length; omega
        generalize C = streams at *
        huff_tail
      · rw [if_neg hsh]
        rw [WP.spec_ok]
        rcases prev with _ | ⟨full, B⟩
        · intro l h; cases h
        · exact absurd hh.1 hsh

end zstd_decoder
