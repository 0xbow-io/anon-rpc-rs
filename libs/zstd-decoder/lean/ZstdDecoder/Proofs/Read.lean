/-
`Huffman::read` (src/lib.rs), the header of a Huffman tree description, RFC 8878 section 4.2.1.1:
a header byte of 128 or more gives its weights directly, which `of` then turns into the table.
-/
module
public import ZstdDecoder.Proofs.Decode
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- Weight `s` of the direct representation, from the packed bytes. -/
def nib (packed : List Std.U8) (s : Nat) : Nat :=
  if s % 2 = 0 then (packed.getD (s / 2) 0#u8).val / 16 else (packed.getD (s / 2) 0#u8).val % 16

theorem u8_and15 (x : Nat) (h : x < 256) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

/-- The unpacking loop of `read`: weight `i` from half byte `i` of `packed`, high half first. -/
theorem read_loop_spec (count : Std.Usize) (packed : Slice Std.U8) (hc : count.val ≤ 256)
    (hp : (count.val + 1) / 2 ≤ packed.length) (bytes : Bytes)
    (weights : Std.Array Std.U8 256#usize) (i : Std.Usize) (hi : i.val ≤ count.val) :
    Huffman.read_loop bytes weights count packed i ⦃ y => y.1 = bytes ∧
      ∀ s, (y.2.val[s]?).map (·.val) =
        if i.val ≤ s ∧ s < count.val then some (nib packed.val s) else (weights.val[s]?).map (·.val) ⦄ := by
  unfold Huffman.read_loop
  refine loop_run _ (fun x : Bytes × Std.Array Std.U8 256#usize × Std.Usize => count.val - x.2.2.val)
    (fun x : Bytes × Std.Array Std.U8 256#usize × Std.Usize => x.1 = bytes ∧ x.2.2.val ≤ count.val)
    (fun (x : Bytes × Std.Array Std.U8 256#usize × Std.Usize)
        (y : Slice Std.U8 × Std.Array Std.U8 256#usize) => y.1 = x.1 ∧ ∀ s, (y.2.val[s]?).map (·.val) =
        if x.2.2.val ≤ s ∧ s < count.val then some (nib packed.val s)
        else (x.2.1.val[s]?).map (·.val)) ?_ (bytes, weights, i) ⟨rfl, hi⟩
  rintro ⟨b, w, j⟩ ⟨hb, hj⟩
  dsimp only at hb hj ⊢
  unfold Huffman.read_loop.body
  split
  · rename_i hlt
    have hj2 : j.val / 2 < packed.length := by scalar_tac
    step*
    simp only [Steps]
    refine ⟨⟨hb, by scalar_tac⟩, by scalar_tac, ?_⟩
    rintro y ⟨hy1, hy2⟩
    refine ⟨hy1, fun s => ?_⟩
    rw [hy2 s]
    have hv : i7.val = nib packed.val j.val := by
      have h2 : i2.val < 256 := i2.hBounds
      rw [i7_post, UScalar.val_and, show (15#u8 : Std.U8).val = 15 from rfl, i6_post,
        Nat.shiftRight_eq_div_pow, u8_and15 _ (by have := Nat.div_le_self i2.val (2 ^ i5.val); omega)]
      have hg : (packed.val.getD (j.val / 2) 0#u8) = i2 := by
        rw [List.getD_eq_getElem _ _ (by scalar_tac), i2_post]; simp only [i1_post]
      simp only [nib, hg]
      by_cases he : j.val % 2 = 0
      · rw [if_pos he, i5_post, i4_post, i3_post, he]
        simp; omega
      · rw [if_neg he, i5_post, i4_post, i3_post, show j.val % 2 = 1 by omega]
        simp
    by_cases hs : s = j.val
    · subst hs
      rw [if_neg (by omega), if_pos ⟨le_refl _, hlt⟩, a_post, Array.set_val_eq,
        List.getElem?_set_self (by simp; scalar_tac)]
      simp [hv]
    · rw [a_post, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      by_cases h1 : j.val + 1 ≤ s ∧ s < count.val
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    refine ⟨trivial, fun s => ?_⟩
    rw [if_neg (by scalar_tac)]

/-- `read` on no byte at all: `CUT`. -/
theorem firstWeights_direct (w : Std.Array Std.U8 256#usize) (n : Nat) (hn : n ≤ 256)
    (packed : List Std.U8)
    (hw : ∀ s, (w.val[s]?).map (·.val) = if 0 ≤ s ∧ s < n then some (nib packed s)
      else ((Array.repeat 256#usize 0#u8).val[s]?).map (·.val)) :
    firstWeights w n = directWeights n (packed.map (·.val)) := by
  apply List.ext_getElem?
  intro s
  simp only [firstWeights, directWeights, List.getElem?_map, List.getElem?_take, List.getElem?_range]
  by_cases hs : s < n
  · rw [if_pos hs, List.getElem?_range hs, hw s, if_pos ⟨Nat.zero_le _, hs⟩]
    simp only [Option.map_some, nib]
    have : (packed.map (·.val)).getD (s / 2) 0 = (packed.getD (s / 2) 0#u8).val := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases packed[s / 2]? <;> rfl
    rw [this]
  · rw [if_neg hs, List.getElem?_eq_none (by simp; omega)]; rfl

theorem read_nil (self : Huffman) (bytes : Bytes) (frame : Slice Std.U8) (h : bytes.val = []) :
    Huffman.read self bytes frame = ok (.Err CUT, bytes, self) := by
  unfold Huffman.read
  rw [byte_nil bytes h]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- RFC 8878 section 4.2.1.1, direct representation: a header byte `hd` of 128 or more is
followed by `(hd - 127 + 1) / 2` bytes of weights, two to a byte; with fewer bytes `read` is
`CUT`, and otherwise it takes those bytes and builds the table of `directWeights` with `of`. -/
theorem read_direct (self : Huffman) (bytes : Bytes) (frame : Slice Std.U8) (hd : Std.U8)
    (rest : List Std.U8) (hb : bytes.val = hd :: rest) (hh : 128 ≤ hd.val) :
    Huffman.read self bytes frame ⦃ r =>
      if rest.length < (hd.val - 127 + 1) / 2 then r.1 = .Err CUT ∧ r.2.2 = self
      else r.2.1.val = rest.drop ((hd.val - 127 + 1) / 2) ∧
        OfRfc (directWeights (hd.val - 127) ((rest.take ((hd.val - 127 + 1) / 2)).map (·.val)))
          self r.1 r.2.2 ⦄ := by
  unfold Huffman.read
  rw [byte_cons bytes hd rest hb]
  have hn : ¬ hd < 128#u8 := by scalar_tac
  step*
  rename_i hcv _
  rw [cf_post] at hcv
  cases hcv
  simp only [lift, bind_ok]
  have hcnt : (core.convert.num.FromUsizeU8.from i).val = hd.val - 127 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, i_post]
  step with core.num.Usize.div_ceil.spec_bounds
  have hi1 : i1.val = (hd.val - 127 + 1) / 2 := by omega
  step
  have hlen : (Slice.from rest (by have := bytes.property; rw [hb] at this; simp at this; omega)
      : Bytes).val.length = rest.length := by simp
  by_cases hl : rest.length < (hd.val - 127 + 1) / 2
  · obtain ⟨rfl, rfl⟩ := r1_post1 (by omega)
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hl]
  · obtain ⟨t, rfl, ht, hrest⟩ := r1_post (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hc : (core.convert.num.FromUsizeU8.from i).val ≤ 256 := by
      have : hd.val < 256 := by scalar_tac
      omega
    apply WP.spec_bind (read_loop_spec _ t hc (by rw [hcnt, Slice.length, ht]; simp; omega)
      bytes2 (Array.repeat 256#usize 0#u8) 0#usize (by simp))
    rintro ⟨s1, w⟩ ⟨hs1, hw⟩
    step with of_rfc self w _ hc
    rw [if_neg hl]
    simp only [Slice.from_val] at ht hrest hs1
    refine ⟨by rw [hs1, hrest, hi1], ?_⟩
    have := firstWeights_direct w _ hc t.val (fun s => hw s)
    rw [this, hcnt, ht, hi1] at r_post
    exact r_post

/-- The RFC's example tree (section 4.2.1.3), sent directly as header byte 132 and the bytes
`0x43 0x20 0x10`: `read` accepts it, takes the four bytes, and its table decodes as
`spec.decodeWindow` on the weights 4, 3, 2, 0, 1, 1 with Max_Number_of_Bits 4. -/
theorem read_example (self : Huffman) (bytes : Bytes) (frame : Slice Std.U8)
    (hb : bytes.val = [132#u8, 0x43#u8, 0x20#u8, 0x10#u8]) :
    Huffman.read self bytes frame ⦃ r => r.1 = .Ok () ∧ r.2.1.val = [] ∧
      r.2.2.longest.val = 4 ∧
      ∀ y < 2048, ∃ s n, decodeWindow [4, 3, 2, 0, 1, 1] 4 (y / 2 ^ (11 - 4)) = some (s, n) ∧
        (r.2.2.entries.val[y]?).map (·.val) = some (entryVal n s) ⦄ := by
  apply WP.spec_mono (read_direct self bytes frame 132#u8 _ hb (by decide))
  intro r hr
  have hw : directWeights ((132#u8 : Std.U8).val - 127)
      (([0x43#u8, 0x20#u8, 0x10#u8].take (((132#u8 : Std.U8).val - 127 + 1) / 2)).map (·.val)) =
      [4, 3, 2, 0, 1] := by decide
  rw [if_neg (by decide), hw] at hr
  obtain ⟨hrest, ⟨hagree, hdec⟩⟩ := hr
  have ht := example_weights
  simp only [OfAgrees, ht] at hagree
  refine ⟨hagree.2.2.1, by rw [hrest]; decide, hagree.2.2.2.1, hdec _ _ ht⟩

end zstd_decoder
