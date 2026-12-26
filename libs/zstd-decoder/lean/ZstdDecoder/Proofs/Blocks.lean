/-
A block against RFC 8878 section 3.1.1.2: `Blocks::literals` for every literals kind
(`literals_spec`), `Blocks::block` for a Compressed_Block (`block_spec`), `Blocks::next` for
one block of any kind (`blocks_next_spec`) and the loop over the blocks
(`blocks_run_loop_spec`). Each step's result is the RFC's `blockStep` and `blocks`.
-/
module
public import ZstdDecoder.Proofs.Literals
public import ZstdDecoder.Proofs.Section
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder
open spec

/-- The post of a block's literals, for every kind. -/
abbrev LitDone (self : Blocks) (S : List Nat) (block : Bytes)
    (r : core.result.Result Literals Error × alloc.vec.Vec MU × Blocks × Bytes × Huffman) :
    List Nat → List Nat → Option HuffTable → Literals → Prop :=
  fun lits rest T lit => LitsDone self S block lits rest lit r.2.2.1 r.2.2.2.1 ∧ HuffOk r.2.2.1.huffman T r.2.2.2.2

theorem litPost_mono (self : Blocks) (P : Option (List Nat × List Nat × Option HuffTable))
    (ok : core.result.Result Literals Error) (D D' : List Nat → List Nat → Option HuffTable → Literals → Prop)
    (h : LitPost self P ok D) (hD : ∀ lits rest T lit, D lits rest T lit → D' lits rest T lit) :
    LitPost self P ok D' := by
  unfold LitPost at *
  rcases P with _ | ⟨lits, rest, T⟩
  · exact h
  · rcases h with ⟨lit, h1, h2⟩ | h
    · exact Or.inl ⟨lit, h1, hD _ _ _ _ h2⟩
    · exact Or.inr h

/-- `Blocks::literals` against the Literals_Section of RFC 8878 section 3.1.1.3.1. -/
theorem literals_spec (self : Blocks) (S : List Nat) (block : Bytes) (held : alloc.vec.Vec MU)
    (huffman : Huffman) (prev : Option HuffTable) (hb : BlocksOk self S) (hfr : BlockIn self block)
    (h8 : block.length + 8 ≤ self.frame.length)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) (hh : HuffOk self.huffman prev huffman) :
    Blocks.literals self block held huffman ⦃ r =>
      LitPost self (literalsSection prev self.block_max.val (nats block.val)) r.1 (LitDone self S block r) ⦄ := by
  unfold Blocks.literals
  simp only [core.slice.Slice.first, bind_ok]
  rcases hbl : block.val with _ | ⟨b0, tl⟩
  · simp only [List.head?_nil, core.option.Option.ok_or, bind_ok]
    err_branch
    intro l h; cases h
  simp only [List.head?_cons, core.option.Option.ok_or, bind_ok, branch_ok_eq, lift]
  have hb0 : b0.val < 256 := by scalar_tac
  step as ⟨i, hi, _⟩
  have hk : (b0 &&& 3#u8).val = b0.val % 4 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have hf : (i &&& 3#u8).val = b0.val / 4 % 4 := by
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hi,
      Nat.shiftRight_eq_div_pow]
  split
  · rename_i hlt
    have hk2 : (b0 &&& 3#u8).val < 2 := hlt
    apply WP.spec_bind (plain_literals_spec self S block held (b0 &&& 3#u8) (i &&& 3#u8) b0 tl prev hbl hk hf
      hk2 hb hfr hg)
    rintro ⟨r1, held1, self1, block1⟩ hp
    show (ok _) ⦃ _ ⦄
    rw [WP.spec_ok]
    rw [← hbl]
    refine litPost_mono _ _ _ _ _ hp ?_
    rintro lits rest T lit ⟨rfl, hd, hhf⟩
    exact ⟨hd, by show HuffOk self1.huffman T huffman; rw [hhf]; exact hh⟩
  · rename_i hge
    have hk2 : 2 ≤ (b0 &&& 3#u8).val := Nat.not_lt.mp hge
    rw [← hbl]
    exact huffman_literals_spec self S block held huffman (b0 &&& 3#u8) (i &&& 3#u8) b0 tl prev hbl hk hf
      hk2 hb hfr h8 hg hh

/-- A block's output holds the output before it and all its literals: the sequences copy every
literal once and add their matches. -/
theorem sequencesSection_size (R : Repeats) (bytes : List Nat) (cap : Nat) (h : Nat × Nat × Nat)
    (out lits o : List Nat) (h' : Nat × Nat × Nat) (R' : Repeats)
    (hs : sequencesSection R bytes cap h out lits = some (o, h', R')) :
    out.length + lits.length ≤ o.length ∧ o.length ≤ cap := by
  unfold sequencesSection at hs
  split at hs
  · cases hs
  rename_i count k _
  split_ifs at hs with h0 h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp; omega
  · split at hs
    · cases hs
    rename_i m rest _
    split_ifs at hs
    repeat (split at hs; · cases hs)
    rename_i t _
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨⟨o1, h1⟩, he, hr⟩ := hs
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, -, -⟩ := hr
    exact execBlock_size he

/-- What the decoder keeps between blocks against the RFC's `spec.Blocks`: the output, the
repeated offsets, the sequence tables and the Huffman table. -/
def StateOk (self : Blocks) (scratch : Decoder) (st : spec.Blocks) : Prop :=
  Holds self.out.spare.val st.out ∧ self.at.val = st.out.length ∧ triple self.offsets = st.history ∧
    Nonzero self.offsets ∧ TablesOk self.table_bits scratch.tables.entries st.repeats ∧
    HuffOk self.huffman st.huffman scratch.huffman

/-- A Compressed_Block's content `P` the RFC decodes against what `Blocks::block` returns. -/
def BlockPost (self : Blocks) (P : Option spec.Blocks)
    (r : core.result.Result Unit Error × Blocks × Bytes × Decoder) : Prop :=
  (r.1 = .Ok () ↔ ∃ st', P = some st') ∧ ∀ st', P = some st' → StateOk r.2.1 r.2.2.2 st' ∧
    r.2.1.out.spare.length = self.out.spare.length ∧
    r.2.1 = { self with
      out := r.2.1.out, «at» := r.2.1.at, offsets := r.2.1.offsets, table_bits := r.2.1.table_bits,
      huffman := r.2.1.huffman }

/-- `Blocks::block` against a Compressed_Block's content (RFC 8878 section 3.1.1.3). -/
theorem block_spec (self : Blocks) (block : Bytes) (scratch : Decoder) (st : spec.Blocks)
    (hb : BlocksOk self st.out) (hst : StateOk self scratch st) (hfr : BlockIn self block)
    (h8 : block.length + 8 ≤ self.frame.length) (hfl : self.frame.length ≤ wild.BLOCK_MAX + 8)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Blocks.block self block scratch ⦃ r =>
      BlockPost self (compressedBlock st self.block_max.val self.len.val (nats block.val)) r ⦄ := by
  obtain ⟨-, hat, hof, hnz, hT, hh⟩ := hst
  unfold Blocks.block
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]
  apply WP.spec_bind (literals_spec self st.out block scratch.literals scratch.huffman st.huffman hb hfr h8 hg hh)
  rintro ⟨r, held1, self1, block1, h⟩ hL
  have hcap : min self.len.val (st.out.length + self.block_max.val) = limitOf self := by
    simp only [limitOf]; rw [hat]
  unfold compressedBlock
  revert hL
  generalize literalsSection st.huffman self.block_max.val (nats block.val) = L
  rintro hL
  rcases L with _ | ⟨lits, rest, T⟩
  · simp only [LitPost] at hL
    cases r with
    | Ok l => exact absurd rfl (hL l)
    | Err e =>
      show (ok _) ⦃ _ ⦄
      rw [WP.spec_ok]
      simp [BlockPost]
  · simp only [LitPost] at hL
    rw [hcap]
    rcases hL with ⟨lit, hr, ⟨hlo, hlb, hH1, hsp1, hs1, hrest, hblk1⟩, hh1⟩ | ⟨hr, hlt⟩
    · subst hr
      dsimp only at hlo hlb hH1 hsp1 hs1 hrest hblk1 hh1
      show (Std.bind (Blocks.sequences _ _ _ _) _) ⦃ _ ⦄
      obtain ⟨_, hat0, hal, hroom, hap, hbm, _⟩ := hb
      obtain ⟨hbi, hfi, hsufb, hmax⟩ := hfr
      have he1 : self1.at = self.at ∧ self1.len = self.len ∧ self1.block_max = self.block_max ∧
          self1.frame = self.frame ∧ self1.offsets = self.offsets ∧ self1.table_bits = self.table_bits := by
        rw [hs1]; simp
      obtain ⟨ea, el, ebm, efr, eof, etb⟩ := he1
      have hlim : limitOf self1 = limitOf self := by simp only [limitOf, ea, el, ebm]
      have hb1 : BlocksOk self1 st.out := ⟨hH1, by rw [ea]; exact hat0, by rw [ea, el]; exact hal,
        by rw [el, hsp1]; exact hroom, by rw [el]; exact hap, by rw [ebm]; exact hbm, by rw [eof]; exact hnz⟩
      have hbl1 : block1.length ≤ block.length := by
        have := congrArg List.length hblk1; simp at this
        show block1.val.length ≤ block.val.length; omega
      have hsuf1 : self1.frame.val.drop (self1.frame.length - block1.length) = block1.val := by
        rw [efr, hblk1, ← hsufb, List.drop_drop]
        congr 1
        omega
      have hA : 2 ^ 31 - 1 ≤ wild.apart := by
        obtain ⟨h1, h2⟩ := usize_size_max
        simp only [wild.apart]; omega
      have hBM : wild.BLOCK_MAX = 131072 := rfl
      apply WP.spec_bind (sequences_spec self1 block1 lit scratch.tables st.out lits st.repeats hb1
        (by rw [ea, hlim]; exact hlo) (by rw [ebm]; exact hlb) hsuf1 (by rw [efr]; omega)
        (by rw [efr]; omega) (by rw [etb]; exact hT))
      rintro ⟨d, self2, block2, t⟩ ⟨hiff, hok, hsp2, hs2⟩
      dsimp only at hiff hok hsp2 hs2
      show (ok _) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hP : sequencesSection st.repeats (nats block1.val) (limitOf self1) (triple self1.offsets) st.out lits =
          sequencesSection st.repeats rest (limitOf self) st.history st.out lits := by
        rw [hlim, eof, hof, hrest]
      rw [hP] at hiff hok
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [hiff]; simp
      · intro st' hst'
        simp only [Option.map_eq_some_iff] at hst'
        obtain ⟨⟨o, h', R'⟩, hq, rfl⟩ := hst'
        obtain ⟨h1, h2, h3, h4, h5⟩ := hok o h' R' hq
        have hhf : self2.huffman = self1.huffman := by rw [hs2]
        refine ⟨⟨h1, h2, h3, h4, h5, by rw [hhf]; exact hh1⟩, by rw [hsp2, hsp1], ?_⟩
        rw [hs2, hs1]
    · cases r with
      | Ok l => exact absurd rfl (hr l)
      | Err e =>
        show (ok _) ⦃ _ ⦄
        rw [WP.spec_ok]
        have hnone : sequencesSection st.repeats rest (limitOf self) st.history st.out lits = none := by
          cases hq : sequencesSection st.repeats rest (limitOf self) st.history st.out lits with
          | none => rfl
          | some q =>
            obtain ⟨o, h', R'⟩ := q
            have := sequencesSection_size _ _ _ _ _ _ _ _ _ hq
            rw [← hat] at this; omega
        dsimp only
        rw [hnone]
        simp [BlockPost]

end zstd_decoder

namespace zstd_decoder
open spec

/-- Bytes written at the end of the output extend what it holds. -/
theorem holds_set (spare : List MU) (S ws : List Nat) (s' : List MU) (hH : Holds spare S)
    (hl : s'.length = ws.length) (hw : ∀ j < ws.length, (s'[j]!).map (·.val) = some ws[j]!)
    (hfit : S.length + ws.length ≤ spare.length) :
    Holds (spare.setSlice! S.length s') (S ++ ws) := by
  refine ⟨by simp [List.length_setSlice!]; omega, fun i hi => ?_⟩
  rw [setSlice_get!]
  have hi' : i < S.length + ws.length := by simpa using hi
  by_cases hi1 : i < S.length
  · rw [if_neg (by omega), hH.2 i hi1, getElem!_pos S i hi1, getElem!_pos (S ++ ws) i (by simp; omega),
      List.getElem_append_left hi1]
  · rw [if_pos ⟨by omega, by omega, by omega⟩, hw _ (by omega), getElem!_pos _ i (by simp; omega),
      getElem!_pos _ (i - S.length) (by omega), List.getElem_append_right (by omega)]

/-- `Blocks::raw`: a Raw_Block's bytes go to the output when they fit in its room. -/
theorem raw_spec (self : Blocks) (S : List Nat) (bytes : Slice Std.U8) (hb : BlocksOk self S)
    (hn : bytes.length ≤ wild.BLOCK_MAX) :
    Blocks.raw self bytes ⦃ r => if self.len.val < S.length + bytes.length then ∀ u, r.1 ≠ .Ok u
      else r.1 = .Ok () ∧ Holds r.2.out.spare.val (S ++ nats bytes.val) ∧
        r.2.at.val = S.length + bytes.length ∧ r.2.out.spare.length = self.out.spare.length ∧
        r.2 = { self with out := r.2.out, «at» := r.2.at } ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hA := apart_le
  have hA2 : 2 * wild.apart ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.apart := by
    obtain ⟨h1, h2⟩ := usize_size_max
    simp only [wild.apart]; omega
  have hsp : self.out.spare.length = self.out.spare.val.length := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hS : wild.SLACK = 64 := rfl
  have hbl : bytes.length = bytes.val.length := rfl
  unfold Blocks.raw
  simp only
  apply WP.spec_bind (blocks_room_spec self (Slice.len bytes) (by simp; omega) (by omega))
  rintro (e | e) he
  rotate_left
  · simp only at he
    err_branch
    rw [if_pos (by simp at he; omega)]
    intro u h; cases h
  · simp only at he
    show_branch
    simp only [branch_ok_eq, bind_ok, output.Out.room]
    have hel : e.val ≤ self.out.spare.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := self.at, «end» := e }
      self.out.spare (by show self.at.val ≤ e.val; simp at he; omega) hel as ⟨s1, back, hs1, hs1l, hback⟩
    apply WP.spec_bind (write_copy_spec s1 bytes (by rw [hs1l]; simp at he ⊢; omega))
    rintro to2 hto2
    rw [WP.spec_ok]
    simp at he
    rw [if_neg (by omega)]
    refine ⟨rfl, ?_, by simp; omega, ?_, rfl⟩
    · show Holds (back to2).val _
      rw [hback, Slice.setSlice!_val, hat]
      refine holds_set _ _ _ _ hH (by rw [hto2]; simp) (fun j hj => ?_) (by simp; omega)
      rw [hto2]
      simp only [nats, List.length_map] at hj
      rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by simp; omega)]
      simp
    · show (back to2).length = _
      rw [hback]; simp [Slice.length, List.length_setSlice!]

/-- Where the reader stands in the frame: `bytes` is the input's suffix, after a header of 6 bytes
or more, and 8 bit positions fit in a `usize` for every input byte. -/
def ReaderIn (self : Blocks) (bytes : Bytes) : Prop :=
  bytes.val = self.input.val.drop (self.input.length - bytes.length) ∧ bytes.length + 6 ≤ self.input.length ∧
    8 * self.input.length + 7 ≤ Usize.max

/-- One block `P` the RFC reads against what `Blocks::next` returns. -/
def NextPost (self : Blocks) (bytes : Bytes) (P : Option (spec.Blocks × Bool × Nat))
    (r : core.result.Result Bool Error × Blocks × Bytes × Decoder) : Prop :=
  match P with
  | none => ∀ b, r.1 ≠ .Ok b
  | some (st', last, used) => r.1 = .Ok last ∧ r.2.2.1.val = bytes.val.drop used ∧ 3 ≤ used ∧
      used ≤ bytes.length ∧ BlocksOk r.2.1 st'.out ∧ StateOk r.2.1 r.2.2.2 st' ∧
      r.2.1.input = self.input ∧ r.2.1.len = self.len ∧ r.2.1.block_max = self.block_max

theorem compressedBlock_size (st st' : spec.Blocks) (blockMax room : Nat) (content : List Nat)
    (h : compressedBlock st blockMax room content = some st') : st'.out.length ≤ room := by
  unfold compressedBlock at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, h', R'⟩, hq, rfl⟩ := h
    have := (sequencesSection_size _ _ _ _ _ _ _ _ _ hq).2
    simp only; omega

theorem out_step (self self1 : Blocks) (scratch : Decoder) (st : spec.Blocks) (o : List Nat)
    (hb : BlocksOk self st.out) (hst : StateOk self scratch st) (hH : Holds self1.out.spare.val (st.out ++ o))
    (hat : self1.at.val = st.out.length + o.length) (hle : self1.at.val ≤ self.len.val)
    (hsp : self1.out.spare.length = self.out.spare.length)
    (hs : self1 = { self with out := self1.out, «at» := self1.at }) :
    BlocksOk self1 ({ st with out := st.out ++ o } : spec.Blocks).out ∧
      StateOk self1 scratch { st with out := st.out ++ o } ∧
      self1.input = self.input ∧ self1.len = self.len ∧ self1.block_max = self.block_max := by
  obtain ⟨_, hat0, hal, hroom, hap, hbm, hnz⟩ := hb
  obtain ⟨_, _, hof, _, hT, hh⟩ := hst
  have e : self1.len = self.len ∧ self1.block_max = self.block_max ∧ self1.offsets = self.offsets ∧
      self1.table_bits = self.table_bits ∧ self1.huffman = self.huffman ∧ self1.input = self.input := by
    rw [hs]; simp
  obtain ⟨el, ebm, eof, etb, ehf, ein⟩ := e
  simp only [List.length_append] at hat ⊢
  refine ⟨⟨hH, by simpa using hat, by rw [el]; omega, by rw [el, hsp]; exact hroom, by rw [el]; exact hap,
    by rw [ebm]; exact hbm, by rw [eof]; exact hnz⟩, ⟨hH, by simpa using hat, by rw [eof]; exact hof,
    by rw [eof]; exact hnz, by rw [etb]; exact hT, by rw [ehf]; exact hh⟩, ein, el, ebm⟩

/-- `Blocks::next` against one block of RFC 8878 section 3.1.1.2. -/
theorem blocks_next_spec (self : Blocks) (bytes : Bytes) (scratch : Decoder) (st : spec.Blocks)
    (hb : BlocksOk self st.out) (hst : StateOk self scratch st) (hin : ReaderIn self bytes)
    (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Blocks.next self bytes scratch ⦃ r =>
      NextPost self bytes (blockStep st self.block_max.val self.len.val (nats bytes.val)) r ⦄ := by
  have hbl : bytes.length = bytes.val.length := rfl
  unfold Blocks.next
  simp only
  apply WP.spec_bind (integer_spec bytes 3#usize (by simp))
  rintro ⟨r, bytes1⟩ ⟨hlong, hshort⟩
  by_cases h3 : bytes.val.length < 3
  · obtain ⟨rfl, rfl⟩ := hshort h3
    err_branch
    simp only [NextPost, blockStep, nats, List.length_map, if_pos h3]
    intro b h; cases h
  obtain ⟨v, rfl, hv, hb1⟩ := hlong (by simp; omega)
  have hv' : v.val = le (nats (bytes.val.take 3)) := hv
  have hb1' : bytes1.val = bytes.val.drop 3 := hb1
  clear hv hb1 hshort
  have hb1l : bytes1.val.length = bytes.val.length - 3 := by rw [hb1']; simp
  have hfield : spec.field (nats bytes.val) 0 3 = v.val := by rw [hv']; simp [spec.field, nats, List.map_take]
  have hv24 : v.val < 2 ^ 24 := by
    have := le_lt (bytes.val.take 3)
    rw [← hv'] at this; simp at this
    rw [show min 3 bytes.val.length = 3 by omega] at this; exact this
  have hsp : blockStep st self.block_max.val self.len.val (nats bytes.val) =
      if self.block_max.val < v.val / 8 then none
      else match v.val / 2 % 4 with
        | 0 =>
          if ((nats bytes.val).drop 3).length < v.val / 8 ∨ self.len.val < st.out.length + v.val / 8 then none
          else some ({ st with out := st.out ++ ((nats bytes.val).drop 3).take (v.val / 8) }, decide (v.val % 2 = 1),
            3 + v.val / 8)
        | 1 =>
          match (nats bytes.val).drop 3 with
          | [] => none
          | x :: _ =>
            if self.len.val < st.out.length + v.val / 8 then none
            else some ({ st with out := st.out ++ List.replicate (v.val / 8) x }, decide (v.val % 2 = 1), 4)
        | 2 =>
          if ((nats bytes.val).drop 3).length < v.val / 8 then none
          else (compressedBlock st self.block_max.val self.len.val (((nats bytes.val).drop 3).take (v.val / 8))).map
            (·, decide (v.val % 2 = 1), 3 + v.val / 8)
        | _ => none := by
    have hlen : (nats bytes.val).length = bytes.val.length := by simp
    simp only [blockStep]
    rw [if_neg (by rw [hlen]; exact h3), hfield]
    rfl
  rw [hsp]
  show_branch
  simp only [branch_ok_eq, bind_ok]
  apply WP.spec_bind (low_val v)
  rintro i hi
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  have hnb3 : ((3#i32 : Std.I32).val : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hnb1 : ((1#i32 : Std.I32).val : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨block, hblock⟩
  have hbv : block.val = v.val := by
    rw [hblock]
    first
      | (simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [hi]; apply Nat.mod_eq_of_lt; have := usize_size_max; scalar_tac)
      | (simp; rw [hi]; have := usize_size_max; scalar_tac)
      | (rw [← hi]; scalar_tac)
  step as ⟨size, hsize, _⟩
  have hsz : size.val = v.val / 8 := by rw [hsize, hbv, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hbig
    rw [WP.spec_ok, if_pos (by rw [← hsz]; exact hbig)]
    intro b h; cases h
  rename_i hsmall
  rw [if_neg (by rw [← hsz]; exact hsmall)]
  have hsm : size.val ≤ self.block_max.val := by scalar_tac
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = v.val / 2 % 4 := by
    rw [hi2, UScalar.val_and, show (3#usize).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hi1,
      hbv, Nat.shiftRight_eq_div_pow]
  have hlast : ∀ i5 : Std.Usize, i5.val = (block &&& 1#usize).val → (i5 != 0#usize) = decide (v.val % 2 = 1) := by
    intro i5 h5
    have h5' : i5.val = v.val % 2 := by
      rw [h5, UScalar.val_and, show (1#usize).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hbv]
    rcases Nat.mod_two_eq_zero_or_one v.val with h | h
    · have : i5 = 0#usize := by scalar_tac
      simp [this, h]
    · have : i5 ≠ 0#usize := fun e => by rw [e] at h5'; simp at h5'; omega
      simp [this, h]
  rw [hi2v]
  rcases (by omega : v.val / 2 % 4 = 0 ∨ v.val / 2 % 4 = 1 ∨ v.val / 2 % 4 = 2 ∨ v.val / 2 % 4 = 3) with
    hk | hk | hk | hk <;> simp only [hk]
  · apply WP.spec_bind (take_spec bytes1 size)
    rintro ⟨r1, bytes2⟩ ⟨htake, hcut⟩
    have hd3 : ((nats bytes.val).drop 3).length = bytes1.val.length := by rw [hb1']; simp
    by_cases hs1 : size.val ≤ bytes1.val.length
    · obtain ⟨t, rfl, ht, hb2⟩ := htake hs1
      show_branch
      simp only [branch_ok_eq, bind_ok]
      have hBM : wild.BLOCK_MAX = 131072 := rfl
      have htl : t.length = size.val := by
        show t.val.length = _; rw [ht]; simp; omega
      apply WP.spec_bind (raw_spec self st.out t hb (by have := hb.2.2.2.2.2.1; omega))
      rintro ⟨r2, self1⟩ hraw
      simp only at hraw
      split_ifs at hraw with hroom
      · cases r2 with
        | Ok u => exact absurd rfl (hraw u)
        | Err e =>
          err_branch
          rw [if_pos (Or.inr (by rw [← hsz, ← htl]; exact hroom))]
          intro b h; cases h
      · obtain ⟨rfl, hH, hat', hsp', hs'⟩ := hraw
        rw [if_neg (not_or.mpr ⟨by rw [hd3, ← hsz]; omega, by rw [← hsz, ← htl]; exact hroom⟩)]
        show_branch
        simp only [branch_ok_eq, bind_ok]
        have hb2l : bytes2.val.length + 3 ≤ bytes.val.length := by rw [hb2, hb1']; simp; omega
        step as ⟨i4, hi4⟩
        step
        step as ⟨i5, hi5⟩
        simp only [NextPost]
        have hto : nats t.val = ((nats bytes.val).drop 3).take (v.val / 8) := by
          rw [ht, hb1', ← hsz]; simp [nats, List.map_take, List.map_drop]
        have htl' : (nats t.val).length = t.length := by simp
        obtain ⟨hB, hS, ein, el, ebm⟩ := out_step self self1 scratch st (nats t.val) hb hst hH
          (by rw [hat', htl']) (by rw [hat']; omega) hsp' hs'
        rw [hto] at hB hS
        refine ⟨by rw [hlast i5 hi5], ?_, by omega, by rw [hbl, ← hsz]; omega, hB, hS, ein, el, ebm⟩
        rw [hb2, hb1', List.drop_drop, hsz]
    · obtain ⟨rfl, rfl⟩ := hcut (by omega)
      err_branch
      rw [if_pos (Or.inl (by rw [hd3, ← hsz]; omega))]
      intro b h; cases h
  · have hd3 : (nats bytes.val).drop 3 = nats bytes1.val := by rw [hb1']; simp [nats, List.map_drop]
    rw [hd3]
    rcases hb1v : bytes1.val with _ | ⟨x, l⟩
    · rw [byte_nil bytes1 hb1v]
      simp only [bind_ok]
      err_branch
      intro b h; cases h
    rw [byte_cons bytes1 x l hb1v]
    simp only [bind_ok, nats, List.map_cons]
    show_branch
    simp only [branch_ok_eq, bind_ok]
    obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
    have hA2 : 2 * wild.apart ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.apart := by
      obtain ⟨h1, h2⟩ := usize_size_max
      simp only [wild.apart]; omega
    have hBM : wild.BLOCK_MAX = 131072 := rfl
    have hsp : self.out.spare.length = self.out.spare.val.length := rfl
    apply WP.spec_bind (blocks_room_spec self size (by omega) (by omega))
    rintro (e | e) he
    rotate_left
    · simp only at he
      err_branch
      rw [if_pos (by rw [← hsz, ← hat]; exact he)]
      intro b h; cases h
    simp only at he
    obtain ⟨he1, he2⟩ := he
    rw [if_neg (by rw [← hsz, ← hat]; omega)]
    show_branch
    simp only [branch_ok_eq, bind_ok, output.Out.room]
    have hel : e.val ≤ self.out.spare.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := self.at, «end» := e }
      self.out.spare (by show self.at.val ≤ e.val; omega) hel as ⟨s1, back, hs1, hs1l, hback⟩
    simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
    apply WP.spec_bind (core.slice.Slice.fill.spec _ s1 (some x) (by
      simp [core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone,
        core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone.clone]))
    rintro s2 ⟨hs2l, hs2v⟩
    have hb2l : (Slice.from l (by have := bytes1.property; rw [hb1v] at this; simp at this; omega) : Bytes).val.length + 3 ≤
        bytes.val.length := by
      simp only [Slice.from_val]
      have := congrArg List.length hb1v; simp at this; omega
    have hs1len : s1.length = size.val := by rw [hs1l]; show e.val - self.at.val = _; omega
    have hs1len' : s1.val.length = size.val := hs1len
    step as ⟨i4, hi4⟩
    step
    step as ⟨i5, hi5⟩
    simp only [NextPost]
    obtain ⟨hB, hS, ein, el, ebm⟩ := out_step self { self with out := { spare := back s2 }, «at» := e } scratch st
      (List.replicate size.val x.val) ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ hst (by
        show Holds (back s2).val _
        rw [hback, Slice.setSlice!_val, hat]
        refine holds_set _ _ _ _ hH (by rw [hs2v]; simp; exact hs1len) (fun j hj => ?_) (by simp; omega)
        rw [hs2v]
        simp only [List.length_replicate] at hj
        rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by simp; omega)]
        simp)
      (by show e.val = _; simp; omega) (by show e.val ≤ _; omega) (by show (back s2).length = _; rw [hback]; simp [Slice.length, List.length_setSlice!]) rfl
    rw [← hsz]
    have h4 : 4 ≤ bytes.val.length := by have := congrArg List.length hb1v; simp at this; omega
    refine ⟨by rw [hlast i5 hi5], ?_, by omega, by omega, hB, hS, ?_⟩
    swap
    · simp
    simp only [Slice.from_val]
    have := congrArg (List.drop 1) hb1v
    simp at this
    rw [← this, hb1', ← List.drop_one, List.drop_drop]
  · apply WP.spec_bind (take_spec bytes1 size)
    rintro ⟨r1, bytes2⟩ ⟨htake, hcut⟩
    have hd3 : ((nats bytes.val).drop 3).length = bytes1.val.length := by rw [hb1']; simp
    by_cases hs1 : size.val ≤ bytes1.val.length
    swap
    · obtain ⟨rfl, rfl⟩ := hcut (by omega)
      err_branch
      rw [if_pos (by rw [hd3, ← hsz]; omega)]
      intro b h; cases h
    obtain ⟨t, rfl, ht, hb2⟩ := htake hs1
    rw [if_neg (by rw [hd3, ← hsz]; omega)]
    show_branch
    simp only [branch_ok_eq, bind_ok]
    obtain ⟨hinv, hin6, hmax⟩ := hin
    have hil : self.input.length = self.input.val.length := rfl
    have hb2l : bytes2.val.length = bytes.val.length - 3 - size.val := by rw [hb2, hb1']; simp; omega
    have hBM : wild.BLOCK_MAX = 131072 := rfl
    have hbm := hb.2.2.2.2.2.1
    have hq1 : (Slice.len self.input).val = self.input.val.length := by simp
    have hq2 : (Slice.len bytes2).val = bytes2.val.length := by simp
    have hbl' : bytes.length = bytes.val.length := rfl
    step as ⟨e1, he1⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := i6, «end» := e1 } self.input
      (by show i6.val ≤ e1.val; omega) (by show e1.val ≤ self.input.length; omega) as ⟨fr, hfr1, hfr2⟩
    have htl : t.length = size.val := by
      show t.val.length = _; rw [ht]; simp; omega
    have hfrl : fr.length = size.val + 8 := by rw [hfr2]; show e1.val - i6.val = _; omega
    have hIn : BlockIn { self with frame := fr, base := i6 } t := by
      refine ⟨by show i6.val + fr.length ≤ self.input.length; omega, ?_, ?_, hmax⟩
      · show fr.val = (self.input.val.drop i6.val).take fr.length
        rw [hfr1, List.slice, hfrl]; congr 1; show e1.val - i6.val = _; omega
      · show fr.val.drop (fr.length - t.length) = t.val
        have key : ∀ (l : List Std.U8) (a b c d : Nat), a = c → b = d → (l.drop b).take a = (l.drop d).take c := by
          intros; subst_vars; rfl
        have hpos : i6.val + 8 = self.input.val.length - bytes.val.length + 3 := by omega
        rw [hfrl, htl, hfr1, List.slice, ht, hb1', hinv]
        simp only [List.drop_take, List.drop_drop]
        apply key <;> omega
    apply WP.spec_bind (block_spec { self with frame := fr, base := i6 } t scratch st hb hst hIn
      (by rw [htl, hfrl]) (by show fr.length ≤ _; omega) hg)
    rintro ⟨r2, self1, x2, scratch1⟩ ⟨hiff, hok⟩
    dsimp only at hiff hok
    have hnt : nats t.val = ((nats bytes.val).drop 3).take (v.val / 8) := by
      rw [ht, hb1', ← hsz]; simp [nats, List.map_take, List.map_drop]
    rw [hnt, ← hsz] at hiff hok
    rw [← hsz]
    cases hP : compressedBlock st self.block_max.val self.len.val (((nats bytes.val).drop 3).take size.val) with
    | none =>
      rw [hP] at hiff
      cases r2 with
      | Ok u => exact absurd (hiff.mp rfl) (by simp)
      | Err e =>
        err_branch
        intro b h; cases h
    | some st' =>
      rw [hP] at hiff hok
      obtain ⟨hS, hsp1, hs1⟩ := hok st' rfl
      have hr2 : r2 = .Ok () := hiff.mpr ⟨_, rfl⟩
      subst hr2
      show_branch
      simp only [branch_ok_eq, bind_ok]
      have hb2l3 : bytes2.val.length + 3 ≤ bytes.val.length := by omega
      step as ⟨i8, hi8⟩
      step
      step as ⟨i9, hi9⟩
      simp only [NextPost, Option.map_some]
      have e : self1.input = self.input ∧ self1.len = self.len ∧ self1.block_max = self.block_max := by
        rw [hs1]; simp
      obtain ⟨ein, el, ebm⟩ := e
      obtain ⟨_, hat0, hal, hroom, hap, hbm', hnz⟩ := hb
      have hlen := compressedBlock_size _ _ _ _ _ hP
      refine ⟨by rw [hlast i9 hi9], ?_, by omega, by omega,
        ⟨hS.1, hS.2.1, by rw [hS.2.1, el]; exact hlen, by rw [el, hsp1]; exact hroom, by rw [el]; exact hap,
          by rw [ebm]; exact hbm', hS.2.2.2.1⟩, hS, ein, el, ebm⟩
      rw [hb2, hb1', List.drop_drop]
  · rw [WP.spec_ok]
    intro b h; cases h

/-- The blocks `P` the RFC reads to the last against what `Blocks::run` returns. -/
def BlocksRunPost (self : Blocks) (bytes : Bytes) (P : Option (spec.Blocks × Nat))
    (r : core.result.Result Unit Error × Blocks × Bytes × Decoder) : Prop :=
  match P with
  | none => ∀ u, r.1 ≠ .Ok u
  | some (st', used) => r.1 = .Ok () ∧ r.2.2.1.val = bytes.val.drop used ∧ used ≤ bytes.length ∧
      BlocksOk r.2.1 st'.out ∧ r.2.1.input = self.input ∧ r.2.1.len = self.len ∧
      r.2.1.block_max = self.block_max

theorem readerIn_drop (self self1 : Blocks) (bytes bytes1 : Bytes) (used : Nat) (hin : ReaderIn self bytes)
    (hb1 : bytes1.val = bytes.val.drop used) (hu : used ≤ bytes.length) (he : self1.input = self.input) :
    ReaderIn self1 bytes1 := by
  obtain ⟨h1, h2, h3⟩ := hin
  have hl : bytes1.length = bytes.length - used := by
    show bytes1.val.length = bytes.val.length - used; rw [hb1]; simp
  unfold ReaderIn
  rw [he]
  refine ⟨?_, by omega, h3⟩
  rw [hb1, h1, List.drop_drop, hl]
  congr 1
  have : bytes.length ≤ self.input.length := by omega
  omega

/-- `Blocks::run` against the blocks of RFC 8878 section 3.1.1.2, from the reader to the last
block; `fuel` past the reader's length is enough for the RFC's count of blocks. -/
theorem blocks_run_loop_spec (self : Blocks) (bytes : Bytes) (scratch : Decoder) (st : spec.Blocks)
    (fuel : Nat) (hf : bytes.length < fuel) (hb : BlocksOk self st.out) (hst : StateOk self scratch st)
    (hin : ReaderIn self bytes) (hg : ∀ n, n ≤ 32768 → output.grants n = true) :
    Blocks.run_loop self bytes scratch ⦃ r =>
      BlocksRunPost self bytes (blocks self.block_max.val self.len.val fuel st (nats bytes.val)) r ⦄ := by
  induction hn : bytes.length using Nat.strong_induction_on generalizing self bytes scratch st fuel with
  | _ n ih =>
  subst hn
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  unfold Blocks.run_loop
  rw [loop]
  simp only [Blocks.run_loop.body]
  rw [Std.bind_assoc]
  apply WP.spec_bind (blocks_next_spec self bytes scratch st hb hst hin hg)
  rintro ⟨r, self1, bytes1, scratch1⟩ hnp
  show (Std.bind (Std.bind (core.result.Result.Insts.CoreOpsTry.branch _) _) _) ⦃ _ ⦄
  rw [Std.bind_assoc]
  simp only [blocks]
  revert hnp
  cases hP : blockStep st self.block_max.val self.len.val (nats bytes.val) with
  | none =>
    intro hnp
    simp only [NextPost] at hnp
    cases r with
    | Ok b => exact absurd rfl (hnp b)
    | Err e =>
      rw [branch_err_eq, bind_ok]
      simp only [residual_err_eq, bind_ok]
      rw [WP.spec_ok]
      intro u h; cases h
  | some x =>
    obtain ⟨st', last, used⟩ := x
    intro hnp
    obtain ⟨rfl, hb1, h3, hu, hB, hS, ein, el, ebm⟩ := hnp
    rw [branch_ok_eq, bind_ok]
    cases last with
    | true =>
      simp only [if_true, bind_ok]
      rw [WP.spec_ok]
      exact ⟨rfl, hb1, hu, hB, ein, el, ebm⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_ok]
      have hl1 : bytes1.length = bytes.length - used := by
        show bytes1.val.length = bytes.val.length - used; rw [hb1]; simp
      have hd : nats bytes1.val = (nats bytes.val).drop used := by rw [hb1]; simp [nats, List.map_drop]
      apply WP.spec_mono (ih bytes1.length (by omega) self1 bytes1 scratch1 st' f (by omega) hB hS
        (readerIn_drop self self1 bytes bytes1 used hin hb1 hu ein) rfl)
      rintro ⟨r2, self2, bytes2, scratch2⟩ hR
      rw [hd, el, ebm] at hR
      simp only [Option.map]
      revert hR
      cases blocks self.block_max.val self.len.val f st' ((nats bytes.val).drop used) with
      | none => exact id
      | some y =>
        obtain ⟨st'', used'⟩ := y
        rintro ⟨h1, h2, h3', h4, h5, h6, h7⟩
        refine ⟨h1, ?_, by omega, h4, by rw [h5, ein], by rw [h6, el], by rw [h7, ebm]⟩
        rw [h2, hb1, List.drop_drop]

end zstd_decoder
