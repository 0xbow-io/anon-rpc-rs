/-
`Blocks::sequences` of src/lib.rs against RFC 8878 section 3.1.1.3.2 (`sequences_spec`): the
block's Sequences_Section as `spec.sequencesSection` reads it, from Number_of_Sequences
(`sequence_count_spec`) and the three tables by their modes (`table_held_spec`) to the bitstream
that `Blocks::execute` decodes. Each table's 512 words hold the RFC's decoding table, its next
states numbered from the table's first word; `execBlock_shift` and `execBlock_drop` carry the
RFC's block, read from the bitstream's own bytes with states from 0, to the one `execute_spec`
reads in the frame. The flags and words a block leaves hold its tables for the next block's
Repeat_Mode (`TablesOk`). The `wild` models used here (`Wild::new`, `Wild::rest`) are those in
FunsExternal.lean, each checked against src/wild.rs by its Kani harness.
-/
module
public import ZstdDecoder.Proofs.Execute
public import ZstdDecoder.Spec.Section
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder.spec

/-- A cell whose next states are numbered from `f`. -/
def shiftCell (f : Nat) (c : Cell) : Cell := { c with next := c.next + f }

def addStates (F : Nat × Nat × Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (s.1 + F.1, s.2.1 + F.2.1, s.2.2 + F.2.2)

def addS (F : Nat × Nat × Nat) (X : SeqState) : SeqState := { X with states := addStates F X.states }

theorem readSequence_shift (bytes : List Nat) (p : Nat) (ll of ml : Cell) (st F : Nat × Nat × Nat)
    (last : Bool) :
    readSequence bytes p (shiftCell F.1 ll) (shiftCell F.2.1 of) (shiftCell F.2.2 ml) (addStates F st) last =
      let R := readSequence bytes p ll of ml st last
      { R with states := addStates F R.states } := by
  cases last <;> simp [readSequence, shiftCell, addStates] <;> omega

/-- Cells `R` numbered from `f` agree with the RFC's cells `C` of a table of `2^g` states. -/
def Agree (R C : Nat → Cell) (f g : Nat) : Prop := ∀ s < 2 ^ g, R (s + f) = shiftCell f (C s)

/-- The RFC's cells of a table of `2^g` states lead to states of the table. -/
def Inside (C : Nat → Cell) (g : Nat) : Prop := ∀ s < 2 ^ g, (C s).next + 2 ^ (C s).bits ≤ 2 ^ g

def StIn (st G : Nat × Nat × Nat) : Prop := st.1 < 2 ^ G.1 ∧ st.2.1 < 2 ^ G.2.1 ∧ st.2.2 < 2 ^ G.2.2

theorem readSequence_states (bytes : List Nat) (p : Nat) (L O M : Nat → Cell) (st G : Nat × Nat × Nat)
    (last : Bool) (hL : Inside L G.1) (hO : Inside O G.2.1) (hM : Inside M G.2.2) (hs : StIn st G) :
    StIn (readSequence bytes p (L st.1) (O st.2.1) (M st.2.2) st last).states G := by
  obtain ⟨h1, h2, h3⟩ := hs
  have b := fun q n => bitsBelow_lt bytes q n
  cases last
  · simp only [readSequence, Bool.false_eq_true, ↓reduceIte, StIn]
    refine ⟨?_, ?_, ?_⟩
    · have := hL _ h1; have := b ((p - (O st.2.1).extra - (M st.2.2).extra - (L st.1).extra)) (L st.1).bits; omega
    · have := hO _ h2
      have := b (p - (O st.2.1).extra - (M st.2.2).extra - (L st.1).extra - (L st.1).bits -
        (M st.2.2).bits) (O st.2.1).bits; omega
    · have := hM _ h3
      have := b (p - (O st.2.1).extra - (M st.2.2).extra - (L st.1).extra - (L st.1).bits) (M st.2.2).bits
      omega
  · simp only [readSequence, ↓reduceIte]; exact ⟨h1, h2, h3⟩

theorem seqStep_shift (bytes : List Nat) (start cap : Nat) (L O M Lr Or Mr : Nat → Cell)
    (F G : Nat × Nat × Nat) (hL : Agree Lr L F.1 G.1) (hO : Agree Or O F.2.1 G.2.1)
    (hM : Agree Mr M F.2.2 G.2.2) (last : Bool) (X : SeqState) (hs : StIn X.states G) :
    seqStep bytes start cap Lr Or Mr last (addS F X) = (seqStep bytes start cap L O M last X).map (addS F) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have e : readSequence bytes X.p (Lr (X.states.1 + F.1)) (Or (X.states.2.1 + F.2.1))
      (Mr (X.states.2.2 + F.2.2)) (addStates F X.states) last =
      let R := readSequence bytes X.p (L X.states.1) (O X.states.2.1) (M X.states.2.2) X.states last
      { R with states := addStates F R.states } := by
    rw [hL _ h1, hO _ h2, hM _ h3]; exact readSequence_shift _ _ _ _ _ _ _ _
  unfold seqStep
  simp only [addS, addStates] at e ⊢
  simp only [e]
  generalize readSequence bytes X.p (L X.states.1) (O X.states.2.1) (M X.states.2.2) X.states last = R
  split_ifs <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split_ifs <;> rfl

theorem seqStep_states (bytes : List Nat) (start cap : Nat) (L O M : Nat → Cell) (G : Nat × Nat × Nat)
    (hL : Inside L G.1) (hO : Inside O G.2.1) (hM : Inside M G.2.2) (last : Bool) (X Y : SeqState)
    (hs : StIn X.states G) (h : seqStep bytes start cap L O M last X = some Y) : StIn Y.states G := by
  have := readSequence_states bytes X.p L O M X.states G last hL hO hM hs
  unfold seqStep at h
  dsimp only at h
  split_ifs at h
  split at h
  · cases h
  · split at h
    · cases h
    · split_ifs at h
      simp only [Option.some.injEq] at h
      rw [← h]; exact this

/-- The run with cells and states numbered from `F` is the RFC's run, its states shifted. -/
theorem seqRun_shift (bytes : List Nat) (start cap : Nat) (L O M Lr Or Mr : Nat → Cell)
    (F G : Nat × Nat × Nat) (hL : Agree Lr L F.1 G.1) (hO : Agree Or O F.2.1 G.2.1)
    (hM : Agree Mr M F.2.2 G.2.2) (iL : Inside L G.1) (iO : Inside O G.2.1) (iM : Inside M G.2.2)
    (n : Nat) (X : SeqState) (hs : StIn X.states G) :
    seqRun bytes start cap Lr Or Mr n (addS F X) = (seqRun bytes start cap L O M n X).map (addS F) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    simp only [seqRun]
    rw [seqStep_shift bytes start cap L O M Lr Or Mr F G hL hO hM _ X hs]
    cases hY : seqStep bytes start cap L O M (decide (n = 0)) X with
    | none => rfl
    | some Y =>
      simp only [Option.map_some]
      exact ih Y (seqStep_states bytes start cap L O M G iL iO iM _ X Y hs hY)

end zstd_decoder.spec

namespace zstd_decoder


theorem sequence_count_spec (block : Bytes) :
    sequence_count block ⦃ r => match spec.seqCount (nats block.val) with
      | none => ∃ e, r.1 = .Err e
      | some (n, k) => (∃ v : Std.Usize, r.1 = .Ok v ∧ v.val = n) ∧ r.2.val = block.val.drop k ⦄ := by
  unfold sequence_count
  rcases hb : block.val with _ | ⟨x, l⟩
  · rw [byte_nil block hb]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, nats, spec.seqCount]
  · rw [byte_cons block x l hb]
    apply spec_ok_bind
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok x : core.result.Result Std.U8 Error)) _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift]
    apply spec_ok_bind
    apply spec_ok_bind
    have hfv := core.convert.num.FromUsizeU8.from_val_eq x
    generalize core.convert.num.FromUsizeU8.from x = f at hfv ⊢
    have hx : x.val < 256 := by scalar_tac
    have hn : nats block.val = x.val :: nats l := by rw [hb]; rfl
    have hl : l.length ≤ Usize.max := by have := block.property; rw [hb] at this; simp at this; omega
    rw [if_pos (show (0#usize) ≤ f from (by show (0#usize).val ≤ f.val; simp))]
    by_cases h1 : x.val < 128
    · rw [if_pos (show f < 128#usize from (by show f.val < (128#usize).val; simp; omega)), WP.spec_ok]
      simp only [nats, List.map_cons, spec.seqCount, if_pos h1]
      exact ⟨⟨f, rfl, hfv⟩, by simp [hb]⟩
    rw [if_neg (show ¬ f < 128#usize from (by show ¬ f.val < (128#usize).val; simp; omega)),
      if_pos (show 128#usize ≤ f from (by show (128#usize).val ≤ f.val; simp; omega))]
    by_cases h2 : x.val < 255
    · rw [if_pos (show f < 255#usize from (by show f.val < (255#usize).val; simp; omega))]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1, _hi1⟩
      case hy => simp; rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hUS : 2 ^ 32 ≤ Usize.size := by
        obtain ⟨h1, h2⟩ := usize_size_max
        have hsz' : UScalar.size .Usize = Usize.size := by
          rw [UScalar.size_def, Usize.size_def]; simp [UScalarTy.Usize_numBits_eq, Usize.numBits]
        omega
      have hi1v : i1.val = (x.val - 128) * 256 := by
        rw [hi1, hi, hfv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      rcases l with _ | ⟨y, l'⟩
      · rw [byte_nil _ (by simp)]
        apply spec_ok_bind
        show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Err CUT : core.result.Result Std.U8 Error)) _) ⦃ _ ⦄
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_ok_bind
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        apply WP.spec_bind (Pₘ := fun r => r = core.result.Result.Err CUT)
        · apply spec_ok_bind; rw [WP.spec_ok]
        rintro r rfl
        rw [WP.spec_ok]
        simp only [nats, List.map_cons, List.map_nil, spec.seqCount, if_neg h1, if_pos h2]
        exact ⟨_, rfl⟩
      · rw [byte_cons _ y l' (by simp)]
        apply spec_ok_bind
        show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok y : core.result.Result Std.U8 Error)) _) ⦃ _ ⦄
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_ok_bind
        simp only [lift]
        have hy : y.val < 256 := by scalar_tac
        have hyv := core.convert.num.FromUsizeU8.from_val_eq y
        generalize core.convert.num.FromUsizeU8.from y = g at hyv ⊢
        step as ⟨i2, hi2⟩
        simp only [nats, List.map_cons, spec.seqCount, if_neg h1, if_pos h2]
        refine ⟨⟨i2, rfl, by rw [hi2, hi1v, hyv]⟩, by simp [hb]⟩
    · rw [if_neg (show ¬ f < 255#usize from (by show ¬ f.val < (255#usize).val; simp; omega))]
      have hx255 : x.val = 255 := by omega
      apply WP.spec_bind (integer_spec (Slice.from l hl) 2#usize (by simp))
      rintro ⟨r1, block2⟩ ⟨hok, hcut⟩
      try simp only [Slice.from_val] at hok hcut
      by_cases h2l : 2 ≤ l.length
      · obtain ⟨v, hv1, hv, hrest⟩ := hok (by simp; omega)
        try simp only at hv1 hrest
        subst hv1
        show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok v : core.result.Result Std.U64 Error)) _) ⦃ _ ⦄
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_ok_bind
        step with low_val as ⟨w, hw⟩
        have hcv : (UScalar.cast UScalarTy.Usize w).val = w.val := by
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
        generalize UScalar.cast UScalarTy.Usize w = cw at hcv ⊢
        obtain ⟨c, d, l', rfl⟩ : ∃ c d l', l = c :: d :: l' := by
          rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
          · simp at h2l
          · simp at h2l
          · exact ⟨c, d, l', rfl⟩
        have hc : c.val < 256 := by scalar_tac
        have hd : d.val < 256 := by scalar_tac
        have hcd : w.val = c.val + 256 * d.val := by
          rw [hw, hv]; simp [nats, spec.le]; omega
        have := usize_ge32
        step as ⟨i1, hi1⟩
        have hn3 : nats (x :: c :: d :: l') = x.val :: c.val :: d.val :: nats l' := rfl
        rw [hn3]
        simp only [spec.seqCount, if_neg h1, if_neg h2]
        refine ⟨⟨i1, rfl, by rw [hi1, hcv, hcd]⟩, by simp only [hrest]; rfl⟩
      · obtain ⟨hr, -⟩ := hcut (by simp; omega)
        try simp only at hr
        subst hr
        show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Err CUT : core.result.Result Std.U64 Error)) _) ⦃ _ ⦄
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_ok_bind
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        apply WP.spec_bind (Pₘ := fun r => r = core.result.Result.Err CUT)
        · apply spec_ok_bind; rw [WP.spec_ok]
        rintro r rfl
        rw [WP.spec_ok]
        rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
        · simp only [nats, List.map_cons, List.map_nil, spec.seqCount, if_neg h1, if_neg h2]
          exact ⟨_, rfl⟩
        · simp only [nats, List.map_cons, List.map_nil, spec.seqCount, if_neg h1, if_neg h2]
          exact ⟨_, rfl⟩
        · simp at h2l

end zstd_decoder

namespace zstd_decoder

theorem seqCell_word (lo ex base bits : Nat) (hlo : lo < 2 ^ 32) (hex : ex < 256) (hb : base < 2 ^ 16)
    (hbits : bits < 256) :
    seqCell (lo + 2 ^ 56 * ex + 2 ^ 32 * base + 2 ^ 48 * bits) = ⟨lo, ex, bits, base⟩ := by
  simp only [seqCell, spec.Cell.mk.injEq]
  omega

theorem seqCell_cellWord (c : Codes) (hc : CodesOk c) (codes : List (Nat × Nat))
    (hv : c.values.val.map (fun p => (p.1.val, p.2.val)) = codes) (first log : Nat) (cs : List Int)
    (i : Nat) (hsym : spec.stateSym log cs i < c.values.length)
    (hb : spec.stateBase log cs i + first < 2 ^ 16) (hbits : spec.stateBits log cs i < 256) :
    seqCell (cellWord c.words first log cs i) = spec.shiftCell first (spec.fseCell codes log cs i) := by
  obtain ⟨hl, -, hw⟩ := hc
  have hsl : spec.stateSym log cs i < c.values.val.length := hsym
  have e := hw (spec.stateSym log cs i) (by omega)
  have hlo := (c.values.val[spec.stateSym log cs i]!).1.hBounds
  have hex := (c.values.val[spec.stateSym log cs i]!).2.hBounds
  unfold cellWord
  rw [e]
  rw [seqCell_word _ _ _ _ (by scalar_tac) (by scalar_tac) hb hbits]
  simp only [spec.shiftCell, spec.fseCell, ← hv, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hsl, Option.map_some, Option.getD_some]
  rw [getElem!_pos c.values.val _ hsl]

end zstd_decoder

namespace zstd_decoder

theorem append_get!_left {α : Type} [Inhabited α] (a b : List α) (i : Nat) (h : i < a.length) :
    (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i h, List.getElem_append_left h]

theorem append_get!_right {α : Type} [Inhabited α] (a b : List α) (i : Nat) (h : a.length ≤ i) :
    (a ++ b)[i]! = b[i - a.length]! := by
  by_cases h2 : i < a.length + b.length
  · rw [getElem!_pos _ i (by simp; omega), getElem!_pos b _ (by omega), List.getElem_append_right h]
  · rw [getElem!_neg _ i (by simp; omega), getElem!_neg b _ (by omega)]

theorem first_chunk_mut_some {T : Type} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.first_chunk_mut N s ⦃ r => ∃ a : Std.Array T N, r.1 = some a ∧
      a.val = s.val.take N.val ∧ ∀ a' : Std.Array T N, (r.2 (some a')).val = a'.val ++ s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.first_chunk_mut core.slice.Slice.first_chunk
  rw [dif_pos h]
  apply spec_ok_bind
  rw [WP.spec_ok]
  refine ⟨_, rfl, by simp, fun a' => ?_⟩
  have ha := a'.property
  have hs := s.property
  simp only
  rw [dif_pos (by simp [ha]; have : s.length = s.val.length := rfl; omega)]
  simp [Slice.from_val]

/-- `Tables::part k`: the 512 words of table `k` from word `512 k`, and the back function that puts
them back in place. -/
theorem part_spec (t : Tables) (k : Std.Usize) (hk : k.val < 3) :
    Tables.part t k ⦃ r => r.1.2.val = 512 * k.val ∧
      (∀ i < 512, r.1.1.val[i]! = t.entries.val[512 * k.val + i]!) ∧
      ∀ a : Std.Array Std.U64 512#usize, ∀ j, (r.2 a).entries.val[j]! =
        if 512 * k.val ≤ j ∧ j < 512 * k.val + 512 then a.val[j - 512 * k.val]! else t.entries.val[j]! ⦄ := by
  unfold Tables.part
  step as ⟨first, hf, _hf⟩
  case hy => simp [STATE_BITS]; rcases System.Platform.numBits_eq with h | h <;> omega
  have hfv : first.val = 512 * k.val := by
    rw [hf, state_bits_val, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)]; ring
  have hel : t.entries.val.length = 2048 := t.entries.property
  step*
  step with first_chunk_mut_some 512#usize s (by simp; have : s.length = s.val.length := rfl; omega) as ⟨o, fb, a0, ho, ha0, hfb⟩
  subst ho
  simp only []
  simp only [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by scalar_tac)]
  apply spec_ok_bind
  simp only [core.result.Result.expect]
  apply spec_ok_bind
  rw [WP.spec_ok]
  have hsl : s.val.length = 2048 - 512 * k.val := by rw [s_post]; simp [hel, hfv]
  refine ⟨?_, fun i hi => ?_, fun a j => ?_⟩
  · simp only [UScalar.cast_val_eq]; rw [Nat.mod_eq_of_lt (by simp [U16.numBits]; omega)]; exact hfv
  · rw [ha0, s_post, hfv, getElem!_pos _ i (by simp; omega), getElem!_pos t.entries.val _ (by omega)]
    simp
  · simp only []
    rw [s_post2, hfb, setSlice_get!]
    have hal : a.val.length = 512 := a.property
    by_cases hj : 512 * k.val ≤ j ∧ j < 512 * k.val + 512
    · rw [if_pos (by simp [hal, hsl]; omega), if_pos hj, hfv, append_get!_left _ _ _ (by omega)]
    · rw [if_neg hj]
      by_cases hj2 : 512 * k.val ≤ j ∧ j < 2048
      · rw [if_pos (by simp [hal, hsl]; omega), hfv, append_get!_right _ _ _ (by omega), s_post, hfv]
        rw [getElem!_pos _ _ (by simp [hel, hal]; omega), getElem!_pos t.entries.val j (by omega)]
        simp only [List.getElem_drop]; congr 1; simp only [hal]; omega
      · rw [if_neg (by simp [hal, hsl, hfv]; omega)]

end zstd_decoder

namespace zstd_decoder
open spec

def addP (k : Nat) (X : SeqState) : SeqState := { X with p := k + X.p }

theorem readSequence_drop (l : List Std.U8) (S p : Nat) (ll of ml : Cell) (st : Nat × Nat × Nat)
    (last : Bool) (h : (readSequence (nats (l.drop S)) p ll of ml st last).used ≤ p) :
    readSequence (nats l) (8 * S + p) ll of ml st last = readSequence (nats (l.drop S)) p ll of ml st last := by
  have e : ∀ q n, n ≤ q → bitsBelow (nats l) (8 * S + q) n = bitsBelow (nats (l.drop S)) q n :=
    fun q n hq => bitsBelow_drop l S q n hq
  have h1 : 8 * S + p - of.extra = 8 * S + (p - of.extra) := by
    cases last <;> simp [readSequence] at h <;> omega
  have h2 : 8 * S + (p - of.extra) - ml.extra = 8 * S + (p - of.extra - ml.extra) := by
    cases last <;> simp [readSequence] at h <;> omega
  have h3 : 8 * S + (p - of.extra - ml.extra) - ll.extra = 8 * S + (p - of.extra - ml.extra - ll.extra) := by
    cases last <;> simp [readSequence] at h <;> omega
  cases last
  · simp only [readSequence, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have h4 : 8 * S + (p - of.extra - ml.extra - ll.extra) - ll.bits =
        8 * S + (p - of.extra - ml.extra - ll.extra - ll.bits) := by omega
    have h5 : 8 * S + (p - of.extra - ml.extra - ll.extra - ll.bits) - ml.bits =
        8 * S + (p - of.extra - ml.extra - ll.extra - ll.bits - ml.bits) := by omega
    rw [h1, h2, h3, h4, h5, e _ _ (by omega), e _ _ (by omega), e _ _ (by omega), e _ _ (by omega),
      e _ _ (by omega), e _ _ (by omega)]
  · simp only [readSequence, ↓reduceIte] at h ⊢
    rw [h1, h2, e _ _ (by omega), e _ _ (by omega), e _ _ (by omega)]

theorem readSequence_used (b1 b2 : List Nat) (p1 p2 : Nat) (ll of ml : Cell) (st : Nat × Nat × Nat)
    (last : Bool) : (readSequence b1 p1 ll of ml st last).used = (readSequence b2 p2 ll of ml st last).used := by
  cases last <;> simp [readSequence]

theorem seqStep_drop (l : List Std.U8) (S cap : Nat) (L O M : Nat → Cell) (last : Bool) (X : SeqState) :
    seqStep (nats l) (8 * S) cap L O M last (addP (8 * S) X) =
      (seqStep (nats (l.drop S)) 0 cap L O M last X).map (addP (8 * S)) := by
  unfold seqStep
  simp only [addP]
  have hu := readSequence_used (nats l) (nats (l.drop S)) (8 * S + X.p) X.p (L X.states.1) (O X.states.2.1)
    (M X.states.2.2) X.states last
  simp only [Nat.zero_add]
  generalize hR : readSequence (nats (l.drop S)) X.p (L X.states.1) (O X.states.2.1) (M X.states.2.2)
      X.states last = R at hu
  by_cases hp : X.p < R.used
  · have c1 : 8 * S + X.p < 8 * S + (readSequence (nats l) (8 * S + X.p) (L X.states.1) (O X.states.2.1)
        (M X.states.2.2) X.states last).used := by rw [hu]; omega
    simp only [c1, hp, ↓reduceIte, Option.map_none]
  · have c1 : ¬ 8 * S + X.p < 8 * S + (readSequence (nats l) (8 * S + X.p) (L X.states.1) (O X.states.2.1)
        (M X.states.2.2) X.states last).used := by rw [hu]; omega
    simp only [c1, hp, ↓reduceIte]
    have hr := readSequence_drop l S X.p (L X.states.1) (O X.states.2.1) (M X.states.2.2) X.states last
      (by rw [hR]; omega)
    rw [hR] at hr
    simp only [hr]
    split <;> try rfl
    split <;> try rfl
    split_ifs <;> try rfl
    simp only [Option.map_some, Option.some.injEq, addP]
    congr 1; omega

theorem seqRun_drop (l : List Std.U8) (S cap : Nat) (L O M : Nat → Cell) (n : Nat) (X : SeqState) :
    seqRun (nats l) (8 * S) cap L O M n (addP (8 * S) X) =
      (seqRun (nats (l.drop S)) 0 cap L O M n X).map (addP (8 * S)) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    simp only [seqRun]
    rw [seqStep_drop]
    cases seqStep (nats (l.drop S)) 0 cap L O M (decide (n = 0)) X with
    | none => rfl
    | some Y => exact ih Y

/-- The block's sequences read from the frame's bytes past the `S` bytes before the bitstream are
the sequences read from the bitstream's own bytes. -/
theorem execBlock_drop (l : List Std.U8) (S t cap : Nat) (L O M : Nat → Cell) (F logs : Nat × Nat × Nat)
    (count : Nat) (h out lits) :
    execBlock (nats l) (8 * S) (8 * S + t) cap L O M F logs count h out lits =
      execBlock (nats (l.drop S)) 0 t cap L O M F logs count h out lits := by
  unfold execBlock
  by_cases ht : t < logs.1 + logs.2.1 + logs.2.2
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]
    have e1 := bitsBelow_drop l S t logs.1 (by omega)
    have e2 := bitsBelow_drop l S (t - logs.1) logs.2.1 (by omega)
    have e3 := bitsBelow_drop l S (t - logs.1 - logs.2.1) logs.2.2 (by omega)
    have r1 : 8 * S + t - logs.1 = 8 * S + (t - logs.1) := by omega
    have r2 : 8 * S + (t - logs.1) - logs.2.1 = 8 * S + (t - logs.1 - logs.2.1) := by omega
    have r3 : 8 * S + (t - logs.1 - logs.2.1) - logs.2.2 = 8 * S + (t - logs.1 - logs.2.1 - logs.2.2) := by
      omega
    simp only [r1, r2, r3, e1, e2, e3]
    have hX := seqRun_drop l S cap L O M count
      ⟨t - logs.1 - logs.2.1 - logs.2.2, (F.1 + bitsBelow (nats (l.drop S)) t logs.1,
        F.2.1 + bitsBelow (nats (l.drop S)) (t - logs.1) logs.2.1,
        F.2.2 + bitsBelow (nats (l.drop S)) (t - logs.1 - logs.2.1) logs.2.2), h, out, lits⟩
    simp only [addP] at hX
    rw [hX]
    cases seqRun (nats (l.drop S)) 0 cap L O M count _ with
    | none => rfl
    | some X =>
      simp only [Option.map_some, addP]
      by_cases hc : X.p = 0 ∧ X.out.length + X.lits.length ≤ cap
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]

/-- The block's sequences with cells and states numbered from `F` are the RFC's, numbered from 0. -/
theorem execBlock_shift (bytes : List Nat) (start top cap : Nat) (L O M Lr Or Mr : Nat → Cell)
    (F G : Nat × Nat × Nat) (hL : Agree Lr L F.1 G.1) (hO : Agree Or O F.2.1 G.2.1)
    (hM : Agree Mr M F.2.2 G.2.2) (iL : Inside L G.1) (iO : Inside O G.2.1) (iM : Inside M G.2.2)
    (count : Nat) (h out lits) :
    execBlock bytes start top cap Lr Or Mr F G count h out lits =
      execBlock bytes start top cap L O M (0, 0, 0) G count h out lits := by
  unfold execBlock
  split_ifs with ht
  · rfl
  · have hX := seqRun_shift bytes start cap L O M Lr Or Mr F G hL hO hM iL iO iM count
      ⟨top - G.1 - G.2.1 - G.2.2, (bitsBelow bytes top G.1, bitsBelow bytes (top - G.1) G.2.1,
        bitsBelow bytes (top - G.1 - G.2.1) G.2.2), h, out, lits⟩
      ⟨bitsBelow_lt _ _ _, bitsBelow_lt _ _ _, bitsBelow_lt _ _ _⟩
    simp only [addS, addStates] at hX
    simp only [Nat.zero_add]
    rw [show F.1 + bitsBelow bytes top G.1 = bitsBelow bytes top G.1 + F.1 by omega,
      show F.2.1 + bitsBelow bytes (top - G.1) G.2.1 = bitsBelow bytes (top - G.1) G.2.1 + F.2.1 by omega,
      show F.2.2 + bitsBelow bytes (top - G.1 - G.2.1) G.2.2 =
        bitsBelow bytes (top - G.1 - G.2.1) G.2.2 + F.2.2 by omega, hX]
    cases seqRun bytes start cap L O M count _ with
    | none => rfl
    | some X => rfl

end zstd_decoder

namespace zstd_decoder
open spec

theorem countsLoop_len (cap : Nat) (bytes : List Nat) (fuel p left : Nat) (acc cs : List Int) (q : Nat)
    (h : countsLoop cap bytes fuel p left acc = .ok cs q) : cs.length ≤ cap := by
  induction fuel generalizing p left acc with
  | zero => simp [countsLoop] at h
  | succ f ih =>
    simp only [countsLoop] at h
    split at h
    · split at h
      · cases h
      · rename_i h1; cases h; omega
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · exact ih _ _ _ h
          · split at h
            · cases h
            · exact ih _ _ _ h

theorem readCounts_len (cap maxLog : Nat) (bytes : List Nat) (log : Nat) (cs : List Int) (used : Nat)
    (h : readCounts cap maxLog bytes = .ok log cs used) : cs.length ≤ cap := by
  simp only [readCounts] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i cs' p hl
      split at h
      · cases h
      · cases h; exact countsLoop_len _ _ _ _ _ _ _ _ hl

/-- A table of 512 words from word `first` on holds the RFC's table `T`: each state's cell, its
next state numbered from `first`, and cells meeting `C`. -/
def HeldA (C : Cell → Prop) (a : Std.Array Std.U64 512#usize) (first : Nat) (T : SeqTable) : Prop :=
  T.log ≤ 9 ∧ (∀ s < 2 ^ T.log, seqCell (a.val[s]!).val = shiftCell first (T.cell s)) ∧
    Inside T.cell T.log ∧ ∀ s < 2 ^ T.log, C (T.cell s)

/-- The code set `c` is the RFC's kind `K`. -/
def KindOk (c : Codes) (K : CodeKind) : Prop :=
  CodesOk c ∧ DefaultOk c ∧ c.values.val.map (fun p => (p.1.val, p.2.val)) = K.codes ∧
    ints c.counts = K.counts ∧ c.log.val = K.log ∧ c.max_log.val = K.maxLog

/-- The cells of a distribution's table. -/
theorem fse_held (c : Codes) (K : CodeKind) (hK : KindOk c K) (C : Cell → Prop)
    (hC : ∀ x ∈ K.codes, ∀ b ≤ 9, ∀ n, C ⟨x.1, x.2, b, n⟩) (log : Nat) (cs : List Int)
    (h4 : 4 ≤ log) (h9 : log ≤ 9) (hf : Fills log cs) (hv : ∀ x ∈ cs, -1 ≤ x)
    (hcl : cs.length ≤ K.codes.length) (first : Nat) (hfirst : first ≤ 1536)
    (a : Std.Array Std.U64 512#usize)
    (ha : ∀ i < 2 ^ log, (a.val[i]!).val = cellWord c.words first log cs i) :
    HeldA C a first (fseTable K log cs) := by
  obtain ⟨hc, -, hv', -, -, -⟩ := hK
  have hvl : c.values.length = K.codes.length := by
    rw [← hv']; simp [Slice.length]
  have h256 : K.codes.length ≤ 256 := by have := hc.1; omega
  have hp9 : 2 ^ log ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) h9
  refine ⟨h9, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨-, hb1, hb2⟩ := cell_bounds log h4 cs hf hv (by omega) s hs
    have hsym := (cell_facts log h4 cs hf hv s hs).1
    rw [ha s hs]
    exact seqCell_cellWord c hc K.codes hv' first log cs s (by omega)
      (by have := Nat.one_le_two_pow (n := stateBits log cs s); omega) (by omega)
  · obtain ⟨-, -, hb2⟩ := cell_bounds log h4 cs hf hv (by omega) s hs
    exact hb2
  · have hsym := (cell_facts log h4 cs hf hv s hs).1
    obtain ⟨-, hb1, -⟩ := cell_bounds log h4 cs hf hv (by omega) s hs
    simp only [fseTable, fseCell]
    have hm : K.codes.getD (stateSym log cs s) (0, 0) ∈ K.codes := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hC _ hm _ (by omega) _

/-- What a table's flag and words hold before the block: no table, or the RFC's table `T`. -/
def Prev (C : Cell → Prop) (a : Std.Array Std.U64 512#usize) (first : Nat) :
    Option SeqTable → Option Std.U8 → Prop
  | none, none => True
  | some T, some l => T.log = l.val ∧ HeldA C a first T
  | _, _ => False

/-- `table` reads the RFC's table of section 3.1.1.3.2.1 for its mode. -/
theorem table_held_spec (c : Codes) (K : CodeKind) (hK : KindOk c K) (C : Cell → Prop)
    (hC : ∀ x ∈ K.codes, ∀ b ≤ 9, ∀ n, C ⟨x.1, x.2, b, n⟩) (modes : Std.U8) (tb : Option Std.U8)
    (prev : Option SeqTable) (t : Std.Array Std.U64 512#usize) (first : Std.U16)
    (hfirst : first.val ≤ 1024) (hprev : Prev C t first.val prev tb)
    (block : Bytes) (hm : 8 * block.length + 16 ≤ Usize.max) :
    table c modes tb (t, first) block ⦃ r =>
      match readTable K (modes.val % 4) prev (nats block.val) with
      | none => ∃ e, r.1 = .Err e
      | some (T, rest) => ∃ l : Std.U8, r.1 = .Ok l ∧ T.log = l.val ∧ r.2.1 = some l ∧
          nats r.2.2.2.val = rest ∧ (∃ j, r.2.2.2.val = block.val.drop j) ∧ HeldA C r.2.2.1 first.val T ⦄ := by
  have hK' := hK
  obtain ⟨hc, hd, hv', hcs, hlog, hml⟩ := hK'
  have hvl : c.values.length = K.codes.length := by
    rw [← hv']; simp [Slice.length]
  apply WP.spec_mono (table_spec c hc hd modes tb t first (by omega) block hm)
  intro r hr
  generalize hmv : modes.val % 4 = mv at hr
  have hmv4 : mv < 4 := by omega
  match mv, hmv4 with
  | 0, _ =>
    obtain ⟨h1, h2, h3, h4⟩ := hr
    obtain ⟨d4, d9, dcl, dv, dF⟩ := hd
    simp only [readTable]
    refine ⟨c.log, h1, by simp [fseTable, hlog], h2, by rw [h3], ⟨0, by rw [h3]; rfl⟩, ?_⟩
    rw [← hcs, ← hlog]
    exact fse_held c K hK C hC c.log.val (ints c.counts) d4 d9 dF dv
      (by simp [ints]; have : c.counts.length = c.counts.val.length := rfl; omega) first.val (by omega) _ h4
  | 1, _ =>
    simp only [readTable]
    rcases hb : block.val with _ | ⟨b, rest⟩
    · rw [hb] at hr; simp only [nats, List.map_nil]; exact ⟨_, hr.1⟩
    · rw [hb] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      simp only [nats, List.map_cons]
      by_cases hbl : b.val < K.codes.length
      · rw [if_pos hbl]
        obtain ⟨e1, e2, e3⟩ := h2 (by omega)
        refine ⟨0#u8, e1, rfl, e2, by rw [h1], ⟨1, by rw [h1]; rfl⟩, by simp only [Nat.zero_le], fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
        · have hs0 : s = 0 := by simp at hs; omega
          subst hs0
          have hw := hc.2.2 b.val (by have := hc.1; omega)
          have hbv : b.val < c.values.val.length := by have : c.values.length = c.values.val.length := rfl; omega
          have hlo := (c.values.val[b.val]!).1.hBounds
          have hex := (c.values.val[b.val]!).2.hBounds
          rw [e3, hw]
          rw [show (c.values.val[b.val]!).1.val + 2 ^ 56 * (c.values.val[b.val]!).2.val + 2 ^ 32 * first.val =
            (c.values.val[b.val]!).1.val + 2 ^ 56 * (c.values.val[b.val]!).2.val + 2 ^ 32 * first.val +
              2 ^ 48 * 0 by ring]
          rw [seqCell_word _ _ _ _ (by scalar_tac) (by scalar_tac) (by omega) (by omega)]
          simp only [shiftCell, ← hv', List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hbv, Option.map_some, Option.getD_some, Nat.zero_add]
          rw [getElem!_pos c.values.val _ hbv]
        · simp
        · have hm : K.codes.getD b.val (0, 0) ∈ K.codes := by
            rw [List.getD_eq_getElem _ _ hbl]; exact List.getElem_mem _
          exact hC _ hm 0 (by omega) 0
      · rw [if_neg hbl]
        exact ⟨_, (h3 (by omega)).1⟩
  | 2, _ =>
    simp only [readTable]
    rw [← hvl, ← hml]
    revert hr
    cases hR : readCounts c.values.length c.max_log.val (nats block.val) with
    | ok log cs used =>
      intro hr
      obtain ⟨h1, h2, h3⟩ := hr
      obtain ⟨r5, r9, rv, -, -⟩ := readCounts_ok _ _ _ _ _ _ hR
      have rl := readCounts_len _ _ _ _ _ _ hR
      simp only
      by_cases hF : Fills log cs
      · rw [if_pos hF]
        obtain ⟨⟨l, e1, e2, e3⟩, e4⟩ := h2 hF
        refine ⟨l, e1, by simp [fseTable, e3], e2, by rw [h1]; simp [nats], ⟨used, h1⟩, ?_⟩
        exact fse_held c K hK C hC log cs (by omega) (by have := hc.2.1; omega) hF rv (by omega)
          first.val (by omega) _ e4
      · rw [if_neg hF]; exact ⟨_, (h3 hF).1⟩
    | counts => intro hr; exact ⟨_, hr.1⟩
    | cut => intro hr; exact ⟨_, hr.1⟩
  | 3, _ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    simp only [readTable]
    unfold Prev at hprev
    rcases prev with _ | T <;> rcases tb with _ | l
    · exact h5 rfl
    · exact hprev.elim
    · exact hprev.elim
    · obtain ⟨hT, hH⟩ := hprev
      simp only [Option.map_some]
      exact ⟨l, h4 l rfl, hT, h1, by rw [h3], ⟨0, by rw [h3]; rfl⟩, by rw [h2]; exact hH⟩

end zstd_decoder

namespace zstd_decoder
open spec

/-- Part `k` of the tables holds the RFC's table `T`. -/
def HeldE (C : Cell → Prop) (entries : Std.Array Std.U64 2048#usize) (k : Nat) (T : SeqTable) : Prop :=
  T.log ≤ 9 ∧ (∀ s < 2 ^ T.log, seqCell (entries.val[512 * k + s]!).val = shiftCell (512 * k) (T.cell s)) ∧
    Inside T.cell T.log ∧ ∀ s < 2 ^ T.log, C (T.cell s)

def PrevE (C : Cell → Prop) (entries : Std.Array Std.U64 2048#usize) (k : Nat) :
    Option SeqTable → Option Std.U8 → Prop
  | none, none => True
  | some T, some l => T.log = l.val ∧ HeldE C entries k T
  | _, _ => False

/-- The tables flags and words hold the RFC's tables of the last block with sequences. -/
def TablesOk (tb : Std.Array (Option Std.U8) 3#usize) (entries : Std.Array Std.U64 2048#usize)
    (R : Repeats) : Prop :=
  PrevE LengthCell entries 0 R.literals tb.val[0]! ∧ PrevE OffsetCell entries 1 R.offsets tb.val[1]! ∧
    PrevE LengthCell entries 2 R.lengths tb.val[2]!

theorem pow_log_le {g : Nat} (h : g ≤ 9) : 2 ^ g ≤ 512 :=
  (Nat.pow_le_pow_right (by omega) h).trans (by norm_num)

theorem prevA_of_E (C : Cell → Prop) (entries : Std.Array Std.U64 2048#usize) (k : Nat)
    (a : Std.Array Std.U64 512#usize) (ha : ∀ i < 512, a.val[i]! = entries.val[512 * k + i]!)
    (P : Option SeqTable) (tb : Option Std.U8) (h : PrevE C entries k P tb) : Prev C a (512 * k) P tb := by
  unfold PrevE at h; unfold Prev
  rcases P with _ | T <;> rcases tb with _ | l <;> try exact h
  obtain ⟨h1, h9, h2, h3, h4⟩ := h
  refine ⟨h1, h9, fun s hs => ?_, h3, h4⟩
  have := pow_log_le h9
  rw [ha s (by omega)]; exact h2 s hs

theorem heldE_of_A (C : Cell → Prop) (entries : Std.Array Std.U64 2048#usize) (k : Nat)
    (a : Std.Array Std.U64 512#usize) (ha : ∀ i < 512, entries.val[512 * k + i]! = a.val[i]!)
    (T : SeqTable) (h : HeldA C a (512 * k) T) : HeldE C entries k T := by
  obtain ⟨h9, h2, h3, h4⟩ := h
  refine ⟨h9, fun s hs => ?_, h3, h4⟩
  have := pow_log_le h9
  rw [ha s (by omega)]; exact h2 s hs

theorem prevE_frame (C : Cell → Prop) (e e' : Std.Array Std.U64 2048#usize) (k : Nat)
    (he : ∀ i < 512, e'.val[512 * k + i]! = e.val[512 * k + i]!)
    (P : Option SeqTable) (tb : Option Std.U8) (h : PrevE C e k P tb) : PrevE C e' k P tb := by
  unfold PrevE at h ⊢
  rcases P with _ | T <;> rcases tb with _ | l <;> try exact h
  obtain ⟨h1, h9, h2, h3, h4⟩ := h
  refine ⟨h1, h9, fun s hs => ?_, h3, h4⟩
  have := pow_log_le h9
  rw [he s (by omega)]; exact h2 s hs

theorem lengthCell_shift (f : Nat) (c : Cell) : LengthCell (shiftCell f c) ↔ LengthCell c := by
  simp [LengthCell, shiftCell]

theorem offsetCell_shift (f : Nat) (c : Cell) : OffsetCell (shiftCell f c) ↔ OffsetCell c := by
  simp [OffsetCell, shiftCell]

/-- The cells of a held table, numbered from `512 k`. -/
theorem agree_of_held (C : Cell → Prop) (entries : Std.Array Std.U64 2048#usize) (k : Nat) (hk : k < 3)
    (T : SeqTable) (h : HeldE C entries k T) : Agree (cellL entries) T.cell (512 * k) T.log := by
  obtain ⟨h9, h2, -, -⟩ := h
  intro s hs
  have := pow_log_le h9
  simp only [cellL]
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  exact h2 s hs

theorem partOk_of_held (C : Cell → Prop) (hC : ∀ f c, C (shiftCell f c) ↔ C c)
    (cell : Nat → Cell) (f : Nat) (T : SeqTable) (hA : Agree cell T.cell f T.log)
    (hI : Inside T.cell T.log) (hc : ∀ s < 2 ^ T.log, C (T.cell s)) : PartOk C cell f T.log := by
  intro s h1 h2
  have e := hA (s - f) (by omega)
  rw [Nat.sub_add_cancel h1] at e
  rw [e]
  have := hI (s - f) (by omega)
  simp only [shiftCell]
  exact ⟨(hC _ _).mpr (hc _ (by omega)), by omega, by omega⟩

/-- The cells of the literals length and match length codes. -/
theorem lengthCodes_ok : ∀ x ∈ literalLengthCodes, ∀ b ≤ 9, ∀ n, LengthCell ⟨x.1, x.2, b, n⟩ := by
  have h1 : ∀ x ∈ literalLengthCodes, x.2 ≤ 16 ∧ x.1 + 2 ^ x.2 ≤ 2 ^ 18 := by decide
  intro x hx b hb n
  exact ⟨(h1 x hx).1, hb, (h1 x hx).2⟩

theorem matchCodes_ok : ∀ x ∈ matchLengthCodes, ∀ b ≤ 9, ∀ n, LengthCell ⟨x.1, x.2, b, n⟩ := by
  have h1 : ∀ x ∈ matchLengthCodes, x.2 ≤ 16 ∧ x.1 + 2 ^ x.2 ≤ 2 ^ 18 := by decide
  intro x hx b hb n
  exact ⟨(h1 x hx).1, hb, (h1 x hx).2⟩

theorem offsetCodes_ok : ∀ x ∈ offsetCodes, ∀ b ≤ 9, ∀ n, OffsetCell ⟨x.1, x.2, b, n⟩ := by
  have h1 : ∀ x ∈ offsetCodes, x.2 ≤ 31 ∧ x.1 = 2 ^ x.2 := by decide
  intro x hx b hb n
  exact ⟨(h1 x hx).1, hb, (h1 x hx).2⟩

theorem seqCount_le (bytes : List Nat) (n k : Nat) (h : seqCount bytes = some (n, k))
    (hb : ∀ x ∈ bytes, x < 256) : n ≤ 98304 ∧ k ≤ bytes.length := by
  unfold seqCount at h
  rcases bytes with _ | ⟨b, rest⟩
  · cases h
  · have hb0 := hb b (by simp)
    simp only at h
    split_ifs at h
    · cases h; simp; omega
    · rcases rest with _ | ⟨c, _⟩
      · cases h
      · cases h; have := hb c (by simp); simp; omega
    · rcases rest with _ | ⟨c, _ | ⟨d, _⟩⟩
      · cases h
      · cases h
      · cases h; have := hb c (by simp); have := hb d (by simp); simp; omega

theorem nats_lt (l : List Std.U8) : ∀ x ∈ nats l, x < 256 := by
  intro x hx
  simp only [nats, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have := y.hBounds; simpa using this

theorem suffix_drop (frame block : List Std.U8) (j : Nat)
    (h : frame.drop (frame.length - block.length) = block) :
    frame.drop (frame.length - (block.drop j).length) = block.drop j := by
  have hbl : block.length ≤ frame.length := by
    have := congrArg List.length h; rw [List.length_drop] at this; omega
  have e : frame.length - (block.drop j).length = (frame.length - block.length) + j ∨
      (block.drop j = [] ∧ frame.length - (block.drop j).length = frame.length) := by
    rw [List.length_drop]
    by_cases hj : j ≤ block.length
    · left; omega
    · right; exact ⟨List.drop_eq_nil_of_le (by omega), by omega⟩
  rcases e with e | ⟨e1, e2⟩
  · rw [e, ← List.drop_drop, h]
  · rw [e2, e1, List.drop_length]

end zstd_decoder

namespace zstd_decoder
open spec

/-- A block with no sequences: its literals, when they fit. -/
theorem zero_spec (self : Blocks) (literals : Literals) (block1 : Bytes) (tables : Tables) (S lits : List Nat)
    (hb : BlocksOk self S) (hlits : LitsOk literals self.out.spare.val self.at.val (limitOf self) lits)
    (hlb : lits.length ≤ self.block_max.val) :
    (do
        let i ← Literals.count literals
        let r1 ← Blocks.room self i
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i1 ← self.at + self.block_max
          let limit ← lift (core.cmp.impls.OrdUsize.min self.len i1)
          let (s, room_back) ← output.Out.room self.out
          let i2 ← SLACK
          let i3 ← 2#usize * i2
          let i4 ← limit + i3
          let (out, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice
              (core.mem.maybe_uninit.MaybeUninit Std.U8)) s { «end» := i4 }
          let (copier, new_back) ←
            wild.Wild.new out literals self.at (limit, self.len)
          let (r2, copier1, rest_back) ← wild.Wild.rest copier i self.at
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let copier2 := rest_back copier1
            let out1 := new_back copier2
            let s1 := index_mut_back out1
            let o := room_back s1
            ok (core.result.Result.Ok (),
              { self with out := o, «at» := val1 }, block1, tables)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame Error) residual
            let copier2 := rest_back copier1
            let out1 := new_back copier2
            let s1 := index_mut_back out1
            let o := room_back s1
            ok (r3, { self with out := o }, block1, tables)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame Error) residual
          ok (r2, self, block1, tables)) ⦃ r =>
      (r.1 = .Ok () ↔ S.length + lits.length ≤ limitOf self) ∧
      (S.length + lits.length ≤ limitOf self → Holds r.2.1.out.spare.val (S ++ lits) ∧
        r.2.1.at.val = S.length + lits.length) ∧
      r.2.1.out.spare.length = self.out.spare.length ∧
      r.2.1 = { self with out := r.2.1.out, «at» := r.2.1.at } ∧ r.2.2 = (block1, tables) ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hapart : wild.APART ≤ Usize.max := by simp only [wild.APART]; exact Nat.div_le_self _ _
  have hA2 : 2 * wild.APART ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.APART := by
    obtain ⟨h1, h2⟩ := usize_size_max
    simp only [wild.APART]
    omega
  step with lits_count_spec literals _ _ _ lits hlits as ⟨n, hn⟩
  have hl0 : lits.length ≤ wild.BLOCK_MAX := hlits.1
  unfold Blocks.room
  have hsum : self.at.val + n.val ≤ Usize.max := by rw [hn]; omega
  step as ⟨e1, he1⟩
  by_cases hbig : e1 > self.len
  · rw [if_pos hbig]
    have hno : ¬ S.length + lits.length ≤ limitOf self := by
      have hb' : self.len.val < e1.val := hbig
      simp only [limitOf]; omega
    apply WP.spec_bind (Pₘ := fun r => ∃ e, r = core.result.Result.Err e)
    · unfold longer
      simp only [lift, bind_ok]
      have := usize_max_lt64
      have : self.len.val + 1 ≤ U64.max := by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
      step as ⟨u, hu⟩
      exact ⟨_, rfl⟩
    rintro r ⟨e, rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    apply WP.spec_bind (Pₘ := fun r1 => r1 = core.result.Result.Err e) ((WP.spec_ok _).mpr rfl)
    rintro r1 rfl
    rw [WP.spec_ok]
    refine ⟨⟨fun h => by simp at h, fun h => absurd h hno⟩, fun h => absurd h hno, rfl, rfl, rfl⟩
  · rw [if_neg hbig]
    have hb' : e1.val ≤ self.len.val := Nat.not_lt.mp hbig
    apply spec_ok_bind
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_ok_bind
    step as ⟨i1, hi1⟩
    simp only [lift, bind_tc_ok]
    have hlim : (core.cmp.impls.OrdUsize.min self.len i1).val = limitOf self := by
      rw [core.cmp.impls.OrdUsize.min_val, hi1]; rfl
    generalize core.cmp.impls.OrdUsize.min self.len i1 = limit at hlim
    simp only [output.Out.room, bind_tc_ok]
    have hlen : limit.val ≤ self.len.val ∧ self.at.val ≤ limit.val ∧
        S.length + lits.length ≤ limit.val := by
      rw [hlim]; simp only [limitOf]; omega
    step with slack_spec as ⟨k, hk⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val ≤ self.out.spare.length := by omega
    step with index_mut_to_spec self.out.spare i4 hi4' as ⟨out, imb, hout, himb⟩
    have hol : out.length = i4.val := by
      show out.val.length = _; rw [hout]; simp; omega
    step with wild_new_spec out literals self.at limit self.len S lits
      (by rw [hout]; exact holds_take _ _ _ hH (by omega)) hat hlen.2.1 hlen.1 (by omega) (by omega)
      (by rw [hout]; exact litsOk_take _ _ _ _ _ _ (hlim ▸ hlits) (by omega) hi4') hlen.2.2
      as ⟨copier, nb, hwc, hco, hcc, hcl, hclen, hccount, hcsrc, hnb⟩
    have hcop : copier.out.length < wild.APART := by rw [hco]; omega
    step with wild_rest_spec copier n self.at S lits hwc hn hat hcop hcsrc
      as ⟨r1, copier2, rest_back, e, hre, he, hH2, hl2, hrb⟩
    subst hre
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_ok_bind
    rw [WP.spec_ok]
    have hfit : S.length + lits.length ≤ limitOf self := by rw [← hlim]; exact hlen.2.2
    refine ⟨⟨fun _ => hfit, fun _ => rfl⟩, fun _ => ⟨?_, he⟩, ?_, rfl, rfl⟩
    · show Holds (imb (nb (rest_back copier2))).val (S ++ lits)
      rw [himb, hrb, hnb]
      exact holds_setSlice0 _ _ _ hH2 (by
        show copier2.out.length ≤ self.out.spare.length
        rw [hl2, hco]; omega)
    · show (imb (nb (rest_back copier2))).val.length = self.out.spare.val.length
      rw [himb]; simp [List.length_setSlice!]

/-- What `Blocks::sequences` leaves, for the RFC's section `P`. -/
def SectionPost (self : Blocks) (P : Option (List Nat × (Nat × Nat × Nat) × Repeats))
    (r : core.result.Result Unit Error × Blocks × Bytes × Tables) : Prop :=
  (r.1 = .Ok () ↔ ∃ o h R', P = some (o, h, R')) ∧
  (∀ o h R', P = some (o, h, R') → Holds r.2.1.out.spare.val o ∧ r.2.1.at.val = o.length ∧
    triple r.2.1.offsets = h ∧ Nonzero r.2.1.offsets ∧ TablesOk r.2.1.table_bits r.2.2.2.entries R') ∧
  r.2.1.out.spare.length = self.out.spare.length ∧
  r.2.1 = { self with
    out := r.2.1.out, «at» := r.2.1.at, offsets := r.2.1.offsets, table_bits := r.2.1.table_bits }

theorem sectionPost_err (self : Blocks) (P : Option (List Nat × (Nat × Nat × Nat) × Repeats)) (hP : P = none)
    (e : Error) (b : Bytes) (t : Tables) (tb : Std.Array (Option Std.U8) 3#usize) :
    SectionPost self P (.Err e, { self with table_bits := tb }, b, t) := by
  subst hP
  unfold SectionPost
  refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun _ _ _ h => (by cases h), rfl, rfl⟩
  obtain ⟨_, _, _, h⟩ := h
  cases h

theorem err_tail (self : Blocks) (P : Option (List Nat × (Nat × Nat × Nat) × Repeats)) (hP : P = none)
    (e : Error) (tb : Std.Array (Option Std.U8) 3#usize) (b : Bytes) (t : Tables) :
    (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
        (core.convert.FromSame Error) (core.result.Result.Err e)
      ok (r, { self with table_bits := tb }, b, t)) ⦃ r => SectionPost self P r ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  apply WP.spec_bind (Pₘ := fun r => r = core.result.Result.Err e)
  · apply spec_ok_bind; rw [WP.spec_ok]
  rintro r rfl
  rw [WP.spec_ok]
  exact sectionPost_err self P hP e b t tb

theorem agreeO_of_held (entries : Std.Array Std.U64 2048#usize) (O : SeqTable)
    (h : HeldE OffsetCell entries 1 O) :
    Agree (cellO (decide (O.log = 0)) entries (entries.val[512]!)) O.cell 512 O.log := by
  by_cases h0 : O.log = 0
  · intro s hs
    rw [h0] at hs
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    have := h.2.1 0 (by rw [h0]; simp)
    simp only [cellO, decide_eq_true h0, ↓reduceIte]
    simpa using this
  · intro s hs
    simp only [cellO, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    exact agree_of_held OffsetCell entries 1 (by omega) O h s hs

theorem seq_finish (self : Blocks) (bits : Bits) (l1 l2 l3 : Std.U8) (hl : [l1, l2, l3].length = 3)
    (v : Std.Usize) (literals : Literals) (tables3 : Tables) (S lits : List Nat) (L O M : SeqTable)
    (block5 block6 : Bytes) (tb : Std.Array (Option Std.U8) 3#usize) (t n : Nat)
    (P : Option (List Nat × (Nat × Nat × Nat) × Repeats))
    (hb : BlocksOk self S) (hlits : LitsOk literals self.out.spare.val self.at.val (limitOf self) lits)
    (hlb : lits.length ≤ self.block_max.val)
    (hbf : bits.frame = self.frame) (hbs : bits.start.val = 8 * (self.frame.length - block5.length))
    (hba : bits.at.val = 8 * (self.frame.length - block5.length) + t)
    (hB : 8 + block5.length ≤ self.frame.length) (hsmall : 8 * self.frame.length + 7 < wild.APART)
    (hsfx : self.frame.val.drop (self.frame.length - block5.length) = block5.val)
    (htop : streamTop (nats block5.val) = some t) (hv : v.val = n) (hn : n ≤ 98304)
    (h1 : L.log = l1.val) (h2 : O.log = l2.val) (h3 : M.log = l3.val)
    (hL : HeldE LengthCell tables3.entries 0 L) (hO : HeldE OffsetCell tables3.entries 1 O)
    (hM : HeldE LengthCell tables3.entries 2 M)
    (htb : tb.val[0]! = some l1 ∧ tb.val[1]! = some l2 ∧ tb.val[2]! = some l3)
    (hP : (execBlock (nats block5.val) 0 t (limitOf self) L.cell O.cell M.cell (0, 0, 0)
      (L.log, O.log, M.log) n (triple self.offsets) S lits).map
        (fun r => (r.1, r.2, ⟨some L, some O, some M⟩)) = P) :
    (do
      let (r6, self1) ← Blocks.execute { self with table_bits := tb } bits (Array.make 3#usize [l1, l2, l3] hl)
        v literals tables3
      ok (r6, self1, block6, tables3)) ⦃ r => SectionPost self P r ⦄ := by
  have hfl : self.frame.length = self.frame.val.length := rfl
  have hb5 : block5.length = block5.val.length := rfl
  have htl := streamTop_lt block5.val t htop
  have hA : (Array.make 3#usize [l1, l2, l3] hl).val = [l1, l2, l3] := rfl
  have hL9 := hL.1
  have hO9 := hO.1
  have hM9 := hM.1
  have hparts : PartsOk ((Array.make 3#usize [l1, l2, l3] hl).val[1]!.val = 0) tables3.entries
      (tables3.entries.val[512]!) (0, 512, 1024)
      (((Array.make 3#usize [l1, l2, l3] hl).val[0]!).val, ((Array.make 3#usize [l1, l2, l3] hl).val[1]!).val,
        ((Array.make 3#usize [l1, l2, l3] hl).val[2]!).val) := by
    simp only [hA]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, ← h1, ← h2, ← h3]
    refine ⟨?_, ?_, ?_, fun h => of_decide_eq_true h⟩
    · have := partOk_of_held LengthCell lengthCell_shift (cellL tables3.entries) 0 L
        (by have := agree_of_held LengthCell tables3.entries 0 (by omega) L hL; simpa using this)
        hL.2.2.1 hL.2.2.2
      exact this
    · exact partOk_of_held OffsetCell offsetCell_shift _ 512 O (agreeO_of_held tables3.entries O hO)
        hO.2.2.1 hO.2.2.2
    · exact partOk_of_held LengthCell lengthCell_shift (cellL tables3.entries) 1024 M
        (agree_of_held LengthCell tables3.entries 2 (by omega) M hM) hM.2.2.1 hM.2.2.2
  apply WP.spec_bind (execute_spec { self with table_bits := tb } bits (Array.make 3#usize [l1, l2, l3] hl) v
    literals tables3 S lits hb hlits hlb (by rw [hbs]; omega) (by rw [hbs, hba]; omega)
    (by rw [hba, hbf]; rw [hb5] at hB ⊢; omega) (by rw [hbf]; exact hsmall)
    (by simp only [hA, List.getElem!_cons_zero, List.getElem!_cons_succ]; omega) (by omega) hparts)
  rintro ⟨r6, self1⟩ ⟨hok, hres, hsp, hself⟩
  simp only at hok hres hsp hself
  show (ok (r6, self1, block6, tables3) : Result _) ⦃ _ ⦄
  rw [WP.spec_ok]
  -- the block's sequences, as the RFC reads them from the bitstream's own bytes
  have hE : execBlock (nats bits.frame.val) bits.start.val bits.at.val (limitOf { self with table_bits := tb })
      (cellL tables3.entries)
      (cellO (((Array.make 3#usize [l1, l2, l3] hl).val[1]!).val = 0) tables3.entries (tables3.entries.val[512]!))
      (cellL tables3.entries) (0, 512, 1024)
      (((Array.make 3#usize [l1, l2, l3] hl).val[0]!).val, ((Array.make 3#usize [l1, l2, l3] hl).val[1]!).val,
        ((Array.make 3#usize [l1, l2, l3] hl).val[2]!).val) v.val (triple self.offsets) S lits =
      execBlock (nats block5.val) 0 t (limitOf self) L.cell O.cell M.cell (0, 0, 0)
        (L.log, O.log, M.log) n (triple self.offsets) S lits := by
    simp only [hA, List.getElem!_cons_zero, List.getElem!_cons_succ, ← h1, ← h2, ← h3, hv]
    rw [execBlock_shift _ _ _ _ L.cell O.cell M.cell _ _ _ (0, 512, 1024) (L.log, O.log, M.log)
      (by have := agree_of_held LengthCell tables3.entries 0 (by omega) L hL; simpa using this)
      (agreeO_of_held tables3.entries O hO)
      (agree_of_held LengthCell tables3.entries 2 (by omega) M hM) hL.2.2.1 hO.2.2.1 hM.2.2.1]
    rw [hbs, hba, hbf, execBlock_drop, hsfx]
    rfl
  rw [hE] at hok hres
  unfold SectionPost
  rw [← hP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Option.map_eq_some_iff]
    rw [hok]
    constructor
    · rintro ⟨o, h, he⟩; exact ⟨o, h, _, _, he, rfl⟩
    · rintro ⟨o, h, R', ⟨o', h'⟩, he, hx⟩
      exact ⟨o', h', he⟩
  · intro o h R' hx
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨⟨o', h'⟩, he, hx⟩ := hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨hH, hat, hh, hnz⟩ := hres o' h' he
    refine ⟨hH, hat, hh, hnz, ?_⟩
    have htb' : self1.table_bits = tb := by rw [hself]
    rw [htb']
    simp only
    refine ⟨?_, ?_, ?_⟩
    · rw [htb.1]; exact ⟨h1, hL⟩
    · rw [htb.2.1]; exact ⟨h2, hO⟩
    · rw [htb.2.2]; exact ⟨h3, hM⟩
  · exact hsp
  · simp only
    rw [hself]

/-- RFC 8878 section 3.1.1.3.2: `Blocks::sequences` decodes the block's Sequences_Section. -/
theorem sequences_spec (self : Blocks) (block : Bytes) (literals : Literals) (tables : Tables)
    (S lits : List Nat) (R : Repeats)
    (hb : BlocksOk self S) (hlits : LitsOk literals self.out.spare.val self.at.val (limitOf self) lits)
    (hlb : lits.length ≤ self.block_max.val)
    (hsuf : self.frame.val.drop (self.frame.length - block.length) = block.val)
    (h8 : 8 + block.length ≤ self.frame.length) (hsmall : 8 * self.frame.length + 7 < wild.APART)
    (hT : TablesOk self.table_bits tables.entries R) :
    Blocks.sequences self block literals tables ⦃ r =>
      SectionPost self (sequencesSection R (nats block.val) (limitOf self) (triple self.offsets) S lits) r ⦄ := by
  have hbl : block.length = block.val.length := rfl
  have hfl : self.frame.length = self.frame.val.length := rfl
  have hA2 : 2 * wild.APART ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.APART := by
    obtain ⟨h1, h2⟩ := usize_size_max
    simp only [wild.APART]
    omega
  unfold Blocks.sequences
  apply WP.spec_bind (sequence_count_spec block)
  rintro ⟨r0, block1⟩ hsc
  simp only at hsc
  generalize hP : sequencesSection R (nats block.val) (limitOf self) (triple self.offsets) S lits = P
  unfold sequencesSection at hP
  revert hsc
  cases hc : seqCount (nats block.val) with
  | none =>
    rw [hc] at hP
    rintro ⟨e, rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_ok_bind
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind (Pₘ := fun r => r = core.result.Result.Err e)
    · apply spec_ok_bind; rw [WP.spec_ok]
    rintro r rfl
    rw [WP.spec_ok]
    exact sectionPost_err self P hP.symm e block1 tables self.table_bits
  | some nk =>
    obtain ⟨n, k⟩ := nk
    rw [hc] at hP
    simp only at hP
    rintro ⟨⟨v, rfl, hv⟩, hb1⟩
    obtain ⟨hn98, hkl⟩ := seqCount_le _ _ _ hc (nats_lt _)
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_ok_bind
    simp only []
    have hnl : (nats block.val).length = block.val.length := by simp [nats]
    by_cases hv0 : v = 0#usize
    · rw [if_pos hv0]
      have hn0 : n = 0 := by rw [← hv, hv0]; rfl
      rw [if_pos hn0] at hP
      simp only [core.slice.Slice.is_empty]
      apply spec_ok_bind
      by_cases he : block1.length = 0
      · have hk : (nats block.val).length = k := by
          have : block1.val.length = 0 := he
          rw [hb1, List.length_drop] at this; omega
        rw [if_pos (by simp [he])]
        apply WP.spec_mono (zero_spec self literals block1 tables S lits hb hlits hlb)
        rintro r ⟨h1, h2, h3, h4, h5⟩
        unfold SectionPost
        by_cases hfit : S.length + lits.length ≤ limitOf self
        · rw [if_pos ⟨hk, hfit⟩] at hP
          subst hP
          obtain ⟨hH, hat⟩ := h2 hfit
          refine ⟨⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => h1.mpr hfit⟩, fun o h R' hoh => ?_, h3, ?_⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hoh
            obtain ⟨rfl, rfl, rfl⟩ := hoh
            rw [h4, h5]
            exact ⟨hH, by simp [hat], rfl, hb.2.2.2.2.2.2, hT⟩
          · rw [h4]
        · rw [if_neg (fun h => hfit h.2)] at hP
          subst hP
          refine ⟨⟨fun h => absurd (h1.mp h) hfit, fun h => ?_⟩, fun _ _ _ h => (by cases h), h3, (by rw [h4])⟩
          obtain ⟨_, _, _, h⟩ := h
          cases h
      · have hk : ¬ (nats block.val).length = k := by
          intro hk'
          apply he
          show block1.val.length = 0
          rw [hb1, List.length_drop]; omega
        rw [if_neg (by simp [he])]
        rw [if_neg (fun h => hk h.1)] at hP
        rw [WP.spec_ok]
        exact sectionPost_err self P hP.symm _ block1 tables self.table_bits
    · rw [if_neg hv0]
      have hn0 : n ≠ 0 := by intro h; apply hv0; apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
      rw [if_neg hn0] at hP
      rcases hd : block1.val with _ | ⟨m, rest⟩
      · rw [byte_nil block1 hd]
        have hdr : (nats block.val).drop k = [] := by
          unfold nats; rw [← List.map_drop, ← hb1, hd]; rfl
        rw [hdr] at hP
        apply spec_ok_bind
        apply spec_ok_bind
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        apply WP.spec_bind (Pₘ := fun r => r = core.result.Result.Err CUT)
        · apply spec_ok_bind; rw [WP.spec_ok]
        rintro r rfl
        rw [WP.spec_ok]
        exact sectionPost_err self P hP.symm _ block1 tables self.table_bits
      · rw [byte_cons block1 m rest hd]
        have hdr : (nats block.val).drop k = m.val :: nats rest := by
          unfold nats; rw [← List.map_drop, ← hb1, hd]; rfl
        rw [hdr] at hP
        simp only at hP
        apply spec_ok_bind
        apply spec_ok_bind
        simp only [lift]
        apply spec_ok_bind
        rcases and3_cases m with ⟨e3, hm4⟩ | ⟨e3, hm4⟩ | ⟨e3, hm4⟩ | ⟨e3, hm4⟩
        rotate_left
        · rw [if_pos (by rw [e3]; decide)]
          rw [if_pos (by omega)] at hP
          rw [WP.spec_ok]
          exact sectionPost_err self P hP.symm _ _ tables self.table_bits
        · rw [if_pos (by rw [e3]; decide)]
          rw [if_pos (by omega)] at hP
          rw [WP.spec_ok]
          exact sectionPost_err self P hP.symm _ _ tables self.table_bits
        · rw [if_pos (by rw [e3]; decide)]
          rw [if_pos (by omega)] at hP
          rw [WP.spec_ok]
          exact sectionPost_err self P hP.symm _ _ tables self.table_bits
        rw [if_neg (by rw [e3]; decide)]
        rw [if_neg (by omega)] at hP
        have hrl : rest.length + 1 = block1.length := by
          show _ = block1.val.length; rw [hd]; rfl
        have hb1l : block1.length ≤ block.length := by
          show block1.val.length ≤ _; rw [hb1, List.length_drop]; omega
        have hmax : 8 * self.frame.length + 16 ≤ Usize.max := by omega
        -- the literals length table
        apply WP.spec_bind literal_lengths_spec
        intro c hKL
        change KindOk c literalLengthKind at hKL
        step as ⟨i1, hi1⟩
        step as ⟨o, imb, ho, himb⟩
        apply WP.spec_bind (part_spec tables 0#usize (by decide))
        rintro ⟨⟨a, i2⟩, pb⟩ ⟨hi2, ha, hpb⟩
        simp only at hi2 ha hpb
        have hT1 := hT.1
        rw [getElem!_pos self.table_bits.val 0 (by simp)] at hT1
        rw [← ho] at hT1
        have hpv := prevA_of_E LengthCell tables.entries 0 a ha _ _ hT1
        rw [← show i2.val = 512 * 0 by rw [hi2]; rfl] at hpv
        apply WP.spec_bind (table_held_spec c literalLengthKind hKL LengthCell lengthCodes_ok i1 o
          R.literals a i2 (by rw [hi2]; simp) hpv (Slice.from rest _)
          (by rw [show ∀ h, (Slice.from rest h).length = rest.length from
            fun h => by show (Slice.from rest h).val.length = _; rw [Slice.from_val]]; omega))
        rintro ⟨r2, o1, a1, block3⟩ hL
        simp only at hL
        have hi1v : i1.val % 4 = m.val / 64 % 4 := by rw [hi1]; simp [Nat.shiftRight_eq_div_pow]
        rw [hi1v] at hL
        show (do let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2; _) ⦃ _ ⦄
        simp only [Slice.from_val] at hL
        revert hL hP
        cases hRL : readTable literalLengthKind (m.val / 64 % 4) R.literals (nats rest) with
        | none =>
          intro hP hL
          obtain ⟨e, he⟩ := hL
          rw [he]
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          apply spec_ok_bind
          exact err_tail self P hP.symm e _ _ _
        | some Lr =>
          obtain ⟨L, r1s⟩ := Lr
          intro hP hL
          simp only at hP
          obtain ⟨l1, he, hl1, ho1, hr1, hsuf1, hH1⟩ := hL
          rw [he]
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          apply spec_ok_bind
          simp only []
          -- the offset table
          apply WP.spec_bind offsets_spec
          intro c1 hKO
          change KindOk c1 offsetKind at hKO
          step as ⟨i3, hi3⟩
          step as ⟨o2, imb1, ho2, himb1⟩
          apply WP.spec_bind (part_spec (pb a1) 1#usize (by decide))
          rintro ⟨⟨a3, i4⟩, pb1⟩ ⟨hi4, ha3, hpb1⟩
          simp only at hi4 ha3 hpb1
          have hT2 := hT.2.1
          have ho2' : o2 = self.table_bits.val[1]! := by
            rw [ho2, himb]; simp
          rw [← ho2'] at hT2
          have ha3' : ∀ i < 512, a3.val[i]! = tables.entries.val[512 * 1 + i]! := by
            intro i hi
            rw [ha3 i hi, hpb a1, if_neg (by simp)]; rfl
          have hpv1 := prevA_of_E OffsetCell tables.entries 1 a3 ha3' _ _ hT2
          rw [← show i4.val = 512 * 1 by rw [hi4]; rfl] at hpv1
          have hb3l : block3.length ≤ rest.length := by
            obtain ⟨j, hj⟩ := hsuf1
            show block3.val.length ≤ _; rw [hj, List.length_drop]; omega
          apply WP.spec_bind (table_held_spec c1 offsetKind hKO OffsetCell offsetCodes_ok i3 o2
            R.offsets a3 i4 (by rw [hi4]; simp) hpv1 block3 (by omega))
          rintro ⟨r3, o3, a4, block4⟩ hO
          simp only at hO
          have hi3v : i3.val % 4 = m.val / 16 % 4 := by rw [hi3]; simp [Nat.shiftRight_eq_div_pow]
          rw [hi3v, hr1] at hO
          show (do let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3; _) ⦃ _ ⦄
          revert hO hP
          cases hRO : readTable offsetKind (m.val / 16 % 4) R.offsets r1s with
          | none =>
            intro hP hO
            obtain ⟨e, he⟩ := hO
            rw [he]
            simp only [core.result.Result.Insts.CoreOpsTry.branch]
            apply spec_ok_bind
            exact err_tail self P hP.symm e _ _ _
          | some Or =>
            obtain ⟨O, r2s⟩ := Or
            intro hP hO
            simp only at hP
            obtain ⟨l2, he, hl2, ho3, hr2, hsuf2, hH2⟩ := hO
            rw [he]
            simp only [core.result.Result.Insts.CoreOpsTry.branch]
            apply spec_ok_bind
            simp only []
            -- the match length table
            apply WP.spec_bind match_lengths_spec
            intro c2 hKM
            change KindOk c2 matchLengthKind at hKM
            step as ⟨i5, hi5⟩
            step as ⟨o4, imb2, ho4, himb2⟩
            apply WP.spec_bind (part_spec (pb1 a4) 2#usize (by decide))
            rintro ⟨⟨a6, i6⟩, pb2⟩ ⟨hi6, ha6, hpb2⟩
            simp only at hi6 ha6 hpb2
            have hT3 := hT.2.2
            have ho4' : o4 = self.table_bits.val[2]! := by
              rw [ho4, himb1, ho3, himb]; simp
            rw [← ho4'] at hT3
            have ha6' : ∀ i < 512, a6.val[i]! = tables.entries.val[512 * 2 + i]! := by
              intro i hi
              rw [ha6 i hi, show (2#usize).val = 2 from rfl, hpb1 a4, show (1#usize).val = 1 from rfl,
                if_neg (show ¬(512 * 1 ≤ 512 * 2 + i ∧ 512 * 2 + i < 512 * 1 + 512) by omega), hpb a1,
                show (0#usize).val = 0 from rfl,
                if_neg (show ¬(512 * 0 ≤ 512 * 2 + i ∧ 512 * 2 + i < 512 * 0 + 512) by omega)]
            have hpv2 := prevA_of_E LengthCell tables.entries 2 a6 ha6' _ _ hT3
            rw [← show i6.val = 512 * 2 by rw [hi6]; rfl] at hpv2
            have hb4l : block4.length ≤ block3.length := by
              obtain ⟨j, hj⟩ := hsuf2
              show block4.val.length ≤ block3.val.length; rw [hj, List.length_drop]; omega
            apply WP.spec_bind (table_held_spec c2 matchLengthKind hKM LengthCell matchCodes_ok i5 o4
              R.lengths a6 i6 (by rw [hi6]; simp) hpv2 block4 (by omega))
            rintro ⟨r4, o5, a7, block5⟩ hM
            simp only at hM
            have hi5v : i5.val % 4 = m.val / 4 % 4 := by rw [hi5]; simp [Nat.shiftRight_eq_div_pow]
            rw [hi5v, hr2] at hM
            show (do let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4; _) ⦃ _ ⦄
            revert hM hP
            cases hRM : readTable matchLengthKind (m.val / 4 % 4) R.lengths r2s with
            | none =>
              intro hP hM
              obtain ⟨e, he⟩ := hM
              rw [he]
              simp only [core.result.Result.Insts.CoreOpsTry.branch]
              apply spec_ok_bind
              exact err_tail self P hP.symm e _ _ _
            | some Mr =>
              obtain ⟨M, r3s⟩ := Mr
              intro hP hM
              simp only at hP
              obtain ⟨l3, he, hl3, ho5, hr3, hsuf3, hH3⟩ := hM
              rw [he]
              simp only [core.result.Result.Insts.CoreOpsTry.branch]
              apply spec_ok_bind
              simp only []
              -- the bitstream: the rest of the block
              have hsfx1 : self.frame.val.drop (self.frame.length - block1.length) = block1.val := by
                rw [show block1.length = block1.val.length from rfl, hb1]
                rw [show self.frame.length = self.frame.val.length from rfl] at hsuf ⊢
                rw [show block.length = block.val.length from rfl] at hsuf
                exact suffix_drop _ _ k hsuf
              have hsfx5 : self.frame.val.drop (self.frame.length - block5.length) = block5.val := by
                obtain ⟨j1, hj1⟩ := hsuf1
                obtain ⟨j2, hj2⟩ := hsuf2
                obtain ⟨j3, hj3⟩ := hsuf3
                have hrest : rest = block1.val.drop 1 := by rw [hd]; rfl
                rw [hrest, List.drop_drop] at hj1
                rw [hj1, List.drop_drop] at hj2
                rw [hj2, List.drop_drop] at hj3
                rw [show block5.length = block5.val.length from rfl, hj3]
                rw [show self.frame.length = self.frame.val.length from rfl] at hsfx1 ⊢
                rw [show block1.length = block1.val.length from rfl] at hsfx1
                exact suffix_drop _ _ _ hsfx1
              have hb5l : block5.length ≤ block.length := by
                obtain ⟨j3, hj3⟩ := hsuf3
                have : block5.val.length ≤ block4.val.length := by rw [hj3, List.length_drop]; omega
                show block5.val.length ≤ _
                have : block4.val.length = block4.length := rfl
                have : block3.val.length = block3.length := rfl
                omega
              apply WP.spec_bind (stream_spec block5 (Slice.len block5) self.frame hsfx5 (by omega) (by omega))
              rintro ⟨r5, block6⟩ hst
              simp only [Slice.len_val, show ¬ block5.length < block5.length from Nat.lt_irrefl _,
                ite_false, List.take_length] at hst
              obtain ⟨-, hst⟩ := hst
              rw [← hr3] at hP
              show (do let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5; _) ⦃ _ ⦄
              revert hst hP
              cases hTop : streamTop (nats block5.val) with
              | none =>
                intro hP hst
                rw [hst]
                simp only [core.result.Result.Insts.CoreOpsTry.branch]
                apply spec_ok_bind
                exact err_tail self P hP.symm _ _ _ _
              | some t =>
                intro hP hst
                simp only at hP
                obtain ⟨bits, hbits, hbf, hbs, hba⟩ := hst
                rw [hbits]
                simp only [core.result.Result.Insts.CoreOpsTry.branch]
                apply spec_ok_bind
                simp only []
                simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
                  show (2#usize).val = 2 from rfl] at hpb hpb1 hpb2 hi2 hi4 hi6
                have hE0 : ∀ i < 512, (pb2 a7).entries.val[512 * 0 + i]! = a1.val[i]! := by
                  intro i hi
                  rw [hpb2 a7, if_neg (show ¬(512 * 2 ≤ 512 * 0 + i ∧ 512 * 0 + i < 512 * 2 + 512) by omega),
                    hpb1 a4, if_neg (show ¬(512 * 1 ≤ 512 * 0 + i ∧ 512 * 0 + i < 512 * 1 + 512) by omega),
                    hpb a1, if_pos (show 512 * 0 ≤ 512 * 0 + i ∧ 512 * 0 + i < 512 * 0 + 512 by omega),
                    Nat.add_sub_cancel_left]
                have hE1 : ∀ i < 512, (pb2 a7).entries.val[512 * 1 + i]! = a4.val[i]! := by
                  intro i hi
                  rw [hpb2 a7, if_neg (show ¬(512 * 2 ≤ 512 * 1 + i ∧ 512 * 1 + i < 512 * 2 + 512) by omega),
                    hpb1 a4, if_pos (show 512 * 1 ≤ 512 * 1 + i ∧ 512 * 1 + i < 512 * 1 + 512 by omega),
                    Nat.add_sub_cancel_left]
                have hE2 : ∀ i < 512, (pb2 a7).entries.val[512 * 2 + i]! = a7.val[i]! := by
                  intro i hi
                  rw [hpb2 a7, if_pos (show 512 * 2 ≤ 512 * 2 + i ∧ 512 * 2 + i < 512 * 2 + 512 by omega),
                    Nat.add_sub_cancel_left]
                rw [hi2, show (0 : Nat) = 512 * 0 by rfl] at hH1
                rw [hi4, show (512 : Nat) = 512 * 1 by rfl] at hH2
                rw [hi6] at hH3
                have hHL := heldE_of_A LengthCell (pb2 a7).entries 0 a1 hE0 L hH1
                have hHO := heldE_of_A OffsetCell (pb2 a7).entries 1 a4 hE1 O hH2
                have hHM := heldE_of_A LengthCell (pb2 a7).entries 2 a7 hE2 M hH3
                have htb : (imb2 o5).val[0]! = some l1 ∧ (imb2 o5).val[1]! = some l2 ∧
                    (imb2 o5).val[2]! = some l3 := by
                  rw [himb2, ho3, himb1, ho1, himb, ho5]; simp
                exact seq_finish self bits l1 l2 l3 _ v literals (pb2 a7) S lits L O M block5 block6 (imb2 o5)
                  t n P hb hlits hlb hbf hbs hba (by omega) hsmall hsfx5 hTop hv hn98 hl1 hl2 hl3 hHL hHO hHM htb hP

end zstd_decoder
