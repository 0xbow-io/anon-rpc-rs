/-
`Sequences::run` of src/lib.rs against RFC 8878 sections 3.1.1.3.2.2 and 3.1.2: the `wild`
model's `Wild::sequence` executes a sequence as `spec.execSequence` does (`wild_sequence_spec`),
and the loop runs `spec.seqRun` (`run_loop_spec`, `run_spec`). A sequence that reads below the
stream's first bit makes the RFC's run fail, and `run_verdict` shows the block's final check then
refuses it: `Blocks::execute` takes a run only when it is the RFC's.
-/
module
public import ZstdDecoder.Proofs.SeqStep
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder

theorem spec_copyMatch_length (out : List Nat) (off n : Nat) :
    (spec.copyMatch out off n).length = out.length + n := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => simp only [spec.copyMatch]; rw [ih]; simp; omega

theorem copyMatch_prefix (out : List Nat) (off n i : Nat) (h : i < out.length) :
    (spec.copyMatch out off n)[i]! = out[i]! := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    simp only [spec.copyMatch]
    rw [ih _ (by simp; omega)]
    rw [getElem!_pos (out ++ [out.getD (out.length - off) 0]) i (by simp; omega), getElem!_pos out i h,
      List.getElem_append_left h]

/-- The bytes `out` holds below `S.length` are `S`'s. -/
def Holds (out : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) (S : List Nat) : Prop :=
  S.length ≤ out.length ∧ ∀ i < S.length, (out[i]!).map (·.val) = some (S[i]!)

theorem copyLiterals_eq (w : wild.Wild) (n : Nat) :
    ∀ (out : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) (dst k : Nat),
    (w.src = none → dst ≤ w.placed + k) →
    ∀ i, (wild.copyLiterals w out dst k n)[i]! =
      if dst ≤ i ∧ i < dst + n ∧ i < out.length then wild.literal w out (k + (i - dst)) else out[i]! := by
  induction n with
  | zero => intro out dst k _ i; simp [wild.copyLiterals]; intro h1 h2; omega
  | succ n ih =>
    intro out dst k hs i
    simp only [wild.copyLiterals]
    rw [ih _ _ _ (by intro h; have := hs h; omega)]
    have hlit : ∀ j, 1 ≤ j → j ≤ n → wild.literal w (out.set dst (wild.literal w out k)) (k + j) =
        wild.literal w out (k + j) := by
      intro j hj1 hjn
      unfold wild.literal
      cases hsrc : w.src with
      | some l => rfl
      | none =>
        have := hs hsrc
        simp only
        rw [getElem!_set_ne_at _ _ _ _ (by omega)]
    simp only [List.length_set]
    by_cases h1 : dst + 1 ≤ i ∧ i < dst + 1 + n ∧ i < out.length
    · rw [if_pos h1, if_pos (by omega)]
      rw [show k + 1 + (i - (dst + 1)) = k + (i - dst) by omega]
      exact hlit _ (by omega) (by omega)
    · rw [if_neg h1]
      by_cases h2 : i = dst ∧ dst < out.length
      · obtain ⟨rfl, h2⟩ := h2
        rw [getElem!_set_eq_at _ _ _ h2, if_pos (by omega)]; simp
      · rw [if_neg (by omega)]
        by_cases h3 : i = dst
        · subst h3; rw [List.set_eq_of_length_le (by omega)]
        · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm h3)]

theorem copyMatch_holds (back n : Nat) (hb1 : 1 ≤ back) :
    ∀ (out : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) (S : List Nat),
    Holds out S → back ≤ S.length → S.length + n ≤ out.length →
    Holds (wild.copyMatch out S.length back n) (spec.copyMatch S back n) ∧
      ∀ i, (i < S.length ∨ S.length + n ≤ i) → (wild.copyMatch out S.length back n)[i]! = out[i]! := by
  induction n with
  | zero => intro out S h _ _; exact ⟨h, fun _ _ => rfl⟩
  | succ n ih =>
    intro out S ⟨hl, hS⟩ hb hn
    simp only [wild.copyMatch, spec.copyMatch]
    have hS1 : Holds (out.set S.length out[S.length - back]!) (S ++ [S.getD (S.length - back) 0]) := by
      refine ⟨by simp; omega, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i = S.length
      · subst hi'
        rw [getElem!_set_eq_at _ _ _ (by omega), hS _ (by omega)]
        rw [getElem!_pos (S ++ [S.getD (S.length - back) 0]) S.length (by simp),
          List.getElem_append_right (by omega)]
        simp [getElem!_pos S (S.length - back) (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show S.length - back < S.length by omega)]
      · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hi'), hS _ (by omega),
          getElem!_pos (S ++ [S.getD (S.length - back) 0]) i (by simp; omega),
          getElem!_pos S i (by omega), List.getElem_append_left (by omega)]
    have := ih _ _ hS1 (by simp; omega) (by simp; omega)
    simp only [List.length_append, List.length_singleton] at this
    refine ⟨this.1, fun i hi => ?_⟩
    rw [this.2 i (by omega)]
    rw [getElem!_set_ne_at _ _ _ _ (by omega)]

/-- The copier for a block holding the frame's output `S` below its cursor and the literals
`lits` still to copy, readable from `count - lits.length` on; the cursor and the literals left
stay below the ceiling, and with the literals in the output buffer the ceiling sits `SLACK`
below their end, so the cursor stays clear of the literals it has not read. -/
def WildOk (w : wild.Wild) (S lits : List Nat) : Prop :=
  Holds w.out.val S ∧ lits.length ≤ w.count ∧
  (∀ j < lits.length,
    (wild.literal w w.out.val (w.count - lits.length + j)).map (·.val) = some (lits[j]!)) ∧
  S.length + lits.length ≤ w.ceiling ∧ w.ceiling ≤ w.limit ∧ w.limit + 2 * wild.SLACK ≤ w.out.length ∧
  (w.src = none → w.ceiling + wild.SLACK = w.placed + w.count)

theorem exec_holds (w : wild.Wild) (S lits : List Nat) (hw : WildOk w S lits) (ll off ml : Nat)
    (hll : ll ≤ lits.length) (ho1 : 1 ≤ off) (ho2 : off ≤ S.length + ll)
    (hroom : S.length + ll + ml + (lits.length - ll) ≤ w.ceiling) :
    Holds (wild.copyMatch (wild.copyLiterals w w.out.val S.length (w.count - lits.length) ll)
        (S.length + ll) off ml) (spec.copyMatch (S ++ lits.take ll) off ml) ∧
      ∀ i, S.length + ll + ml ≤ i → (wild.copyMatch (wild.copyLiterals w w.out.val S.length
        (w.count - lits.length) ll) (S.length + ll) off ml)[i]! = w.out.val[i]! := by
  obtain ⟨⟨hSl, hS⟩, hcnt, hlit, hcl, hlim, hout, hsrc⟩ := hw
  have hlen : w.out.val.length = w.out.length := rfl
  have hk : w.src = none → S.length ≤ w.placed + (w.count - lits.length) := by
    intro h; have := hsrc h; omega
  have hcl1 := copyLiterals_eq w ll w.out.val S.length (w.count - lits.length) hk
  have h1 : Holds (wild.copyLiterals w w.out.val S.length (w.count - lits.length) ll) (S ++ lits.take ll) := by
    refine ⟨by rw [wild.copyLiterals_length]; simp; omega, fun i hi => ?_⟩
    simp only [List.length_append, List.length_take] at hi
    rw [hcl1 i]
    by_cases hi1 : i < S.length
    · rw [if_neg (by omega), hS i hi1, getElem!_pos (S ++ lits.take ll) i (by simp; omega),
        getElem!_pos S i hi1, List.getElem_append_left hi1]
    · rw [if_pos (by omega), hlit (i - S.length) (by omega),
        getElem!_pos (S ++ lits.take ll) i (by simp; omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_take]
      rw [getElem!_pos lits _ (by omega)]
  have h2 := copyMatch_holds off ml ho1 _ _ h1 (by simp; omega) (by
    rw [wild.copyLiterals_length]; simp; omega)
  simp only [List.length_append, List.length_take, show min ll lits.length = ll by omega] at h2
  refine ⟨h2.1, fun i hi => ?_⟩
  rw [h2.2 i (by omega), hcl1 i, if_neg (by omega)]

/-- Two copiers for the same block: only the output bytes may differ. -/
def Same (a b : wild.Wild) : Prop :=
  a.src = b.src ∧ a.count = b.count ∧ a.placed = b.placed ∧ a.ceiling = b.ceiling ∧
    a.limit = b.limit ∧ a.len = b.len ∧ a.out.length = b.out.length

theorem same_refl (a : wild.Wild) : Same a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_trans {a b c : wild.Wild} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7⟩

/-- `Wild::sequence` executes a sequence exactly as section 3.1.2 does when it fits below the
ceiling, and refuses it otherwise. -/
theorem wild_sequence_spec (w : wild.Wild) (c : Cursor) (sq : Sequence) (S lits : List Nat)
    (hw : WildOk w S lits) (hap : w.out.length < wild.APART) (hat : c.at.val = S.length)
    (hleft : c.left.val = lits.length)
    (hroom : c.room.val = (w.ceiling : Int) - (S.length + lits.length))
    (hb : sq.back.val ≠ 0) (hsz : sq.literals.val < 2 ^ 18 ∧ sq.length.val < 2 ^ 18) :
    wild.Wild.sequence w c sq ⦃ r =>
      Same r.1.1 w ∧
      (r.1.2 = .Ok () → ∃ S' lits', spec.execSequence S lits sq.literals.val sq.back.val
          sq.length.val = some (S', lits') ∧ S'.length + lits'.length ≤ w.ceiling ∧ WildOk r.1.1 S' lits') ∧
      ((∃ S' lits', spec.execSequence S lits sq.literals.val sq.back.val sq.length.val = some (S', lits') ∧
          S'.length + lits'.length ≤ w.ceiling) → r.1.2 = .Ok ()) ⦄ := by
  obtain ⟨hH, hcnt, hlit, hcl, hlim, hout, hsrc⟩ := hw
  have hlen : w.out.val.length = w.out.length := rfl
  have hisz : (2 : Int) ^ 18 < Isize.max := by
    have : (2 : Int) ^ 31 - 1 ≤ Isize.max := by
      simp only [Isize.max, Isize.numBits]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    omega
  unfold wild.Wild.sequence
  rw [if_neg (by omega)]
  by_cases hl : c.left.val < sq.literals.val
  · rw [if_pos hl]
    simp only [WP.spec_ok]
    refine ⟨same_refl w, ?_, ?_⟩
    · intro h; simp at h
    rintro ⟨S', lits', he, -⟩
    simp only [spec.execSequence, show lits.length < sq.literals.val by omega, ite_true] at he
    cases he
  · rw [if_neg hl]
    have hamax : c.at.val + sq.literals.val ≤ Usize.max := by
      have : wild.APART ≤ Usize.max := by simp only [wild.APART]; exact Nat.div_le_self _ _
      omega
    step as ⟨start, hstart⟩
    have hmin : min (sq.length.val : Int) Isize.max = sq.length.val := by omega
    rw [hmin]
    have hex : spec.execSequence S lits sq.literals.val sq.back.val sq.length.val =
        if S.length + sq.literals.val < sq.back.val then none
        else some (spec.copyMatch (S ++ lits.take sq.literals.val) sq.back.val sq.length.val,
          lits.drop sq.literals.val) := by
      simp only [spec.execSequence, show ¬ lits.length < sq.literals.val by omega, ite_false]
    have hfit : ∀ S' lits', spec.execSequence S lits sq.literals.val sq.back.val sq.length.val =
        some (S', lits') → S'.length + lits'.length = S.length + lits.length + sq.length.val := by
      intro S' lits' he
      rw [hex] at he
      split_ifs at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [spec_copyMatch_length]; simp; omega
    by_cases hr : c.room.val < sq.length.val
    · rw [if_pos hr]
      have hov : wild.overflow w.limit w.len ⦃ _ => True ⦄ := by
        unfold wild.overflow
        split_ifs with h1 h2
        · simp
        · exfalso; apply h2
          have : wild.APART < 2 ^ 64 := by
            simp only [wild.APART]
            have := usize_size_max
            have h64 : Usize.max < 2 ^ 64 := by
              simp only [Usize.max, Usize.numBits]
              rcases System.Platform.numBits_eq with h | h <;> simp [h]
            omega
          omega
        · simp
      apply WP.spec_bind hov
      intro e _
      simp only [WP.spec_ok]
      refine ⟨same_refl w, ?_, ?_⟩
      · intro h; simp at h
      · intro S' lits' he hle
        have := hfit _ _ he
        omega
    · rw [if_neg hr]
      by_cases hsb : start.val < sq.back.val
      · rw [if_pos hsb]
        simp only [WP.spec_ok]
        refine ⟨same_refl w, ?_, ?_⟩
        · intro h; simp at h
        · intro S' lits' he _
          rw [hex, if_pos (by omega)] at he
          cases he
      · rw [if_neg hsb, if_neg (by push_cast; omega)]
        simp only [WP.spec_ok]
        have hat' : start.val = S.length + sq.literals.val := by omega
        have hcnt' : w.count - c.left.val = w.count - lits.length := by rw [hleft]
        have hE := exec_holds w S lits ⟨hH, hcnt, hlit, hcl, hlim, hout, hsrc⟩ sq.literals.val
          sq.back.val sq.length.val (by omega) (by omega) (by omega) (by omega)
        rw [← hat'] at hE
        simp only [hat, hleft]
        have hex' : spec.execSequence S lits sq.literals.val sq.back.val sq.length.val =
            some (spec.copyMatch (S ++ lits.take sq.literals.val) sq.back.val sq.length.val,
              lits.drop sq.literals.val) := by rw [hex, if_neg (by omega)]
        have hlen' := hfit _ _ hex'
        have hL : (wild.copyMatch (wild.copyLiterals w w.out.val S.length (w.count - lits.length)
            sq.literals.val) start.val sq.back.val sq.length.val).length = w.out.length := by
          simp [wild.copyMatch_length, wild.copyLiterals_length]
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, fun _ => ⟨_, _, hex', by omega, ?_⟩, fun _ _ _ _ => trivial⟩
        · simp only [Slice.length, Slice.from_val]; exact hL
        simp only [WildOk, Slice.from_val, Slice.length]
        refine ⟨hE.1, by simp; omega, fun j hj => ?_, by simp at hlen' ⊢; omega, hlim, ?_, hsrc⟩
        swap
        · rw [hL]; exact hout
        simp only [List.length_drop] at hj
        have hj' := hlit (sq.literals.val + j) (by omega)
        rw [List.getElem!_drop] at *
        rw [List.length_drop, show w.count - (lits.length - sq.literals.val) + j = w.count - lits.length + (sq.literals.val + j) by omega]
        rw [← hj']
        unfold wild.literal
        cases hs : w.src with
        | some l => rfl
        | none =>
          simp only
          have := hsrc hs
          rw [hE.2 _ (by omega)]

/-- The cell of a Literals_Length or Match_Length state: the table word at the state. -/
def cellL (tables : Std.Array Std.U64 2048#usize) (s : Nat) : spec.Cell :=
  seqCell (tables.val[s % 2048]!).val

/-- The cell of an Offset state: the one fixed word in a repeat or RLE table, else the word at
the state. -/
def cellO (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64) (s : Nat) :
    spec.Cell :=
  if FIXED then seqCell fixed.val else cellL tables s

/-- An FSE decoding table of `2^log` states from `first` on (section 4.1.1): every state's cell
meets `C`, and its next states stay in the table. -/
def PartOk (C : spec.Cell → Prop) (cell : Nat → spec.Cell) (first log : Nat) : Prop :=
  ∀ s, first ≤ s → s < first + 2 ^ log →
    C (cell s) ∧ first ≤ (cell s).next ∧ (cell s).next + 2 ^ (cell s).bits ≤ first + 2 ^ log

def InPart (s first log : Nat) : Prop := first ≤ s ∧ s < first + 2 ^ log

/-- The three tables of a block, from `F` with `2^G` states each; a fixed offset table has one
state. -/
def PartsOk (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (F G : Nat × Nat × Nat) : Prop :=
  PartOk LengthCell (cellL tables) F.1 G.1 ∧ PartOk OffsetCell (cellO FIXED tables fixed) F.2.1 G.2.1 ∧
    PartOk LengthCell (cellL tables) F.2.2 G.2.2 ∧ (FIXED = true → G.2.1 = 0)

def StatesIn (st : Std.Array Std.U32 3#usize) (F G : Nat × Nat × Nat) : Prop :=
  InPart (states3 st).1 F.1 G.1 ∧ InPart (states3 st).2.1 F.2.1 G.2.1 ∧ InPart (states3 st).2.2 F.2.2 G.2.2

/-- The cursor of `Sequences::run` at output `S` with literals `lits` left. -/
def CursorOk (w : wild.Wild) (c : Cursor) (S lits : List Nat) : Prop :=
  c.at.val = S.length ∧ c.left.val = lits.length ∧
    c.room.val = (w.ceiling : Int) - (S.length + lits.length)

/-- Where `Sequences::run`'s loop stands against `spec.seqRun` from its start: the bits used so
far, the output and literals, and either the run so far matches the RFC's from a position at or
above the stream's start, or the RFC's run fails, having read below the stream's start. -/
def RunInv (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (F G : Nat × Nat × Nat) (frame : Slice Std.U8) (start at0 n : Nat) (copier : wild.Wild)
    (init : spec.SeqState)
    (x : (wild.Wild → wild.Wild) × wild.Wild × Stream × Std.Array Std.U32 3#usize × Cursor × Std.Usize) :
    Prop :=
  ∃ cum S lits, x.2.2.1.frame = frame ∧ (x.2.2.1.at.val + cum) % Usize.size = at0 ∧
    cum + 90 * x.2.2.2.2.2.val ≤ 90 * n ∧ StatesIn x.2.2.2.1 F G ∧ Nonzero x.2.2.2.2.1.history ∧
    Same x.2.1 copier ∧ WildOk x.2.1 S lits ∧ CursorOk x.2.1 x.2.2.2.2.1 S lits ∧
    ((cum + start ≤ at0 ∧
        spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
          (cellL tables) n init =
        spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
          (cellL tables) x.2.2.2.2.2.val
          ⟨x.2.2.1.at.val, states3 x.2.2.2.1, triple x.2.2.2.2.1.history, S, lits⟩) ∨
      (spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
          (cellL tables) n init = none ∧ at0 < cum + start))

theorem read_used_le (bytes : List Nat) (p : Nat) (L O M : spec.Cell) (st : Nat × Nat × Nat) (last : Bool)
    (hL : LengthCell L) (hO : OffsetCell O) (hM : LengthCell M) :
    (spec.readSequence bytes p L O M st last).used ≤ 90 := by
  obtain ⟨a1, a2, -⟩ := hL; obtain ⟨b1, b2, -⟩ := hO; obtain ⟨c1, c2, -⟩ := hM
  unfold spec.readSequence; cases last <;> simp <;> omega

theorem read_states (bytes : List Nat) (p : Nat) (L O M : spec.Cell) (st : Nat × Nat × Nat) :
    (spec.readSequence bytes p L O M st true).states = st := by
  unfold spec.readSequence; simp

theorem parts_cells {FIXED : Bool} {tables : Std.Array Std.U64 2048#usize} {fixed : Std.U64}
    {F G : Nat × Nat × Nat} {st : Std.Array Std.U32 3#usize} (hp : PartsOk FIXED tables fixed F G)
    (hs : StatesIn st F G) :
    LengthCell (seqCell (tables.val[(st.val[0]!).val % 2048]!).val) ∧
    OffsetCell (seqCell (wordO FIXED tables fixed st)) ∧
    LengthCell (seqCell (tables.val[(st.val[2]!).val % 2048]!).val) ∧
    (FIXED = true → (seqCell fixed.val).bits = 0 ∧ (seqCell fixed.val).next = (st.val[1]!).val) := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, ⟨s3, s3'⟩⟩ := hs
  have hw : seqCell (wordO FIXED tables fixed st) = cellO FIXED tables fixed (states3 st).2.1 := by
    cases FIXED <;> rfl
  refine ⟨(p1 _ s1 s1').1, hw ▸ (p2 _ s2 s2').1, (p3 _ s3 s3').1, fun hf => ?_⟩
  have hg := p4 hf
  rw [hg] at s2' p2
  obtain ⟨-, n1, n2⟩ := p2 _ s2 s2'
  have : cellO FIXED tables fixed (states3 st).2.1 = seqCell fixed.val := by simp [cellO, hf]
  rw [this] at n1 n2
  have : 1 ≤ 2 ^ (seqCell fixed.val).bits := Nat.one_le_two_pow
  simp only [pow_zero] at s2' n2
  have hb : 2 ^ (seqCell fixed.val).bits = 1 := by omega
  refine ⟨by simpa using hb, ?_⟩
  show (seqCell fixed.val).next = (states3 st).2.1
  omega

theorem states_next {FIXED : Bool} {tables : Std.Array Std.U64 2048#usize} {fixed : Std.U64}
    {F G : Nat × Nat × Nat} {st st' : Std.Array Std.U32 3#usize} (hp : PartsOk FIXED tables fixed F G)
    (hs : StatesIn st F G)
    (h : (cellL tables (states3 st).1).next ≤ (states3 st').1 ∧
      (states3 st').1 < (cellL tables (states3 st).1).next + 2 ^ (cellL tables (states3 st).1).bits ∧
      (cellO FIXED tables fixed (states3 st).2.1).next ≤ (states3 st').2.1 ∧
      (states3 st').2.1 < (cellO FIXED tables fixed (states3 st).2.1).next +
        2 ^ (cellO FIXED tables fixed (states3 st).2.1).bits ∧
      (cellL tables (states3 st).2.2).next ≤ (states3 st').2.2 ∧
      (states3 st').2.2 < (cellL tables (states3 st).2.2).next + 2 ^ (cellL tables (states3 st).2.2).bits) :
    StatesIn st' F G := by
  obtain ⟨p1, p2, p3, -⟩ := hp
  obtain ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, ⟨s3, s3'⟩⟩ := hs
  obtain ⟨-, q1, q1'⟩ := p1 _ s1 s1'; obtain ⟨-, q2, q2'⟩ := p2 _ s2 s2'
  obtain ⟨-, q3, q3'⟩ := p3 _ s3 s3'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem isize_big : (2 : Int) ^ 31 - 1 ≤ Isize.max ∧ Isize.min ≤ -(2 : Int) ^ 31 := by
  simp only [Isize.max, Isize.min, Isize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem cursor_advance_spec (c : Cursor) (sq : Sequence) (hl : sq.literals.val ≤ c.left.val)
    (hs : sq.literals.val < 2 ^ 18 ∧ sq.length.val < 2 ^ 18)
    (ha : c.at.val + sq.literals.val + sq.length.val ≤ Usize.max) (hr : (sq.length.val : Int) ≤ c.room.val) :
    Cursor.advance c sq ⦃ c' => c'.at.val = c.at.val + sq.literals.val + sq.length.val ∧
      c'.left.val = c.left.val - sq.literals.val ∧ c'.room.val = c.room.val - sq.length.val ∧
      c'.history = c.history ⦄ := by
  have hb := isize_big
  unfold Cursor.advance Sequence.signed_length
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hlt : (sq.length.val : Int) < 2 ^ (IScalarTy.Isize.numBits - 1) := by
    have : (2 : Int) ^ 31 ≤ 2 ^ (IScalarTy.Isize.numBits - 1) := by
      rcases System.Platform.numBits_eq with h | h <;> simp [IScalarTy.Isize_numBits_eq, h]
    omega
  simp only [Isize.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, dif_pos hlt, bind_ok,
    core.result.Result.unwrap_or]
  step as ⟨i4, hi4⟩
  exact ⟨by rw [hi2, hi1]; omega, hi, hi4⟩

theorem pos_eq {b cum at0 n : Nat} (h : (b + cum) % n = at0) (hb : b < n) (ha : at0 < n)
    (hc : cum ≤ at0) : b = at0 - cum := by
  by_cases hl : b + cum < n
  · rw [Nat.mod_eq_of_lt hl] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

theorem run_succ (bytes : List Nat) (start cap : Nat) (L O M : Nat → spec.Cell) (n : Nat) (X : spec.SeqState) :
    spec.seqRun bytes start cap L O M (n + 1) X =
      match spec.seqStep bytes start cap L O M (decide (n = 0)) X with
      | none => none
      | some s' => spec.seqRun bytes start cap L O M n s' := rfl

theorem exec_lengths {S lits S' lits' : List Nat} {ll off ml : Nat}
    (h : spec.execSequence S lits ll off ml = some (S', lits')) :
    ll ≤ lits.length ∧ S'.length = S.length + ll + ml ∧ lits'.length = lits.length - ll := by
  unfold spec.execSequence at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by omega, ?_, by simp⟩
  rw [spec_copyMatch_length]; simp; omega

/-- What `Sequences::run`'s loop ends with. -/
def RunPost (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (frame : Slice Std.U8) (start at0 n : Nat) (copier : wild.Wild) (init : spec.SeqState)
    (y : wild.Wild × core.result.Result Unit Error × Slice Std.U8 × Std.Usize ×
      Std.Array Std.U32 3#usize × Cursor × Std.Usize × (wild.Wild → wild.Wild)) : Prop :=
  let run := spec.seqRun (nats frame.val) start copier.ceiling (cellL tables)
    (cellO FIXED tables fixed) (cellL tables) n init
  Same y.1 copier ∧
  (y.2.1 ≠ .Ok () → run = none) ∧
  (y.2.1 = .Ok () → ∃ cum S lits, y.2.2.1 = frame ∧ (y.2.2.2.1.val + cum) % Usize.size = at0 ∧
    cum ≤ 90 * n ∧ WildOk y.1 S lits ∧ CursorOk y.1 y.2.2.2.2.2.1 S lits ∧
    ((cum + start ≤ at0 ∧
        run = some ⟨y.2.2.2.1.val, states3 y.2.2.2.2.1, triple y.2.2.2.2.2.1.history, S, lits⟩) ∨
      (run = none ∧ at0 < cum + start)))

theorem run_loop_spec (FIXED : Bool) (back : wild.Wild → wild.Wild) (s : Slice Std.U8)
    (i : Std.Usize) (states1 : Std.Array Std.U32 3#usize) (cursor : Cursor) (left : Std.Usize)
    (copier : wild.Wild) (fixed : Std.U64) (bits : Stream) (states2 : Std.Array Std.U32 3#usize)
    (cursor1 : Cursor) (tables : Std.Array Std.U64 2048#usize) (left1 : Std.Usize)
    (F G : Nat × Nat × Nat) (start : Nat) (S lits : List Nat)
    (hparts : PartsOk FIXED tables fixed F G) (hst : StatesIn states2 F G)
    (hn : Nonzero cursor1.history) (hw : WildOk copier S lits) (hc : CursorOk copier cursor1 S lits)
    (hap : copier.out.length < wild.APART)
    (h64 : 64 ≤ start) (hstart : start ≤ bits.at.val) (hend : bits.at.val ≤ 8 * bits.frame.length)
    (hguard : 8 * bits.frame.length + 7 ≤ Usize.max) (hcount : left1.val ≤ 98304) :
    Sequences.run_loop FIXED back s i states1 cursor left copier fixed bits states2 cursor1 tables left1
      ⦃ y => RunPost FIXED tables fixed bits.frame start bits.at.val left1.val copier
        ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ y ⦄ := by
  unfold Sequences.run_loop
  refine loop_run _ (fun x => x.2.2.2.2.2.val)
    (RunInv FIXED tables fixed F G bits.frame start bits.at.val left1.val copier
      ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩)
    (fun _ y => RunPost FIXED tables fixed bits.frame start bits.at.val left1.val copier
      ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ y) ?_ _ ?_
  · rintro ⟨back1, copier1, bits1, st, cur, lft⟩
      ⟨cum, S1, lits1, hfr, hpos, hcum, hsti, hnz, hsame, hw1, hc1, hgood⟩
    simp only at hfr hpos hcum hsti hnz hsame hw1 hc1 hgood
    simp only [Sequences.run_loop.body]
    have hsz := usize_size_max
    have hsz' : UScalar.size .Usize = Usize.size := by
      rw [UScalar.size_def, Usize.size_def]; simp [UScalarTy.Usize_numBits_eq, Usize.numBits]
    rw [hsz'] at hsz
    by_cases hl0 : lft > 0#usize
    · rw [if_pos hl0]
      have hl1 : 1 ≤ lft.val := by scalar_tac
      step as ⟨left2, hleft2⟩
      obtain ⟨cL, cO, cM, cF⟩ := parts_cells hparts hsti
      step with decode_sequence_spec FIXED bits1 tables fixed st cur.history _ cL cO cM cF hnz as
        ⟨r, bits2, st3, hist, hP⟩
      have hwO : seqCell (wordO FIXED tables fixed st) = cellO FIXED tables fixed (states3 st).2.1 := by
        cases FIXED <;> rfl
      rw [hwO] at hP cO
      change LengthCell (cellL tables (states3 st).1) at cL
      change LengthCell (cellL tables (states3 st).2.2) at cM
      change SeqPost bits1 (cellL tables (states3 st).1) (cellO FIXED tables fixed (states3 st).2.1)
        (cellL tables (states3 st).2.2) st cur.history _ _ at hP
      have hlast : (!decide (left2 > 0#usize)) = decide (left2.val = 0) := by
        by_cases h : left2.val = 0
        · have : ¬ left2 > 0#usize := by scalar_tac
          simp [h, this]
        · have : left2 > 0#usize := by scalar_tac
          simp [h, this]
      obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩ := hP
      simp only [hlast, hfr] at hP2 hP7
      have hu := read_used_le (nats bits.frame.val) bits1.at.val _ _ _ (states3 st) (decide (left2.val = 0)) cL cO cM
      generalize hR : spec.readSequence (nats bits.frame.val) bits1.at.val (cellL tables (states3 st).1)
        (cellO FIXED tables fixed (states3 st).2.1) (cellL tables (states3 st).2.2) (states3 st)
        (decide (left2.val = 0)) = R at hP2 hP7 hu
      have hpos' : (bits2.at.val + (cum + R.used)) % Usize.size = bits.at.val := by
        rw [← hpos, ← hP2, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm cum]
      have hb1 : bits1.at.val < Usize.size := by have := bits1.at.hmax; scalar_tac
      have hb0 : bits.at.val < Usize.size := by omega
      generalize hrun : spec.seqRun (nats bits.frame.val) start copier.ceiling (cellL tables)
        (cellO FIXED tables fixed) (cellL tables) = run at hgood ⊢
      have hX := run_succ (nats bits.frame.val) start copier.ceiling (cellL tables)
        (cellO FIXED tables fixed) (cellL tables) left2.val
        ⟨bits1.at.val, states3 st, triple cur.history, S1, lits1⟩
      rw [hrun, show left2.val + 1 = lft.val by omega] at hX
      simp only [spec.seqStep, hR] at hX
      have hcase : (run left1.val ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ = none ∧
            bits.at.val < cum + R.used + start) ∨
          (cum + R.used + start ≤ bits.at.val ∧ bits1.at.val = bits.at.val - cum ∧
            run left1.val ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ =
              run lft.val ⟨bits1.at.val, states3 st, triple cur.history, S1, lits1⟩) := by
        rcases hgood with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
        · have hbe := pos_eq hpos hb1 hb0 (by omega)
          by_cases hin : cum + R.used + start ≤ bits.at.val
          · exact Or.inr ⟨hin, hbe, hg2⟩
          · refine Or.inl ⟨?_, by omega⟩
            rw [hg2, hX, if_pos (by omega)]
        · exact Or.inl ⟨hg1, by omega⟩
      clear hgood
      have hap1 : copier1.out.length < wild.APART := by rw [hsame.2.2.2.2.2.2]; exact hap
      have hceil : copier1.ceiling = copier.ceiling := hsame.2.2.2.1
      have hb2 : bits2.at.val < Usize.size := by have := bits2.at.hmax; scalar_tac
      rcases r with sq | e
      · obtain ⟨hlb, hmb, hbk⟩ := hP4 sq rfl
        have hsz18 : sq.literals.val < 2 ^ 18 ∧ sq.length.val < 2 ^ 18 := by
          obtain ⟨-, -, a3⟩ := cL; obtain ⟨-, -, c3⟩ := cM; omega
        obtain ⟨hca, hcl, hcr⟩ := hc1
        simp only []
        step with wild_sequence_spec copier1 { cur with history := hist } sq S1 lits1 hw1 hap1 hca hcl hcr
          hbk hsz18 as ⟨next, accepted, sback, hW1, hW2, hW3⟩
        rw [hceil] at hW2 hW3
        -- the sequence the RFC reads here, when the bits lie in the stream
        have hgood : cum + R.used + start ≤ bits.at.val → bits1.at.val = bits.at.val - cum →
            ∃ off h', spec.repeatOffset R.offset R.literals (triple cur.history) = some (off, h') ∧
              sq.literals.val = R.literals ∧ sq.back.val = off ∧ sq.length.val = R.length ∧
              triple hist = h' ∧ states3 st3 = R.states ∧ bits2.at.val = bits1.at.val - R.used := by
          intro hin hbe
          obtain ⟨hst3, hm⟩ := hP7 (by omega) (by rw [hfr] at *; omega) hguard
          rcases hro : spec.repeatOffset R.offset R.literals (triple cur.history) with _ | ⟨off, h'⟩
          · rw [hro] at hm; obtain ⟨e, he⟩ := hm; cases he
          · rw [hro] at hm
            obtain ⟨⟨s0, hs0, h1, h2, h3⟩, h4⟩ := hm
            cases hs0
            exact ⟨off, h', rfl, h1, h2, h3, h4, hst3, pos_eq hP2 hb2 hb1 (by omega)⟩
        rcases accepted with ⟨⟩ | e2
        · obtain ⟨S', lits', hex, hle, hw'⟩ := hW2 rfl
          obtain ⟨hl1', hS', hlits'⟩ := exec_lengths hex
          have hlimit := hw1.2.2.2.2.1
          have hapart : wild.APART ≤ Usize.max := by simp only [wild.APART]; exact Nat.div_le_self _ _
          have hout := hw1.2.2.2.2.2.1
          simp only []
          step with cursor_advance_spec { cur with history := hist } sq (by simp; omega) hsz18
            (by show cur.at.val + sq.literals.val + sq.length.val ≤ Usize.max
                have := hw1.2.2.2.1; simp only [Slice.length] at hout hap1; omega)
            (by show (sq.length.val : Int) ≤ cur.room.val
                rw [hcr]; have := hw1.2.2.2.1; push_cast; omega) as ⟨c2, hc2a, hc2l, hc2r, hc2h⟩
          have hc2a' : c2.at.val = S'.length := by
            rw [hc2a]; show cur.at.val + sq.literals.val + sq.length.val = S'.length; omega
          have hc2l' : c2.left.val = lits'.length := by
            rw [hc2l]; show cur.left.val - sq.literals.val = lits'.length; omega
          have hc2r' : c2.room.val = cur.room.val - sq.length.val := hc2r
          simp only [Steps, RunInv, hrun]
          refine ⟨?_, by omega, fun _ h => h⟩
          refine ⟨cum + R.used, S', lits', hP1.trans hfr, hpos', by omega, ?_, by rw [hc2h]; exact hP3,
            same_trans hW1 hsame,
            hw', ⟨hc2a', hc2l', ?_⟩, ?_⟩
          · by_cases hz : left2.val = 0
            · have : decide (left2 > 0#usize) = false := by simp; scalar_tac
              have h5 := hP5 this; simp only at h5; rw [h5]; exact hsti
            · have : decide (left2 > 0#usize) = true := by simp; scalar_tac
              have h6 := hP6 this; simp only at h6
              exact states_next hparts hsti h6
          · rw [hc2r', hcr, hW1.2.2.2.1, hceil]; push_cast; omega
          · rcases hcase with ⟨hc1, hc1'⟩ | ⟨hin, hbe, hg⟩
            · exact Or.inr ⟨hc1, by omega⟩
            · obtain ⟨off, h', hro, e1, e2, e3, e4, e5, e6⟩ := hgood hin hbe
              refine Or.inl ⟨by omega, ?_⟩
              rw [hg, hX, if_neg (by omega), hro]
              simp only []
              rw [e1, e2, e3] at hex
              rw [hex]; simp only []
              rw [if_neg (by omega), hc2h]
              simp only []
              rw [e4, e5, e6]
        · simp only [WP.spec_ok, Steps, RunPost, hrun]
          refine ⟨same_trans hW1 hsame, fun _ => ?_, fun h => by simp at h⟩
          rcases hcase with ⟨hc1, -⟩ | ⟨hin, hbe, hg⟩
          · exact hc1
          · obtain ⟨off, h', hro, e1, e2, e3, e4, e5, e6⟩ := hgood hin hbe
            rw [hg, hX, if_neg (by omega), hro]
            simp only []
            rw [e1, e2, e3] at hW3
            rcases hex : spec.execSequence S1 lits1 R.literals off R.length with _ | ⟨S', lits'⟩
            · rfl
            · simp only []
              rw [if_pos]
              by_contra hc
              have := hW3 S' lits' hex (by omega)
              cases this
      · simp only [WP.spec_ok, Steps, RunPost, hrun]
        refine ⟨hsame, fun _ => ?_, fun h => by simp at h⟩
        rcases hcase with ⟨hc1, -⟩ | ⟨hin, hbe, hg⟩
        · exact hc1
        · obtain ⟨-, hm⟩ := hP7 (by omega) (by rw [hfr] at *; omega) hguard
          rw [hg, hX, if_neg (by omega)]
          rcases hro : spec.repeatOffset R.offset R.literals (triple cur.history) with _ | ⟨off, h'⟩
          · rfl
          · rw [hro] at hm
            obtain ⟨⟨s0, hs0, -⟩, -⟩ := hm
            cases hs0
    · rw [if_neg hl0]
      simp only [WP.spec_ok, Steps, RunPost]
      have hl : lft.val = 0 := by scalar_tac
      refine ⟨hsame, fun h => absurd rfl h, fun _ => ⟨cum, S1, lits1, hfr, hpos, by omega, hw1, hc1, ?_⟩⟩
      rcases hgood with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · left; refine ⟨hg1, ?_⟩; rw [hg2, hl]; rfl
      · right; exact ⟨hg1, hg2⟩
  · refine ⟨0, S, lits, rfl, by simp, by simp,
      hst, hn, same_refl _, hw, hc, Or.inl ⟨by omega, rfl⟩⟩


/-- `Sequences::run` from its own fields: `RunPost` of the loop. -/
theorem run_spec (FIXED : Bool) (self : Sequences) (copier : wild.Wild) (fixed : Std.U64)
    (F G : Nat × Nat × Nat) (start : Nat) (S lits : List Nat)
    (hparts : PartsOk FIXED self.tables fixed F G) (hst : StatesIn self.states F G)
    (hn : Nonzero self.cursor.history) (hw : WildOk copier S lits)
    (hc : CursorOk copier self.cursor S lits) (hap : copier.out.length < wild.APART)
    (h64 : 64 ≤ start) (hstart : start ≤ self.bits.at.val)
    (hend : self.bits.at.val ≤ 8 * self.bits.frame.length)
    (hguard : 8 * self.bits.frame.length + 7 ≤ Usize.max) (hcount : self.left.val ≤ 98304) :
    Sequences.run FIXED self copier fixed ⦃ r =>
      RunPost FIXED self.tables fixed self.bits.frame start self.bits.at.val self.left.val copier
        ⟨self.bits.at.val, states3 self.states, triple self.cursor.history, S, lits⟩
        (r.1.1, r.1.2, r.2.1.bits.frame, r.2.1.bits.at, r.2.1.states, r.2.1.cursor, r.2.1.left, r.2.2) ∧
      r.2.1.tables = self.tables ⦄ := by
  unfold Sequences.run
  apply WP.spec_bind (run_loop_spec FIXED _ _ _ _ _ _ copier fixed self.bits self.states self.cursor
    self.tables self.left F G start S lits hparts hst hn hw hc hap h64 hstart hend hguard hcount)
  rintro ⟨w, r, s, i, a, c, i1, back⟩ hp
  show (ok _ : Result _) ⦃ _ ⦄
  simp only [WP.spec_ok]
  exact ⟨hp, trivial⟩

/-- The verdict at the end of a block's sequences: `Blocks::execute` takes the run only when it
ended `Ok` with the stream read down to its first bit, and that is exactly when the RFC's run
succeeds and ends at the stream's first bit. Then the output and literals are the RFC's. -/
theorem run_verdict {FIXED : Bool} {tables : Std.Array Std.U64 2048#usize} {fixed : Std.U64}
    {frame : Slice Std.U8} {start at0 n : Nat} {copier : wild.Wild} {init : spec.SeqState}
    {y : wild.Wild × core.result.Result Unit Error × Slice Std.U8 × Std.Usize ×
      Std.Array Std.U32 3#usize × Cursor × Std.Usize × (wild.Wild → wild.Wild)}
    (hp : RunPost FIXED tables fixed frame start at0 n copier init y) (hstart : start ≤ at0)
    (hat : at0 < Usize.size) (hn : n ≤ 98304) :
    (y.2.1 = .Ok () ∧ y.2.2.2.1.val = start) ↔
      ∃ X, spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
        (cellL tables) n init = some X ∧ X.p = start := by
  have hsz := usize_size_max
  have hsz' : UScalar.size .Usize = Usize.size := by
    rw [UScalar.size_def, Usize.size_def]; simp [UScalarTy.Usize_numBits_eq, Usize.numBits]
  rw [hsz'] at hsz
  obtain ⟨-, herr, hok⟩ := hp
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨cum, S, lits, -, hpos, hcum, -, -, hgood⟩ := hok h1
    rcases hgood with ⟨-, hr⟩ | ⟨-, hlt⟩
    · exact ⟨_, hr, h2⟩
    · exfalso
      rw [h2] at hpos
      by_cases hl : start + cum < Usize.size
      · rw [Nat.mod_eq_of_lt hl] at hpos; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hpos; omega
  · rintro ⟨X, hX, hXp⟩
    by_cases h1 : y.2.1 = .Ok ()
    · refine ⟨h1, ?_⟩
      obtain ⟨cum, S, lits, -, -, -, -, -, hgood⟩ := hok h1
      rcases hgood with ⟨-, hr⟩ | ⟨hr, -⟩
      · rw [hX] at hr; cases hr; exact hXp
      · rw [hX] at hr; cases hr
    · rw [herr h1] at hX; cases hX

end zstd_decoder
