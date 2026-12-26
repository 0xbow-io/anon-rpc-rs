/-
`Blocks::execute` of src/lib.rs against RFC 8878 sections 3.1.1.3.2.2 and 3.1.2: a block's
sequences read from its bitstream (the three initial states, then `Sequences::run`) and executed
on the frame's output, with the literals left after the last sequence, as `spec.execBlock` does
(`execute_spec`). The block is taken exactly when the RFC decodes it; the output it holds up to
the cursor is the RFC's, and it never panics, on 32-bit targets too. The `wild` models used here
(`Wild::new`, `Wild::room`, `Wild::rest`) are those in FunsExternal.lean, each checked against
src/wild.rs by its Kani harness.
-/
module
public import ZstdDecoder.Proofs.SeqRun
public import ZstdDecoder.Proofs.Finish
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder

/-- `wild_sequence_spec` with the back function, the identity. -/
theorem wild_sequence_spec_back (w : wild.Wild) (c : Cursor) (sq : Sequence) (S lits : List Nat)
    (hw : WildOk w S lits) (hap : w.out.length < wild.apart) (hat : c.at.val = S.length)
    (hleft : c.left.val = lits.length)
    (hroom : c.room.val = (w.ceiling : Int) - (S.length + lits.length))
    (hb : sq.back.val ≠ 0) (hsz : sq.literals.val < 2 ^ 18 ∧ sq.length.val < 2 ^ 18) :
    wild.Wild.sequence w c sq ⦃ r =>
      Same r.1.1 w ∧
      (r.1.2 = .Ok () → ∃ S' lits', spec.execSequence S lits sq.literals.val sq.back.val
          sq.length.val = some (S', lits') ∧ S'.length + lits'.length ≤ w.ceiling ∧ WildOk r.1.1 S' lits') ∧
      ((∃ S' lits', spec.execSequence S lits sq.literals.val sq.back.val sq.length.val = some (S', lits') ∧
          S'.length + lits'.length ≤ w.ceiling) → r.1.2 = .Ok ()) ∧ ∀ x, r.2 x = x ⦄ := by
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
    refine ⟨same_refl w, ?_, ?_, fun _ => rfl⟩
    · intro h; simp at h
    rintro ⟨S', lits', he, -⟩
    simp only [spec.execSequence, show lits.length < sq.literals.val by omega, ite_true] at he
    cases he
  · rw [if_neg hl]
    have hamax : c.at.val + sq.literals.val ≤ Usize.max := by
      have : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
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
          have : wild.apart < 2 ^ 64 := by
            simp only [wild.apart]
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
      refine ⟨same_refl w, ?_, ?_, fun _ => rfl⟩
      · intro h; simp at h
      · intro S' lits' he hle
        have := hfit _ _ he
        omega
    · rw [if_neg hr]
      by_cases hsb : start.val < sq.back.val
      · rw [if_pos hsb]
        simp only [WP.spec_ok]
        refine ⟨same_refl w, ?_, ?_, fun _ => rfl⟩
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
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, fun _ => ⟨_, _, hex', by omega, ?_⟩, fun _ _ _ _ => trivial, fun _ => rfl⟩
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

/-- No run that ends at the stream's first bit `start`. -/
def NoGood (start : Nat) (r : Option spec.SeqState) : Prop := ∀ X, r = some X → X.p ≠ start

theorem nogood_of_none {start : Nat} {r : Option spec.SeqState} (h : r = none) : NoGood start r := by
  intro X hX; rw [h] at hX; cases hX

theorem seqRun_p_le {bytes : List Nat} {start cap : Nat} {L O M : Nat → spec.Cell} {n : Nat}
    {X Y : spec.SeqState} (h : spec.seqRun bytes start cap L O M n X = some Y) : Y.p ≤ X.p := by
  induction n generalizing X with
  | zero => simp only [spec.seqRun, Option.some.injEq] at h; rw [h]
  | succ n ih =>
    simp only [spec.seqRun] at h
    split at h
    · cases h
    · rename_i s' hs
      have := ih h
      simp only [spec.seqStep] at hs
      split_ifs at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · split_ifs at hs
          simp only [Option.some.injEq] at hs
          rw [← hs] at this; simp only at this; omega

/-- `RunInv` for a stream that may start above the position the run starts at: the RFC's run
then ends nowhere at the stream's first bit. -/
def RunInvG (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (F G : Nat × Nat × Nat) (frame : Slice Std.U8) (start at0 n : Nat) (copier : wild.Wild)
    (init : spec.SeqState)
    (x : (wild.Wild → wild.Wild) × wild.Wild × Stream × Std.Array Std.U32 3#usize × Cursor × Std.Usize) :
    Prop :=
  (∀ w, x.1 w = w) ∧ ∃ cum S lits, x.2.2.1.frame = frame ∧ (x.2.2.1.at.val + cum) % Usize.size = at0 ∧
    cum + 90 * x.2.2.2.2.2.val ≤ 90 * n ∧ StatesIn x.2.2.2.1 F G ∧ Nonzero x.2.2.2.2.1.history ∧
    Same x.2.1 copier ∧ WildOk x.2.1 S lits ∧ CursorOk x.2.1 x.2.2.2.2.1 S lits ∧
    ((cum + start ≤ at0 ∧
        spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
          (cellL tables) n init =
        spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
          (cellL tables) x.2.2.2.2.2.val
          ⟨x.2.2.1.at.val, states3 x.2.2.2.1, triple x.2.2.2.2.1.history, S, lits⟩) ∨
      (NoGood start (spec.seqRun (nats frame.val) start copier.ceiling (cellL tables)
          (cellO FIXED tables fixed) (cellL tables) n init) ∧ at0 < cum + start))

/-- `RunPost` for a stream that may start above the run's first position. -/
def RunPostG (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (frame : Slice Std.U8) (start at0 n : Nat) (copier : wild.Wild) (init : spec.SeqState)
    (y : wild.Wild × core.result.Result Unit Error × Slice Std.U8 × Std.Usize ×
      Std.Array Std.U32 3#usize × Cursor × Std.Usize × (wild.Wild → wild.Wild)) : Prop :=
  let run := spec.seqRun (nats frame.val) start copier.ceiling (cellL tables)
    (cellO FIXED tables fixed) (cellL tables) n init
  (∀ w, y.2.2.2.2.2.2.2 w = w) ∧ Same y.1 copier ∧
  (y.2.1 ≠ .Ok () → NoGood start run) ∧
  (y.2.1 = .Ok () → ∃ cum S lits, y.2.2.1 = frame ∧ (y.2.2.2.1.val + cum) % Usize.size = at0 ∧
    cum ≤ 90 * n ∧ WildOk y.1 S lits ∧ CursorOk y.1 y.2.2.2.2.2.1 S lits ∧
    ((cum + start ≤ at0 ∧
        run = some ⟨y.2.2.2.1.val, states3 y.2.2.2.2.1, triple y.2.2.2.2.2.1.history, S, lits⟩) ∨
      (NoGood start run ∧ at0 < cum + start)))

theorem run_loop_any (FIXED : Bool) (back : wild.Wild → wild.Wild) (s : Slice Std.U8)
    (i : Std.Usize) (states1 : Std.Array Std.U32 3#usize) (cursor : Cursor) (left : Std.Usize)
    (copier : wild.Wild) (fixed : Std.U64) (bits : Stream) (states2 : Std.Array Std.U32 3#usize)
    (cursor1 : Cursor) (tables : Std.Array Std.U64 2048#usize) (left1 : Std.Usize)
    (F G : Nat × Nat × Nat) (start : Nat) (S lits : List Nat)
    (hparts : PartsOk FIXED tables fixed F G) (hst : StatesIn states2 F G)
    (hn : Nonzero cursor1.history) (hw : WildOk copier S lits) (hc : CursorOk copier cursor1 S lits)
    (hap : copier.out.length < wild.apart) (hback : ∀ w, back w = w)
    (h64 : 64 ≤ start) (hend : bits.at.val ≤ 8 * bits.frame.length)
    (hguard : 8 * bits.frame.length + 7 ≤ Usize.max) (hcount : left1.val ≤ 98304) :
    Sequences.run_loop FIXED back s i states1 cursor left copier fixed bits states2 cursor1 tables left1
      ⦃ y => RunPostG FIXED tables fixed bits.frame start bits.at.val left1.val copier
        ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ y ⦄ := by
  unfold Sequences.run_loop
  refine loop_run _ (fun x => x.2.2.2.2.2.val)
    (RunInvG FIXED tables fixed F G bits.frame start bits.at.val left1.val copier
      ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩)
    (fun _ y => RunPostG FIXED tables fixed bits.frame start bits.at.val left1.val copier
      ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ y) ?_ _ ?_
  · rintro ⟨back1, copier1, bits1, st, cur, lft⟩
      ⟨hbk1, cum, S1, lits1, hfr, hpos, hcum, hsti, hnz, hsame, hw1, hc1, hgood⟩
    simp only at hbk1 hfr hpos hcum hsti hnz hsame hw1 hc1 hgood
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
      have hcase : (NoGood start (run left1.val ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩) ∧
            bits.at.val < cum + R.used + start) ∨
          (cum + R.used + start ≤ bits.at.val ∧ bits1.at.val = bits.at.val - cum ∧
            run left1.val ⟨bits.at.val, states3 states2, triple cursor1.history, S, lits⟩ =
              run lft.val ⟨bits1.at.val, states3 st, triple cur.history, S1, lits1⟩) := by
        rcases hgood with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
        · have hbe := pos_eq hpos hb1 hb0 (by omega)
          by_cases hin : cum + R.used + start ≤ bits.at.val
          · exact Or.inr ⟨hin, hbe, hg2⟩
          · refine Or.inl ⟨nogood_of_none ?_, by omega⟩
            rw [hg2, hX, if_pos (by omega)]
        · exact Or.inl ⟨hg1, by omega⟩
      clear hgood
      have hap1 : copier1.out.length < wild.apart := by rw [hsame.2.2.2.2.2.2]; exact hap
      have hceil : copier1.ceiling = copier.ceiling := hsame.2.2.2.1
      have hb2 : bits2.at.val < Usize.size := by have := bits2.at.hmax; scalar_tac
      rcases r with sq | e
      · obtain ⟨hlb, hmb, hbk⟩ := hP4 sq rfl
        have hsz18 : sq.literals.val < 2 ^ 18 ∧ sq.length.val < 2 ^ 18 := by
          obtain ⟨-, -, a3⟩ := cL; obtain ⟨-, -, c3⟩ := cM; omega
        obtain ⟨hca, hcl, hcr⟩ := hc1
        simp only []
        step with wild_sequence_spec_back copier1 { cur with history := hist } sq S1 lits1 hw1 hap1 hca hcl hcr
          hbk hsz18 as ⟨next, accepted, sback, hW1, hW2, hW3, hsb⟩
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
          have hapart : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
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
          simp only [Steps, RunInvG, hrun]
          refine ⟨?_, by omega, fun _ h => h⟩
          refine ⟨fun w => by rw [hsb, hbk1], cum + R.used, S', lits', hP1.trans hfr, hpos', by omega, ?_, by rw [hc2h]; exact hP3,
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
        · simp only [WP.spec_ok, Steps, RunPostG, hrun]
          refine ⟨fun w => by rw [hsb, hbk1], same_trans hW1 hsame, fun _ => ?_, fun h => by simp at h⟩
          rcases hcase with ⟨hc1, -⟩ | ⟨hin, hbe, hg⟩
          · exact hc1
          · obtain ⟨off, h', hro, e1, e2, e3, e4, e5, e6⟩ := hgood hin hbe
            apply nogood_of_none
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
      · simp only [WP.spec_ok, Steps, RunPostG, hrun]
        refine ⟨hbk1, hsame, fun _ => ?_, fun h => by simp at h⟩
        rcases hcase with ⟨hc1, -⟩ | ⟨hin, hbe, hg⟩
        · exact hc1
        · obtain ⟨-, hm⟩ := hP7 (by omega) (by rw [hfr] at *; omega) hguard
          apply nogood_of_none
          rw [hg, hX, if_neg (by omega)]
          rcases hro : spec.repeatOffset R.offset R.literals (triple cur.history) with _ | ⟨off, h'⟩
          · rfl
          · rw [hro] at hm
            obtain ⟨⟨s0, hs0, -⟩, -⟩ := hm
            cases hs0
    · rw [if_neg hl0]
      simp only [WP.spec_ok, Steps, RunPostG]
      have hl : lft.val = 0 := by scalar_tac
      refine ⟨hbk1, hsame, fun h => absurd rfl h, fun _ => ⟨cum, S1, lits1, hfr, hpos, by omega, hw1, hc1, ?_⟩⟩
      rcases hgood with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · left; refine ⟨hg1, ?_⟩; rw [hg2, hl]; rfl
      · right; exact ⟨hg1, hg2⟩
  · refine ⟨hback, 0, S, lits, rfl, by simp, by simp, hst, hn, same_refl _, hw, hc, ?_⟩
    by_cases hs : start ≤ bits.at.val
    · exact Or.inl ⟨by omega, rfl⟩
    · refine Or.inr ⟨fun X hX => ?_, by omega⟩
      have := seqRun_p_le hX
      simp only at this
      omega

/-- `run_verdict` for `RunPostG`: the block's final check passes exactly when the RFC's run ends
at the stream's first bit. -/
theorem run_verdict_g {FIXED : Bool} {tables : Std.Array Std.U64 2048#usize} {fixed : Std.U64}
    {frame : Slice Std.U8} {start at0 n : Nat} {copier : wild.Wild} {init : spec.SeqState}
    {y : wild.Wild × core.result.Result Unit Error × Slice Std.U8 × Std.Usize ×
      Std.Array Std.U32 3#usize × Cursor × Std.Usize × (wild.Wild → wild.Wild)}
    (hp : RunPostG FIXED tables fixed frame start at0 n copier init y)
    (hroom : start + 90 * n < Usize.size) :
    (y.2.1 = .Ok () ∧ y.2.2.2.1.val = start) ↔
      ∃ X, spec.seqRun (nats frame.val) start copier.ceiling (cellL tables) (cellO FIXED tables fixed)
        (cellL tables) n init = some X ∧ X.p = start := by
  obtain ⟨-, -, herr, hok⟩ := hp
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨cum, S, lits, -, hpos, hcum, -, -, hgood⟩ := hok h1
    rcases hgood with ⟨-, hr⟩ | ⟨-, hlt⟩
    · exact ⟨_, hr, h2⟩
    · exfalso
      rw [h2, Nat.mod_eq_of_lt (by omega)] at hpos; omega
  · rintro ⟨X, hX, hXp⟩
    by_cases h1 : y.2.1 = .Ok ()
    · refine ⟨h1, ?_⟩
      obtain ⟨cum, S, lits, -, -, -, -, -, hgood⟩ := hok h1
      rcases hgood with ⟨-, hr⟩ | ⟨hr, -⟩
      · rw [hX] at hr; cases hr; exact hXp
      · exact absurd hXp (hr X hX)
    · exact absurd hXp (herr h1 X hX)

/-- `Bits::take` at any position: a value below `2^n`, the position down by `n` (to 0 at
least), and with the bits to read, the RFC's `bitsBelow`. -/
theorem bits_take_any (b : Bits) (n : Std.U8) (hn : n.val ≤ 31) :
    Bits.take b n ⦃ r => r.1.val < 2 ^ n.val ∧ r.2.frame = b.frame ∧ r.2.start = b.start ∧
      r.2.at.val = b.at.val - n.val ∧
      (Reads b → r.1.val = spec.bitsBelow (nats b.frame.val) b.at.val n.val) ⦄ := by
  by_cases hr : Reads b
  · apply WP.spec_mono (bits_take_spec b n hn hr)
    rintro ⟨v, b'⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4, fun _ => h1⟩
    rw [h1, spec.bitsBelow]; exact Nat.mod_lt _ (by positivity)
  · unfold Bits.take Bits.peek Peek.take
    step with peek_at_total as ⟨w⟩
    simp only [lift, bind_ok]
    have hn1 : (core.convert.num.FromU32U8.from n).val = n.val := by
      simp [core.convert.num.FromU32U8.from_val_eq]
    step as ⟨i, hi, _hi⟩
    step as ⟨i1, hi1, _hi1⟩
    step as ⟨i2, hi2, _hi2⟩
    step with low_val as ⟨v, hv⟩
    step as ⟨i3, _hi3⟩
    step as ⟨i4, _hi4⟩
    simp only [Bits.skip, lift, bind_ok, WP.spec_ok]
    refine ⟨?_, trivial, trivial, by rw [sat_sub_val]; simp [hn1], fun h => absurd h hr⟩
    have hw : w.val < 2 ^ 64 := w.hBounds
    have hi' : i.val < 2 ^ 63 := by rw [hi, Nat.shiftRight_eq_div_pow]; omega
    have hi2' : i2.val < 2 ^ n.val := by
      rw [hi2, Nat.shiftRight_eq_div_pow, hi1, hn1, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
        show n.val + (63 - n.val) = 63 by omega]
      exact hi'
    rw [hv]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi2'


theorem slack_spec : SLACK ⦃ k => k.val = 64 ⦄ := by
  simp only [SLACK, CHUNK]
  step as ⟨z, hz⟩
  rw [hz]

/-- A block's literals `lits` as `Literals` holds them: in the input or the held buffer, each
with `SLACK` bytes past them, or in the output `out` from `start`, ending `SLACK` past `limit`. -/
def LitsOk (lit : Literals) (out : List MU) (at0 limit : Nat) (lits : List Nat) : Prop :=
  lits.length ≤ wild.BLOCK_MAX ∧
  match lit with
  | .Input b => wild.SLACK ≤ b.length ∧ lits = nats (b.val.take (b.length - wild.SLACK))
  | .Held b => wild.SLACK ≤ b.length ∧ b.length - wild.SLACK = lits.length ∧
      ∀ j < lits.length, (b.val[j]!).map (·.val) = some (lits[j]!)
  | .Output st c => c.val = lits.length ∧ at0 + wild.SLACK ≤ st.val ∧
      st.val + c.val = limit + wild.SLACK ∧
      ∀ j < c.val, (out[st.val + j]!).map (·.val) = some (lits[j]!)

theorem lits_count_spec (lit : Literals) (out : List MU) (at0 limit : Nat) (lits : List Nat)
    (h : LitsOk lit out at0 limit lits) : Literals.count lit ⦃ n => n.val = lits.length ⦄ := by
  obtain ⟨-, h⟩ := h
  unfold Literals.count
  cases lit with
  | Input b =>
    have hbl : b.length = b.val.length := rfl
    obtain ⟨h1, h2⟩ := h
    step with slack_spec as ⟨k, hk⟩
    have : k.val ≤ (Slice.len b).val := by simp [wild.SLACK] at h1 ⊢; omega
    step as ⟨n, hn⟩
    rw [hn, h2, hk]; simp [wild.SLACK]
  | Held b =>
    have hbl : b.length = b.val.length := rfl
    obtain ⟨h1, h2, -⟩ := h
    step with slack_spec as ⟨k, hk⟩
    have : k.val ≤ (Slice.len b).val := by simp [wild.SLACK] at h1 ⊢; omega
    step as ⟨n, hn⟩
    rw [hn, ← h2, hk]; simp [wild.SLACK]
  | Output st c =>
    obtain ⟨h1, -⟩ := h
    simp only [WP.spec_ok]; exact h1

/-- `Wild::new` under the bounds its Kani harness checks: a copier for output `S` and the block's
literals, with ceiling `limit`. -/
theorem wild_new_spec (out : Slice MU) (lit : Literals) (at0 limit len : Std.Usize) (S lits : List Nat)
    (hH : Holds out.val S) (hat : at0.val = S.length) (hal : at0.val ≤ limit.val)
    (hll : limit.val ≤ len.val) (hout : out.length = limit.val + 2 * wild.SLACK)
    (hap : out.length < wild.apart) (hlits : LitsOk lit out.val at0.val limit.val lits)
    (hfit : S.length + lits.length ≤ limit.val) :
    wild.Wild.new out lit at0 (limit, len) ⦃ r => WildOk r.1 S lits ∧ r.1.out = out ∧
      r.1.ceiling = limit.val ∧ r.1.limit = limit.val ∧ r.1.len = len.val ∧
      r.1.count = lits.length ∧ (r.1.src = none ∨ r.1.placed = wild.apart) ∧ ∀ w, r.2 w = w.out ⦄ := by
  obtain ⟨hbm, hl⟩ := hlits
  unfold wild.Wild.new
  simp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hS : wild.SLACK = 64 := rfl
  have hA : wild.SLACK < wild.apart := by
    simp only [wild.apart, hS]; have := usize_size_max; simp only [Usize.max] at *; omega
  cases lit with
  | Input b =>
    have hbl : b.length = b.val.length := rfl
    obtain ⟨h1, h2⟩ := hl
    have hlen : lits.length = b.length - wild.SLACK := by rw [h2]; simp [nats, Slice.length]
    apply WP.spec_bind (Pₘ := fun x => x = (some ((b.val.take (b.length - wild.SLACK)).map some),
      b.length - wild.SLACK, wild.apart))
    · simp only [if_neg (show ¬ b.length < wild.SLACK by omega), WP.spec_ok]
    intro x h
    subst h
    show (if wild.BLOCK_MAX < b.length - wild.SLACK then fail .panic else _) ⦃ _ ⦄
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]
    simp only [WP.spec_ok]
    have hol : out.length = out.val.length := rfl
    refine ⟨⟨hH, by simp; omega, fun j hj => ?_, by simp; omega, le_refl _, by simp; omega,
      fun h => by cases h⟩, by trivial, by trivial, by trivial, by trivial, by simp; omega, Or.inr (by trivial), fun _ => by trivial⟩
    simp only [wild.literal]
    rw [show b.length - wild.SLACK - lits.length + j = j by omega, h2]
    have hj' : j < (b.val.take (b.length - wild.SLACK)).length := by
      simp [Slice.length] at hlen ⊢; omega
    rw [getElem!_pos _ j (by simpa using hj'), getElem!_pos (nats _) j (by simpa [nats] using hj')]
    simp [nats]
  | Held b =>
    have hbl : b.length = b.val.length := rfl
    obtain ⟨h1, h2, h3⟩ := hl
    apply WP.spec_bind (Pₘ := fun x => x = (some (b.val.take (b.length - wild.SLACK)),
      b.length - wild.SLACK, wild.apart))
    · simp only [if_neg (show ¬ b.length < wild.SLACK by omega), WP.spec_ok]
    intro x h
    subst h
    show (if wild.BLOCK_MAX < b.length - wild.SLACK then fail .panic else _) ⦃ _ ⦄
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]
    simp only [WP.spec_ok]
    have hol : out.length = out.val.length := rfl
    refine ⟨⟨hH, by simp; omega, fun j hj => ?_, by simp; omega, le_refl _, by simp; omega,
      fun h => by cases h⟩, by trivial, by trivial, by trivial, by trivial, by simp; omega, Or.inr (by trivial), fun _ => by trivial⟩
    simp only [wild.literal]
    rw [show b.length - wild.SLACK - lits.length + j = j by omega, ← h3 j hj]
    have hj' : j < (b.val.take (b.length - wild.SLACK)).length := by
      simp [Slice.length] at h2 ⊢; omega
    rw [getElem!_pos _ j hj', getElem!_pos b.val j (by simp [Slice.length] at h2 ⊢; omega)]
    simp
  | Output st c =>
    obtain ⟨h1, h2, h3, h4⟩ := hl
    apply WP.spec_bind (Pₘ := fun x => x = (none, c.val, st.val))
    · simp only [if_neg (show ¬ ¬ (at0.val + wild.SLACK ≤ st.val) by omega),
        if_neg (show ¬ ¬ (st.val + c.val ≤ limit.val + wild.SLACK) by omega), WP.spec_ok]
    intro x h
    subst h
    show (if wild.BLOCK_MAX < c.val then fail .panic else _) ⦃ _ ⦄
    have hol : out.length = out.val.length := rfl
    have hst : st.val ≠ wild.apart := by omega
    simp only [if_neg hst]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [WP.spec_ok]
    refine ⟨⟨hH, by first | omega | (simp; omega) | (show _ = _; omega), fun j hj => ?_, by first | omega | (simp; omega) | (show _ = _; omega), by first | omega | (simp; omega) | (show _ = _; omega), by first | omega | (simp; omega) | (show _ = _; omega),
      fun _ => by first | omega | (simp; omega) | (show _ = _; omega)⟩, by trivial, by first | omega | (simp; omega) | (show _ = _; omega), by trivial, by trivial, by first | omega | (simp; omega) | (show _ = _; omega),
      Or.inl (by trivial), fun _ => by trivial⟩
    simp only [wild.literal]
    rw [show c.val - lits.length + j = j by omega]
    exact h4 j (by omega)

theorem apart_lt : (wild.apart : Int) < 2 ^ (IScalarTy.Isize.numBits - 1) := by
  simp only [wild.apart, Usize.max, IScalarTy.Isize_numBits_eq, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- `Wild::room` below `APART`. -/
theorem wild_room_spec (w : wild.Wild) (a l : Std.Usize) (h1 : w.ceiling < wild.apart)
    (h2 : a.val + l.val < wild.apart) :
    wild.Wild.room w a l ⦃ r => r.val = (w.ceiling : Int) - (a.val + l.val : Nat) ⦄ := by
  have := apart_lt
  unfold wild.Wild.room
  rw [dif_pos ⟨by omega, by omega⟩]
  simp only [WP.spec_ok]
  rw [IScalar.ofInt_val_eq]

theorem setSlice_get! {α : Type _} [Inhabited α] (s s' : List α) (i j : Nat) :
    (s.setSlice! i s')[j]! = if i ≤ j ∧ j - i < s'.length ∧ j < s.length then s'[j - i]! else s[j]! := by
  split_ifs with h
  · simp only [getElem!_def, List.setSlice!_getElem?_middle _ _ _ _ h]
  · by_cases h1 : j < i
    · simp only [getElem!_def, List.setSlice!_getElem?_prefix _ _ _ _ h1]
    · by_cases h2 : i + s'.length ≤ j
      · simp only [getElem!_def, List.setSlice!_getElem?_suffix _ _ _ _ h2]
      · have : s.length ≤ j := by omega
        rw [getElem!_neg _ _ (by simp [List.length_setSlice!]; omega), getElem!_neg _ _ (by omega)]

/-- `Wild::rest` copies the literals left after the output `S`, giving `S ++ lits`. -/
theorem wild_rest_spec (w : wild.Wild) (n a : Std.Usize) (S lits : List Nat) (hw : WildOk w S lits)
    (hn : n.val = lits.length) (ha : a.val = S.length) (hap : w.out.length < wild.apart)
    (hpl : w.src = none ∨ w.placed = wild.apart) :
    wild.Wild.rest w n a ⦃ r => (∃ e : Std.Usize, r.1 = .Ok e ∧ e.val = S.length + lits.length) ∧
      Holds r.2.1.out.val (S ++ lits) ∧ r.2.1.out.length = w.out.length ∧ ∀ x, r.2.2 x = x ⦄ := by
  obtain ⟨⟨hSl, hS⟩, hcnt, hlit, hcl, hlim, hout, hsrc⟩ := hw
  have hlen : w.out.val.length = w.out.length := rfl
  have hapart : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
  unfold wild.Wild.rest
  rw [if_neg (by omega)]
  step as ⟨e, he⟩
  rw [if_neg (by omega), if_neg ?_]
  swap
  · intro h; apply h
    by_cases hp : w.placed = wild.apart
    · exact Or.inl hp
    · right
      have := hsrc (by rcases hpl with h | h; exact h; exact absurd h hp)
      omega
  simp only [WP.spec_ok]
  refine ⟨⟨e, rfl, by omega⟩, ⟨by simp [List.length_setSlice!]; omega, fun i hi => ?_⟩,
    by simp [Slice.length, List.length_setSlice!], fun _ => rfl⟩
  simp only [Slice.from_val]
  rw [setSlice_get!]
  simp only [List.length_append] at hi
  by_cases h1 : i < S.length
  · rw [if_neg (by omega), hS i h1, getElem!_pos (S ++ lits) i (by simp; omega),
      getElem!_pos S i h1, List.getElem_append_left h1]
  · rw [if_pos (by simp; omega)]
    simp only [List.length_map, List.length_range] at *
    rw [getElem!_pos _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show w.count - n.val + (i - a.val) = w.count - lits.length + (i - S.length) by omega,
      hlit _ (by omega), getElem!_pos (S ++ lits) i (by simp; omega),
      List.getElem_append_right (by omega), getElem!_pos lits _ (by omega)]


theorem seqStep_size {bytes : List Nat} {start cap : Nat} {L O M : Nat → spec.Cell} {last : Bool}
    {X Y : spec.SeqState} (h : spec.seqStep bytes start cap L O M last X = some Y) :
    X.out.length + X.lits.length ≤ Y.out.length + Y.lits.length := by
  simp only [spec.seqStep] at h
  split_ifs at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hex
      split_ifs at h
      simp only [Option.some.injEq] at h
      rw [← h]
      obtain ⟨-, h1, h2⟩ := exec_lengths hex
      simp only; omega

theorem seqRun_size {bytes : List Nat} {start cap : Nat} {L O M : Nat → spec.Cell} {n : Nat}
    {X Y : spec.SeqState} (h : spec.seqRun bytes start cap L O M n X = some Y) :
    X.out.length + X.lits.length ≤ Y.out.length + Y.lits.length := by
  induction n generalizing X with
  | zero => simp only [spec.seqRun, Option.some.injEq] at h; rw [h]
  | succ n ih =>
    simp only [spec.seqRun] at h
    split at h
    · cases h
    · rename_i s' hs
      exact le_trans (seqStep_size hs) (ih h)

/-- A block the RFC decodes keeps the output so far and its literals, and stays within `cap`. -/
theorem execBlock_size {bytes : List Nat} {start top cap : Nat} {L O M : Nat → spec.Cell}
    {F logs : Nat × Nat × Nat} {count : Nat} {history : Nat × Nat × Nat} {out lits o : List Nat}
    {h : Nat × Nat × Nat}
    (he : spec.execBlock bytes start top cap L O M F logs count history out lits = some (o, h)) :
    out.length + lits.length ≤ o.length ∧ o.length ≤ cap := by
  simp only [spec.execBlock] at he
  split_ifs at he
  split at he
  · cases he
  · rename_i X hX
    split_ifs at he with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := seqRun_size hX
    simp only at this
    simp only [List.length_append]; omega

/-- `Sequences::run` from its own fields, for a stream that may start above its first position. -/
theorem run_any_spec (FIXED : Bool) (self : Sequences) (copier : wild.Wild) (fixed : Std.U64)
    (F G : Nat × Nat × Nat) (start : Nat) (S lits : List Nat)
    (hparts : PartsOk FIXED self.tables fixed F G) (hst : StatesIn self.states F G)
    (hn : Nonzero self.cursor.history) (hw : WildOk copier S lits)
    (hc : CursorOk copier self.cursor S lits) (hap : copier.out.length < wild.apart)
    (h64 : 64 ≤ start) (hend : self.bits.at.val ≤ 8 * self.bits.frame.length)
    (hguard : 8 * self.bits.frame.length + 7 ≤ Usize.max) (hcount : self.left.val ≤ 98304) :
    Sequences.run FIXED self copier fixed ⦃ r =>
      RunPostG FIXED self.tables fixed self.bits.frame start self.bits.at.val self.left.val copier
        ⟨self.bits.at.val, states3 self.states, triple self.cursor.history, S, lits⟩
        (r.1.1, r.1.2, r.2.1.bits.frame, r.2.1.bits.at, r.2.1.states, r.2.1.cursor, r.2.1.left, r.2.2) ⦄ := by
  unfold Sequences.run
  apply WP.spec_bind (run_loop_any FIXED _ _ _ _ _ _ copier fixed self.bits self.states self.cursor
    self.tables self.left F G start S lits hparts hst hn hw hc hap (fun _ => rfl) h64 hend hguard hcount)
  rintro ⟨w, r, s, i, a, c, i1, back⟩ hp
  show (ok _ : Result _) ⦃ _ ⦄
  simp only [WP.spec_ok]
  exact hp

/-- The output after a copier's bytes are put back at its start. -/
theorem holds_setSlice0 (spare w : List MU) (S : List Nat) (h : Holds w S) (hl : w.length ≤ spare.length) :
    Holds (spare.setSlice! 0 w) S := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [List.length_setSlice!]; omega, fun i hi => ?_⟩
  rw [setSlice_get!, if_pos (by omega)]
  simpa using h2 i hi

theorem holds_take (spare : List MU) (S : List Nat) (n : Nat) (h : Holds spare S) (hn : S.length ≤ n) :
    Holds (spare.take n) S := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; omega), List.getElem_take, ← getElem!_pos spare i (by omega)]
  exact h2 i hi

theorem litsOk_take (lit : Literals) (spare : List MU) (at0 limit : Nat) (lits : List Nat) (n : Nat)
    (h : LitsOk lit spare at0 limit lits) (hn : limit + wild.SLACK ≤ n) (hs : n ≤ spare.length) :
    LitsOk lit (spare.take n) at0 limit lits := by
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, ?_⟩
  cases lit with
  | Input b => exact h
  | Held b => exact h
  | Output st c =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_take, ← getElem!_pos spare _ (by omega)]
    exact h4 j hj


/-- The block's output bound: `min(len, at + block_max)`. -/
def limitOf (self : Blocks) : Nat := min self.len.val (self.at.val + self.block_max.val)

/-- What `Blocks::execute` needs of `Blocks`: output `S` below `at`, room for `len` bytes and the
copies' slack, all below `APART`. -/
def BlocksOk (self : Blocks) (S : List Nat) : Prop :=
  Holds self.out.spare.val S ∧ self.at.val = S.length ∧ self.at.val ≤ self.len.val ∧
    self.len.val + 2 * wild.SLACK ≤ self.out.spare.length ∧ self.len.val + 2 * wild.SLACK < wild.apart ∧
    self.block_max.val ≤ wild.BLOCK_MAX ∧ Nonzero self.offsets

theorem usize_max_lt64 : Usize.max < 2 ^ 64 := by
  simp only [Usize.max_def, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- The test at the end of a block: the stream's bits fill it when the reader stands at its start. -/
theorem fill_check_spec (s : Stream) (start : Std.Usize) (h0 : 0 < start.val) (hm : start.val ≤ Isize.max) :
    (do
      let b ← Stream.bits s start
      let o ← Bits.left b
      core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize) o (some 0#usize))
      ⦃ b1 => b1 = true ↔ s.at.val ≠ start.val ⦄ := by
  have hv : core.num.Isize.MAX.val = Isize.max := by
    simp only [core.num.Isize.MAX]; rw [IScalar.ofInt_val_eq]
  have hIM : Isize.max = 2 ^ (System.Platform.numBits - 1) - 1 := by
    simp [Isize.max, Isize.numBits]
  have hh : core.num.Isize.MAX.val.natAbs < 2 ^ UScalarTy.Usize.numBits := by
    rw [hv, hIM, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold Stream.bits core.num.Isize.unsigned_abs
  rw [dif_pos hh]
  have hnat : (Usize.ofNatCore core.num.Isize.MAX.val.natAbs hh).val = Isize.max.natAbs := by
    rw [Usize.ofNatCore_val_eq, hv]
  have hm' : (start.val : Int) ≤ Isize.max := hm
  have key : ∀ b : Bits, b.start = start → (b.at.val = s.at.val ∨ (b.at.val = 0 ∧ Isize.max < (s.at.val : Int))) →
      (do let o ← Bits.left b
          core.cmp.PartialEq.ne.trait_default
            (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize) o (some 0#usize))
        ⦃ b1 => b1 = true ↔ s.at.val ≠ start.val ⦄ := by
    intro b hbs hba
    unfold Bits.left
    apply WP.spec_bind (Pₘ := fun o => o = b.at.checked_sub b.start) ((WP.spec_ok _).mpr rfl)
    rintro o rfl
    have hcs := Usize.checked_sub_bv_spec b.at b.start
    have hne : b.at.val = start.val ↔ s.at.val = start.val := by
      rcases hba with h | ⟨h1, h2⟩
      · rw [h]
      · rw [h1]; constructor <;> intro h <;> omega
    have heq : (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize).eq
        (b.at.checked_sub b.start) (some 0#usize) ⦃ r => r ↔ b.at.checked_sub b.start = some 0#usize ⦄ := by
      revert hcs
      cases b.at.checked_sub b.start with
      | none => intro _; simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
      | some z =>
        intro _
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2]
    apply WP.spec_mono (core.cmp.PartialEq.ne.trait_default.spec _ _ _ heq)
    intro r hr
    rw [hr, ← not_iff_not, not_not, not_not, ← hne]
    revert hcs
    cases b.at.checked_sub b.start with
    | none => intro h; simp only at h; rw [hbs] at h; simp; omega
    | some z =>
      intro h; simp only at h; rw [hbs] at h
      constructor
      · intro hz; simp only [Option.some.injEq] at hz; rw [hz] at h; simp at h; omega
      · intro he; congr 1; apply UScalar.eq_of_val_eq; simp; omega
  apply WP.spec_bind (Pₘ := fun b : Bits => b.start = start ∧
    (b.at.val = s.at.val ∨ (b.at.val = 0 ∧ Isize.max < (s.at.val : Int))))
  · apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val = Isize.max.natAbs) ((WP.spec_ok _).mpr hnat)
    intro i hi
    split
    · rename_i hgt
      rw [WP.spec_ok]
      refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      have hgt' : i.val < s.at.val := hgt
      have : (0 : Int) ≤ Isize.max := by rw [hIM]; have := Nat.one_le_two_pow (n := System.Platform.numBits - 1); omega
      omega
    · rw [WP.spec_ok]; exact ⟨rfl, Or.inl rfl⟩
  · rintro b ⟨h1, h2⟩; exact key b h1 h2

theorem spec_ok_bind {α β : Type} (x : α) (k : α → Result β) (P : β → Prop) (h : k x ⦃ P ⦄) :
    Std.bind (ok x) k ⦃ P ⦄ :=
  WP.spec_bind (Pₘ := fun y => y = x) ((WP.spec_ok _).mpr rfl) (fun _ hy => hy ▸ h)

theorem fill_check_k (s : Stream) (start : Std.Usize) (h0 : 0 < start.val) (hm : start.val ≤ Isize.max)
    {β : Type} (k : Bool → Result β) (P : β → Prop)
    (hk : ∀ b1, (b1 = true ↔ s.at.val ≠ start.val) → k b1 ⦃ P ⦄) :
    (do
      let b ← Stream.bits s start
      let o ← Bits.left b
      let b1 ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize) o (some 0#usize)
      k b1) ⦃ P ⦄ := by
  have h := fill_check_spec s start h0 hm
  simp only [← Std.bind_assoc] at h ⊢
  exact WP.spec_bind h hk

/-- All three repeated offsets nonzero (section 3.1.2.5). -/
def NZ (h : Nat × Nat × Nat) : Prop := h.1 ≠ 0 ∧ h.2.1 ≠ 0 ∧ h.2.2 ≠ 0

theorem nz_repeat {ofv ll : Nat} {r : Nat × Nat × Nat} {o : Nat} {h : Nat × Nat × Nat} (hr : NZ r)
    (he : spec.repeatOffset ofv ll r = some (o, h)) : NZ h := by
  obtain ⟨r1, r2, r3⟩ := hr
  unfold spec.repeatOffset at he
  generalize (if ll = 0 then ofv + 1 else ofv) = k at he
  by_cases h3 : 3 < ofv
  · rw [if_pos h3] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact ⟨by omega, r1, r2⟩
  · rw [if_neg h3] at he
    rcases k with _ | _ | _ | _ | k <;> simp only at he <;> split_ifs at he with hz <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact ⟨hz, r1, r2⟩
    · exact ⟨r1, r2, r3⟩
    · exact ⟨r2, r1, r3⟩
    · exact ⟨r3, r1, r2⟩
    · exact ⟨hz, r1, r2⟩

theorem nz_seqRun {bytes : List Nat} {start cap : Nat} {L O M : Nat → spec.Cell} {n : Nat}
    {X Y : spec.SeqState} (hx : NZ X.history) (h : spec.seqRun bytes start cap L O M n X = some Y) :
    NZ Y.history := by
  induction n generalizing X with
  | zero => simp only [spec.seqRun, Option.some.injEq] at h; rw [← h]; exact hx
  | succ n ih =>
    simp only [spec.seqRun] at h
    split at h
    · cases h
    · rename_i s' hs
      apply ih _ h
      simp only [spec.seqStep] at hs
      split_ifs at hs
      split at hs
      · cases hs
      · rename_i o hh hrep
        split at hs
        · cases hs
        · split_ifs at hs
          simp only [Option.some.injEq] at hs
          rw [← hs]
          exact nz_repeat hx hrep

theorem postG_fixed (t : Std.Array Std.U64 2048#usize) (f g : Std.U64) (frame : Slice Std.U8)
    (start at0 n : Nat) (copier : wild.Wild) (init : spec.SeqState)
    (y : wild.Wild × core.result.Result Unit Error × Slice Std.U8 × Std.Usize ×
      Std.Array Std.U32 3#usize × Cursor × Std.Usize × (wild.Wild → wild.Wild)) :
    RunPostG false t f frame start at0 n copier init y ↔ RunPostG false t g frame start at0 n copier init y := by
  have : cellO false t f = cellO false t g := by funext s; simp [cellO]
  unfold RunPostG; rw [this]

theorem partsOk_fixed (t : Std.Array Std.U64 2048#usize) (f g : Std.U64) (F G : Nat × Nat × Nat) :
    PartsOk false t f F G ↔ PartsOk false t g F G := by
  have : cellO false t f = cellO false t g := by funext s; simp [cellO]
  unfold PartsOk; rw [this]

set_option maxHeartbeats 4000000 in
theorem execute_spec (self : Blocks) (bits : Bits) (a : Std.Array Std.U8 3#usize) (count : Std.Usize)
    (literals : Literals) (tables : Tables) (S lits : List Nat)
    (hb : BlocksOk self S) (hlits : LitsOk literals self.out.spare.val self.at.val (limitOf self) lits)
    (hlb : lits.length ≤ self.block_max.val)
    (h64 : 64 ≤ bits.start.val) (hse : bits.start.val ≤ bits.at.val)
    (hend : bits.at.val ≤ 8 * bits.frame.length) (hsmall : 8 * bits.frame.length + 7 < wild.apart)
    (ha : (a.val[0]!).val ≤ 9 ∧ (a.val[1]!).val ≤ 9 ∧ (a.val[2]!).val ≤ 9)
    (hcount : count.val ≤ 98304)
    (hparts : PartsOk ((a.val[1]!).val = 0) tables.entries (tables.entries.val[512]!) (0, 512, 1024)
      ((a.val[0]!).val, (a.val[1]!).val, (a.val[2]!).val)) :
    Blocks.execute self bits a count literals tables ⦃ r =>
      let E := spec.execBlock (nats bits.frame.val) bits.start.val bits.at.val (limitOf self)
        (cellL tables.entries) (cellO ((a.val[1]!).val = 0) tables.entries (tables.entries.val[512]!))
        (cellL tables.entries) (0, 512, 1024) ((a.val[0]!).val, (a.val[1]!).val, (a.val[2]!).val)
        count.val (triple self.offsets) S lits
      (r.1 = .Ok () ↔ ∃ o h, E = some (o, h)) ∧
      (∀ o h, E = some (o, h) → Holds r.2.out.spare.val o ∧ r.2.at.val = o.length ∧
        triple r.2.offsets = h ∧ Nonzero r.2.offsets) ∧
      r.2.out.spare.length = self.out.spare.length ∧
      r.2 = { self with out := r.2.out, «at» := r.2.at, offsets := r.2.offsets } ⦄ := by
  obtain ⟨hH, hat, hal, hroom, hap, hbm, hnz⟩ := hb
  have hS : wild.SLACK = 64 := rfl
  have hBM : wild.BLOCK_MAX = 131072 := rfl
  have hapart : wild.apart ≤ Usize.max := by simp only [wild.apart]; exact Nat.div_le_self _ _
  have hl3 : a.val.length = 3 := a.property
  have hA2 : 2 * wild.apart ≤ Usize.max ∧ 2 ^ 31 - 1 ≤ wild.apart := by
    obtain ⟨h1, h2⟩ := usize_size_max
    simp only [wild.apart]
    omega
  unfold Blocks.execute
  step as ⟨lb, hlb0⟩
  step as ⟨ob, hob0⟩
  step as ⟨rb, hrb0⟩
  step with lits_count_spec literals _ _ _ lits hlits as ⟨n, hn⟩
  have hl0 : lits.length ≤ wild.BLOCK_MAX := hlits.1
  unfold Blocks.room
  have hsum : self.at.val + n.val ≤ Usize.max := by rw [hn]; omega
  step as ⟨e1, he1⟩
  -- the RFC's block, and what it needs of the output so far
  generalize hE : spec.execBlock (nats bits.frame.val) bits.start.val bits.at.val (limitOf self)
    (cellL tables.entries) (cellO ((a.val[1]!).val = 0) tables.entries (tables.entries.val[512]!))
    (cellL tables.entries) (0, 512, 1024) ((a.val[0]!).val, (a.val[1]!).val, (a.val[2]!).val)
    count.val (triple self.offsets) S lits = E
  have hEsize : ∀ o h, E = some (o, h) → S.length + lits.length ≤ o.length ∧ o.length ≤ limitOf self :=
    fun o h he => execBlock_size (hE.trans he)
  by_cases hbig : e1 > self.len
  · rw [if_pos hbig]
    have hno : ∀ o h, E ≠ some (o, h) := by
      intro o h he
      have := hEsize o h he
      have hb' : self.len.val < e1.val := hbig
      simp only [limitOf] at this
      omega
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
    beta_reduce
    refine ⟨⟨fun h => by simp at h, fun ⟨o, h, he⟩ => absurd he (hno o h)⟩,
      fun o h he => absurd he (hno o h), rfl, rfl⟩
  · rw [if_neg hbig]
    have hb' : e1.val ≤ self.len.val := Nat.not_lt.mp hbig
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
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
    have hl9 := ha
    simp only [getElem!_pos a.val 0 (by omega), getElem!_pos a.val 1 (by omega),
      getElem!_pos a.val 2 (by omega)] at hl9 hparts hE ⊢
    step with bits_take_any bits lb (by rw [hlb0]; omega) as ⟨v1, b1, hv1, hf1, hs1, ha1, hr1⟩
    step with bits_take_any b1 ob (by rw [hob0]; omega) as ⟨v2, b2, hv2, hf2, hs2, ha2, hr2⟩
    step as ⟨i7, hi7, _hi7⟩
    case hy => simp [STATE_BITS]
    have hi7v : i7.val = 512 := by
      rw [hi7, state_bits_val, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]
    have hv1' : v1.val < 512 := by
      have : 2 ^ lb.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by rw [hlb0]; omega)
      omega
    have hv2' : v2.val < 512 := by
      have : 2 ^ ob.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by rw [hob0]; omega)
      omega
    step as ⟨i8, hi8⟩
    step with bits_take_any b2 rb (by rw [hrb0]; omega) as ⟨v3, b3, hv3, hf3, hs3, ha3, hr3⟩
    have hv3' : v3.val < 512 := by
      have : 2 ^ rb.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by rw [hrb0]; omega)
      omega
    step as ⟨i10, hi10, _hi10⟩
    case hy => simp [STATE_BITS]
    have hi10v : i10.val = 1024 := by
      rw [hi10, state_bits_val, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]
    step as ⟨i11, hi11⟩
    simp only [Stream.new, bind_tc_ok]
    have hwr : copier.ceiling < wild.apart ∧ self.at.val + n.val < wild.apart := by omega
    step with wild_room_spec copier self.at n hwr.1 hwr.2 as ⟨i12, hi12⟩
    generalize hst0 : Array.make 3#usize [v1, i8, i11] _ = st0
    have hst3 : states3 st0 = (v1.val, i8.val, i11.val) := by rw [← hst0]; rfl
    have hfr : b3.frame = bits.frame := by rw [hf3, hf2, hf1]
    have hstt : b3.start = bits.start := by rw [hs3, hs2, hs1]
    have hcur : CursorOk copier ⟨self.at, n, i12, self.offsets⟩ S lits := by
      refine ⟨hat, hn, ?_⟩
      show i12.val = _
      rw [hi12, ← hat, ← hn]; push_cast; ring
    have hSt : StatesIn st0 (0, 512, 1024) (lb.val, ob.val, rb.val) := by
      simp only [StatesIn, InPart, hst3]; omega
    apply WP.spec_bind (Pₘ := fun x => RunPostG (decide (ob.val = 0)) tables.entries (tables.entries.val[512]!)
      bits.frame bits.start.val b3.at.val count.val copier
      ⟨b3.at.val, states3 st0, triple self.offsets, S, lits⟩
      (x.2.1, x.2.2.1, x.1.bits.frame, x.1.bits.at, x.1.states, x.1.cursor, x.1.left, x.2.2.2))
    · have hpa := hparts
      rw [← hlb0, ← hob0, ← hrb0] at hpa
      have hcop : copier.out.length < wild.apart := by rw [hco]; omega
      have hendb : b3.at.val ≤ 8 * b3.frame.length := by rw [hfr]; omega
      have hgd : 8 * b3.frame.length + 7 ≤ Usize.max := by rw [hfr]; omega
      split
      · rename_i hob
        have hob' : ob.val = 0 := by rw [hob]; rfl
        step as ⟨i13, hi13, _hi13⟩
        case hy => simp [STATE_BITS]; rcases System.Platform.numBits_eq with h | h <;> omega
        have hi13v : i13.val = 512 := by
          rw [hi13, state_bits_val, Nat.shiftLeft_eq]
          exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
        step as ⟨i14, hi14⟩
        rw [decide_eq_true hob'] at hpa ⊢
        have hi14' : i14 = tables.entries.val[512]! := by simp [hi14, hi13v]
        subst hi14'
        apply WP.spec_bind (run_any_spec true _ copier _ (0, 512, 1024) (lb.val, ob.val, rb.val)
          bits.start.val S lits hpa hSt hnz hwc hcur hcop h64 hendb hgd hcount)
        rintro ⟨⟨w, r1⟩, sq, rb'⟩ hp
        show (ok _ : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        simp only [hfr] at hp
        exact hp
      · rename_i hob
        have hob' : ob.val ≠ 0 := fun h => hob (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [decide_eq_false hob'] at hpa ⊢
        apply WP.spec_bind (run_any_spec false _ copier 0#u64 (0, 512, 1024) (lb.val, ob.val, rb.val)
          bits.start.val S lits ((partsOk_fixed tables.entries (tables.entries.val[512]!) 0#u64 _ _).mp hpa) hSt hnz hwc hcur hcop h64 hendb hgd hcount)
        rintro ⟨⟨w, r1⟩, sq, rb'⟩ hp
        show (ok _ : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        simp only [hfr] at hp
        exact (postG_fixed tables.entries 0#u64 (tables.entries.val[512]!) _ _ _ _ _ _ _).mp hp
    rintro ⟨sq, copier1, ran, back⟩ hp
    -- the RFC's block from the reader's position after the three initial states
    have hgd' : 8 * bits.frame.length + 7 ≤ Usize.max := by omega
    have hE' : E = if b3.at.val < bits.start.val then none else
        match spec.seqRun (nats bits.frame.val) bits.start.val (limitOf self) (cellL tables.entries)
          (cellO (decide (ob.val = 0)) tables.entries (tables.entries.val[512]!)) (cellL tables.entries) count.val
          ⟨b3.at.val, states3 st0, triple self.offsets, S, lits⟩ with
        | none => none
        | some X => if X.p = bits.start.val ∧ X.out.length + X.lits.length ≤ limitOf self then
            some (X.out ++ X.lits, X.history) else none := by
      rw [← hE, ← hlb0, ← hob0, ← hrb0]
      unfold spec.execBlock
      simp only []
      rw [show bits.at.val - lb.val - ob.val - rb.val = b3.at.val by omega]
      by_cases hlt : b3.at.val < bits.start.val
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
        have hR0 : Reads bits := ⟨by omega, hend, hgd'⟩
        have hR1 : Reads b1 := ⟨by omega, by rw [hf1]; omega, by rw [hf1]; omega⟩
        have hR2 : Reads b2 := ⟨by omega, by rw [hf2, hf1]; omega, by rw [hf2, hf1]; omega⟩
        have hstates : states3 st0 = (0 + spec.bitsBelow (nats bits.frame.val) bits.at.val lb.val,
            512 + spec.bitsBelow (nats bits.frame.val) (bits.at.val - lb.val) ob.val,
            1024 + spec.bitsBelow (nats bits.frame.val) (bits.at.val - lb.val - ob.val) rb.val) := by
          rw [hst3, hr1 hR0, hi8, hi11, hr2 hR1, hr3 hR2, hi7v, hi10v, ha2, ha1, hf2, hf1]
          simp only [Prod.mk.injEq]; omega
        rw [hstates]
        rfl
    show (do let cf1 ← core.result.Result.Insts.CoreOpsTry.branch ran; _) ⦃ _ ⦄
    unfold RunPostG at hp
    obtain ⟨hbk, hsame, herr, hok⟩ := hp
    simp only at hbk hsame herr hok
    rw [hcc, hlim] at herr hok
    set run := spec.seqRun (nats bits.frame.val) bits.start.val (limitOf self) (cellL tables.entries)
      (cellO (decide (ob.val = 0)) tables.entries (tables.entries.val[512]!)) (cellL tables.entries) count.val
      ⟨b3.at.val, states3 st0, triple self.offsets, S, lits⟩ with hrun
    have hEno : (∀ X, run = some X → X.p ≠ bits.start.val) → E = none := by
      intro hng
      rw [hE']
      split_ifs
      · rfl
      · cases hR : run with
        | none => rfl
        | some X =>
          simp only
          rw [if_neg]
          rintro ⟨h1, -⟩
          exact hng X hR h1
    have hsplen : ∀ c : wild.Wild, ({ spare := imb (nb (back c)) } : output.Out).spare.length =
        self.out.spare.length := by
      intro c
      show (imb (nb (back c))).val.length = self.out.spare.val.length
      rw [himb]; simp [List.length_setSlice!]
    obtain ⟨sr1, sr2, sr3, sr4, sr5, sr6, sr7⟩ := hsame
    cases ran with
    | Err e =>
      have hEn : E = none := hEno (herr (by simp))
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_ok_bind
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      apply WP.spec_bind (Pₘ := fun r1 => r1 = core.result.Result.Err e) ((WP.spec_ok _).mpr rfl)
      rintro r1 rfl
      rw [WP.spec_ok]
      beta_reduce
      refine ⟨⟨fun h => by simp at h, fun ⟨o, h, he⟩ => by rw [hEn] at he; cases he⟩,
        fun o h (he : E = some (o, h)) => (by rw [hEn] at he; cases he), hsplen _, rfl⟩
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_ok_bind
      simp only []
      obtain ⟨cum, S', lits', hfr', hpos, hcum, hw', hc', hgood⟩ := hok rfl
      have hfit' := hw'.2.2.2.1
      have hwr' : copier1.ceiling < wild.apart ∧ sq.cursor.at.val + sq.cursor.left.val < wild.apart := by
        rw [sr4, hc'.1, hc'.2.1]; omega
      step with wild_room_spec copier1 sq.cursor.at sq.cursor.left hwr'.1 hwr'.2 as ⟨rv, hrv⟩
      have hmeq : sq.cursor.room = rv := by
        apply IScalar.eq_of_val_eq
        rw [hrv, hc'.2.2, hc'.1, hc'.2.1]; push_cast; ring
      simp only [massert, hmeq, ↓reduceIte]
      apply spec_ok_bind
      have hA3 := apart_lt
      have hIs : (bits.start.val : Int) ≤ Isize.max := by
        rw [Isize.max_def, Isize.numBits_def]
        have : (bits.start.val : Int) < wild.apart := by omega
        omega
      apply fill_check_k sq.bits b3.start (by rw [hstt]; omega) (by rw [hstt]; exact hIs)
      intro b1 hb1
      rw [hstt] at hb1
      by_cases hb : b1 = true
      · rw [if_pos hb, WP.spec_ok]
        have hne := hb1.mp hb
        have hEn : E = none := by
          apply hEno
          intro X hX
          rcases hgood with ⟨-, hr⟩ | ⟨hng, -⟩
          · rw [hr, Option.some.injEq] at hX; rw [← hX]; exact hne
          · exact hng X hX
        refine ⟨⟨fun h => by simp at h, fun ⟨o, h, he⟩ => by rw [hEn] at he; cases he⟩,
          fun o h (he : E = some (o, h)) => (by rw [hEn] at he; cases he), hsplen _, rfl⟩
      · rw [if_neg hb]
        have hat' : sq.bits.at.val = bits.start.val := by
          by_contra hc; exact hb (hb1.mpr hc)
        have hcap1 : copier1.out.length < wild.apart := by rw [sr7, hco]; omega
        have hpl1 : copier1.src = none ∨ copier1.placed = wild.apart := by rw [sr1, sr3]; exact hcsrc
        step with wild_rest_spec copier1 sq.cursor.left sq.cursor.at S' lits' hw' hc'.2.1 hc'.1 hcap1 hpl1
          as ⟨r1, copier2, rest_back, e, hre, he, hH2, hl2, hrb⟩
        subst hre
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_ok_bind
        simp only []
        rw [WP.spec_ok]
        have hUS : 2 ^ 32 ≤ Usize.size ∧ Usize.max + 1 = Usize.size := by
          obtain ⟨h1, h2⟩ := usize_size_max
          have hsz' : UScalar.size .Usize = Usize.size := by
            rw [UScalar.size_def, Usize.size_def]; simp [UScalarTy.Usize_numBits_eq, Usize.numBits]
          omega
        have hgood' : run = some ⟨sq.bits.at.val, states3 sq.states, triple sq.cursor.history, S', lits'⟩ := by
          rcases hgood with ⟨-, hr⟩ | ⟨-, hlt⟩
          · exact hr
          · exfalso
            rw [hat', Nat.mod_eq_of_lt (by omega)] at hpos
            omega
        have hge : bits.start.val ≤ b3.at.val := by
          rcases hgood with ⟨hle, -⟩ | ⟨-, hlt⟩
          · omega
          · exfalso
            rw [hat', Nat.mod_eq_of_lt (by omega)] at hpos
            omega
        have hEs : E = some (S' ++ lits', triple sq.cursor.history) := by
          rw [hE', if_neg (by omega), hgood']
          simp only
          rw [if_pos ⟨hat', by rw [← hlim, ← hcc, ← sr4]; exact hfit'⟩]
        have hnz' : NZ (triple sq.cursor.history) := by
          have := nz_seqRun (X := ⟨b3.at.val, states3 st0, triple self.offsets, S, lits⟩) hnz hgood'
          exact this
        refine ⟨⟨fun _ => ⟨_, _, hEs⟩, fun _ => rfl⟩, fun o h hoh => ?_, hsplen _, rfl⟩
        rw [hEs] at hoh
        simp only [Option.some.injEq, Prod.mk.injEq] at hoh
        obtain ⟨rfl, rfl⟩ := hoh
        refine ⟨?_, by simp only [List.length_append]; omega, rfl, hnz'⟩
        show Holds (imb (nb (back (rest_back copier2)))).val (S' ++ lits')
        rw [himb, hrb, hbk, hnb]
        exact holds_setSlice0 _ _ _ hH2 (by
          show copier2.out.length ≤ self.out.spare.length
          rw [hl2, sr7, hco]; omega)


end zstd_decoder
