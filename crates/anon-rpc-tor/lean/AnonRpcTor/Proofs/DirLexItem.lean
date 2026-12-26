/-
`dir::lex::Lexer::next_item` (`src/dir/lex.rs`) against `Spec.Netdoc.nextItem`, on F4's lexer
specs (`Proofs.LexerOps`): on a text where no continuation octet follows an ASCII octet
(`asciiBounded`, which every UTF-8 text meets), `next_item` returns the item `nextItem` reads,
keyword, line, arguments and object, or its error, and moves to the position after it.
-/
import AnonRpcTor.Proofs.LexerOps
import AnonRpcTor.Proofs.DirSigned

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

/-- At a position inside the text, the line `peek_line_text` returns is `peekLine`'s, and
`next_line_start` is the character boundary `peekLine` moves to. -/
theorem line_at (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text)))
    (hlt : l.position.val < (sv l.text).length) :
    ∃ i : Std.Usize, ∃ n, dir.lex.Lexer.next_line_start l = ok i ∧ i.val = l.position.val + n ∧
      peekLine (nats ((sv l.text).drop l.position.val)) =
        some (nats (sv (strRange l.text l.position.val l.line_end.val)), n) ∧
      i.val ≤ (sv l.text).length ∧ isCharBoundary l.text i.val = true := by
  obtain ⟨o, ho, hov⟩ := spec_ok_exists (peek_line_text_spec l h)
  have hn : ¬ (sv l.text).length ≤ l.position.val := by omega
  simp only [hn, ite_false] at hov
  subst hov
  obtain ⟨i, hi, -⟩ := spec_ok_exists (next_line_start_spec l h)
  obtain ⟨e, he, -⟩ := spec_ok_exists (newline_from_spec l.text i)
  have ht : dir.lex.Lexer.take_line l = ok (some (strRange l.text l.position.val l.line_end.val),
      { l with position := i, line_end := e }) := by
    unfold dir.lex.Lexer.take_line dir.lex.Lexer.seek
    simp [ho, hi, he, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  obtain ⟨p, hp, -, hinv, -, hm⟩ := spec_ok_exists (take_line_spec l h ha)
  rw [ht, ok.injEq] at hp
  subst hp
  obtain ⟨hp1, hb1, -⟩ := hinv
  split at hm
  · simp at hm
  · rename_i line n hpk
    obtain ⟨⟨s, hs, hsl, -⟩, hpos⟩ := hm
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨i, n, hi, hpos, by rw [hpk, hsl], hp1, hb1⟩


/-- `at_dash`: the octet at the position is `-`. -/
theorem at_dash_eq (l : dir.lex.Lexer) :
    dir.lex.Lexer.at_dash l =
      ok (decide ((nats ((sv l.text).drop l.position.val)).head? = some 0x2d)) := by
  unfold dir.lex.Lexer.at_dash
  rw [as_bytes_bind]
  erw [byte_at_eq]
  have hd : (nats ((sv l.text).drop l.position.val)).head? =
      (l.text.val[l.position.val]?).map (·.val) := by
    simp [nats, sv, List.head?_drop]
  rw [hd]
  cases hx : l.text.val[l.position.val]? with
  | none => simp
  | some x =>
    simp only [bind_ok, Option.map_some]
    split
    · simp_all; rfl
    · rename_i hne
      simp only [Option.some.injEq, ok.injEq]
      refine (decide_eq_false ?_).symm
      intro h45
      exact hne (UScalar.eq_of_val_eq (by rw [h45]; rfl))


/-- The keyword `keywordOf` takes has one to 255 octets, and an octet after it is SP, HTAB or NUL. -/
theorem keywordOf_some {L k : List Nat} (h : keywordOf L = some k) :
    0 < k.length ∧ k.length ≤ 255 ∧ k <+: L ∧
      ∀ x, L[k.length]? = some x → keywordStop x = true := by
  unfold keywordOf at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hn
    simp only [Option.some.injEq] at h
    subst h
    simp only [not_or] at hn
    obtain ⟨h0, h1, -⟩ := hn
    refine ⟨List.length_pos_of_ne_nil h0, by unfold keywordLenMax at h1; omega,
      List.takeWhile_prefix _, ?_⟩
    intro x hx
    have hsplit := List.takeWhile_append_dropWhile (p := fun b => !keywordStop b) (l := L)
    have hd : (L.dropWhile (fun b => !keywordStop b))[0]? = some x := by
      have hx2 : (L.takeWhile (fun b => !keywordStop b) ++ L.dropWhile (fun b => !keywordStop b))[
          (L.takeWhile (fun b => !keywordStop b)).length]? = some x := by rw [hsplit]; exact hx
      rw [List.getElem?_append_right (le_refl _)] at hx2
      simpa using hx2
    have hne : L.dropWhile (fun b => !keywordStop b) ≠ [] := by
      intro he; rw [he] at hd; simp at hd
    have := List.head_dropWhile_not (fun b => !keywordStop b) hne
    rw [List.head_eq_getElem] at this
    obtain ⟨hlt, hx'⟩ := List.getElem?_eq_some_iff.mp hd
    rw [hx'] at this
    simpa using this

/-- `line.get(kw.len() + 1..).unwrap_or("")`: the octets of the line after the keyword and its
stop octet. -/
theorem args_val (line : Str) (k : List Nat) (ha : asciiBounded (nats line.val))
    (hk : keywordOf (nats line.val) = some k) (E : Str) (hE : E.val = []) :
    nats (if isCharBoundary line (k.length + 1) then strFrom line (k.length + 1) else E).val =
      (nats line.val).drop (k.length + 1) := by
  obtain ⟨-, -, hpre, hstop⟩ := keywordOf_some hk
  split
  · simp [strFrom, Slice.from_val, nats]
  · rename_i hb
    rw [hE]
    have hkl : k.length ≤ line.val.length := by
      have := hpre.length_le; simpa [nats] using this
    rcases Nat.lt_or_ge k.length line.val.length with hlt | hge
    · exfalso
      obtain ⟨x, hx⟩ : ∃ x, line.val[k.length]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      have hs := hstop x.val (by simp [nats, hx])
      have hx80 : x.val < 0x80 := by
        simp only [keywordStop, Bool.or_eq_true, beq_iff_eq] at hs; omega
      exact hb (bnd_after line ha k.length x hx hx80)
    · simp [nats]; omega

/-- The lexer's item `i` is the model's `it`: the same keyword, line, arguments and object. -/
def ItemIs (i : dir.lex.Item) (it : Item) : Prop :=
  nats (sv i.keyword) = it.keyword ∧ nats (sv i.line) = it.line ∧ nats (sv i.args) = it.args ∧
  match i.object, it.object with
  | none, none => True
  | some ob, some o => nats (sv ob.label) = o.label ∧ nats (sv ob.data) = o.data
  | _, _ => False

/-- `next_item`'s result and lexer match what `nextItem` reads and where it stops. -/
def ItemMatch (m : Except LexError (Option Item) × Nat)
    (p : core.result.Result (Option dir.lex.Item) dir.ParseError × dir.lex.Lexer) : Prop :=
  p.2.position.val = m.2 ∧
  match m.1 with
  | .error e => p.1 = .Err (errOf e)
  | .ok none => p.1 = .Ok none
  | .ok (some it) => ∃ i, p.1 = .Ok (some i) ∧ ItemIs i it

theorem str_len_val (t : Str) : (Slice.len t).val = t.length := Slice.len_val t

theorem charBoundary_length (t : Str) : isCharBoundary t t.length = true := by
  simp [isCharBoundary]

/-- `next_item` reads the item `nextItem` reads, or its error, and moves where `nextItem` does;
the item's line is the text from the position to the line's end. -/
theorem next_item_spec (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    dir.lex.Lexer.next_item l ⦃ p => p.2.text = l.text ∧ Inv p.2 ∧
      l.position.val ≤ p.2.position.val ∧
      ItemMatch (nextItem (nats (sv l.text)) l.position.val) p ∧
      ∀ i, p.1 = .Ok (some i) → i.line = strRange l.text l.position.val l.line_end.val ⦄ := by
  unfold dir.lex.Lexer.next_item
  obtain ⟨o, ho, hov⟩ := spec_ok_exists (peek_line_text_spec l h)
  rw [ho, bind_ok]
  by_cases hge : (sv l.text).length ≤ l.position.val
  · simp only [hge, ite_true] at hov
    subst hov
    have hnil : (sv l.text).drop l.position.val = [] := List.drop_eq_nil_of_le hge
    simp only [WP.spec_ok]
    refine ⟨by simp, h, by simp, ?_, by simp⟩
    unfold nextItem
    rw [← nats_drop, hnil]
    simp [ItemMatch, nats, peekLine]
  · obtain ⟨i, n, hi, hiv, hpk, hil, hib⟩ := line_at l h ha (by omega)
    simp only [hge, ite_false] at hov
    subst hov
    simp only
    set S := strRange l.text l.position.val l.line_end.val with hS
    unfold nextItem
    rw [← nats_drop, hpk]
    simp only
    have hSa : asciiBounded (nats (strRange l.text l.position.val l.line_end.val).val) :=
      asciiBounded_infix (strRange_infix _ _ _) ha
    obtain ⟨r, hr, hrv⟩ := spec_ok_exists
      (keyword_spec (strRange l.text l.position.val l.line_end.val))
    rw [hr, bind_ok]
    split at hrv
    · rename_i hk
      subst hrv
      have hk' : keywordOf (nats (sv (strRange l.text l.position.val l.line_end.val))) = none := hk
      rw [hk']
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok, ItemMatch, errOf, h]
    · rename_i k hk
      obtain ⟨s, rfl, hsk⟩ := hrv
      have hk' : keywordOf (nats (sv (strRange l.text l.position.val l.line_end.val))) = some k := hk
      rw [hk']
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hi, bind_ok]
      obtain ⟨l1, hl1, ht1, hp1, hinv1⟩ := spec_ok_exists (seek_spec l i hil hib)
      rw [hl1, bind_ok]
      obtain ⟨-, hk255, -, -⟩ := keywordOf_some hk
      have hsl : s.length = k.length := by
        have := congrArg List.length hsk; simpa [nats] using this
      obtain ⟨i2, hi2, hi2v⟩ := spec_ok_exists (Usize.add_spec (x := Slice.len s) (y := 1#usize)
        (by have := s.property; simp only [Slice.length] at hsl; scalar_tac))
      rw [show core.str.Str.len s = ok (Slice.len s) from rfl, bind_ok, hi2, bind_ok]
      have hi2k : i2.val = k.length + 1 := by rw [hi2v]; simp [hsl]
      have hargs := args_val (strRange l.text l.position.val l.line_end.val) k hSa hk
      simp only [core.str.Str.get,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hi2k]
      obtain ⟨A, hA, hAv⟩ : ∃ A : Str,
          (if isCharBoundary (strRange l.text l.position.val l.line_end.val) (k.length + 1) then
            strFrom (strRange l.text l.position.val l.line_end.val) (k.length + 1)
          else toStr "") = A ∧
          nats A.val = (nats (strRange l.text l.position.val l.line_end.val).val).drop
            (k.length + 1) :=
        ⟨_, rfl, hargs _ (by simp [toStr])⟩
      have hsplit : ∀ (F : Str → Result (core.result.Result (Option dir.lex.Item) dir.ParseError ×
          dir.lex.Lexer)), (do
            let o1 ← (if isCharBoundary (strRange l.text l.position.val l.line_end.val)
                (k.length + 1) then
              ok (some (strFrom (strRange l.text l.position.val l.line_end.val) (k.length + 1)))
              else ok none : Result (Option Str))
            let args ← lift (core.option.Option.unwrap_or o1 (toStr ""))
            F args) = F A := by
        intro F
        rw [← hA]
        split <;> simp [lift, core.option.Option.unwrap_or]
      rw [hsplit, at_dash_eq l1, bind_ok, ht1, hp1, hiv, nats_drop]
      have hl1t : asciiBounded (nats (sv l1.text)) := by rw [ht1]; exact ha
      by_cases hd : (List.drop (l.position.val + n) (nats (sv l.text))).head? = some 45
      · simp only [hd, decide_true, ite_true]
        obtain ⟨p, hp, hpt, hpinv, hple, hpm⟩ := spec_ok_exists (object_spec l1 hinv1 hl1t)
        rw [hp, bind_ok]
        rw [ht1, hp1, hiv] at hpm
        rw [hp1, hiv] at hple
        obtain ⟨r1, l2⟩ := p
        cases hOA : objectAt (nats (sv l.text)) (l.position.val + n) with
        | error e =>
          rw [hOA] at hpm
          simp only at hpm
          subst hpm
          show (do
            let i3 ← core.str.Str.len l2.text
            let self3 ← l2.seek i3
            ok (core.result.Result.Err (errOf e), self3)) ⦃ _ ⦄
          rw [show core.str.Str.len l2.text = ok (Slice.len l2.text) from rfl, bind_ok]
          obtain ⟨l3, hl3, ht3, hp3, hinv3⟩ := spec_ok_exists (seek_spec l2 (Slice.len l2.text)
            (by simp [sv]) (by rw [str_len_val]; exact charBoundary_length _))
          rw [hl3, bind_ok, WP.spec_ok]
          rw [hpt, ht1] at ht3
          refine ⟨ht3, hinv3, ?_, ?_, by simp⟩
          · rw [hp3, str_len_val, hpt, ht1]
            exact h.1
          · simp only [ItemMatch]
            refine ⟨?_, trivial⟩
            rw [hp3, str_len_val, hpt, ht1]; simp [nats, sv, Slice.length]
        | ok v =>
          obtain ⟨o, q⟩ := v
          rw [hOA] at hpm
          simp only at hpm
          obtain ⟨ob, rfl, hlab, hdat, -, -, hq⟩ := hpm
          let it : dir.lex.Item := { keyword := s, line := S, args := A, object := some ob }
          show (ok (core.result.Result.Ok (some it), l2)) ⦃ _ ⦄
          rw [WP.spec_ok]
          refine ⟨by rw [hpt, ht1], hpinv, le_trans (Nat.le_add_right _ _) hple, ?_,
            by intro i hi; cases hi; rfl⟩
          simp only [ItemMatch]
          exact ⟨hq, _, rfl, hsk, rfl, hAv, hlab, hdat⟩
      · simp only [hd, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨ht1, hinv1, by rw [hp1, hiv]; omega, ?_, by simp⟩
        simp only [ItemMatch]
        exact ⟨by rw [hp1, hiv], _, rfl, hsk, rfl, hAv, trivial⟩


/-- What `peek_keyword` reads: the keyword of the line at the position, by `keywordOf`. -/
def KeywordMatch (pk : Option (List Nat × Nat))
    (r : core.result.Result (Option Str) dir.ParseError) : Prop :=
  match pk with
  | none => r = .Ok none
  | some (line, _) =>
    match keywordOf line with
    | none => r = .Err .Keyword
    | some k => ∃ s : Str, r = .Ok (some s) ∧ nats (sv s) = k

/-- `peek_keyword` takes `keywordOf` of the line `peekLine` reads at the position. -/
theorem peek_keyword_spec (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    dir.lex.Lexer.peek_keyword l ⦃ r =>
      KeywordMatch (peekLine (nats ((sv l.text).drop l.position.val))) r ⦄ := by
  unfold dir.lex.Lexer.peek_keyword
  obtain ⟨o, ho, hov⟩ := spec_ok_exists (peek_line_text_spec l h)
  rw [ho, bind_ok]
  by_cases hge : (sv l.text).length ≤ l.position.val
  · simp only [hge, ite_true] at hov
    subst hov
    have hnil : (sv l.text).drop l.position.val = [] := List.drop_eq_nil_of_le hge
    rw [hnil, WP.spec_ok]
    simp [KeywordMatch, nats, peekLine]
  · obtain ⟨i, n, -, -, hpk, -, -⟩ := line_at l h ha (by omega)
    simp only [hge, ite_false] at hov
    subst hov
    simp only
    rw [hpk]
    obtain ⟨r, hr, hrv⟩ := spec_ok_exists
      (keyword_spec (strRange l.text l.position.val l.line_end.val))
    rw [hr, bind_ok]
    simp only [KeywordMatch]
    split at hrv
    · rename_i hk
      subst hrv
      have hk' : keywordOf (nats (sv (strRange l.text l.position.val l.line_end.val))) = none := hk
      rw [hk']
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok]
    · rename_i k hk
      obtain ⟨s, rfl, hsk⟩ := hrv
      have hk' : keywordOf (nats (sv (strRange l.text l.position.val l.line_end.val))) = some k := hk
      rw [hk']
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      exact ⟨s, rfl, hsk⟩

/-- `text_since(start)` is the text from `start` to the position, for a `start` on a character
boundary at or before the position. -/
theorem text_since_spec (l : dir.lex.Lexer) (start : Std.Usize) (h : Inv l)
    (hs : start.val ≤ l.position.val) (hb : isCharBoundary l.text start.val = true) :
    dir.lex.Lexer.text_since l start ⦃ s => s = strRange l.text start.val l.position.val ⦄ := by
  unfold dir.lex.Lexer.text_since
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  have hr : rangeOk l.text start.val l.position.val = true := by
    simp [rangeOk, hs, hb, h.2.1]
  simp [hr, bind_ok, WP.spec_ok, core.option.Option.unwrap_or]
end AnonRpcTor.Proofs.Dir
