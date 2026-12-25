/-
`Words` (`src/onion/rules.rs`) against `Spec.OnionNetdoc.nextWord` and `nthWord`: on a text where
no continuation octet follows an ASCII octet, the separators bound each word on character
boundaries, so `next_word` and `nth_word` return the model's words.
-/
import AnonRpcTor.Proofs.OnionSpan

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv)

set_option linter.unusedSimpArgs false

theorem takeWhile_stop {p : Nat → Bool} : ∀ (l : List Nat), (l.takeWhile p).length < l.length →
    p l[(l.takeWhile p).length]! = false
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : p x = true
    · simp only [List.takeWhile_cons, hx, if_true, List.length_cons] at h ⊢
      have := takeWhile_stop (p := p) xs (by omega)
      simpa using this
    · simp only [List.takeWhile_cons, hx, List.length_nil] at h ⊢
      simpa using hx

/-- `sepsEnd` stays at `i` or ends after a separator. -/
theorem sepsEnd_cases (bs : List Nat) (i : Nat) (tab : Bool) (hil : i ≤ bs.length) :
    sepsEnd bs i tab = i ∨ (i < sepsEnd bs i tab ∧ bs[sepsEnd bs i tab - 1]! < 0x80) := by
  by_cases h0 : ((bs.drop i).takeWhile (isSep tab)).length = 0
  · left; unfold sepsEnd; rw [h0]; rfl
  · right
    have hk := length_takeWhile_le (isSep tab) (bs.drop i)
    simp only [List.length_drop] at hk
    refine ⟨by unfold sepsEnd; omega, ?_⟩
    have hj : ((bs.drop i).takeWhile (isSep tab)).length - 1 <
        ((bs.drop i).takeWhile (isSep tab)).length := by omega
    have hs := takeWhile_getElem_mem (bs.drop i) _ hj
    rw [List.getElem_drop] at hs
    unfold sepsEnd
    have hidx : i + ((bs.drop i).takeWhile (isSep tab)).length - 1 =
        i + (((bs.drop i).takeWhile (isSep tab)).length - 1) := by omega
    have hlt : i + (((bs.drop i).takeWhile (isSep tab)).length - 1) < bs.length := by omega
    rw [hidx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact isSep_lt hs

/-- `sepFrom` ends at the end or at a separator. -/
theorem sepFrom_stop (bs : List Nat) (i : Nat) (tab : Bool) (hil : i ≤ bs.length)
    (hlt : sepFrom bs i tab < bs.length) : isSep tab bs[sepFrom bs i tab]! = true := by
  unfold sepFrom at hlt ⊢
  have := takeWhile_stop (p := fun b => !isSep tab b) (bs.drop i) (by simp; omega)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop] at this
  rw [List.getElem!_eq_getElem?_getD]
  simpa using this

theorem natBnd_zero (T : List Nat) : natBnd T 0 = true := by simp [natBnd]

theorem natBnd_at_ascii (T : List Nat) (n : Nat) (hn : n < T.length) (h : T[n]! < 0x80) :
    natBnd T n = true := by
  unfold natBnd
  rw [List.getElem?_eq_getElem hn]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some] at h
  simp [h]

theorem natBnd_end (T : List Nat) : natBnd T T.length = true := by simp [natBnd]

/-- The separator scans bound a word on boundaries. -/
theorem word_bnds (R : List Nat) (ha : asciiBounded R) (tab : Bool) :
    natBnd R (sepsEnd R 0 tab) = true ∧ natBnd R (sepFrom R (sepsEnd R 0 tab) tab) = true ∧
      sepsEnd R 0 tab ≤ sepFrom R (sepsEnd R 0 tab) tab ∧
      sepFrom R (sepsEnd R 0 tab) tab ≤ R.length := by
  have hs : sepsEnd R 0 tab ≤ R.length := by
    unfold sepsEnd; have := length_takeWhile_le (isSep tab) (R.drop 0); simp at this ⊢; omega
  have he := sepFrom_le R (sepsEnd R 0 tab) tab hs
  refine ⟨?_, ?_, he.1, he.2⟩
  · rcases sepsEnd_cases R 0 tab (by omega) with h0 | ⟨h0, hb⟩
    · rw [h0]; exact natBnd_zero R
    · exact natBnd_of_prev R ha _ h0 hs hb
  · by_cases hlt : sepFrom R (sepsEnd R 0 tab) tab < R.length
    · exact natBnd_at_ascii R _ hlt (isSep_lt (sepFrom_stop R _ tab hs hlt))
    · rw [show sepFrom R (sepsEnd R 0 tab) tab = R.length by omega]; exact natBnd_end R

theorem nats_strFrom (t : Str) (a : Nat) : nats (sv (strFrom t a)) = (nats (sv t)).drop a := by
  rw [sv_strFrom, AnonRpcTor.Proofs.Lexer.nats_drop]

/-- `Words::next_word` with tabs splitting: the model's first word and the text after it. -/
@[step] theorem next_word_spec (w : onion.rules.Words) (ht : w.tab_splits = true)
    (ha : asciiBounded (nats (sv w.rest))) :
    onion.rules.Words.next_word w ⦃ p => p.1.map (fun s => nats (sv s)) = (nextWord (nats (sv w.rest))).1 ∧
      nats (sv p.2.rest) = (nextWord (nats (sv w.rest))).2 ∧ p.2.tab_splits = true ∧
      sv p.2.rest <:+: sv w.rest ⦄ := by
  unfold onion.rules.Words.next_word nextWord
  obtain ⟨bytes, hb, hbv⟩ := as_bytes_ex w.rest
  rw [hb, bind_ok]
  have hbn : nats bytes.val = nats (sv w.rest) := by rw [hbv]
  have hbl : bytes.val.length = (sv w.rest).length := by rw [hbv]
  step with separators_end_spec bytes 0#usize w.tab_splits (by simp) as ⟨st, hst, hstl⟩
  step with separator_from_spec bytes st w.tab_splits hstl as ⟨en, hen, henl⟩
  rw [hbn, ht] at hst
  rw [hbn, ht, hst] at hen
  obtain ⟨b1, b2, b12, b2l⟩ := word_bnds (nats (sv w.rest)) ha true
  have hr : rangeOk w.rest st.val en.val = true := by
    unfold rangeOk
    rw [isCharBoundary_eq, isCharBoundary_eq, hst, hen, b1, b2]
    simp [b12]
  have hf : isCharBoundary w.rest en.val = true := by rw [isCharBoundary_eq, hen]; exact b2
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hr, if_true, bind_ok,
    lift, core.option.Option.unwrap_or,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hf,
    core.str.Str.is_empty]
  have hw0 := nats_strRange w.rest st.val en.val
  have hw := hw0
  rw [hst, hen] at hw
  have hwl : (strRange w.rest st.val en.val).length = 0 ↔
      slice (nats (sv w.rest)) (sepsEnd (nats (sv w.rest)) 0 true)
        (sepFrom (nats (sv w.rest)) (sepsEnd (nats (sv w.rest)) 0 true) true) = [] := by
    have e : (strRange w.rest st.val en.val).length =
        (nats (sv (strRange w.rest st.val en.val))).length := by simp [nats, sv, Slice.length]
    rw [e, hw0, hst, hen, List.length_eq_zero_iff]
  have hinf : sv (strFrom w.rest en.val) <:+: sv w.rest := by
    rw [sv_strFrom]; exact (List.drop_suffix _ _).isInfix
  have hrest : nats (sv (strFrom w.rest en.val)) =
      (nats (sv w.rest)).drop (sepFrom (nats (sv w.rest)) (sepsEnd (nats (sv w.rest)) 0 true) true) := by
    rw [nats_strFrom, hen]
  by_cases he : slice (nats (sv w.rest)) (sepsEnd (nats (sv w.rest)) 0 true)
      (sepFrom (nats (sv w.rest)) (sepsEnd (nats (sv w.rest)) 0 true) true) = []
  · rw [if_pos (by simpa using hwl.mpr he), WP.spec_ok, if_pos he]
    exact ⟨rfl, hrest, ht, hinf⟩
  · rw [if_neg (by simpa using (fun h => he (hwl.mp h))), WP.spec_ok, if_neg he]
    exact ⟨by simp only [Option.map_some]; rw [hw0, hst, hen], hrest, ht, hinf⟩

/-- The word `k` words after `cur`, where `r` is the text after `cur`. -/
def nthFrom (r : List Nat) (cur : Option (List Nat)) : Nat → Option (List Nat)
  | 0 => cur
  | k + 1 =>
    match cur with
    | none => none
    | some _ => nthFrom (nextWord r).2 (nextWord r).1 k

theorem nthWord_eq (r : List Nat) (i : Nat) :
    nthWord r i = nthFrom (nextWord r).2 (nextWord r).1 i := by
  induction i generalizing r with
  | zero => rfl
  | succ k ih =>
    unfold nthWord nthFrom
    cases h : nextWord r with
    | mk w r' =>
      cases w with
      | none => rfl
      | some x => simp only; rw [ih]

/-- `Words::nth_word` with tabs splitting: the model's word at `index`. -/
@[step] theorem nth_word_spec (w : onion.rules.Words) (index : Std.Usize) (ht : w.tab_splits = true)
    (ha : asciiBounded (nats (sv w.rest))) :
    onion.rules.Words.nth_word w index ⦃ p =>
      p.1.map (fun s => nats (sv s)) = nthWord (nats (sv w.rest)) index.val ⦄ := by
  unfold onion.rules.Words.nth_word
  step with next_word_spec w ht ha as ⟨word, w1, hw1, hr1, ht1, hi1⟩
  have ha1 : asciiBounded (nats (sv w1.rest)) :=
    AnonRpcTor.Proofs.Lexer.asciiBounded_infix hi1 ha
  have hstart : nthWord (nats (sv w.rest)) index.val =
      nthFrom (nats (sv w1.rest)) (word.map (fun s => nats (sv s))) (index.val - 0) := by
    rw [nthWord_eq, hw1, hr1]; rfl
  unfold onion.rules.Words.nth_word_loop
  refine WP.spec_bind (Pₘ := fun t : Str × Bool × Option Str =>
    t.2.2.map (fun s => nats (sv s)) = nthWord (nats (sv w.rest)) index.val) ?_ ?_
  · apply loop.spec_decr_nat (fun (t : onion.rules.Words × Option Str × Std.Usize) => index.val - t.2.2.val)
      (fun t => t.1.tab_splits = true ∧ asciiBounded (nats (sv t.1.rest)) ∧ t.2.2.val ≤ index.val ∧
        nthWord (nats (sv w.rest)) index.val =
          nthFrom (nats (sv t.1.rest)) (t.2.1.map (fun s => nats (sv s))) (index.val - t.2.2.val))
    · rintro ⟨wa, wd, sk⟩ ⟨hta, haa, hsk, hinv⟩
      unfold onion.rules.Words.nth_word_loop.body
      dsimp only at hta haa hsk hinv ⊢
      split
      · rename_i hlt
        have hlt' : sk.val < index.val := by simpa using hlt
        cases wd with
        | none =>
          rw [if_neg (by simp), WP.spec_ok]
          dsimp only
          rw [hinv]
          rw [show index.val - sk.val = (index.val - sk.val - 1) + 1 by omega]
          rfl
        | some x =>
          rw [if_pos (by simp)]
          step with next_word_spec wa hta haa as ⟨wd2, wa2, hw2, hr2, ht2, hi2⟩
          step as ⟨sk2, hsk2⟩
          refine ⟨ht2, AnonRpcTor.Proofs.Lexer.asciiBounded_infix hi2 haa, by omega, ?_, by omega⟩
          rw [hinv, show index.val - sk.val = (index.val - sk2.val) + 1 by omega]
          simp only [Option.map_some, nthFrom]
          rw [hw2, hr2]
      · rename_i hge
        have hge' : index.val ≤ sk.val := by simp at hge; omega
        rw [WP.spec_ok]
        dsimp only
        rw [hinv, show index.val - sk.val = 0 by omega]
        rfl
    · exact ⟨ht1, ha1, by simp, hstart⟩
  · rintro ⟨s, b, wd⟩ hwd
    show (ok (wd, ({ rest := s, tab_splits := b } : onion.rules.Words))) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact hwd

theorem nthWord_nil (i : Nat) : nthWord [] i = none := by
  cases i <;> rfl

theorem sv_toStr_empty (h) : sv (toStr "" h) = [] := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel

/-- `Item::arg`: the model's argument at `index` when the arguments' span cuts the text on
boundaries; none otherwise, as `Span::of` then gives the empty `str`. -/
@[step] theorem item_arg_spec (it : onion.rules.Item) (text : Str) (index : Std.Usize)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Item.arg it text index ⦃ o => o.map (fun s => nats (sv s)) =
      if rangeOk text it.args.start.val it.args.end.val = true then
        (itemOf it).arg (nats (sv text)) index.val else none ⦄ := by
  unfold onion.rules.Item.arg onion.rules.Item.impl.args onion.rules.Words.new
  rw [span_of_eq, bind_ok, bind_ok]
  split
  · rename_i hr
    have ha' : asciiBounded (nats (sv (strRange text it.args.start.val it.args.end.val))) :=
      AnonRpcTor.Proofs.Lexer.asciiBounded_infix (AnonRpcTor.Proofs.Lexer.strRange_infix _ _ _) ha
    step with nth_word_spec ⟨strRange text it.args.start.val it.args.end.val, true⟩ index rfl ha'
      as ⟨o, w', ho⟩
    rw [ho, nats_strRange]
    rfl
  · have ha' : asciiBounded (nats (sv (toStr ""))) := by
      rw [sv_toStr_empty]; intro i hi; simp at hi
    step with nth_word_spec ⟨toStr "", true⟩ index rfl ha' as ⟨o, w', ho⟩
    rw [ho, sv_toStr_empty]
    exact nthWord_nil _

end AnonRpcTor.Proofs.OnionNetdoc
