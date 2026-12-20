/-
`dir::lex::keyword` (`src/dir/lex.rs`) against `Spec.Netdoc.keywordOf`: for every line, the
lexer's keyword function returns the keyword `keywordOf` takes, or refuses the line exactly when
`keywordOf` does (`keyword_spec`). With `Spec.Netdoc.keywordOf_keywordLine`, it takes the
Keyword of every netdoc KeywordLine whose keyword has at most 255 octets. The lexer's other
functions take str patterns that Aeneas can't translate; `Parity` checks them, through
`Spec.Netdoc.lex`, on vectors.
-/
import AnonRpcTor.Proofs.DirClient
import AnonRpcTor.Spec.Lex

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec.Netdoc

theorem keyword_closure (x : Std.U8) :
    dir.lex.keyword.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (keywordStop x.val, ()) := by
  obtain ⟨n, h, rfl⟩ := u8_cases x
  interval_cases n <;> rfl

theorem keyword_position (l : List Std.U8) (n : Nat) :
    positionFrom dir.lex.keyword.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool l () n =
      ok ((l.findIdx? fun x => keywordStop x.val).map (· + n)) := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih =>
    simp only [positionFrom]
    rw [show dir.lex.keyword.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (keywordStop x.val, ()) from keyword_closure x]
    simp only [bind_ok]
    by_cases h : keywordStop x.val = true
    · simp [List.findIdx?_cons, h]
    · have h' : keywordStop x.val = false := by simpa using h
      rw [h']
      show positionFrom _ l () (n + 1) = _
      rw [ih]
      simp only [List.findIdx?_cons, h', Bool.false_eq_true, ite_false, Option.map_map]
      congr 1; congr 1; funext y; simp only [Function.comp_apply]; omega

/-- `keywordOf` through the index of the line's first stop octet. -/
theorem keywordOf_eq (l : List Std.U8) :
    keywordOf (nats l) =
      if l.findIdx (fun x => keywordStop x.val) = 0 ∨ 255 < l.findIdx (fun x => keywordStop x.val) ∨
          (l[l.findIdx (fun x => keywordStop x.val)]?).map (·.val) = some 0
      then none else some (nats (l.take (l.findIdx (fun x => keywordStop x.val)))) := by
  have hle := List.findIdx_le_length (p := fun x : Std.U8 => keywordStop x.val) (xs := l)
  have htw : (nats l).takeWhile (fun b => !keywordStop b) =
      nats (l.take (l.findIdx (fun x => keywordStop x.val))) := by
    rw [nats, List.takeWhile_map, List.takeWhile_eq_take_findIdx_not]
    simp only [Function.comp_def, Bool.not_not]
  have hlen : (nats (l.take (l.findIdx (fun x => keywordStop x.val)))).length =
      l.findIdx (fun x => keywordStop x.val) := by
    simp [nats]; omega
  have hhead : ((nats l).drop (l.findIdx (fun x => keywordStop x.val))).head? =
      (l[l.findIdx (fun x => keywordStop x.val)]?).map (·.val) := by
    simp [nats, List.head?_drop]
  unfold keywordOf
  simp only [htw, hlen, hhead, keywordLenMax]
  congr 1
  simp only [nats, List.map_eq_nil_iff, List.take_eq_nil_iff]
  apply propext
  constructor
  · rintro (h | h | h)
    · rcases h with h | h
      · exact Or.inl h
      · subst h; exact Or.inl (by simp)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem charBoundary_of_ascii (s : Str) (n : Nat) (x : Std.U8) (h : s.val[n]? = some x)
    (hx : x.val < 0x80) : charBoundary s n = true := by
  simp [charBoundary, h, hx]

theorem keyword_position_spec (w : Slice Std.U8) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      dir.lex.keyword.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool ⟨w, 0⟩ () ⦃ o _ =>
      o.map (·.val) = w.val.findIdx? (fun x => keywordStop x.val) ⦄ := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  simp only [List.drop_zero, keyword_position, Nat.add_zero, Option.map_id']
  simp only [bind_ok]
  cases h : w.val.findIdx? (fun x => keywordStop x.val) with
  | none => simp
  | some k =>
    have : k < w.val.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    have hk : k ≤ Usize.max := by have := w.property; omega
    simp [hk]

/-- The lexer's keyword function takes the keyword `keywordOf` takes, and refuses the line
exactly when `keywordOf` does. -/
theorem keyword_spec (line : Str) :
    dir.lex.keyword line ⦃ r =>
      match keywordOf (nats line.val) with
      | none => r = .Err .Keyword
      | some k => ∃ s : Str, r = .Ok s ∧ nats s.val = k ⦄ := by
  unfold dir.lex.keyword
  have hb : ∀ (f : Slice Std.U8 → Result (core.result.Result Str dir.ParseError)),
      (do let bytes ← core.str.Str.as_bytes line; f bytes) = f line := fun f => by
    unfold core.str.Str.as_bytes; exact bind_tc_ok (α := Str) line f
  rw [hb, keywordOf_eq]
  clear hb
  simp only [core.slice.Slice.get,
    core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    dir.lex.KEYWORD_LEN_MAX, core.slice.Slice.iter]
  have hwin : ∀ (k : Slice Std.U8 → Result (core.result.Result Str dir.ParseError)),
      (do
        let o ← (if (255#usize : Std.Usize).val < line.length then
          ok (some (Slice.from (line.val.take ((255#usize : Std.Usize).val + 1))
            (by simp only [List.length_take]; have := line.property; omega)))
          else ok none : Result (Option (Slice Std.U8)))
        let window ← lift (core.option.Option.unwrap_or o line)
        k window) =
      k (Slice.from (line.val.take 256)
        (by simp only [List.length_take]; have := line.property; omega)) := by
    intro k
    by_cases hl : (255#usize : Std.Usize).val < line.length
    · simp only [hl, ite_true, bind_ok, lift, core.option.Option.unwrap_or]; rfl
    · simp only [hl, ite_false, bind_ok, lift, core.option.Option.unwrap_or]
      congr 1
      apply Slice.ext
      simp only [Slice.length] at hl
      rw [Slice.from_val]
      exact (List.take_of_length_le (by simp at hl; omega)).symm
  rw [hwin]
  clear hwin
  simp only [bind_ok]
  step with keyword_position_spec as ⟨o1, it, ho1⟩
  have hmax := line.property
  rw [Slice.from_val, List.findIdx?_take] at ho1
  generalize hp : (fun x : Std.U8 => keywordStop x.val) = p at *
  generalize hn : line.val.findIdx p = n
  have hle : n ≤ line.val.length := hn ▸ List.findIdx_le_length
  have hfi : line.val.findIdx? p = if n < line.val.length then some n else none := by
    split
    · exact List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨by assumption, hn⟩
    · exact List.findIdx?_eq_none_iff_findIdx_eq.mpr (by omega)
  rw [hfi] at ho1
  simp only [lift, bind_ok, core.option.Option.unwrap_or, core.str.Str.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    core.option.OptionShared0T.copied, core.str.Str.is_empty, core.str.Str.len,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have hgw : ∀ w : Std.Usize,
      @getElem? (Slice Std.U8) Std.Usize Std.U8 _ _ line w = line.val[w.val]? :=
    fun w => Slice.getElem?_Usize_eq line w
  rcases o1 with _ | m
  · have hn' : ¬ (n < line.val.length ∧ n < 256) := by
      rintro ⟨h1, h2⟩
      simp [h1, h2, Option.guard] at ho1
    simp only [hgw, Slice.len_val, Slice.length, Slice.from_val, List.length_take]
    by_cases hsmall : line.val.length ≤ 256
    · have hnl : n = line.val.length := by omega
      have hmin : min 256 line.val.length = line.val.length := by omega
      have hcb : charBoundary line line.val.length = true := by simp [charBoundary]
      subst hnl
      simp only [hmin, hcb, ite_true, bind_ok, Slice.from_val, Slice.length, List.length_take,
        Nat.min_self, gt_iff_lt, UScalar.lt_equiv, Slice.len_val,
        show (255#usize : Std.Usize).val = 255 from rfl, List.getElem?_eq_none (Nat.le_refl _),
        Option.map_none, reduceCtorEq, or_false, bind_ok]
      by_cases h0 : line.val.length = 0
      · simp [h0, WP.spec_ok]
      · by_cases hbig : 255 < line.val.length
        · simp [h0, hbig, WP.spec_ok]
        · simp only [h0, hbig, decide_false, Bool.false_eq_true, ite_false, or_self, WP.spec_ok]
          exact ⟨_, rfl, by rw [Slice.from_val]⟩
    · have hmin : min 256 line.val.length = 256 := by omega
      have h255 : 255 < n := by omega
      simp only [hmin, h255, true_or, or_true, ite_true]
      by_cases hcb : charBoundary line 256 = true
      · simp only [hcb, ite_true, bind_ok, Slice.from_val, List.length_take, gt_iff_lt,
          UScalar.lt_equiv, Slice.len_val, Slice.length,
          show (255#usize : Std.Usize).val = 255 from rfl]
        have : ¬ min 256 line.val.length = 0 := by omega
        have h2 : 255 < min 256 line.val.length := by omega
        simp [this, h2, WP.spec_ok]
      · simp only [hcb, Bool.false_eq_true, ite_false, bind_ok, gt_iff_lt, UScalar.lt_equiv,
          show (255#usize : Std.Usize).val = 255 from rfl]
        have : ¬ line.val.length = 0 := by omega
        have h2 : 255 < line.val.length := by omega
        simp [this, h2, WP.spec_ok]
  · have hm : n < line.val.length ∧ n < 256 ∧ m.val = n := by
      by_cases h1 : n < line.val.length <;>
        simp only [h1, ite_true, ite_false, Option.bind_some, Option.bind_none, Option.map_some,
          Option.guard] at ho1
      · by_cases h2 : n < 256 <;> simp_all
      · simp at ho1
    obtain ⟨hnl, hn256, hmn⟩ := hm
    have hpx : p line.val[n] = true := by
      have := List.findIdx_getElem (xs := line.val) (p := p) (w := hn ▸ hnl); simpa [hn] using this
    have hstop : line.val[n].val = 32 ∨ line.val[n].val = 9 ∨ line.val[n].val = 0 := by
      rw [← hp] at hpx; simp only [keywordStop, Bool.or_eq_true, beq_iff_eq] at hpx; omega
    have hget : line.val[n]? = some line.val[n] := List.getElem?_eq_getElem hnl
    have hcb : charBoundary line n = true :=
      charBoundary_of_ascii line n _ hget (by omega)
    simp only [hmn, hcb, ite_true, bind_ok, Slice.from_val, Slice.length, List.length_take, hget]
    have hgm : @getElem? (Slice Std.U8) Std.Usize Std.U8 _ _ line m = some line.val[n] := by
      exact (Slice.getElem?_Usize_eq line m).trans (by rw [hmn, hget])
    rw [hgm]
    have hmin : min n line.val.length = n := by omega
    have h255 : ¬ 255 < n := by omega
    simp only [hmin, gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length, Slice.from_val,
      List.length_take, show (255#usize : Std.Usize).val = 255 from rfl, h255, liftFun2,
      core.cmp.impls.PartialEqU8.eq, Option.map_some, Option.some.injEq, UScalar.eq_equiv,
      show (0#u8 : Std.U8).val = 0 from rfl, false_or, decide_eq_true_eq, ite_false, bind_ok]
    by_cases h0 : n = 0
    · simp [h0, WP.spec_ok]
    · by_cases hz : line.val[n].val = 0
      · simp [h0, hz, WP.spec_ok]
      · simp only [h0, hz, ite_false, WP.spec_ok, or_self]
        exact ⟨_, rfl, by rw [Slice.from_val]⟩

end AnonRpcTor.Proofs
