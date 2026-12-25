/-
`dir::lex::Lexer`'s line and object reads (`src/dir/lex.rs`) against the model `Spec.Netdoc`
(`peekLine`, `objectAt`). The lexer keeps its text and holds `Inv`: the position is in the text
and on a character boundary, and `line_end` is the first LF from it (`nl`). On a text where no
continuation octet follows an ASCII octet (`asciiBounded`, which every UTF-8 text meets), the
reads follow the model:
- `take_line_spec`: `take_line` returns `peekLine`'s line and advances past it.
- `object_spec`: `object` returns `objectAt`'s label and data and advances past its END line.
Every string the reads return is an infix of the text.
`asciiBounded_of_from_utf8` discharges the premise: a `str` that `str::from_utf8` accepted meets
it (`asciiBounded_of_valid` for any `str` whose octets are UTF-8).
-/
import AnonRpcTor.Proofs.Lex
import AnonRpcTor.Spec.LexerOps

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Lexer

open AnonRpcTor.Spec.Netdoc

set_option linter.unusedSimpArgs false

/-- A `str`'s octets. Statements name them through `sv` so that a goal stays well typed where
`Str` is not unfolded. -/
def sv (t : Str) : List Std.U8 := t.val

theorem sv_length (t : Str) : (sv t).length = t.length := rfl

/-- `newline_from`'s value: the first LF at or after `p` when `p` is a character boundary, else
the length. -/
def nl (t : Str) (p : Nat) : Nat :=
  if strBoundary t p then
    match (t.val.drop p).findIdx? (fun b => b.val == 0x0A) with
    | some k => p + k
    | none => t.length
  else t.length

/-- The lexer's invariant: the position is in the text and on a character boundary, and
`line_end` is the first LF from it. -/
def Inv (l : dir.lex.Lexer) : Prop :=
  l.position.val ≤ (sv l.text).length ∧ isCharBoundary l.text l.position.val = true ∧
    l.line_end.val = nl l.text l.position.val

theorem strBoundary_eq (t : Str) (n : Nat) : strBoundary t n = isCharBoundary t n := rfl

@[step] theorem newline_from_spec (t : Str) (p : Std.Usize) :
    dir.lex.newline_from t p ⦃ r => r.val = nl t p.val ⦄ := by
  unfold dir.lex.newline_from nl
  split
  · split
    · rename_i k hk
      simp only [hk, WP.spec_ok, usizeOf]
      simp
    · rename_i hk
      simp only [hk, WP.spec_ok, Slice.len]
      simp [Slice.length]
  · simp [WP.spec_ok, Slice.len, Slice.length]

theorem nl_le (t : Str) (p : Nat) (hp : p ≤ t.length) : p ≤ nl t p ∧ nl t p ≤ t.length := by
  unfold nl
  split
  · split
    · rename_i k hk
      have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
      simp only [List.length_drop] at this
      simp only [Slice.length] at hp ⊢
      omega
    · exact ⟨hp, le_refl _⟩
  · exact ⟨hp, le_refl _⟩

/-- An octet below 0x80 is followed by a character boundary. -/
theorem bnd_after (t : Str) (ha : asciiBounded (nats t.val)) (i : Nat) (x : Std.U8)
    (hx : t.val[i]? = some x) (hb : x.val < 0x80) : isCharBoundary t (i + 1) = true := by
  have hi : i < t.val.length := (List.getElem?_eq_some_iff.mp hx).1
  unfold isCharBoundary
  cases hy : t.val[i + 1]? with
  | none =>
    have : t.val.length ≤ i + 1 := List.getElem?_eq_none_iff.mp hy
    have he : i + 1 = t.length := by simp only [Slice.length]; omega
    simp [he]
  | some y =>
    have hlt : i + 1 < t.val.length := (List.getElem?_eq_some_iff.mp hy).1
    have h := ha i (by simp [nats]; exact hlt)
      (by simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map, hx, hb])
    simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map, hy, Option.map_some,
      Option.getD_some] at h
    have : y.val < 0x80 ∨ 0xC0 ≤ y.val := by omega
    simp [this]

/-- `nl` stops on a character boundary. -/
theorem nl_bnd (t : Str) (p : Nat) : isCharBoundary t (nl t p) = true := by
  unfold nl
  split
  · split
    · rename_i k hk
      have h1 := List.findIdx?_eq_some_iff_getElem.mp hk
      obtain ⟨hlt, hv, -⟩ := h1
      simp only [List.length_drop] at hlt
      have hget : t.val[p + k]? = some (t.val.drop p)[k] := by
        rw [List.getElem_drop]; exact List.getElem?_eq_getElem _
      have h10 : ((t.val.drop p)[k]).val = 10 := by simpa using hv
      have h10' : (t.val[p + k]'(by omega)).val = 10 := by
        rw [← h10]; simp [List.getElem_drop]
      unfold isCharBoundary
      simp only [hget, List.getElem_drop] at *
      simp [h10']
    · simp [isCharBoundary]
  · simp [isCharBoundary]

theorem nats_drop (l : List Std.U8) (p : Nat) : nats (l.drop p) = (nats l).drop p := by
  simp [nats, List.map_drop]

theorem findIdx_nats (l : List Std.U8) :
    (nats l).findIdx? (· == 10) = l.findIdx? (fun b => b.val == 0x0A) := by
  simp only [nats, List.findIdx?_map]
  rfl

/-- `peek_line_text` is `none` at the end of the text and the line from the position up to the
LF otherwise. -/
@[step] theorem peek_line_text_spec (l : dir.lex.Lexer) (h : Inv l) :
    dir.lex.Lexer.peek_line_text l ⦃ o => o = if (sv l.text).length ≤ l.position.val then none
      else some (strRange l.text l.position.val l.line_end.val) ⦄ := by
  obtain ⟨hp, hb, he⟩ := h
  unfold dir.lex.Lexer.peek_line_text
  simp only [core.str.Str.len, Slice.len, bind_ok]
  split
  · rename_i hc
    have h1 : l.text.length ≤ l.position.val := by scalar_tac
    have : (sv l.text).length ≤ l.position.val := h1
    simp [this, WP.spec_ok]
  · rename_i hc
    have hlt1 : ¬ l.text.length ≤ l.position.val := by scalar_tac
    have hlt : ¬ (sv l.text).length ≤ l.position.val := hlt1
    have hr : rangeOk l.text l.position.val l.line_end.val = true := by
      have := nl_le l.text l.position.val hp
      have hb2 := nl_bnd l.text l.position.val
      simp only [rangeOk, hb, ← he] at hb2 ⊢
      simp [hb2]; omega
    simp [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hr, hlt,
      core.option.Option.unwrap_or, WP.spec_ok, lift]

theorem strRange_val (t : Str) (a b : Nat) :
    (strRange t a b).val = (t.val.drop a).take (b - a) := by
  simp [strRange, Slice.from_val]

theorem strRange_infix (t : Str) (a b : Nat) : (strRange t a b).val <:+: t.val := by
  rw [strRange_val]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- `new` starts at 0 with the first line's end. -/
@[step] theorem new_spec (t : Str) :
    dir.lex.Lexer.new t ⦃ l => l.text = t ∧ l.position.val = 0 ∧ Inv l ⦄ := by
  unfold dir.lex.Lexer.new
  step as ⟨i, hi⟩
  simp only [WP.spec_ok, Inv]
  simp_all [isCharBoundary]

/-- `seek` keeps the text, moves to the position and finds its line end. -/
@[step] theorem seek_spec (l : dir.lex.Lexer) (p : Std.Usize) (hp : p.val ≤ (sv l.text).length)
    (hb : isCharBoundary l.text p.val = true) :
    dir.lex.Lexer.seek l p ⦃ l' => l'.text = l.text ∧ l'.position = p ∧ Inv l' ⦄ := by
  unfold dir.lex.Lexer.seek
  step as ⟨i, hi⟩
  simp only [WP.spec_ok, Inv]
  simp_all

theorem position_eq (l : dir.lex.Lexer) : dir.lex.Lexer.impl.position l = ok l.position := rfl

/-- `rest`: the text from the position on, an infix of the text. -/
@[step] theorem rest_spec (l : dir.lex.Lexer) (h : Inv l) :
    dir.lex.Lexer.rest l ⦃ s => s = strFrom l.text l.position.val ∧ sv s <:+: sv l.text ⦄ := by
  obtain ⟨hp, hb, he⟩ := h
  unfold dir.lex.Lexer.rest
  simp [core.str.Str.get, core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hb,
    core.option.Option.unwrap_or, WP.spec_ok]
  unfold sv strFrom
  rw [Slice.from_val]
  exact (List.drop_suffix _ _).isInfix

@[step] theorem next_line_start_spec (l : dir.lex.Lexer) (h : Inv l) :
    dir.lex.Lexer.next_line_start l ⦃ r => r.val =
      if l.line_end.val < l.text.length then l.line_end.val + 1 else l.text.length ⦄ := by
  obtain ⟨hp, hb, he⟩ := h
  have := nl_le l.text l.position.val hp
  unfold dir.lex.Lexer.next_line_start
  simp only [core.str.Str.len, Slice.len, bind_ok]
  split
  · rename_i hc
    have hc' : l.line_end.val < l.text.length := by scalar_tac
    step*
  · rename_i hc
    have hc' : ¬ l.line_end.val < l.text.length := by scalar_tac
    simp [hc', WP.spec_ok, Slice.length]

/-- `take_line` reads `peekLine`'s line at the position and moves past it; at the end of the text
it reads nothing and keeps the lexer. -/
@[step] theorem take_line_spec (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    dir.lex.Lexer.take_line l ⦃ p => p.2.text = l.text ∧ Inv p.2 ∧
      l.position.val ≤ p.2.position.val ∧
      match peekLine (nats ((sv l.text).drop l.position.val)) with
      | none => p.1 = none ∧ p.2 = l
      | some (line, n) => (∃ s, p.1 = some s ∧ nats (sv s) = line ∧ sv s <:+: sv l.text) ∧
          p.2.position.val = l.position.val + n ⦄ := by
  have h0 := h
  obtain ⟨hp, hb, he⟩ := h
  unfold dir.lex.Lexer.take_line
  step with peek_line_text_spec l h0 as ⟨o, ho⟩
  have hsl := sv_length l.text
  by_cases hge : (sv l.text).length ≤ l.position.val
  · rw [if_pos hge] at ho
    subst ho
    have hnil : (sv l.text).drop l.position.val = [] := by simp [hge]
    simp [hnil, peekLine, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact h0
  · rw [if_neg hge] at ho
    subst ho
    have hlt : l.position.val < l.text.val.length := by
      have : (sv l.text).length = l.text.val.length := rfl
      omega
    have hne : nats (l.text.val.drop l.position.val) ≠ [] := by simp [nats]; omega
    have hbs : strBoundary l.text l.position.val = true := hb
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    step with next_line_start_spec l h0 as ⟨i, hi⟩
    cases hk : (l.text.val.drop l.position.val).findIdx? (fun b => b.val == 0x0A) with
    | none =>
      have hle : l.line_end.val = l.text.length := by rw [he]; simp [nl, hbs, hk]
      have hi' : i.val = l.text.length := by rw [hi, hle]; simp
      have hpeek : peekLine (nats ((sv l.text).drop l.position.val)) =
          some (nats ((sv l.text).drop l.position.val), (nats ((sv l.text).drop l.position.val)).length) := by
        show peekLine (nats (l.text.val.drop l.position.val)) =
          some (nats (l.text.val.drop l.position.val), (nats (l.text.val.drop l.position.val)).length)
        simp only [peekLine, hne, if_false, findIdx_nats, hk]
      rw [hpeek]
      step with seek_spec l i (by omega) (by rw [hi']; simp [isCharBoundary]) as ⟨l', ht, hpos, hinv⟩
      refine ⟨ht, hinv, by rw [hpos, hi']; exact hp, ⟨_, rfl, ?_, strRange_infix _ _ _⟩, ?_⟩
      · show nats (strRange l.text l.position.val l.line_end.val).val = nats (l.text.val.drop _)
        rw [strRange_val, hle, nats]
        congr 1
        apply List.take_of_length_le
        simp [Slice.length]
      · rw [hpos]
        simp only [nats, List.length_map, List.length_drop, sv]
        have : l.text.length = l.text.val.length := rfl
        omega
    | some k =>
      obtain ⟨hklt, hkv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
      simp only [List.length_drop] at hklt
      have hle : l.line_end.val = l.position.val + k := by rw [he]; simp [nl, hbs, hk]
      have hlt2 : l.line_end.val < l.text.length := by simp only [Slice.length]; omega
      have hi' : i.val = l.position.val + k + 1 := by rw [hi, if_pos hlt2, hle]
      have hx : l.text.val[l.position.val + k]? = some (l.text.val.drop l.position.val)[k] := by
        rw [List.getElem_drop]; exact List.getElem?_eq_getElem _
      have h10 : ((l.text.val.drop l.position.val)[k]).val = 10 := by simpa using hkv
      have hpeek : peekLine (nats ((sv l.text).drop l.position.val)) =
          some ((nats ((sv l.text).drop l.position.val)).take k, k + 1) := by
        show peekLine (nats (l.text.val.drop l.position.val)) =
          some ((nats (l.text.val.drop l.position.val)).take k, k + 1)
        simp only [peekLine, hne, if_false, findIdx_nats, hk]
      rw [hpeek]
      step with seek_spec l i (by have : (sv l.text).length = l.text.val.length := rfl; omega)
        (by rw [hi']; exact bnd_after l.text ha _ _ hx (by omega)) as ⟨l', ht, hpos, hinv⟩
      refine ⟨ht, hinv, by rw [hpos, hi']; omega, ⟨_, rfl, ?_, strRange_infix _ _ _⟩, ?_⟩
      · show nats (strRange l.text l.position.val l.line_end.val).val =
          (nats (l.text.val.drop l.position.val)).take k
        rw [strRange_val, hle, nats, nats, List.map_take]
        congr 2; omega
      · rw [hpos, hi']; omega

theorem nats_inj' {l m : List Std.U8} : nats l = nats m ↔ l = m := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro a b hab; exact UScalar.eq_of_val_eq hab
  · intro h; rw [h]

theorem slice_u8_eq (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y
    simp [core.cmp.PartialEqU8, WP.spec_ok])
  cases hx : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b with
  | ret v =>
    rw [hx] at h
    have := (WP.spec_ok _).mp h
    show ok v = ok _
    congr 1
    cases v <;> simp_all
  | vis e k => rw [hx] at h; simp [WP.spec_vis] at h
  | div => rw [hx] at h; simp [WP.spec_div] at h

theorem as_bytes_bind {β : Type} (s : Str) (f : Slice Std.U8 → Result β) :
    (do let b ← core.str.Str.as_bytes s; f b) = f s := by
  unfold core.str.Str.as_bytes; exact bind_tc_ok (α := Str) s f

theorem isPrefixOf_nats (a b : List Std.U8) :
    (nats a).isPrefixOf (nats b) = decide (b.take a.length = a) := by
  have : (nats a).isPrefixOf (nats b) = true ↔ b.take a.length = a := by
    rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
    simp only [nats, List.length_map, ← List.map_take]
    constructor
    · intro h; exact (nats_inj'.mp h.symm)
    · intro h; rw [h]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact this

theorem has_prefix_eq (text pre : Str) :
    dir.lex.has_prefix text pre = ok ((nats pre.val).isPrefixOf (nats text.val)) := by
  unfold dir.lex.has_prefix
  rw [as_bytes_bind]
  simp only [core.str.Str.len, Slice.len, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  by_cases hl : pre.val.length ≤ text.val.length
  · have hl' : (Usize.ofNatCore pre.val.length (by have := pre.property; scalar_tac)).val ≤
        text.length := by simp [Slice.length]; exact hl
    rw [if_pos hl', bind_ok, as_bytes_bind]
    simp only [bind_ok, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqShared,
      core.cmp.impls.PartialEqShared.eq, Slice.Insts.CoreCmpPartialEqSlice, slice_u8_eq]
    refine (slice_u8_eq _ _).trans ?_
    rw [isPrefixOf_nats]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro h; have := congrArg (fun x : Slice Std.U8 => x.val) h
      simpa [Slice.from_val, List.slice] using this
    · intro h; apply Slice.ext; simp [Slice.from_val, List.slice, h]
  · have hl' : ¬ (Usize.ofNatCore pre.val.length (by have := pre.property; scalar_tac)).val ≤
        text.length := by simp [Slice.length]; omega
    rw [if_neg hl', bind_ok, as_bytes_bind]
    simp only [bind_ok, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    rw [isPrefixOf_nats]
    symm
    congr 1
    apply decide_eq_false
    intro h
    have := congrArg List.length h
    simp at this; omega

theorem isSuffixOf_nats (a b : List Std.U8) :
    (nats a).isSuffixOf (nats b) = decide (b.drop (b.length - a.length) = a) := by
  have : (nats a).isSuffixOf (nats b) = true ↔ b.drop (b.length - a.length) = a := by
    rw [List.isSuffixOf_iff_suffix, List.suffix_iff_eq_drop]
    simp only [nats, List.length_map, ← List.map_drop]
    constructor
    · intro h; exact (nats_inj'.mp h.symm)
    · intro h; rw [h]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact this

theorem has_suffix_eq (text suf : Str) :
    dir.lex.has_suffix text suf = ok ((nats suf.val).isSuffixOf (nats text.val)) := by
  unfold dir.lex.has_suffix
  rw [as_bytes_bind]
  simp only [core.str.Str.len, Slice.len, bind_ok]
  rw [isSuffixOf_nats]
  by_cases hl : suf.val.length ≤ text.val.length
  · rw [if_pos (by scalar_tac)]
    have hsub : (Usize.ofNatCore text.val.length (by have := text.property; scalar_tac) -
        Usize.ofNatCore suf.val.length (by have := suf.property; scalar_tac)) ⦃ r =>
        r.val = text.val.length - suf.val.length ⦄ := by
      step*
    cases hx : (Usize.ofNatCore text.val.length (by have := text.property; scalar_tac) -
        Usize.ofNatCore suf.val.length (by have := suf.property; scalar_tac)) with
    | vis e k => rw [hx] at hsub; simp [WP.spec_vis] at hsub
    | div => rw [hx] at hsub; simp [WP.spec_div] at hsub
    | ret d =>
      have hx' : (Usize.ofNatCore text.val.length (by have := text.property; scalar_tac) -
        Usize.ofNatCore suf.val.length (by have := suf.property; scalar_tac)) = ok d := hx
      rw [hx'] at hsub
      have hd := (WP.spec_ok _).mp hsub
      simp only [bind_ok, bind_tc_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      rw [if_pos (by simp [Slice.length]; omega), bind_ok, as_bytes_bind]
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqShared,
        core.cmp.impls.PartialEqShared.eq, Slice.Insts.CoreCmpPartialEqSlice]
      refine (slice_u8_eq _ _).trans ?_
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; have := congrArg (fun x : Slice Std.U8 => x.val) h
        simpa [Slice.drop, Slice.from_val, hd] using this
      · intro h; apply Slice.ext; simp [Slice.drop, Slice.from_val, hd, h]
  · rw [if_neg (by scalar_tac)]
    congr 1
    symm
    apply decide_eq_false
    intro h
    have := congrArg List.length h
    simp at this; omega

theorem ofNatCore_val (n : Nat) (h) : (Usize.ofNatCore n h).val = n := rfl

theorem tag_end_val : nats dir.lex.TAG_END.val = ascii "-----" := by
  unfold dir.lex.TAG_END; decide +kernel

theorem begin_val : nats dir.lex.BEGIN.val = ascii "-----BEGIN " := by
  unfold dir.lex.BEGIN; decide +kernel

theorem end_val : nats dir.lex.END.val = ascii "-----END " := by
  unfold dir.lex.END; decide +kernel

theorem tag_end_length : dir.lex.TAG_END.val.length = 5 := by
  have := congrArg List.length tag_end_val
  simpa [nats, ascii] using this

theorem isSuffixOf_drop (s l : List Nat) (L : Nat) (h : L + s.length ≤ l.length) :
    s.isSuffixOf (l.drop L) = s.isSuffixOf l := by
  rw [Bool.eq_iff_iff, List.isSuffixOf_iff_suffix, List.isSuffixOf_iff_suffix,
    List.suffix_iff_eq_drop, List.suffix_iff_eq_drop, List.drop_drop, List.length_drop]
  have : L + (l.length - L - s.length) = l.length - s.length := by omega
  rw [this]

theorem delimiter_eq (line start : List Nat) :
    delimiter line start = if start.isPrefixOf line = true ∧ start.length + 5 ≤ line.length ∧
      (ascii "-----").isSuffixOf line = true then
      some ((line.drop start.length).take (line.length - start.length - 5)) else none := by
  unfold delimiter
  dsimp only
  have h5 : (ascii "-----").length = 5 := by decide
  by_cases hp : start.isPrefixOf line = true
  · by_cases hl : start.length + 5 ≤ line.length
    · rw [isSuffixOf_drop _ _ _ (by omega)]
      by_cases hs : (ascii "-----").isSuffixOf line = true
      · simp [hp, hl, hs, List.length_drop]
      · simp [hp, hs]
    · have hs : (ascii "-----").isSuffixOf (line.drop start.length) = false := by
        cases h : (ascii "-----").isSuffixOf (line.drop start.length) with
        | false => rfl
        | true =>
          have := (List.isSuffixOf_iff_suffix.mp h).length_le
          simp at this; omega
      simp [hp, hl, hs]
  · simp [hp]

theorem prefix_getElem (l p : List Std.U8) (h : (nats p).isPrefixOf (nats l) = true) (i : Nat)
    (hi : i < p.length) : l[i]? = p[i]? := by
  rw [isPrefixOf_nats, decide_eq_true_iff] at h
  rw [← h]
  have : i < l.length := by
    have := congrArg List.length h; simp at this; omega
  simp [List.getElem?_take, hi]

/-- A delimiter line's label, as `Spec.Netdoc.delimiter` reads it, for a delimiter start that
ends in an ASCII octet. -/
theorem delimiter_spec_val (line start : Str) (ha : asciiBounded (nats line.val))
    (hs0 : start.val ≠ []) (hs : ∀ x ∈ start.val.getLast?, x.val < 0x80)
    (hsl : start.val.length + 5 ≤ Usize.max) :
    dir.lex.delimiter line start ⦃ r =>
      match delimiter (nats line.val) (nats start.val) with
      | none => r = .Err .ObjectDelimiters
      | some lab => ∃ s : Str, r = .Ok s ∧ nats s.val = lab ∧ s.val <:+: line.val ⦄ := by
  unfold dir.lex.delimiter
  simp only [core.str.Str.len, Slice.len, bind_ok]
  have h5 := tag_end_length
  have hadd : (Usize.ofNatCore start.val.length (by have := start.property; scalar_tac) +
      Usize.ofNatCore dir.lex.TAG_END.val.length (by have := dir.lex.TAG_END.property; scalar_tac))
      ⦃ r => r.val = start.val.length + 5 ⦄ := by
    step*
  apply WP.spec_bind hadd
  intro i3 hi3
  have hL : 1 ≤ start.val.length := by
    cases hst : start.val with
    | nil => exact absurd hst hs0
    | cons _ _ => simp
  split
  · rename_i hc
    have hlt : line.val.length < start.val.length + 5 := by scalar_tac
    have hnone : delimiter (nats line.val) (nats start.val) = none := by
      rw [delimiter_eq, if_neg]
      simp only [nats, List.length_map]; omega
    rw [hnone]
    simp [WP.spec_ok]
  · rename_i hc
    have hge : start.val.length + 5 ≤ line.val.length := by scalar_tac
    rw [has_prefix_eq, bind_ok]
    split
    · rename_i hpre
      rw [has_suffix_eq, bind_ok, tag_end_val]
      split
      · rename_i hsuf
        step as ⟨i4, hi4⟩
        have hb1 : isCharBoundary line start.val.length = true := by
          obtain ⟨x, hx⟩ : ∃ x, start.val.getLast? = some x := by
            cases h : start.val.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp h) hs0
            | some x => exact ⟨x, rfl⟩
          have hxl : start.val[start.val.length - 1]? = some x := by
            rw [List.getLast?_eq_getElem?] at hx; exact hx
          have hlx : line.val[start.val.length - 1]? = some x := by
            rw [prefix_getElem line.val start.val hpre _ (by omega)]; exact hxl
          have := bnd_after line ha (start.val.length - 1) x hlx (hs x hx)
          rwa [show start.val.length - 1 + 1 = start.val.length by omega] at this
        have hb2 : isCharBoundary line (line.val.length - 5) = true := by
          have hd := List.suffix_iff_eq_drop.mp (List.isSuffixOf_iff_suffix.mp hsuf)
          have h0 : ((nats line.val).drop ((nats line.val).length - (ascii "-----").length))[0]? =
              some 45 := by rw [← hd]; decide
          simp only [List.getElem?_drop, nats, List.length_map, List.getElem?_map,
            show (ascii "-----").length = 5 by decide, Nat.add_zero] at h0
          cases hx : line.val[line.val.length - 5]? with
          | none => rw [hx] at h0; simp at h0
          | some x =>
            rw [hx] at h0
            simp only [Option.map_some, Option.some.injEq] at h0
            unfold isCharBoundary
            simp [hx, h0]
        have hi4' : i4.val = line.val.length - 5 := by
          rw [hi4]; simp only [ofNatCore_val, h5]
        have hr : rangeOk line (Usize.ofNatCore start.val.length
            (by have := start.property; scalar_tac)).val i4.val = true := by
          simp only [rangeOk, ofNatCore_val, hi4', hb1, hb2, Bool.and_true]
          simp only [decide_eq_true_eq]; omega
        have hsome : delimiter (nats line.val) (nats start.val) =
            some (((nats line.val).drop (nats start.val).length).take
              ((nats line.val).length - (nats start.val).length - 5)) := by
          rw [delimiter_eq, if_pos ⟨hpre, by simp only [nats, List.length_map]; omega, hsuf⟩]
        rw [hsome]
        simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hr, if_true, bind_ok,
          core.option.Option.ok_or, WP.spec_ok]
        refine ⟨_, rfl, ?_, strRange_infix _ _ _⟩
        rw [strRange_val]
        simp only [nats, List.map_take, List.map_drop, List.length_map, ofNatCore_val, hi4']
        congr 1; omega
      · rename_i hsuf
        have hnone : delimiter (nats line.val) (nats start.val) = none := by
          rw [delimiter_eq, if_neg]
          intro h; exact hsuf h.2.2
        rw [hnone]
        simp [WP.spec_ok]
    · rename_i hpre
      have hnone : delimiter (nats line.val) (nats start.val) = none := by
        rw [delimiter_eq, if_neg]
        intro h; exact hpre h.1
      rw [hnone]
      simp [WP.spec_ok]

/-- `delimiter` reads the model's label of a `<start><label>-----` line, an infix of the line. -/
@[step] theorem delimiter_spec (line start : Str) (ha : asciiBounded (nats (sv line)))
    (hs0 : start.val ≠ []) (hs : ∀ x ∈ start.val.getLast?, x.val < 0x80)
    (hsl : start.val.length + 5 ≤ Usize.max) :
    dir.lex.delimiter line start ⦃ r =>
      match delimiter (nats (sv line)) (nats (sv start)) with
      | none => r = .Err .ObjectDelimiters
      | some lab => ∃ s : Str, r = .Ok s ∧ nats (sv s) = lab ∧ sv s <:+: sv line ⦄ :=
  delimiter_spec_val line start ha hs0 hs hsl

theorem byte_at_eq (bytes : Slice Std.U8) (i : Std.Usize) :
    dir.args.byte_at bytes i = ok bytes.val[i.val]? := by
  unfold dir.args.byte_at
  rw [slice_get_usize]
  simp only [bind_ok]
  split <;> simp_all

/-- `dataLen` across a line with no LF before its end: from a line start whose first octet is
not `-`, or from inside a line, to the start of the next line. -/
theorem dataLen_line (ys : List Nat) : ∀ (xs : List Nat) (b : Bool), (∀ x ∈ xs, x ≠ 10) →
    (b = true → xs.head? ≠ some 45) →
    dataLen b (xs ++ 10 :: ys) = (dataLen true ys).map (· + (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro b _ _
    cases b <;> simp [dataLen, Option.map_map, Function.comp_def]
  | cons x xs ih =>
    intro b hx hb
    have hx10 : x ≠ 10 := hx x (by simp)
    have hrest := ih false (fun y hy => hx y (by simp [hy])) (by simp)
    have hxb : (x == 10) = false := by simp [hx10]
    cases b with
    | true =>
      have h45 : x ≠ 45 := fun h => hb rfl (by simp [h])
      simp only [List.cons_append, dataLen, h45, if_false, hxb, hrest, Option.map_map]
      congr 1
    | false =>
      simp only [List.cons_append, dataLen, hxb, hrest, Option.map_map]
      congr 1

/-- `dataLen` on a last line with no LF: the text ends before any line starts with `-`. -/
theorem dataLen_last : ∀ (xs : List Nat) (b : Bool), (∀ x ∈ xs, x ≠ 10) →
    (b = true → xs.head? ≠ some 45) → dataLen b xs = none := by
  intro xs
  induction xs with
  | nil => intro b _ _; cases b <;> rfl
  | cons x xs ih =>
    intro b hx hb
    have hx10 : x ≠ 10 := hx x (by simp)
    have hrest := ih false (fun y hy => hx y (by simp [hy])) (by simp)
    have hxb : (x == 10) = false := by simp [hx10]
    cases b with
    | true =>
      have h45 : x ≠ 45 := fun h => hb rfl (by simp [h])
      simp [dataLen, h45, hxb, hrest]
    | false => simp [dataLen, hxb, hrest]

theorem head_ne (l : List Std.U8) (k : Nat) (h : l.head?.map (·.val) ≠ some 45) :
    (nats (l.take k)).head? ≠ some 45 := by
  cases l with
  | nil => simp [nats]
  | cons x xs =>
    cases k with
    | zero => simp [nats]
    | succ k => simpa [nats] using h

/-- From a line start whose first octet is not `-`, the data runs on to the next line start, or
to the end of the text with no line left. -/
theorem dataLen_step (t : Str) (p : Nat) (hb : isCharBoundary t p = true)
    (hn : (t.val.drop p).head?.map (·.val) ≠ some 45) :
    (nl t p < t.length → dataLen true (nats (t.val.drop p)) =
      (dataLen true (nats (t.val.drop (nl t p + 1)))).map (· + (nl t p + 1 - p))) ∧
    (¬ nl t p < t.length → dataLen true (nats (t.val.drop p)) = none) := by
  have hbs : strBoundary t p = true := hb
  unfold nl
  rw [if_pos hbs]
  cases hk : (t.val.drop p).findIdx? (fun b => b.val == 0x0A) with
  | none =>
    have hall := List.findIdx?_eq_none_iff.mp hk
    refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
    apply dataLen_last _ true
    · intro x hx
      simp only [nats, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hall y hy
      simpa using this
    · intro _; simpa [nats] using hn
  | some k =>
    obtain ⟨hklt, hkv, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [List.length_drop] at hklt
    dsimp only
    refine ⟨fun _ => ?_, fun h => absurd (by have : t.length = t.val.length := rfl; omega) h⟩
    have hsplit : t.val.drop p = (t.val.drop p).take k ++
        (t.val.drop p)[k] :: t.val.drop (p + k + 1) := by
      conv_lhs => rw [← List.take_append_drop k (t.val.drop p)]
      congr 1
      rw [List.drop_drop, List.drop_eq_getElem_cons (by omega)]
      congr 1
      rw [List.getElem_drop]
    have h10 : ((t.val.drop p)[k]).val = 10 := by simpa using hkv
    rw [hsplit]
    simp only [nats, List.map_append, List.map_cons, h10]
    rw [dataLen_line _ _ true]
    · simp only [List.length_map, List.length_take, List.length_drop]
      congr 1
      funext n; omega
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take] at hj
      have := hmin j (by omega)
      simp only [List.getElem_take] at this ⊢
      simpa using this
    · intro _; exact head_ne _ k hn

theorem nl_get (t : Str) (p : Nat) (hb : isCharBoundary t p = true) (hl : nl t p < t.length) :
    ∃ x, t.val[nl t p]? = some x ∧ x.val = 10 := by
  have hbs : strBoundary t p = true := hb
  revert hl
  unfold nl
  rw [if_pos hbs]
  cases hk : (t.val.drop p).findIdx? (fun b => b.val == 0x0A) with
  | none => intro hl; exact absurd hl (lt_irrefl _)
  | some k =>
    intro _
    obtain ⟨hklt, hkv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    refine ⟨(t.val.drop p)[k], ?_, by simpa using hkv⟩
    rw [List.getElem_drop]; exact List.getElem?_eq_getElem _

/-- The data_end loop's state: once `missing`, the data has no end; otherwise the position is a
line start from which the data ends where it ends from `start`. -/
def DataInv (t : Str) (start : Nat) (s : Std.Usize × Std.Usize × Bool) : Prop :=
  if s.2.2 then dataLen true (nats ((sv t).drop start)) = none
  else start ≤ s.1.val ∧ s.1.val ≤ (sv t).length ∧ isCharBoundary t s.1.val = true ∧
    s.2.1.val = nl t s.1.val ∧
    (dataLen true (nats ((sv t).drop start))).map (· + start) =
      (dataLen true (nats ((sv t).drop s.1.val))).map (· + s.1.val)

theorem data_end_loop_spec (t : Str) (bytes : Slice Std.U8) (hbv : bytes.val = t.val)
    (ha : asciiBounded (nats t.val)) (start : Nat)
    (pos le : Std.Usize) (missing : Bool) (h : DataInv t start (pos, le, missing)) :
    dir.lex.data_end_loop t bytes pos le missing ⦃ r =>
      (dataLen true (nats ((sv t).drop start))).map (· + start) =
        (if r.2 then none else some r.1.val) ∧
      (r.2 = false → r.1.val ≤ (sv t).length ∧ isCharBoundary t r.1.val = true) ⦄ := by
  unfold dir.lex.data_end_loop
  apply loop.spec_decr_nat
    (fun (s : Std.Usize × Std.Usize × Bool) => (if s.2.2 then 0 else 1) + ((sv t).length + 1 - s.1.val))
    (DataInv t start)
  · rintro ⟨p1, l1, m1⟩ hinv
    unfold dir.lex.data_end_loop.body
    cases m1 with
    | true =>
      simp only [DataInv, if_true] at hinv
      simp only [if_true, WP.spec_ok]
      refine ⟨by rw [hinv]; rfl, fun h => by cases h⟩
    | false =>
      simp only [DataInv, Bool.false_eq_true, if_false] at hinv
      obtain ⟨hs, hp, hb, he, hR⟩ := hinv
      have hsvl : (sv t).length = t.length := rfl
      have hlen : (Slice.len bytes).val = (sv t).length := by
        simp only [Slice.len, ofNatCore_val, Slice.length, hbv]; rfl
      simp only [Bool.false_eq_true, if_false]
      rw [byte_at_eq, bind_ok]
      cases hx0 : bytes.val[p1.val]? with
      | none =>
        have hx : t.val[p1.val]? = none := by rw [← hbv]; exact hx0
        have hpl : p1.val = t.length := by
          have := List.getElem?_eq_none_iff.mp hx
          have : t.length = t.val.length := rfl
          omega
        have hle : l1.val = t.length := by
          rw [he, hpl]; unfold nl; split
          · simp [Slice.length]
          · rfl
        simp only [bind_ok, Bool.false_eq_true, if_false]
        split
        · rename_i hc
          exfalso
          have : l1.val < (Slice.len bytes).val := hc
          omega
        simp only [WP.spec_ok, DataInv, if_true]
        refine ⟨?_, by omega⟩
        have hnil : dataLen true (nats ((sv t).drop p1.val)) = none := by
          have : (sv t).drop p1.val = [] := by
            simp only [List.drop_eq_nil_iff]; have : (sv t).length = t.length := rfl; omega
          rw [this]; rfl
        rw [hnil, Option.map_none] at hR
        exact Option.map_eq_none_iff.mp hR
      | some x =>
        have hx : t.val[p1.val]? = some x := by rw [← hbv]; exact hx0
        have hdx : t.val.drop p1.val = x :: t.val.drop (p1.val + 1) := by
          rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hx).1]
          congr 1
          exact (List.getElem?_eq_some_iff.mp hx).2
        simp only [bind_ok]
        split
        · rename_i hm
          simp only [bind_ok, if_true, WP.spec_ok, Bool.false_eq_true, if_false]
          refine ⟨?_, fun _ => ⟨hp, hb⟩⟩
          rw [hR]
          have hd0 : dataLen true (nats ((sv t).drop p1.val)) = some 0 := by
            show dataLen true (nats (t.val.drop p1.val)) = some 0
            rw [hdx]; simp [nats, dataLen]; rfl
          rw [hd0]; simp
        · rename_i hm
          have hx45 : x.val ≠ 45 := by
            intro h45
            apply hm
            exact UScalar.eq_of_val_eq (by rw [h45]; rfl)
          simp only [bind_ok, Bool.false_eq_true, if_false]
          have hn : (t.val.drop p1.val).head?.map (·.val) ≠ some 45 := by
            rw [hdx]; simpa using hx45
          have hst := dataLen_step t p1.val hb hn
          split
          · rename_i hc
            have hlt : nl t p1.val < t.length := by
              have : l1.val < (Slice.len bytes).val := hc
              omega
            obtain ⟨y, hy, hy10⟩ := nl_get t p1.val hb hlt
            have hnl := nl_le t p1.val (by omega)
            step as ⟨q, hq⟩
            step as ⟨le2, hle2⟩
            simp only [DataInv, Bool.false_eq_true, if_false]
            have hqv : q.val = nl t p1.val + 1 := by rw [hq, he]
            refine ⟨⟨by omega, by omega, ?_, hle2, ?_⟩, by omega⟩
            · rw [hqv]; exact bnd_after t ha _ y hy (by omega)
            · have h1 : dataLen true (nats ((sv t).drop p1.val)) =
                  (dataLen true (nats ((sv t).drop (nl t p1.val + 1)))).map
                    (· + (nl t p1.val + 1 - p1.val)) := hst.1 hlt
              rw [hR, h1, Option.map_map, hqv]
              congr 1; funext n; simp only [Function.comp]; omega
          · rename_i hc
            have hge : ¬ nl t p1.val < t.length := by
              have : ¬ l1.val < (Slice.len bytes).val := hc
              omega
            simp only [WP.spec_ok, DataInv, if_true]
            refine ⟨?_, by omega⟩
            have h2 : dataLen true (nats ((sv t).drop p1.val)) = none := hst.2 hge
            rw [h2, Option.map_none] at hR
            exact Option.map_eq_none_iff.mp hR
  · exact h

/-- `data_end` from a line start: where the data lines end, or `none` when the text ends first. -/
theorem data_end_spec (t : Str) (ha : asciiBounded (nats (sv t))) (start le : Std.Usize)
    (hs : start.val ≤ (sv t).length) (hb : isCharBoundary t start.val = true)
    (he : le.val = nl t start.val) :
    dir.lex.data_end t start le ⦃ o =>
      match dataLen true (nats ((sv t).drop start.val)) with
      | none => o = none
      | some m => ∃ d : Std.Usize, o = some d ∧ d.val = start.val + m ∧ d.val ≤ (sv t).length ∧
          isCharBoundary t d.val = true ⦄ := by
  unfold dir.lex.data_end
  rw [as_bytes_bind]
  have hinv : DataInv t start.val (start, le, false) := by
    simp only [DataInv, Bool.false_eq_true, if_false]
    exact ⟨le_refl _, hs, hb, he, trivial⟩
  apply WP.spec_bind (data_end_loop_spec t t rfl ha start.val start le false hinv)
  rintro ⟨d, miss⟩ ⟨hR, hB⟩
  dsimp only at hR hB ⊢
  cases miss with
  | true =>
    show WP.spec (if true = true then ok none else ok (some d)) _
    rw [if_pos rfl, WP.spec_ok]
    rw [if_pos rfl, Option.map_eq_none_iff] at hR
    rw [hR]
  | false =>
    show WP.spec (if false = true then ok none else ok (some d)) _
    rw [if_neg (by decide), WP.spec_ok]
    rw [if_neg (by decide)] at hR
    obtain ⟨hd, hdb⟩ := hB rfl
    cases hm : dataLen true (nats ((sv t).drop start.val)) with
    | none => rw [hm] at hR; cases hR
    | some m =>
      rw [hm] at hR
      simp only [Option.map_some, Option.some.injEq] at hR
      exact ⟨d, rfl, by omega, hd, hdb⟩

theorem asciiBounded_infix {a b : List Std.U8} (h : a <:+: b) (hb : asciiBounded (nats b)) :
    asciiBounded (nats a) := by
  obtain ⟨u, v, rfl⟩ := h
  intro i hi hx hy
  simp only [nats, List.length_map] at hi
  have := hb (u.length + i) (by simp [nats]; omega)
  simp only [nats, List.map_append, List.getElem!_eq_getElem?_getD] at this hx hy ⊢
  apply this
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
      List.length_map, Nat.add_sub_cancel_left]
    exact hx
  · rw [show u.length + i + 1 = u.length + (i + 1) by omega,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
      List.length_map, Nat.add_sub_cancel_left]
    exact hy

theorem str_ne_eq (a b : Str) :
    core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr a b =
      ok (decide ¬ (sv a = sv b)) := by
  simp only [core.cmp.impls.PartialEqShared.ne, Str.Insts.CoreCmpPartialEqStr,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok]
  rfl

/-- The model's refusals as the lexer's errors. -/
def errOf : LexError → dir.ParseError
  | .keyword => .Keyword
  | .objectDelimiters => .ObjectDelimiters
  | .objectLabels => .ObjectLabels
  | .objectMissingFooter => .ObjectMissingFooter

theorem begin_hyps : dir.lex.BEGIN.val ≠ [] ∧ (∀ x ∈ dir.lex.BEGIN.val.getLast?, x.val < 0x80) ∧
    dir.lex.BEGIN.val.length + 5 ≤ Usize.max := by
  unfold dir.lex.BEGIN
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : (toStr "-----BEGIN ").val.length = 11 := by decide +kernel
  rw [this]; scalar_tac

theorem end_hyps : dir.lex.END.val ≠ [] ∧ (∀ x ∈ dir.lex.END.val.getLast?, x.val < 0x80) ∧
    dir.lex.END.val.length + 5 ≤ Usize.max := by
  unfold dir.lex.END
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : (toStr "-----END ").val.length = 9 := by decide +kernel
  rw [this]; scalar_tac

/-- `object` reads `objectAt`'s object at the position: its label and data, both infixes of the
text, and moves past its END line; it refuses with `objectAt`'s error. -/
@[step] theorem object_spec (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    dir.lex.Lexer.object l ⦃ p => p.2.text = l.text ∧ Inv p.2 ∧
      l.position.val ≤ p.2.position.val ∧
      match objectAt (nats (sv l.text)) l.position.val with
      | .error e => p.1 = .Err (errOf e)
      | .ok (o, q) => ∃ ob : dir.lex.Object, p.1 = .Ok ob ∧ nats (sv ob.label) = o.label ∧
          nats (sv ob.data) = o.data ∧ sv ob.label <:+: sv l.text ∧ sv ob.data <:+: sv l.text ∧
          p.2.position.val = q ⦄ := by
  unfold dir.lex.Lexer.object objectAt
  simp only [← nats_drop]
  have hsl0 := sv_length l.text
  step with take_line_spec l h ha as ⟨o, l1, ht1, hinv1, hle1, hm1⟩
  cases hpk : peekLine (nats ((sv l.text).drop l.position.val)) with
  | none =>
    rw [hpk] at hm1
    obtain ⟨rfl, rfl⟩ := hm1
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, WP.spec_ok, errOf]
    exact h
  | some bn =>
    obtain ⟨line, n⟩ := bn
    rw [hpk] at hm1
    obtain ⟨⟨s, rfl, hsl, hsi⟩, hp1⟩ := hm1
    simp only [core.option.Option.ok_or, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hsa : asciiBounded (nats (sv s)) := asciiBounded_infix hsi ha
    obtain ⟨hb0, hb1, hb2⟩ := begin_hyps
    step with delimiter_spec s dir.lex.BEGIN hsa hb0 hb1 hb2 as ⟨r1, hr1⟩
    have hbv : nats (sv dir.lex.BEGIN) = ascii "-----BEGIN " := begin_val
    rw [hbv, hsl] at hr1
    cases hdl : delimiter line (ascii "-----BEGIN ") with
    | none =>
      rw [hdl] at hr1
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, WP.spec_ok, errOf]
      exact ⟨ht1, hinv1, hle1⟩
    | some label =>
      rw [hdl] at hr1
      obtain ⟨v1, rfl, hv1, hv1i⟩ := hr1
      simp only [bind_tc_ok]
      obtain ⟨hq1, hqb1, hqe1⟩ := hinv1
      have ha1 : asciiBounded (nats (sv l1.text)) := by rw [ht1]; exact ha
      step with data_end_spec l1.text ha1 l1.position l1.line_end hq1 hqb1 hqe1 as ⟨o1, ho1⟩
      have hdrop1 : (sv l1.text).drop l1.position.val = (sv l.text).drop (l.position.val + n) := by
        rw [ht1, hp1]
      rw [hdrop1] at ho1
      cases hdm : dataLen true (nats ((sv l.text).drop (l.position.val + n))) with
      | none =>
        rw [hdm] at ho1
        subst ho1
        simp only [WP.spec_ok, errOf]
        exact ⟨ht1, ⟨hq1, hqb1, hqe1⟩, hle1, trivial⟩
      | some m =>
        rw [hdm] at ho1
        obtain ⟨d, rfl, hdv, hdle, hdb⟩ := ho1
        simp only []
        step with seek_spec l1 d hdle hdb as ⟨l2, ht2, hpos2, hinv2⟩
        have hr : rangeOk l2.text l1.position.val d.val = true := by
          rw [ht2]
          simp only [rangeOk, hqb1, hdb, Bool.and_true, decide_eq_true_eq]
          omega
        simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hr, if_true,
          core.option.Option.unwrap_or, lift, bind_tc_ok]
        have ha2 : asciiBounded (nats (sv l2.text)) := by rw [ht2]; exact ha1
        step with take_line_spec l2 hinv2 ha2 as ⟨o3, l3, ht3, hinv3, hle3, hm3⟩
        have hdrop2 : (sv l2.text).drop l2.position.val =
            (sv l.text).drop (l.position.val + n + m) := by
          rw [ht2, ht1, hpos2, hdv, hp1]
        rw [hdrop2] at hm3
        have hpos3 : l.position.val ≤ l3.position.val := by
          rw [hpos2] at hle3; omega
        have ht3' : l3.text = l.text := by rw [ht3, ht2, ht1]
        cases hpk2 : peekLine (nats ((sv l.text).drop (l.position.val + n + m))) with
        | none =>
          rw [hpk2] at hm3
          obtain ⟨rfl, rfl⟩ := hm3
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, WP.spec_ok, errOf]
          exact ⟨by rw [ht2, ht1], hinv2, by rw [hpos2]; omega⟩
        | some ek =>
          obtain ⟨endLine, k⟩ := ek
          rw [hpk2] at hm3
          obtain ⟨⟨s2, rfl, hs2l, hs2i⟩, hp3⟩ := hm3
          simp only [core.option.Option.ok_or, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          have hsa2 : asciiBounded (nats (sv s2)) := asciiBounded_infix hs2i ha2
          obtain ⟨he0, he1, he2⟩ := end_hyps
          step with delimiter_spec s2 dir.lex.END hsa2 he0 he1 he2 as ⟨r3, hr3⟩
          have hev : nats (sv dir.lex.END) = ascii "-----END " := end_val
          rw [hev, hs2l] at hr3
          cases hdl2 : delimiter endLine (ascii "-----END ") with
          | none =>
            rw [hdl2] at hr3
            subst hr3
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, WP.spec_ok, errOf]
            exact ⟨ht3', hinv3, hpos3⟩
          | some endLabel =>
            rw [hdl2] at hr3
            obtain ⟨v3, rfl, hv3, hv3i⟩ := hr3
            simp only [bind_tc_ok, str_ne_eq]
            have hiff : (sv v3 = sv v1) ↔ endLabel = label := by
              rw [← hv3, ← hv1]; exact nats_inj'.symm
            by_cases hel : endLabel = label
            · have hvv : sv v3 = sv v1 := hiff.mpr hel
              rw [if_pos hel]
              rw [bind_ok]; dsimp only; rw [bind_ok, if_neg (by simp [hvv]), WP.spec_ok]
              refine ⟨ht3', hinv3, hpos3, _, rfl, hv1, ?_, hv1i.trans hsi, ?_, ?_⟩
              · show nats (strRange l2.text l1.position.val d.val).val = _
                rw [strRange_val, ht2, ht1, hp1, hdv, nats, nats, List.map_take]
                congr 2
                · omega
              · show (strRange l2.text l1.position.val d.val).val <:+: sv l.text
                rw [← ht1, ← ht2]; exact strRange_infix _ _ _
              · rw [hp3, hpos2, hdv, hp1]
            · have hvv : ¬ sv v3 = sv v1 := fun h => hel (hiff.mp h)
              rw [if_neg hel]
              rw [bind_ok]; dsimp only; rw [bind_ok, if_pos (by simp [hvv]), WP.spec_ok]
              exact ⟨ht3', hinv3, hpos3, rfl⟩

/-! `str::from_utf8`'s `Ok` meets `asciiBounded`. -/

/-- A continuation octet. -/
private def cont (y : Nat) : Prop := 0x80 ≤ y ∧ y < 0xC0

/-- The octets of one UTF-8 character: one ASCII octet, or a lead octet from 0xC0 and octets
from 0x80. -/
private def Blk (e : List Nat) : Prop :=
  (∃ n, e = [n] ∧ n < 0x80) ∨ (∃ a rest, e = a :: rest ∧ 0xC0 ≤ a ∧ ∀ x ∈ rest, 0x80 ≤ x)

private theorem or_ge (x : UInt8) (k : UInt8) : k.toNat ≤ (x ||| k).toNat := by
  rw [UInt8.toNat_or]; exact Nat.right_le_or

private theorem blk_char (c : Char) : Blk ((String.utf8EncodeChar c).map UInt8.toNat) := by
  rcases c.utf8Size_eq with hc | hc | hc | hc
  · left
    refine ⟨_, by rw [String.utf8EncodeChar_eq_singleton hc]; rfl, ?_⟩
    have h1 := Char.utf8Size_eq_one_iff.mp hc
    have : c.val.toNat ≤ 127 := by simpa [UInt32.le_iff_toNat_le] using h1
    simp only [UInt32.toNat_toUInt8]
    omega
  · right
    rw [String.utf8EncodeChar_eq_cons_cons hc]
    refine ⟨_, _, rfl, or_ge _ 0xc0, ?_⟩
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact or_ge _ 0x80
  · right
    rw [String.utf8EncodeChar_eq_cons_cons_cons hc]
    refine ⟨_, _, rfl, le_trans (by decide) (or_ge _ 0xe0), ?_⟩
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact or_ge _ 0x80
  · right
    rw [String.utf8EncodeChar_eq_cons_cons_cons_cons hc]
    refine ⟨_, _, rfl, le_trans (by decide) (or_ge _ 0xf0), ?_⟩
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact or_ge _ 0x80

/-- No continuation octet follows an ASCII octet, and the first octet is no continuation. -/
private def Good (L : List Nat) : Prop :=
  (∀ i x y, L[i]? = some x → L[i + 1]? = some y → x < 0x80 → ¬ cont y) ∧
  (∀ y, L[0]? = some y → ¬ cont y)

private theorem good_nil : Good [] := ⟨by simp, by simp⟩

private theorem good_append (e L : List Nat) (he : Blk e) (hL : Good L) : Good (e ++ L) := by
  obtain ⟨hS, hH⟩ := hL
  rcases he with ⟨n, rfl, hn⟩ | ⟨a, rest, rfl, ha, hr⟩
  · refine ⟨?_, ?_⟩
    · intro i x y hx hy hlt
      cases i with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hy
        exact hH y hy
      | succ j =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hx hy
        exact hS j x y hx hy hlt
    · intro y hy
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy; unfold cont; omega
  · refine ⟨?_, ?_⟩
    · intro i x y hx hy hlt
      by_cases hi : i + 1 < (a :: rest).length
      · exfalso
        rw [List.getElem?_append_left (by omega)] at hx
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          omega
        | succ j =>
          simp only [List.getElem?_cons_succ] at hx
          have := hr x (List.mem_of_getElem? hx)
          omega
      · by_cases hi2 : i + 1 = (a :: rest).length
        · rw [List.getElem?_append_right (by omega), hi2, Nat.sub_self] at hy
          exact hH y hy
        · rw [List.getElem?_append_right (by omega)] at hx hy
          have : i + 1 - (a :: rest).length = i - (a :: rest).length + 1 := by omega
          rw [this] at hy
          exact hS _ x y hx hy hlt
    · intro y hy
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy; unfold cont; omega

private theorem good_flat (m : List Char) :
    Good (m.flatMap fun c => (String.utf8EncodeChar c).map UInt8.toNat) := by
  induction m with
  | nil => exact good_nil
  | cons c m ih =>
    rw [List.flatMap_cons]
    exact good_append _ _ (blk_char c) ih

private theorem asciiBounded_of_good (L : List Nat) (h : Good L) : asciiBounded L := by
  intro i hi hx
  have h1 : L[i]? = some L[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : L[i + 1]? = some L[i + 1]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  exact h.1 i _ _ h1 h2 hx

/-- A `str` whose octets are UTF-8 meets `asciiBounded`. -/
theorem asciiBounded_of_valid (t : Str) (h : (strBytes t).IsValidUTF8) :
    asciiBounded (nats (sv t)) := by
  obtain ⟨m, hm⟩ := h
  have hl : (sv t).map (fun b => UInt8.ofBitVec b.bv) = m.flatMap String.utf8EncodeChar := by
    have := congrArg (fun b : ByteArray => b.data.toList) hm
    simpa [strBytes, sv, List.utf8Encode] using this
  have hn : nats (sv t) = m.flatMap fun c => (String.utf8EncodeChar c).map UInt8.toNat := by
    have := congrArg (List.map UInt8.toNat) hl
    rw [List.map_map, List.map_flatMap] at this
    rw [← this]
    simp [nats, Function.comp_def]
  rw [hn]
  exact asciiBounded_of_good _ (good_flat m)

/-- `str::from_utf8`'s `Ok` meets `asciiBounded`. -/
theorem asciiBounded_of_from_utf8 (s : Slice Std.U8) (t : Str)
    (h : core.str.converts.from_utf8 s = ok (.Ok t)) : asciiBounded (nats (sv t)) := by
  unfold core.str.converts.from_utf8 at h
  split at h
  · rename_i hv
    simp only [ok.injEq] at h
    cases h
    exact asciiBounded_of_valid _ hv
  · simp at h

end AnonRpcTor.Proofs.Lexer
