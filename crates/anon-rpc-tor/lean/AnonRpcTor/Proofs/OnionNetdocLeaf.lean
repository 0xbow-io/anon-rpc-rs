/-
The octet scans of `src/onion/rules.rs` against `Spec.OnionNetdoc`: the separator scans
(`separators_end`, `separator_from`), keywords and tags (`keyword_ok`, `tag_ok`), object data
(`object_data_ok`) and prefixes (`starts_with`), and `Items::new`'s refusals of the whole text
(`items_new_spec` against `textRefusal`).
-/
import AnonRpcTor.Proofs.LexerOps
import AnonRpcTor.Spec.OnionNetdoc

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Proofs.Lexer (sv nats_drop)
open AnonRpcTor.Proofs (slice_get_usize)

set_option linter.unusedSimpArgs false

/-- The model's refusals as the reader's errors. -/
def refusalOf : Refusal → onion.rules.NetdocError
  | .byteOrderMark => .ByteOrderMark
  | .nul => .Nul
  | .truncatedLine => .TruncatedLine
  | .emptyLine => .EmptyLine
  | .badKeyword => .BadKeyword
  | .badObjectBeginTag => .BadObjectBeginTag
  | .badObject => .BadObject
  | .badObjectBase64 => .BadObjectBase64

theorem byte_at_eq (bytes : Slice Std.U8) (i : Std.Usize) :
    onion.rules.byte_at bytes i = ok (bytes.val[i.val]?.getD 0#u8) := by
  unfold onion.rules.byte_at
  simp only [slice_get_usize, bind_ok, core.option.OptionShared0T.copied]
  cases bytes.val[i.val]? <;> rfl

theorem byte_at_lt (bytes : Slice Std.U8) (i : Std.Usize) (h : i.val < bytes.val.length) :
    onion.rules.byte_at bytes i = ok (bytes.val[i.val]'h) := by
  rw [byte_at_eq, List.getElem?_eq_getElem h]; rfl

theorem is_separator_eq (b : Std.U8) (tab : Bool) :
    onion.rules.is_separator b tab = ok (isSep tab b.val) := by
  unfold onion.rules.is_separator isSep
  by_cases h32 : b = 32#u8
  · subst h32; simp
  · have : b.val ≠ 32 := fun h => h32 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [if_neg h32]
    cases tab
    · simp [this]
    · simp only [if_true, Bool.true_and]
      have e : (b = 9#u8) ↔ b.val = 9 :=
        ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
      by_cases h9 : b.val = 9
      · have : b = 9#u8 := e.mpr h9
        subst this; simp
      · have : ¬ b = 9#u8 := fun h => h9 (e.mp h)
        simp [this, h9, *]

theorem takeWhile_drop_cons {P : Nat → Bool} (l : List Nat) (i : Nat) (h : i < l.length)
    (hp : P l[i] = true) :
    ((l.drop i).takeWhile P).length = ((l.drop (i + 1)).takeWhile P).length + 1 := by
  rw [List.drop_eq_getElem_cons h, List.takeWhile_cons, if_pos hp, List.length_cons]

theorem takeWhile_drop_stop {P : Nat → Bool} (l : List Nat) (i : Nat) (h : i < l.length)
    (hp : P l[i] = false) : ((l.drop i).takeWhile P).length = 0 := by
  rw [List.drop_eq_getElem_cons h, List.takeWhile_cons]; simp [hp]

theorem takeWhile_drop_end {P : Nat → Bool} (l : List Nat) (i : Nat) (h : l.length ≤ i) :
    ((l.drop i).takeWhile P).length = 0 := by
  rw [List.drop_eq_nil_of_le h]; rfl

/-- A scan from `at` while the octets satisfy `P` ends at `at` plus the run's length. -/
theorem scan_inv (P : Nat → Bool) (l : List Nat) (a b : Nat) (hab : a ≤ b)
    (hrun : ∀ j, a ≤ j → j < b → ∀ hj : j < l.length, P l[j] = true) (hb : b ≤ l.length) :
    a + ((l.drop a).takeWhile P).length = b + ((l.drop b).takeWhile P).length := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [ih (fun j h1 h2 hj => hrun j h1 (by omega) hj) (by omega),
      takeWhile_drop_cons l b (by omega) (hrun b hab (by omega) (by omega))]
    omega

theorem nats_getElem (l : List Std.U8) (i : Nat) (h : i < l.length) :
    (nats l)[i]'(by simp [nats]; exact h) = (l[i]'h).val := by
  simp [nats]

/-- `separators_end`: the end of the separators from `from`. -/
@[step] theorem separators_end_spec (bytes : Slice Std.U8) (fr : Std.Usize) (tab : Bool)
    (h : fr.val ≤ bytes.val.length) :
    onion.rules.separators_end bytes fr tab ⦃ r =>
      r.val = sepsEnd (nats bytes.val) fr.val tab ∧ r.val ≤ bytes.val.length ⦄ := by
  unfold onion.rules.separators_end onion.rules.separators_end_loop
  have hl : (nats bytes.val).length = bytes.val.length := by simp [nats]
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.val.length - s.val)
    (fun s => fr.val ≤ s.val ∧ s.val ≤ bytes.val.length ∧
      sepsEnd (nats bytes.val) fr.val tab = s.val + (((nats bytes.val).drop s.val).takeWhile (isSep tab)).length)
  · rintro a ⟨h1, h2, h3⟩
    unfold onion.rules.separators_end_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < bytes.val.length := by simpa using hlt
      rw [byte_at_lt bytes a hlt', bind_ok, is_separator_eq, bind_ok]
      split
      · rename_i hs
        step as ⟨a1, ha1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [h3, takeWhile_drop_cons (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; exact hs), ha1]
        omega
      · rename_i hs
        rw [WP.spec_ok]
        refine ⟨?_, h2⟩
        rw [h3, takeWhile_drop_stop (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; simpa using hs)]
        rfl
    · rename_i hge
      have hge' : bytes.val.length ≤ a.val := by simp at hge; omega
      rw [WP.spec_ok]
      refine ⟨?_, h2⟩
      rw [h3, takeWhile_drop_end (nats bytes.val) a.val (by omega)]; rfl
  · exact ⟨le_refl _, h, rfl⟩

/-- `separator_from`: the first separator from `from`, or the end. -/
@[step] theorem separator_from_spec (bytes : Slice Std.U8) (fr : Std.Usize) (tab : Bool)
    (h : fr.val ≤ bytes.val.length) :
    onion.rules.separator_from bytes fr tab ⦃ r =>
      r.val = sepFrom (nats bytes.val) fr.val tab ∧ r.val ≤ bytes.val.length ⦄ := by
  unfold onion.rules.separator_from onion.rules.separator_from_loop
  have hl : (nats bytes.val).length = bytes.val.length := by simp [nats]
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.val.length - s.val)
    (fun s => fr.val ≤ s.val ∧ s.val ≤ bytes.val.length ∧
      sepFrom (nats bytes.val) fr.val tab =
        s.val + (((nats bytes.val).drop s.val).takeWhile (fun b => !isSep tab b)).length)
  · rintro a ⟨h1, h2, h3⟩
    unfold onion.rules.separator_from_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < bytes.val.length := by simpa using hlt
      rw [byte_at_lt bytes a hlt', bind_ok, is_separator_eq, bind_ok]
      split
      · rename_i hs
        rw [WP.spec_ok]
        refine ⟨?_, h2⟩
        rw [h3, takeWhile_drop_stop (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; simpa using hs)]
        rfl
      · rename_i hs
        step as ⟨a1, ha1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [h3, takeWhile_drop_cons (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; simpa using hs), ha1]
        omega
    · rename_i hge
      have hge' : bytes.val.length ≤ a.val := by simp at hge; omega
      rw [WP.spec_ok]
      refine ⟨?_, h2⟩
      rw [h3, takeWhile_drop_end (nats bytes.val) a.val (by omega)]; rfl
  · exact ⟨le_refl _, h, rfl⟩

/-- The body of a scan that moves past the octets `f` accepts. -/
def scanBody (bytes : Slice Std.U8) (f : Std.U8 → Result Bool) (a : Std.Usize) :
    Result (ControlFlow Std.Usize Std.Usize) := do
  let i := Slice.len bytes
  if a < i then
    let i1 ← onion.rules.byte_at bytes a
    let b ← f i1
    if b then
      let a1 ← a + 1#usize
      ok (ControlFlow.cont a1)
    else ok (ControlFlow.done a)
  else ok (ControlFlow.done a)

theorem scan_spec (bytes : Slice Std.U8) (f : Std.U8 → Result Bool) (P : Nat → Bool)
    (hf : ∀ b, f b = ok (P b.val)) (fr : Std.Usize) (h : fr.val ≤ bytes.val.length) :
    loop (scanBody bytes f) fr ⦃ r =>
      r.val = fr.val + (((nats bytes.val).drop fr.val).takeWhile P).length ∧
        r.val ≤ bytes.val.length ⦄ := by
  have hl : (nats bytes.val).length = bytes.val.length := by simp [nats]
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.val.length - s.val)
    (fun s => fr.val ≤ s.val ∧ s.val ≤ bytes.val.length ∧
      fr.val + (((nats bytes.val).drop fr.val).takeWhile P).length =
        s.val + (((nats bytes.val).drop s.val).takeWhile P).length)
  · rintro a ⟨h1, h2, h3⟩
    unfold scanBody
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < bytes.val.length := by simpa using hlt
      rw [byte_at_lt bytes a hlt', bind_ok, hf, bind_ok]
      split
      · rename_i hs
        step as ⟨a1, ha1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [h3, takeWhile_drop_cons (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; exact hs), ha1]
        omega
      · rename_i hs
        rw [WP.spec_ok]
        refine ⟨?_, h2⟩
        rw [h3, takeWhile_drop_stop (nats bytes.val) a.val (by omega)
          (by rw [nats_getElem _ _ hlt']; simpa using hs)]
        rfl
    · rename_i hge
      have hge' : bytes.val.length ≤ a.val := by simp at hge; omega
      rw [WP.spec_ok]
      refine ⟨?_, h2⟩
      rw [h3, takeWhile_drop_end (nats bytes.val) a.val (by omega)]; rfl
  · exact ⟨le_refl _, h, rfl⟩

theorem takeWhile_length_iff {P : Nat → Bool} (l : List Nat) :
    (l.takeWhile P).length = l.length ↔ l.all P = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : P x
    · simp [List.takeWhile_cons, hx]
    · simp [List.takeWhile_cons, hx, ih]

theorem alnum_eq (b : Std.U8) :
    core.num.U8.is_ascii_alphanumeric b = ok (Spec.Dir.isAlnum b.val) := by
  simp only [core.num.U8.is_ascii_alphanumeric, Spec.Dir.isAlnum]
  congr 1
  by_cases h : (48 ≤ b.val ∧ b.val ≤ 57 ∨ 65 ≤ b.val ∧ b.val ≤ 90 ∨ 97 ≤ b.val ∧ b.val ≤ 122)
  · rw [decide_eq_true h]; symm
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [decide_eq_false h]; symm
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem lit45 (b : Std.U8) : b = 45#u8 ↔ b.val = 45 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem lit64 (b : Std.U8) : b = 64#u8 ↔ b.val = 64 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem keyword_byte_ok_eq (b : Std.U8) :
    onion.rules.keyword_byte_ok b = ok (keywordByte b.val) := by
  unfold onion.rules.keyword_byte_ok keywordByte
  rw [alnum_eq, bind_ok]
  cases Spec.Dir.isAlnum b.val
  · simp only [Bool.false_eq_true, if_false, Bool.false_or]
    by_cases h : b.val = 45
    · simp [h, (lit45 b).mpr h]
    · have : ¬ b = 45#u8 := fun e => h ((lit45 b).mp e)
      simp [h, this]
  · rfl

theorem opt_eq (a b : Option Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEqU8]

theorem opt_ne (a b : Option Std.U8) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) a b =
      ok (decide ¬ (a = b)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption, opt_eq, bind_tc_ok]
  by_cases h : a = b <;> simp [h]

theorem keyword_ok_loop_eq (kw : Slice Std.U8) (a : Std.Usize) :
    onion.rules.keyword_ok_loop kw a = loop (scanBody kw onion.rules.keyword_byte_ok) a := rfl

/-- `keyword_ok`: a Keyword, with a leading `@` when annotations are allowed. -/
@[step] theorem keyword_ok_spec (kw : Slice Std.U8) (ann : Bool) :
    onion.rules.keyword_ok kw ann ⦃ b => b = keywordOk (nats kw.val) ann ⦄ := by
  unfold onion.rules.keyword_ok
  have hb : (if ann = true then (do
      let o ← core.slice.Slice.first kw
      let o1 ← core.option.OptionShared0T.copied core.marker.CopyU8 o
      core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 o1 (some 64#u8))
      else ok false) = ok (ann && decide (kw.val.head? = some 64#u8)) := by
    cases ann <;> simp [core.slice.Slice.first, core.option.OptionShared0T.copied, opt_eq]
  rw [hb, bind_ok]
  simp only [lift, core.convert.num.FromUsizeBool.from, bind_tc_ok]
  have hhead : (nats kw.val).head? = kw.val.head?.map (·.val) := by
    cases kw.val <;> rfl
  have hbb : (ann && decide (kw.val.head? = some 64#u8)) =
      (ann && (nats kw.val).head? == some 64) := by
    rw [hhead]
    cases hk : kw.val.head? with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq, lit64]
      by_cases h : x.val = 64 <;> simp [h]
  generalize hB : (ann && decide (kw.val.head? = some 64#u8)) = B at hbb ⊢
  have hne : B = true → kw.val ≠ [] := by
    intro hB1 hnil
    rw [← hB, hnil] at hB1; simp at hB1
  have hbare : (if B = true then 1#usize else 0#usize).val = if B then 1 else 0 := by
    cases B <;> rfl
  have hle : (if B = true then 1#usize else 0#usize).val ≤ kw.val.length := by
    rw [hbare]; cases B
    · simp
    · have := hne rfl
      simp only [if_true]
      exact List.length_pos_iff.mpr this
  rw [bind_ok, keyword_ok_loop_eq]
  apply WP.spec_bind (scan_spec kw _ keywordByte keyword_byte_ok_eq _ hle)
  rintro r ⟨hat, hatl⟩
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  have hnl : (nats kw.val).length = kw.val.length := by simp [nats]
  unfold keywordOk
  rw [← hbb]
  by_cases h0 : kw.val.length = 0
  · rw [if_pos (by simp [h0]), WP.spec_ok]
    have : nats kw.val = [] := by rw [← List.length_eq_zero_iff, hnl, h0]
    simp [this]
  · rw [if_neg (by simp [h0])]
    simp only [slice_get_usize, bind_ok, core.option.OptionShared0T.copied, opt_ne]
    have hknil : nats kw.val ≠ [] := by
      intro e; apply h0; rw [← hnl, e]; rfl
    have hget : (kw.val[(if B = true then 1#usize else 0#usize).val]? = some 45#u8) ↔
        (nats kw.val)[if B then 1 else 0]? = some 45 := by
      rw [hbare]
      simp only [nats, List.getElem?_map]
      cases kw.val[if B = true then 1 else 0]? with
      | none => simp
      | some x => simp only [Option.some.injEq, Option.map_some, lit45]
    by_cases h45 : kw.val[(if B = true then 1#usize else 0#usize).val]? = some 45#u8
    · rw [if_neg (by simp [h45]), WP.spec_ok]
      have := hget.mp h45
      simp [hknil, this]
    · rw [if_pos (by simp [h45]), WP.spec_ok]
      have h45' : ¬ (nats kw.val)[if B then 1 else 0]? = some 45 := fun e => h45 (hget.mpr e)
      simp only [hknil, h45', ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        bne_iff_ne, decide_eq_true_eq]
      have hlen : (Slice.len kw).val = kw.val.length := by simp
      have e1 : (r = Slice.len kw) ↔ r.val = kw.val.length := by
        rw [← hlen]; exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      have hall := @takeWhile_length_iff keywordByte ((nats kw.val).drop (if B then 1 else 0))
      simp only [List.length_drop, hnl] at hall
      rw [hbare] at hat hle
      by_cases hr : r.val = kw.val.length
      · rw [decide_eq_true (e1.mpr hr)]
        have : (List.drop (if B then 1 else 0) (nats kw.val)).all keywordByte = true :=
          hall.mp (by omega)
        rw [this, Bool.and_true, bne_iff_ne.mpr h45']
      · rw [decide_eq_false (fun h => hr (e1.mp h))]
        have : ¬ (List.drop (if B then 1 else 0) (nats kw.val)).all keywordByte = true :=
          fun h => by have := hall.mpr h; omega
        rw [Bool.eq_false_iff.mpr this, Bool.and_false]

theorem slice_range_get {T : Type} (s : Slice T) (a b : Std.Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.val.length) :
    ∃ s' : Slice T, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice T) s
      { start := a, «end» := b } = ok (some s') ∧ s'.val = (s.val.drop a.val).take (b.val - a.val) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [if_pos ⟨by scalar_tac, by simpa using h2⟩]
  exact ⟨_, rfl, by simp [List.slice]⟩

theorem take_takeWhile_length {P : Nat → Bool} (l : List Nat) :
    l.take (l.takeWhile P).length = l.takeWhile P := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : P x
    · simp [List.takeWhile_cons, hx]
    · simp [List.takeWhile_cons, hx, ih]

theorem not_sep_false : (fun b => !isSep false b) = (· != 32) := by
  funext b; simp only [isSep, Bool.false_and, Bool.or_false, bne]

theorem tagOk_unfold (t : List Nat) :
    tagOk t = (keywordOk (t.takeWhile (· != 32)) false &&
      (if (t.takeWhile (· != 32)).length < t.length then
        tagOk (t.drop ((t.takeWhile (· != 32)).length + 1)) else true)) := by
  rw [tagOk]; simp

/-- `tag_ok`: space-separated Keywords. -/
@[step] theorem tag_ok_spec (t : Slice Std.U8) :
    onion.rules.tag_ok t ⦃ b => b = tagOk (nats t.val) ⦄ := by
  unfold onion.rules.tag_ok onion.rules.tag_ok_loop
  have hnl : (nats t.val).length = t.val.length := by simp [nats]
  apply loop.spec_decr_nat (fun (s : Std.Usize × Bool) => t.val.length + 1 - s.1.val)
    (fun s => s.1.val ≤ t.val.length ∧
      tagOk (nats t.val) = (s.2 && tagOk ((nats t.val).drop s.1.val)))
  · rintro ⟨st, ok1⟩ ⟨h1, h2⟩
    unfold onion.rules.tag_ok_loop.body
    step with separator_from_spec t st false h1 as ⟨e, he, hel⟩
    unfold sepFrom at he
    rw [not_sep_false] at he
    have hw : ((nats t.val).drop st.val).take (e.val - st.val) =
        ((nats t.val).drop st.val).takeWhile (· != 32) := by
      rw [he, Nat.add_sub_cancel_left, take_takeWhile_length]
    have hkw : (if ok1 = true then (do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t
          { start := st, «end» := e }
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let s1 ← lift (core.option.Option.unwrap_or o s)
        onion.rules.keyword_ok s1 false) else ok false) ⦃ b =>
          b = (ok1 && keywordOk (((nats t.val).drop st.val).takeWhile (· != 32)) false) ⦄ := by
      cases ok1
      · simp [WP.spec_ok]
      · obtain ⟨s', hs', hsv⟩ := slice_range_get t st e (by omega) hel
        simp only [if_true, hs', bind_ok, lift, core.option.Option.unwrap_or, bind_tc_ok,
          Bool.true_and]
        apply WP.spec_mono (keyword_ok_spec s' false)
        intro b hb
        rw [hb, hsv, ← hw, nats, nats, List.map_take, List.map_drop]
    apply WP.spec_bind hkw
    intro ok2 hok2
    rw [h2, tagOk_unfold ((nats t.val).drop st.val)]
    have hlenw : (((nats t.val).drop st.val).takeWhile (· != 32)).length = e.val - st.val := by
      omega
    split
    · rename_i hge
      have hge' : t.val.length ≤ e.val := by simp at hge; omega
      rw [WP.spec_ok, hok2, hlenw]
      rw [if_neg (by simp [List.length_drop, hnl]; omega)]
      cases ok1 <;> simp
    · rename_i hlt
      have hlt' : e.val < t.val.length := by simp at hlt; omega
      step as ⟨st1, hst1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hok2, hlenw, if_pos (by simp [List.length_drop, hnl]; omega), List.drop_drop, hst1]
      have : st.val + (e.val - st.val + 1) = e.val + 1 := by omega
      rw [this, Bool.and_assoc]
  · exact ⟨by simp, by simp⟩

theorem u8_ne (x y : Std.U8) : core.cmp.PartialEqU8.ne x y = ok (decide (x ≠ y)) := by
  simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne]

theorem u8_eq (x y : Std.U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by
  simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.eq]

theorem array_u8_eq {N : Std.Usize} (a b : Std.Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have h := AnonRpcTor.Proofs.Lexer.slice_u8_eq (Slice.from a.val (by scalar_tac)) (Slice.from b.val (by scalar_tac))
  unfold core.slice.cmp.PartialEqSlice.eq at h
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp)]
  rw [if_pos (by simp [Slice.length, Slice.from_val])] at h
  simp only [Slice.from_val] at h
  refine h.trans ?_
  congr 1
  exact decide_eq_decide.mpr ⟨fun e => by simpa [Slice.from_val] using congrArg Slice.val e,
    fun e => by
      have key : ∀ (l1 l2 : List Std.U8) h1 h2, l1 = l2 → Slice.from l1 h1 = Slice.from l2 h2 := by
        intros; subst_vars; rfl
      exact key _ _ _ _ e⟩

/-- `starts_with`: whether the octets start with the prefix. -/
@[step] theorem starts_with_spec {N : Std.Usize} (bytes : Slice Std.U8) (pre : Std.Array Std.U8 N) :
    onion.rules.starts_with bytes pre ⦃ b => b = (nats pre.val).isPrefixOf (nats bytes.val) ⦄ := by
  unfold onion.rules.starts_with core.slice.Slice.split_first_chunk
  have hpl : pre.val.length = N.val := by simp
  split
  · rename_i hN
    simp only [bind_ok, array_u8_eq]
    refine (WP.spec_ok _).mpr ?_
    rw [AnonRpcTor.Proofs.Lexer.isPrefixOf_nats, hpl]
    simp [Array.make]
  · rename_i hN
    simp only [bind_ok, WP.spec_ok]
    rw [AnonRpcTor.Proofs.Lexer.isPrefixOf_nats, hpl]
    symm; rw [decide_eq_false_iff_not]
    intro h
    have := congrArg List.length h
    simp [List.length_take, hpl] at this
    simp [Slice.length] at hN; omega

theorem exists_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ a, x = ok a ∧ P a := by
  cases hx : x with
  | ret v => rw [hx] at h; exact ⟨v, rfl, (WP.spec_ok _).mp h⟩
  | vis e k => rw [hx] at h; simp [WP.spec_vis] at h
  | div => rw [hx] at h; simp [WP.spec_div] at h

/-- The `OBJECT_BYTES` table: `objectByte` of every octet. -/
theorem object_bytes_spec :
    onion.rules.object_bytes ⦃ t => ∀ i (h : i < 256), t.val[i]! = objectByte i ⦄ := by
  unfold onion.rules.object_bytes onion.rules.object_bytes_loop
  apply loop.spec_decr_nat
    (fun (s : Std.Array Bool 256#usize × Std.U8) => 256 - s.2.val)
    (fun s => s.2.val ≤ 255 ∧ ∀ i (h : i < 256), s.1.val[i]! = if i < s.2.val then objectByte i else false)
  · rintro ⟨tb, by1⟩ ⟨h1, h2⟩
    simp only [] at h1 h2
    unfold onion.rules.object_bytes_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : by1.val < 255 := by
        have : by1.val < core.num.U8.MAX.val := hlt
        simp [U8.rMax] at this; omega
      rw [alnum_eq, bind_ok]
      refine WP.spec_bind (Pₘ := fun b1 => b1 = objectByte by1.val) ?_ ?_
      · unfold objectByte
        cases Spec.Dir.isAlnum by1.val
        · simp only [Bool.false_eq_true, if_false, Bool.false_or]
          split
          · rw [WP.spec_ok]; rfl
          · rw [WP.spec_ok]; rfl
          · rw [WP.spec_ok]; rfl
          · rw [WP.spec_ok]; rfl
          · rename_i h1 h2 h3 h4
            have n43 : by1.val ≠ 43 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            have n47 : by1.val ≠ 47 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            have n61 : by1.val ≠ 61 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            have n10 : by1.val ≠ 10 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            rw [WP.spec_ok]; simp [n43, n47, n61, n10]
        · simp [WP.spec_ok]
      rintro b1 rfl
      simp only [lift, bind_tc_ok]
      have hc : (UScalar.cast .Usize by1).val = by1.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
        apply Nat.mod_eq_of_lt
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have hlen : (UScalar.cast .Usize by1).val < tb.length := by rw [hc]; simp; omega
      step with Array.update_spec tb (UScalar.cast .Usize by1) (objectByte by1.val) hlen as ⟨a, ha⟩
      step as ⟨by2, hby2⟩
      refine ⟨by omega, ?_, by omega⟩
      intro i hi
      rw [ha, hby2]
      simp only [Std.Array.set_val_eq, hc]
      by_cases hie : i = by1.val
      · subst hie
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simp; omega)]
        simp
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun h => hie h.symm),
          ← List.getElem!_eq_getElem?_getD, h2 i hi]
        by_cases hl : i < by1.val
        · rw [if_pos hl, if_pos (by omega)]
        · rw [if_neg hl, if_neg (by omega)]
    · rename_i hge
      have h255 : by1.val = 255 := by
        have : ¬ by1.val < core.num.U8.MAX.val := hge
        simp [U8.rMax] at this; omega
      rw [WP.spec_ok]
      intro i hi
      rw [h2 i hi]
      by_cases hl : i < 255
      · rw [if_pos (by omega)]
      · have : i = 255 := by omega
        subst this; rw [if_neg (by omega)]; rfl
  · refine ⟨by simp, fun i hi => ?_⟩
    simp only [Std.Array.repeat_val]
    rw [if_neg (by simp)]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem object_byte_ok_eq (b : Std.U8) :
    onion.rules.object_byte_ok b = ok (objectByte b.val) := by
  obtain ⟨t, ht, htv⟩ := exists_of_spec object_bytes_spec
  unfold onion.rules.object_byte_ok
  rw [show onion.rules.OBJECT_BYTES = onion.rules.object_bytes by unfold onion.rules.OBJECT_BYTES; rfl,
    ht, bind_ok]
  simp only [lift, bind_tc_ok, slice_get_usize, core.option.OptionShared0T.copied, bind_ok]
  have hc : (core.convert.num.FromUsizeU8.from b).val = b.val := by
    show (BitVec.setWidth System.Platform.numBits b.bv).toNat = b.bv.toNat
    rw [BitVec.toNat_setWidth]; apply Nat.mod_eq_of_lt
    have : b.bv.toNat < 2^8 := b.bv.isLt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have hlt : b.val < 256 := b.hBounds
  rw [hc]
  have : (Std.Array.to_slice t).val = t.val := by simp
  rw [this]
  have hl : t.val.length = 256 := by simp
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [core.option.Option.unwrap_or]
  congr 1
  rw [← htv b.val hlt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem object_data_ok_loop_eq (d : Slice Std.U8) (a : Std.Usize) :
    onion.rules.object_data_ok_loop d a = loop (scanBody d onion.rules.object_byte_ok) a := rfl

/-- `object_data_ok`: every octet is base64 or NL. -/
@[step] theorem object_data_ok_spec (d : Slice Std.U8) :
    onion.rules.object_data_ok d ⦃ b => b = (nats d.val).all objectByte ⦄ := by
  unfold onion.rules.object_data_ok
  rw [object_data_ok_loop_eq]
  apply WP.spec_bind (scan_spec d _ objectByte object_byte_ok_eq 0#usize (by simp))
  rintro r ⟨hr, _⟩
  rw [WP.spec_ok]
  have hnl : (nats d.val).length = d.val.length := by simp [nats]
  have hall := @takeWhile_length_iff objectByte (nats d.val)
  rw [hnl] at hall
  have h0 : (0#usize).val = 0 := rfl
  simp only [List.drop_zero, h0, Nat.zero_add] at hr
  have e1 : (r = Slice.len d) ↔ r.val = d.val.length := by
    have : (Slice.len d).val = d.val.length := by simp
    rw [← this]; exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  by_cases h : r.val = d.val.length
  · rw [decide_eq_true (e1.mpr h), hall.mp (by rw [← hr]; omega)]
  · rw [decide_eq_false (fun e => h (e1.mp e))]
    symm; rw [Bool.eq_false_iff]; intro hh; exact h (by rw [hr]; exact hall.mpr hh)

theorem anyM_u8 (x : Std.U8) : ∀ l : List Std.U8,
    List.anyM (core.cmp.PartialEqU8.eq x) l = ok (decide (x ∈ l))
  | [] => rfl
  | y :: ys => by
    simp only [List.anyM, u8_eq, bind_tc_ok]
    by_cases h : x = y
    · subst h; simp; rfl
    · simp [h, anyM_u8 x ys]

theorem mem_zero_nats (l : List Std.U8) : (0#u8 ∈ l) ↔ 0 ∈ nats l := by
  simp only [nats, List.mem_map]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨y, hy, hy0⟩
    have : y = 0#u8 := UScalar.eq_of_val_eq (by rw [hy0]; rfl)
    rw [← this]; exact hy

theorem bom0 : ∃ a, Std.Array.index_usize onion.rules.BYTE_ORDER_MARKS 0#usize = ok a ∧
    nats a.val = [0xEF, 0xBB, 0xBF] := by
  unfold onion.rules.BYTE_ORDER_MARKS
  exact ⟨_, rfl, by decide +kernel⟩

theorem bom1 : ∃ a, Std.Array.index_usize onion.rules.BYTE_ORDER_MARKS 1#usize = ok a ∧
    nats a.val = [0xEF, 0xBF, 0xBE] := by
  unfold onion.rules.BYTE_ORDER_MARKS
  exact ⟨_, rfl, by decide +kernel⟩

theorem as_bytes_ex (s : Str) : ∃ b : Slice Std.U8, core.str.Str.as_bytes s = ok b ∧ b.val = sv s :=
  ⟨s, by unfold core.str.Str.as_bytes; rfl, rfl⟩

/-- `Items::new`: the reader at the start of the text, or the text's refusal. -/
theorem items_new_spec (text : Str) : onion.rules.Items.new text ⦃ r =>
    match textRefusal (nats (sv text)) with
    | some e => r = .Err (refusalOf e)
    | none => ∃ it : onion.rules.Items, r = .Ok it ∧ it.failed = false ∧ it.lexer.text = text ∧
        it.lexer.position.val = 0 ∧ AnonRpcTor.Proofs.Lexer.Inv it.lexer ⦄ := by
  unfold onion.rules.Items.new
  obtain ⟨bytes, hab, hbv⟩ := as_bytes_ex text
  rw [hab, bind_ok]
  unfold textRefusal
  rw [← hbv]
  obtain ⟨a0, ha0, ha0v⟩ := bom0
  obtain ⟨a1, ha1, ha1v⟩ := bom1
  rw [ha0, bind_ok]
  apply WP.spec_bind (starts_with_spec bytes a0)
  rintro b hb
  rw [ha0v] at hb
  subst hb
  by_cases h0 : ([0xEF, 0xBB, 0xBF] : List Nat).isPrefixOf (nats bytes.val) = true
  · rw [if_pos h0, WP.spec_ok, if_pos (by simp [h0])]; rfl
  rw [if_neg h0, ha1, bind_ok]
  apply WP.spec_bind (starts_with_spec bytes a1)
  rintro b hb
  rw [ha1v] at hb
  subst hb
  by_cases h1 : ([0xEF, 0xBF, 0xBE] : List Nat).isPrefixOf (nats bytes.val) = true
  · rw [if_pos h1, WP.spec_ok, if_pos (by simp [h1])]; rfl
  rw [if_neg h1, if_neg (by simp [h0, h1])]
  unfold core.slice.Slice.contains
  rw [anyM_u8, bind_ok]
  by_cases hz : (0#u8 ∈ bytes.val)
  · rw [if_pos (by simpa using hz), WP.spec_ok, if_pos ((mem_zero_nats _).mp hz)]; rfl
  rw [if_neg (by simpa using hz), if_neg (fun h => hz ((mem_zero_nats _).mpr h))]
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases he : bytes.val = []
  · rw [if_pos (by simp [Slice.length, he])]
    have : nats bytes.val = [] := by simp [he, nats]
    rw [if_neg (by simp [this])]
    apply WP.spec_bind (AnonRpcTor.Proofs.Lexer.new_spec text)
    rintro l ⟨ht, hp, hinv⟩
    rw [WP.spec_ok]
    exact ⟨_, rfl, rfl, ht, hp, hinv⟩
  · have hlen0 : ¬ (Slice.length bytes = 0) := by
      intro h; apply he; exact List.eq_nil_of_length_eq_zero h
    rw [if_neg (by simpa using hlen0)]
    simp only [core.slice.Slice.last, core.option.OptionShared0T.copied, opt_ne, bind_ok]
    have hlast : (nats bytes.val).getLast? = bytes.val.getLast?.map (·.val) := by
      simp [nats, List.getLast?_map]
    have hne : nats bytes.val ≠ [] := by simp [nats, he]
    by_cases h10 : bytes.val.getLast? = some 10#u8
    · rw [if_neg (by simpa using h10)]
      have : (nats bytes.val).getLast? = some 10 := by rw [hlast, h10]; rfl
      rw [if_neg (by simp [this])]
      apply WP.spec_bind (AnonRpcTor.Proofs.Lexer.new_spec text)
      rintro l ⟨ht, hp, hinv⟩
      rw [WP.spec_ok]
      exact ⟨_, rfl, rfl, ht, hp, hinv⟩
    · rw [if_pos (by simpa using h10)]
      have : (nats bytes.val).getLast? ≠ some 10 := by
        rw [hlast]; intro e
        apply h10
        cases hl : bytes.val.getLast? with
        | none => rw [hl] at e; cases e
        | some x =>
          rw [hl] at e
          simp only [Option.map_some, Option.some.injEq] at e
          have hx : x = 10#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl)
          rw [hx]
      rw [if_pos ⟨hne, this⟩, WP.spec_ok]; rfl

end AnonRpcTor.Proofs.OnionNetdoc
