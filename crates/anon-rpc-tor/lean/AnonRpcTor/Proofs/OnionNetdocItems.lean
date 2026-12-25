/-
`src/onion/rules.rs`'s item reader (`Items::object`, `Items::item`, `Items::next_item`) against
`Spec.OnionNetdoc.objectOf` and `itemAt`: on a text where no continuation octet follows an ASCII
octet (`asciiBounded`), each read returns the model's item, as spans of the text, or its refusal:
`items_object_spec`, `items_item_spec`, and `next_item_spec`, which ends at the end of the text.
-/
import AnonRpcTor.Proofs.OnionNetdocLeaf

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii peekLine objectAt dataLen delimiter asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv Inv)

set_option linter.unusedSimpArgs false

/-! The model's object bounds. -/

theorem peekLine_some (r line : List Nat) (n : Nat) (h : peekLine r = some (line, n)) :
    (line.length + 1 = n ∧ n ≤ r.length) ∨ (line = r ∧ n = r.length) := by
  unfold peekLine at h
  split at h
  · cases h
  · split at h
    · rename_i e he
      obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; simp; omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; exact ⟨rfl, rfl⟩

theorem dataLen_lt : ∀ (b : Bool) (l : List Nat) (m : Nat), dataLen b l = some m → m < l.length
  | _, [], _, h => by simp [dataLen] at h
  | true, x :: xs, m, h => by
    unfold dataLen at h
    split at h
    · cases h; simp
    · obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
      have := dataLen_lt _ xs m' hm'; simp; omega
  | false, x :: xs, m, h => by
    unfold dataLen at h
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
    have := dataLen_lt _ xs m' hm'; simp; omega

theorem delimiter_length (line st lab : List Nat) (h : delimiter line st = some lab) :
    line.length = st.length + lab.length + 5 := by
  rw [AnonRpcTor.Proofs.Lexer.delimiter_eq] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [List.length_take, List.length_drop]
    omega
  · cases h

/-- An object the model reads ends inside the text, with its data after its BeginLine. -/
theorem objectAt_bound (text : List Nat) (p : Nat) (o : AnonRpcTor.Spec.Netdoc.Object) (q : Nat)
    (h : objectAt text p = .ok (o, q)) :
    p + 11 + o.label.length + 6 + o.data.length ≤ text.length ∧ q ≤ text.length := by
  unfold objectAt at h
  split at h
  · cases h
  · rename_i bgn n hpk
    split at h
    · cases h
    · rename_i label hdl
      dsimp only at h
      split at h
      · cases h
      · rename_i m hm
        split at h
        · cases h
        · rename_i endLine k hpk2
          split at h
          · cases h
          · rename_i el hdl2
            split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb := delimiter_length _ _ _ hdl
              have h11 : (ascii "-----BEGIN ").length = 11 := by decide
              have hml := dataLen_lt _ _ _ hm
              simp only [List.length_drop] at hml
              have hk := peekLine_some _ _ _ hpk2
              simp only [List.length_drop] at hk
              have hn := peekLine_some _ _ _ hpk
              simp only [List.length_drop] at hn
              simp only [List.length_take, List.length_drop]
              rcases hn with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
              · rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;> constructor <;> omega
              · omega
            · cases h

/-! The reader's spans as the model's. -/

def spanOf (s : onion.rules.Span) : Span := ⟨s.start.val, s.end.val⟩
def objOf (o : onion.rules.Object) : Obj := ⟨spanOf o.tag, spanOf o.data⟩
def itemOf (it : onion.rules.Item) : Item := ⟨spanOf it.keyword, spanOf it.args, it.object.map objOf⟩

theorem begin_arr_val : nats onion.rules.BEGIN.val = ascii "-----BEGIN " := by
  unfold onion.rules.BEGIN; decide +kernel

theorem begin_arr_len : (Std.Array.to_slice onion.rules.BEGIN).len.val = 11 := by
  unfold onion.rules.BEGIN; decide +kernel

theorem str_len_val (s : Str) : ∃ n : Std.Usize, core.str.Str.len s = ok n ∧ n.val = (sv s).length :=
  ⟨_, rfl, by simp [Slice.len, sv]⟩

theorem tag_end_len : ∃ n : Std.Usize, core.str.Str.len onion.rules.TAG_END = ok n ∧ n.val = 5 := by
  obtain ⟨n, hn, hv⟩ := str_len_val onion.rules.TAG_END
  refine ⟨n, hn, ?_⟩
  rw [hv]; unfold sv onion.rules.TAG_END; decide +kernel

theorem nats_length (l : List Std.U8) : (nats l).length = l.length := by simp [nats]

theorem sv_strFrom (t : Str) (p : Nat) : sv (strFrom t p) = (sv t).drop p := by
  unfold sv strFrom; simp [Slice.from_val]

/-- `Items::object`: the model's object at the position, as spans, or its refusal. -/
@[step] theorem items_object_spec (self : onion.rules.Items) (h : Inv self.lexer)
    (ha : asciiBounded (nats (sv self.lexer.text))) :
    onion.rules.Items.object self ⦃ p => p.2.failed = self.failed ∧
      p.2.lexer.text = self.lexer.text ∧ Inv p.2.lexer ∧
      self.lexer.position.val ≤ p.2.lexer.position.val ∧
      match objectOf (nats (sv self.lexer.text)) self.lexer.position.val with
      | .error e => p.1 = .Err (refusalOf e)
      | .ok (o, q) => ∃ o', p.1 = .Ok o' ∧ o'.map objOf = o ∧ p.2.lexer.position.val = q ⦄ := by
  unfold onion.rules.Items.object objectOf
  step with AnonRpcTor.Proofs.Lexer.rest_spec self.lexer h as ⟨s, hs, hsi⟩
  obtain ⟨bs, hbs, hbsv⟩ := as_bytes_ex s
  rw [hbs, bind_ok]
  apply WP.spec_bind (starts_with_spec bs onion.rules.BEGIN)
  rintro b hb
  rw [begin_arr_val, hbsv, hs, sv_strFrom, AnonRpcTor.Proofs.Lexer.nats_drop] at hb
  subst hb
  by_cases hpre : (ascii "-----BEGIN ").isPrefixOf ((nats (sv self.lexer.text)).drop self.lexer.position.val) = true
  · rw [if_pos hpre, if_pos hpre, AnonRpcTor.Proofs.Lexer.position_eq, bind_ok]
    step with AnonRpcTor.Proofs.Lexer.object_spec self.lexer h ha as ⟨r, l, ht, hinv, hle, hm⟩
    cases hobj : objectAt (nats (sv self.lexer.text)) self.lexer.position.val with
    | error e =>
      rw [hobj] at hm
      subst hm
      rw [WP.spec_ok]
      exact ⟨rfl, ht, hinv, hle, rfl⟩
    | ok oq =>
      obtain ⟨o, q⟩ := oq
      rw [hobj] at hm
      obtain ⟨ob, rfl, hl, hd, hli, hdi, hq⟩ := hm
      have hbound := objectAt_bound _ _ _ _ hobj
      simp only []
      obtain ⟨lb, hlb, hlbv⟩ := as_bytes_ex ob.label
      rw [hlb, bind_ok]
      apply WP.spec_bind (tag_ok_spec lb)
      rintro tg htg
      rw [hlbv, hl] at htg
      subst htg
      by_cases htag : tagOk o.label = true
      · rw [if_pos htag, if_neg (by simp [htag])]
        obtain ⟨db, hdb, hdbv⟩ := as_bytes_ex ob.data
        rw [hdb, bind_ok]
        apply WP.spec_bind (object_data_ok_spec db)
        rintro dk hdk
        rw [hdbv, hd] at hdk
        subst hdk
        by_cases hdat : o.data.all objectByte = true
        · rw [if_pos hdat, if_neg (by simp [hdat])]
          have hmax : (sv self.lexer.text).length ≤ Usize.max := self.lexer.text.property
          rw [nats_length] at hbound
          obtain ⟨n1, hn1, hn1v⟩ := str_len_val ob.label
          obtain ⟨n6, hn6, hn6v⟩ := str_len_val ob.data
          obtain ⟨n3, hn3, hn3v⟩ := tag_end_len
          have hL : o.label.length = n1.val := by rw [hn1v, ← hl, nats_length]
          have hD : o.data.length = n6.val := by rw [hn6v, ← hd, nats_length]
          rw [hn1, hn3, hn6]
          have h11 := begin_arr_len
          simp only [lift, bind_ok]
          step as ⟨ts, hts⟩
          step as ⟨i2, hi2⟩
          step as ⟨i4, hi4⟩
          step as ⟨ds, hds⟩
          step as ⟨i5, hi5⟩
          step as ⟨i7, hi7⟩
          refine ⟨ht, hinv, hle, _, rfl, ?_, hq⟩
          simp only [Option.map, objOf, spanOf]
          congr 3 <;> omega
        · rw [if_neg hdat, if_pos (by simp [hdat])]
          rw [WP.spec_ok]
          exact ⟨rfl, ht, hinv, hle, rfl⟩
      · rw [if_neg htag, if_pos (by simp [htag])]
        rw [WP.spec_ok]
        exact ⟨rfl, ht, hinv, hle, rfl⟩
  · rw [if_neg hpre, if_neg hpre, WP.spec_ok]
    exact ⟨rfl, rfl, h, le_refl _, _, rfl, rfl, rfl⟩

theorem opt_arr_val : nats onion.rules.OPT.val = ascii "opt " := by
  unfold onion.rules.OPT; decide +kernel

theorem opt_arr_len : (Std.Array.to_slice onion.rules.OPT).len.val = 4 := by
  unfold onion.rules.OPT; decide +kernel

theorem peekLine_pos (r line : List Nat) (n : Nat) (h : peekLine r = some (line, n)) :
    0 < n ∧ line.length ≤ n ∧ n ≤ r.length := by
  have hr : r ≠ [] := by intro e; subst e; simp [peekLine] at h
  have := List.length_pos_iff.mpr hr
  rcases peekLine_some _ _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · subst h1; omega

/-- `Items::item`: the model's item at the position, as spans of the text, or its refusal. -/
@[step] theorem items_item_spec (self : onion.rules.Items) (h : Inv self.lexer)
    (ha : asciiBounded (nats (sv self.lexer.text))) :
    onion.rules.Items.item self ⦃ p => p.2.failed = self.failed ∧
      p.2.lexer.text = self.lexer.text ∧ Inv p.2.lexer ∧
      self.lexer.position.val ≤ p.2.lexer.position.val ∧
      match itemAt (nats (sv self.lexer.text)) self.lexer.position.val with
      | .error e => p.1 = .Err (refusalOf e)
      | .ok (it, q) => ∃ it', p.1 = .Ok it' ∧ itemOf it' = it ∧ p.2.lexer.position.val = q ⦄ := by
  unfold onion.rules.Items.item itemAt
  rw [AnonRpcTor.Proofs.Lexer.position_eq, bind_ok]
  step with AnonRpcTor.Proofs.Lexer.take_line_spec self.lexer h ha as ⟨o, l, ht, hinv, hle, hm⟩
  rw [AnonRpcTor.Proofs.Lexer.nats_drop] at hm
  cases hpk : peekLine ((nats (sv self.lexer.text)).drop self.lexer.position.val) with
  | none =>
    rw [hpk] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [bind_tc_ok, bind_ok, WP.spec_ok]
    exact ⟨by trivial, by trivial, h, le_refl _, by trivial⟩
  | some ln =>
    obtain ⟨line, n⟩ := ln
    rw [hpk] at hm
    obtain ⟨⟨val, rfl, hval, hinf⟩, hpos⟩ := hm
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.str.Str.is_empty]
    have hvl : (sv val).length = line.length := by rw [← hval, nats_length]
    have hpp := peekLine_pos _ _ _ hpk
    have hmax : (sv self.lexer.text).length ≤ Usize.max := self.lexer.text.property
    simp only [List.length_drop, nats_length] at hpp
    by_cases he : line = []
    · rw [if_pos (by rw [decide_eq_true_iff, ← AnonRpcTor.Proofs.Lexer.sv_length, hvl, he]; rfl),
        WP.spec_ok]
      refine ⟨rfl, ht, hinv, hle, ?_⟩
      rw [if_pos he]; rfl
    rw [if_neg (by rw [decide_eq_true_iff, ← AnonRpcTor.Proofs.Lexer.sv_length, hvl]; simpa using he),
      if_neg he]
    obtain ⟨bytes, hb, hbv⟩ := as_bytes_ex val
    rw [hb, bind_ok]
    have hbl : nats bytes.val = line := by rw [hbv]; exact hval
    have hbl' : bytes.val.length = line.length := by rw [← hbl, nats_length]
    apply WP.spec_bind (starts_with_spec bytes onion.rules.OPT)
    rintro b1 hb1
    rw [opt_arr_val, hbl] at hb1
    subst hb1
    generalize hmb : (if (ascii "opt ").isPrefixOf line = true then (sepsEnd line 4 true, false)
      else (0, true)) = mb
    refine WP.spec_bind (Pₘ := fun pr : Std.Usize × Bool =>
      pr.1.val = mb.1 ∧ pr.2 = mb.2 ∧ pr.1.val ≤ bytes.val.length) ?_ ?_
    · rw [← hmb]
      split
      · rename_i hopt
        simp only [lift, bind_ok]
        have h4 : 4 ≤ line.length := by
          have := (List.isPrefixOf_iff_prefix.mp hopt).length_le
          have h4' : (ascii "opt ").length = 4 := by decide
          omega
        step with separators_end_spec bytes _ true (by rw [opt_arr_len]; omega) as ⟨i1, hi1, hi1l⟩
        exact ⟨by rw [hi1, opt_arr_len, hbl], hi1l⟩
      · rename_i hopt
        rw [WP.spec_ok]
        exact ⟨rfl, rfl, by simp⟩
    rintro ⟨body, ann⟩ ⟨hbd, hann, hbdl⟩
    dsimp only at hbd hann hbdl
    subst hann
    step with separator_from_spec bytes body true hbdl as ⟨ke, hke, hkel⟩
    have hke0 : body.val ≤ ke.val := by simp only [hke, sepFrom]; omega
    obtain ⟨kw, hkw, hkwv⟩ := slice_range_get bytes body ke hke0 hkel
    rw [hkw, bind_ok]
    simp only [lift, bind_ok, core.option.Option.unwrap_or]
    have hkwn : nats kw.val = slice line mb.1 (sepFrom line mb.1 true) := by
      rw [hkwv, slice, ← hbd, hke, ← hbl]
      simp [nats, List.map_take, List.map_drop]
    rw [hbl, hbd] at hke
    step with keyword_ok_spec kw mb.2 as ⟨b2, hb2⟩
    rw [hkwn] at hb2
    subst hb2
    by_cases hk : keywordOk (slice line mb.1 (sepFrom line mb.1 true)) mb.2 = true
    · rw [if_pos hk, if_neg (by simp [hk])]
      step with separators_end_spec bytes ke true hkel as ⟨ast, has, hasl⟩
      rw [hbl, hke] at has
      have hl2 : Inv ({ lexer := l, failed := self.failed } : onion.rules.Items).lexer := hinv
      have ha2 : asciiBounded (nats (sv ({ lexer := l, failed := self.failed } : onion.rules.Items).lexer.text)) := by
        simp only [ht]; exact ha
      step with items_object_spec _ hl2 ha2 as ⟨r1, self1, hf1, ht1, hinv1, hle1, hm1⟩
      simp only [ht] at hle1 hm1 ht1 hf1
      rw [hpos] at hle1 hm1
      cases hob : objectOf (nats (sv self.lexer.text)) (self.lexer.position.val + n) with
      | error e =>
        rw [hob] at hm1
        subst hm1
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok]
        simp only [bind_tc_ok, bind_ok, WP.spec_ok]
        exact ⟨hf1, ht1, hinv1, by omega, by trivial⟩
      | ok oq =>
        obtain ⟨ob, q⟩ := oq
        rw [hob] at hm1
        obtain ⟨o', rfl, ho', hq⟩ := hm1
        simp only [bind_ok]
        obtain ⟨n3, hn3, hn3v⟩ := str_len_val val
        rw [hn3]
        step as ⟨i0, hi0⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i4, hi4⟩
        refine ⟨hf1, ht1, hinv1, by omega, _, rfl, ?_, hq⟩
        simp only [itemOf, spanOf, ho']
        rw [hi0, hi1, hi2, hi4, hn3v, hvl, hbd, hke, has]
    · rw [if_neg hk, if_pos (by simp [hk]), WP.spec_ok]
      exact ⟨rfl, ht, hinv, hle, rfl⟩

/-- `Items::next_item` on a reader that has not failed: none at the end of the text, else the
model's item at the position or its refusal, which stops the reader. -/
@[step] theorem next_item_spec (self : onion.rules.Items) (h : Inv self.lexer)
    (ha : asciiBounded (nats (sv self.lexer.text))) (hf : self.failed = false) :
    onion.rules.Items.next_item self ⦃ p => p.2.lexer.text = self.lexer.text ∧ Inv p.2.lexer ∧
      self.lexer.position.val ≤ p.2.lexer.position.val ∧
      if self.lexer.position.val < (sv self.lexer.text).length then
        match itemAt (nats (sv self.lexer.text)) self.lexer.position.val with
        | .error e => p.1 = some (.Err (refusalOf e)) ∧ p.2.failed = true
        | .ok (it, q) => ∃ it', p.1 = some (.Ok it') ∧ itemOf it' = it ∧
            p.2.lexer.position.val = q ∧ p.2.failed = false
      else p.1 = none ∧ p.2 = self ⦄ := by
  unfold onion.rules.Items.next_item
  rw [hf, if_neg (by simp)]
  step with AnonRpcTor.Proofs.Lexer.rest_spec self.lexer h as ⟨s, hs, hsi⟩
  subst hs
  simp only [core.str.Str.is_empty, bind_ok]
  have hsl : (strFrom self.lexer.text self.lexer.position.val).length =
      (sv self.lexer.text).length - self.lexer.position.val := by
    rw [← AnonRpcTor.Proofs.Lexer.sv_length, sv_strFrom, List.length_drop]
  have hp := h.1
  by_cases hlt : self.lexer.position.val < (sv self.lexer.text).length
  · rw [if_neg (by rw [decide_eq_true_iff, hsl]; omega)]
    step with items_item_spec self h ha as ⟨r, self1, hf1, ht1, hinv1, hle1, hm1⟩
    simp only [hlt, if_true]
    cases hia : itemAt (nats (sv self.lexer.text)) self.lexer.position.val with
    | error e =>
      rw [hia] at hm1
      subst hm1
      simp only [core.result.Result.is_err, bind_ok]
      rw [WP.spec_ok]
      exact ⟨ht1, hinv1, hle1, rfl, rfl⟩
    | ok iq =>
      obtain ⟨it, q⟩ := iq
      rw [hia] at hm1
      obtain ⟨it', rfl, hit, hq⟩ := hm1
      simp only [core.result.Result.is_err, bind_ok]
      rw [WP.spec_ok]
      exact ⟨ht1, hinv1, hle1, it', rfl, hit, hq, rfl⟩
  · rw [if_pos (by rw [decide_eq_true_iff, hsl]; omega), WP.spec_ok, if_neg hlt]
    exact ⟨rfl, h, le_refl _, rfl, rfl⟩

end AnonRpcTor.Proofs.OnionNetdoc
