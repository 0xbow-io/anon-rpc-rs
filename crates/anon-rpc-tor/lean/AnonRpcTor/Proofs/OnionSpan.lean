/-
The spans `Items::item` returns cut the text on character boundaries, so `Span::of` returns the
span's octets: an item's keyword (`item_keyword_spec`).
-/
import AnonRpcTor.Proofs.OnionNetdocItems

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii peekLine asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv Inv)

set_option linter.unusedSimpArgs false

/-- `isCharBoundary` on the octet values. -/
def natBnd (T : List Nat) (n : Nat) : Bool :=
  n == 0 || n == T.length || (match T[n]? with
    | some b => b < 0x80 || 0xC0 ≤ b
    | none => false)

theorem isCharBoundary_eq (t : Str) (n : Nat) : isCharBoundary t n = natBnd (nats (sv t)) n := by
  unfold isCharBoundary natBnd
  have hl : (nats (sv t)).length = t.length := by simp [nats, sv, Slice.length]
  rw [hl]
  congr 1
  cases h : t.val[n]? with
  | none =>
    have : (nats (sv t))[n]? = none := by simp [nats, sv, h]
    rw [this]
  | some b =>
    have : (nats (sv t))[n]? = some b.val := by simp [nats, sv, h]
    rw [this]

/-- After an ASCII octet the text is on a boundary. -/
theorem natBnd_of_prev (T : List Nat) (ha : asciiBounded T) (n : Nat) (h0 : 0 < n)
    (hn : n ≤ T.length) (hp : T[n - 1]! < 0x80) : natBnd T n = true := by
  unfold natBnd
  by_cases he : n = T.length
  · simp [he]
  · have hlt : n < T.length := by omega
    have hc := ha (n - 1) (by omega) hp
    rw [show n - 1 + 1 = n by omega] at hc
    rw [List.getElem?_eq_getElem hlt]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hc
    simp only [Option.getD_some] at hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

theorem peekLine_prefix (r line : List Nat) (n : Nat) (h : peekLine r = some (line, n)) :
    line <+: r := by
  unfold peekLine at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact List.take_prefix _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact List.prefix_refl _

theorem getElem!_prefix (T line : List Nat) (pos j : Nat) (h : line <+: T.drop pos)
    (hj : j < line.length) : T[pos + j]! = line[j]! := by
  obtain ⟨u, hu⟩ := h
  have hl : j < (T.drop pos).length := by rw [← hu]; simp; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  have : T[pos + j]? = (T.drop pos)[j]? := by rw [List.getElem?_drop]
  rw [this, ← hu, List.getElem?_append_left hj]

theorem length_takeWhile_le (p : Nat → Bool) (l : List Nat) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_prefix p).length_le

theorem takeWhile_getElem_mem {p : Nat → Bool} (l : List Nat) (j : Nat)
    (hj : j < (l.takeWhile p).length) : p (l[j]'(by
      have := length_takeWhile_le p l; omega)) = true := by
  have hm : (l.takeWhile p)[j] ∈ l.takeWhile p := List.getElem_mem hj
  have hall := List.all_eq_true.mp (List.all_takeWhile (p := p) (l := l)) _ hm
  rwa [(List.takeWhile_prefix p).getElem hj] at hall

theorem isSep_lt {tab : Bool} {x : Nat} (h : isSep tab x = true) : x < 0x80 := by
  unfold isSep at h
  cases tab <;> simp at h <;> omega

/-- The octet before `sepsEnd`'s position is ASCII when the octet before the start is. -/
theorem sepsEnd_prev (bs : List Nat) (i : Nat) (tab : Bool) (hi : 0 < i) (hil : i ≤ bs.length)
    (hb : bs[i - 1]! < 0x80) :
    bs[sepsEnd bs i tab - 1]! < 0x80 ∧ sepsEnd bs i tab ≤ bs.length ∧ i ≤ sepsEnd bs i tab := by
  unfold sepsEnd
  have hk := length_takeWhile_le (isSep tab) (bs.drop i)
  simp only [List.length_drop] at hk
  refine ⟨?_, by omega, by omega⟩
  by_cases h0 : ((bs.drop i).takeWhile (isSep tab)).length = 0
  · rw [h0, Nat.add_zero]; exact hb
  · have hj : ((bs.drop i).takeWhile (isSep tab)).length - 1 <
        ((bs.drop i).takeWhile (isSep tab)).length := by omega
    have hs := takeWhile_getElem_mem (bs.drop i) _ hj
    rw [List.getElem_drop] at hs
    have hidx : i + ((bs.drop i).takeWhile (isSep tab)).length - 1 =
        i + (((bs.drop i).takeWhile (isSep tab)).length - 1) := by omega
    have hlt : i + (((bs.drop i).takeWhile (isSep tab)).length - 1) < bs.length := by omega
    rw [hidx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact isSep_lt hs

theorem keywordByte_lt {b : Nat} (h : keywordByte b = true) : b < 0x80 := by
  unfold keywordByte at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · unfold AnonRpcTor.Spec.Dir.isAlnum at h
    simp at h; omega
  · omega

/-- A Keyword's octets are ASCII. -/
theorem keywordOk_ascii (kw : List Nat) (ann : Bool) (h : keywordOk kw ann = true) :
    ∀ x ∈ kw, x < 0x80 := by
  unfold keywordOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, _⟩, hall⟩ := h
  intro x hx
  by_cases hb : ann = true ∧ (kw.head? == some 64) = true
  · rw [if_pos hb] at hall
    cases kw with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp at hb; omega
      · exact keywordByte_lt (hall x (by simpa using hx))
  · rw [if_neg hb] at hall
    exact keywordByte_lt (hall x (by simpa using hx))

theorem sepFrom_le (bs : List Nat) (i : Nat) (tab : Bool) (h : i ≤ bs.length) :
    i ≤ sepFrom bs i tab ∧ sepFrom bs i tab ≤ bs.length := by
  unfold sepFrom
  have := length_takeWhile_le (fun b => !isSep tab b) (bs.drop i)
  simp only [List.length_drop] at this
  omega

theorem slice_length (bs : List Nat) (a b : Nat) (h : b ≤ bs.length) :
    (slice bs a b).length = b - a := by
  unfold slice; simp; omega

theorem slice_getElem! (bs : List Nat) (a b j : Nat) (h : b ≤ bs.length) (hj : a + j < b) :
    (slice bs a b)[j]! = bs[a + j]! := by
  unfold slice
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    if_pos (by omega), List.getElem?_drop]

theorem opt_third (line : List Nat) (h : (ascii "opt ").isPrefixOf line = true) :
    4 ≤ line.length ∧ line[3]! = 32 := by
  obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  have : ascii "opt " = [111, 112, 116, 32] := by decide
  rw [this]
  simp

/-- An item's keyword span from `itemAt` lies on character boundaries of the text. -/
theorem itemAt_keyword (T : List Nat) (ha : asciiBounded T) (pos : Nat) (hp : natBnd T pos = true)
    (it : Item) (q : Nat) (h : itemAt T pos = .ok (it, q)) :
    natBnd T it.keyword.start = true ∧ natBnd T it.keyword.stop = true ∧
      it.keyword.start ≤ it.keyword.stop ∧ it.keyword.stop ≤ T.length := by
  unfold itemAt at h
  split at h
  · cases h
  rename_i line n hpk
  split at h
  · cases h
  rename_i hne
  generalize hmb : (if (ascii "opt ").isPrefixOf line = true then (sepsEnd line 4 true, false)
    else (0, true)) = mb at h
  obtain ⟨body, ann⟩ := mb
  dsimp only at h
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i o q' hob
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  have hpre := peekLine_prefix _ _ _ hpk
  have hpp := peekLine_pos _ _ _ hpk
  simp only [List.length_drop] at hpp
  -- the keyword's own start
  have hbody : body ≤ line.length ∧ (body = 0 ∨ (0 < body ∧ line[body - 1]! < 0x80)) := by
    split at hmb
    · rename_i hopt
      simp only [Prod.mk.injEq] at hmb
      obtain ⟨rfl, -⟩ := hmb
      obtain ⟨h4, h3⟩ := opt_third line hopt
      have := sepsEnd_prev line 4 true (by omega) h4 (by rw [show 4 - 1 = 3 from rfl, h3]; omega)
      exact ⟨this.2.1, Or.inr ⟨by omega, this.1⟩⟩
    · simp only [Prod.mk.injEq] at hmb
      obtain ⟨rfl, -⟩ := hmb
      exact ⟨by omega, Or.inl rfl⟩
  have hkb := sepFrom_le line body true hbody.1
  simp only [Bool.not_eq_true', Bool.not_eq_false'] at hk
  replace hk : keywordOk (slice line body (sepFrom line body true)) ann = true := by
    simpa using hk
  have hkwa := keywordOk_ascii _ _ hk
  have hkne : slice line body (sepFrom line body true) ≠ [] := by
    intro e; rw [e] at hk; simp [keywordOk] at hk
  have hlen := slice_length line body (sepFrom line body true) hkb.2
  have hlt : body < sepFrom line body true := by
    have := List.length_pos_iff.mpr hkne; omega
  refine ⟨?_, ?_, by omega, by omega⟩
  · rcases hbody.2 with h0 | ⟨h0, hb⟩
    · rw [h0, Nat.add_zero]; exact hp
    · apply natBnd_of_prev T ha _ (by omega) (by omega)
      rw [show pos + body - 1 = pos + (body - 1) by omega,
        getElem!_prefix T line pos (body - 1) hpre (by omega)]
      exact hb
  · apply natBnd_of_prev T ha _ (by omega) (by omega)
    rw [show pos + sepFrom line body true - 1 = pos + (sepFrom line body true - 1) by omega,
      getElem!_prefix T line pos _ hpre (by omega)]
    have hj : sepFrom line body true - 1 - body < (slice line body (sepFrom line body true)).length := by
      omega
    have := slice_getElem! line body (sepFrom line body true) (sepFrom line body true - 1 - body)
      hkb.2 (by omega)
    rw [show body + (sepFrom line body true - 1 - body) = sepFrom line body true - 1 by omega] at this
    rw [← this, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hkwa _ (List.getElem_mem hj)

theorem span_of_eq (sp : onion.rules.Span) (text : Str) :
    onion.rules.Span.of sp text = ok (if rangeOk text sp.start.val sp.end.val = true then
      strRange text sp.start.val sp.end.val else toStr "") := by
  unfold onion.rules.Span.of
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  split <;> simp [core.option.Option.unwrap_or]

theorem nats_strRange (t : Str) (a b : Nat) :
    nats (sv (strRange t a b)) = slice (nats (sv t)) a b := by
  rw [show sv (strRange t a b) = (strRange t a b).val from rfl, AnonRpcTor.Proofs.Lexer.strRange_val]
  simp [slice, nats, sv, List.map_take, List.map_drop]

/-- `Span::of` on a span between boundaries is the span's octets. -/
theorem span_of_bnd (sp : onion.rules.Span) (text : Str)
    (h1 : natBnd (nats (sv text)) sp.start.val = true) (h2 : natBnd (nats (sv text)) sp.end.val = true)
    (h12 : sp.start.val ≤ sp.end.val) :
    ∃ s, onion.rules.Span.of sp text = ok s ∧ nats (sv s) = (spanOf sp).of (nats (sv text)) := by
  refine ⟨_, span_of_eq sp text, ?_⟩
  have : rangeOk text sp.start.val sp.end.val = true := by
    unfold rangeOk
    rw [isCharBoundary_eq, isCharBoundary_eq, h1, h2]
    simp [h12]
  rw [if_pos this, nats_strRange]
  rfl

/-- `Item::keyword` of an item `Items::item` read is its keyword's octets. -/
theorem item_keyword_spec (text : Str) (ha : asciiBounded (nats (sv text))) (pos : Nat)
    (hp : natBnd (nats (sv text)) pos = true) (it' : onion.rules.Item) (q : Nat)
    (h : itemAt (nats (sv text)) pos = .ok (itemOf it', q)) :
    ∃ s, onion.rules.Item.impl.keyword it' text = ok s ∧
      nats (sv s) = (itemOf it').kw (nats (sv text)) := by
  obtain ⟨h1, h2, h12, -⟩ := itemAt_keyword _ ha pos hp _ q h
  exact span_of_bnd it'.keyword text h1 h2 h12

end AnonRpcTor.Proofs.OnionNetdoc
