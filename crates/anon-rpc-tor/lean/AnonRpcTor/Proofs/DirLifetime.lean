/-
`Lifetime::parse` (`src/dir/consensus.rs`): the lifetime of a consensus read from its header
alone (dir-spec section 3.4.1, `valid-after`, `fresh-until`, `valid-until`). Whenever
`Consensus::parse` accepts a document, `Lifetime::parse` accepts it too, with the consensus's
three times, so the header-only read never disagrees with the full parse.

Also `parse_single` (one document filling the text, within its size cap), `Microdesc::parse`
through it, and `take_document`'s parsed case (the netdoc's `parse_document` from the iterator's
position, the document's text the text between the two positions).
-/
import AnonRpcTor.Proofs.OnionDecode
import AnonRpcTor.Proofs.DirMicrodescKeys

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.DirLifetime

open AnonRpcTor.Proofs.OnionInnerParse
open AnonRpcTor.Proofs.Lexer (sv)
open AnonRpcTor.Spec.Netdoc (asciiBounded)
open AnonRpcTor.Proofs.OnionDecode (from_residual_ok branch_cont_iff ok_or_iff)

set_option linter.unusedSimpArgs false

theorem required_ok_iff {T : Type} (slot : Option T) (kw : Str) (v : T) :
    dir.consensus.required slot kw = ok (.Ok v) ↔ slot = some v := by
  cases slot <;> simp [dir.consensus.required]

/-- `Header::finish` keeps the header's three times. -/
theorem finish_times (hd : dir.consensus.Header) (b : dir.consensus.Body)
    (c : dir.consensus.Consensus) (h : dir.consensus.Header.finish hd b = ok (.Ok c)) :
    hd.valid_after_s = some c.valid_after_s ∧ hd.fresh_until_s = some c.fresh_until_s ∧
      hd.valid_until_s = some c.valid_until_s := by
  unfold dir.consensus.Header.finish at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at h
  expose_names
  rw [← Prod.eta val] at h
  simp only [Std.uncurry_apply_pair] at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at h
  all_goals simp only [branch_cont_iff] at *
  all_goals subst_vars
  all_goals exact ⟨(required_ok_iff _ _ _).mp (by assumption),
    (required_ok_iff _ _ _).mp (by assumption), (required_ok_iff _ _ _).mp (by assumption)⟩

/-- `parse_document` reads the consensus's header with `parse_header` from where it starts, and
the consensus is that header's `finish`. -/
theorem parse_document_header (l l' : dir.lex.Lexer) (c : dir.consensus.Consensus)
    (h : dir.consensus.parse_document l = ok (.Ok c, l')) :
    ∃ hd l2 b, dir.consensus.parse_header l = ok (.Ok hd, l2) ∧
      dir.consensus.Header.finish hd b = ok (.Ok c) := by
  unfold dir.consensus.parse_document at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at *
  all_goals try simp only [branch_cont_iff] at *
  all_goals try subst_vars
  all_goals try (exfalso; exact AnonRpcTor.Proofs.OnionDecode.residual_err _ _ ‹_›)
  expose_names
  rw [← Prod.eta p] at h
  try simp only [] at h
  repeat' okpeel
  all_goals try simp only [branch_cont_iff] at *
  all_goals try subst_vars
  all_goals try (exfalso; exact AnonRpcTor.Proofs.OnionDecode.residual_err _ _ ‹_›)
  rcases hq : ‹dir.lex.Lexer × dir.consensus.BeforeSignatures› with ⟨l5, bs⟩
  rw [hq] at h
  try simp only [] at h
  repeat' okpeel
  all_goals try simp only [branch_cont_iff] at *
  all_goals try subst_vars
  all_goals try (exfalso; exact AnonRpcTor.Proofs.OnionDecode.residual_err _ _ ‹_›)
  exact ⟨_, _, _, left_1, ‹_›⟩

/-- A consensus `Consensus::parse` accepts, `Lifetime::parse` accepts with the same
`valid-after`, `fresh-until` and `valid-until`: the two read the one header. -/
theorem consensus_lifetime (text : Str) (c : dir.consensus.Consensus)
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) :
    dir.consensus.Lifetime.parse text =
      ok (.Ok ⟨c.valid_after_s, c.fresh_until_s, c.valid_until_s⟩) := by
  unfold dir.consensus.Consensus.parse dir.lex.parse_single at h
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨m, hm, i, hi, h⟩ := h
  split at h
  · simp at h
  rename_i hgt
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨lx, hlx, ⟨r, l1⟩, hpd, h⟩ := h
  simp only [Std.uncurry_apply_pair, bind_eq_ok_iff'] at h
  obtain ⟨cf, hcf, h⟩ := h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact absurd h (by simp [from_residual_ok])
  | Ok c' =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    have hc : c' = c := by
      simp only [bind_eq_ok_iff'] at h
      obtain ⟨pk, _, h⟩ := h
      obtain ⟨cf1, hcf1, h⟩ := h
      rcases pk with o | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
        subst hcf1
        simp only at h
        cases o
        · simpa using h
        · simp at h
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
        subst hcf1
        exact absurd h (by simp [from_residual_ok])
    subst hc
    simp only [dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc,
      dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document] at hpd
    obtain ⟨hd, l2, b, hph, hfin⟩ := parse_document_header _ _ _ hpd
    obtain ⟨e1, e2, e3⟩ := finish_times hd b c' hfin
    unfold dir.consensus.Lifetime.parse
    simp only [bind_tc_eq, hi, hm, bind_ok, hgt, if_false, hlx, hph, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, e1, e2, e3, dir.consensus.required]

/-- `parse_single` accepts one document that fills the text: within `len_max`, read by the
netdoc's `parse_document` from the text's start, with no keyword after it. -/
theorem parse_single_ok {T : Type} (N : dir.lex.Netdoc T) (text : Str) (m : Std.Usize) (t : T)
    (h : dir.lex.parse_single N text m = ok (.Ok t)) :
    (sv text).length ≤ m.val ∧ ∃ l l', dir.lex.Lexer.new text = ok l ∧
      N.parse_document l = ok (.Ok t, l') ∧ dir.lex.Lexer.peek_keyword l' = ok (.Ok none) := by
  unfold dir.lex.parse_single at h
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  · simp at h
  rename_i hgt
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨lx, hlx, ⟨r, l1⟩, hpd, h⟩ := h
  simp only [Std.uncurry_apply_pair, bind_eq_ok_iff'] at h
  obtain ⟨cf, hcf, h⟩ := h
  have hlen : (sv text).length ≤ m.val := by
    have := AnonRpcTor.Proofs.OnionNetdoc.str_len_val text
    obtain ⟨n, hn, hv⟩ := this
    rw [hn, ok.injEq] at hi
    subst hi
    simp only [gt_iff_lt, not_lt] at hgt
    have := (UScalar.le_equiv _ _).mp hgt
    omega
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact absurd h (by simp [from_residual_ok])
  | Ok c' =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    simp only [bind_eq_ok_iff'] at h
    obtain ⟨pk, hpk, h⟩ := h
    obtain ⟨cf1, hcf1, h⟩ := h
    rcases pk with o | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      simp only at h
      cases o
      · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        exact ⟨hlen, lx, l1, hlx, hpd, hpk⟩
      · simp at h
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      exact absurd h (by simp [from_residual_ok])

/-- A microdescriptor `Microdesc::parse` accepts is one document within `DOCUMENTS_LEN_MAX`,
read by a lexer at the start of that text, with the keys `MdKeysOf` states. -/
theorem microdesc_parse_ok (text : Str) (md : dir.microdesc.Microdesc)
    (ha : asciiBounded (nats text.val))
    (h : dir.microdesc.Microdesc.parse text = ok (.Ok md)) :
    (∃ m, dir.DOCUMENTS_LEN_MAX = ok m ∧ (sv text).length ≤ m.val) ∧
    ∃ l, l.text = text ∧ l.position.val = 0 ∧ AnonRpcTor.Proofs.Dir.MdKeysOf l md := by
  unfold dir.microdesc.Microdesc.parse at h
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨hl, l, l', hnew, hpd, _⟩ := parse_single_ok _ _ _ _ h
  simp only [dir.microdesc.Microdesc.Insts.Anon_rpc_torDirLexNetdoc,
    dir.microdesc.Microdesc.Insts.Anon_rpc_torDirLexNetdoc.parse_document] at hpd
  have hl' := AnonRpcTor.Proofs.Dir.okSpec_of_eq
    (AnonRpcTor.Proofs.Dir.okSpec_of_spec (AnonRpcTor.Proofs.Lexer.new_spec text)) hnew
  refine ⟨⟨m, hm, hl⟩, l, hl'.1, hl'.2.1, ?_⟩
  exact AnonRpcTor.Proofs.Dir.parse_document_keys _ _ _ (by rw [hl'.1]; exact ha) hpd

/-- A document `take_document` yields parsed is the netdoc's `parse_document` from the
iterator's position, the iterator moves on to where that parse stopped, and the document's text
is the text between the two positions. -/
theorem take_document_ok {T : Type} (N : dir.lex.Netdoc T) (ds ds' : dir.lex.Documents T)
    (doc : dir.lex.Document T) (t : T)
    (h : dir.lex.take_document N ds = ok (some doc, ds')) (hp : doc.parsed = .Ok t) :
    ds.finished = false ∧ ∃ l', N.parse_document ds.lexer = ok (.Ok t, l') ∧
      ds' = { ds with lexer := l', finished := false } ∧
      ∃ o, core.str.Str.get core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
        ds.lexer.text { start := ds.lexer.position, «end» := l'.position } = ok o ∧
        doc.text = o.getD (toStr "") := by
  unfold dir.lex.take_document at h
  split at h
  · simp at h
  rename_i hf
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨start, hstart, i, hi, m, hm, h⟩ := h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp at hp
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨⟨o, lx⟩, hnd, h⟩ := h
  simp only [Std.uncurry_apply_pair, bind_eq_ok_iff'] at h
  obtain ⟨cf, hcf, h⟩ := h
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
  | some r =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    cases r with
    | Err e =>
      repeat' okpeel
      all_goals (rename_i hd; simp only [Option.some.injEq] at hd; subst hd; cases hp)
    | Ok t' =>
      have hfin : ds.finished = false := by simpa using hf
      simp only [bind_ok, Std.uncurry_apply_pair, hfin, Bool.false_eq_true, ite_false,
        bind_eq_ok_iff'] at h
      obtain ⟨e, he, o1, ho1, s1, hs1, h⟩ := h
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [core.result.Result.Ok.injEq] at hp
      subst hp
      have hpd : N.parse_document ds.lexer = ok (.Ok t', lx) := by
        unfold dir.lex.next_document at hnd
        simp only [bind_tc_eq, bind_eq_ok_iff'] at hnd
        obtain ⟨pk, _, hnd⟩ := hnd
        rcases pk with o | e
        · cases o with
          | none => simp at hnd
          | some k =>
            simp only [bind_eq_ok_iff'] at hnd
            obtain ⟨⟨r1, l1⟩, h1, hnd⟩ := hnd
            simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at hnd
            obtain ⟨rfl, rfl⟩ := hnd
            exact h1
        · simp at hnd
      have hst : start = ds.lexer.position := by
        simp only [dir.lex.Lexer.impl.position, ok.injEq] at hstart; exact hstart.symm
      simp only [dir.lex.Lexer.impl.position, ok.injEq] at he
      subst hst he
      simp only [lift, ok.injEq] at hs1
      refine ⟨hfin, lx, hpd, rfl, o1, ho1, ?_⟩
      rw [← hs1]
      cases o1 <;> rfl

end AnonRpcTor.Proofs.DirLifetime
