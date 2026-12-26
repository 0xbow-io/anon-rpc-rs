/-
A consensus router status entry's `s` and `v` items (dir-spec §3.4.1) against `Spec.Netdoc`: an
entry `router_status` returns took its flags from an `s` line of the text and its version from a
`v` line. Partial correctness (`OkSpec`), as for the rest of the lexer.
-/
import AnonRpcTor.Proofs.DirRelay
import AnonRpcTor.Proofs.DirArgs

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

theorem lit_m : nats (toStr "m").val = [109] := by decide +kernel
theorem lit_a : nats (toStr "a").val = [97] := by decide +kernel
theorem lit_s : nats (toStr "s").val = [115] := by decide +kernel
theorem lit_v : nats (toStr "v").val = [118] := by decide +kernel
theorem lit_pr : nats (toStr "pr").val = [112, 114] := by decide +kernel
theorem lit_w : nats (toStr "w").val = [119] := by decide +kernel
theorem lit_p : nats (toStr "p").val = [112] := by decide +kernel
theorem lit_id : nats (toStr "id").val = [105, 100] := by decide +kernel
theorem lit_stats : nats (toStr "stats").val = [115, 116, 97, 116, 115] := by decide +kernel

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

/-- What `RouterScan`'s `item` leaves as the flags: the ones before, or, for an `s` item, a set
`flag_bits` returned for the item's arguments with RUNNING and VALID implied. -/
theorem router_item_flags (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.flags = s.items.flags ∨
      nats i.keyword.val = [115] ∧ ∃ (imp b : Std.U16) (v1 : dir.lex.Args), imp.val = 3072 ∧
        dir.consensus.flag_bits { rest := i.args } imp (toStr "s") = ok (.Ok b, v1) ∧
        s'.items.flags = some b := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, lit_a, lit_s, lit_v, lit_pr,
    lit_w, lit_p, lit_id, lit_stats] at h
  by_cases hs : nats i.keyword.val = [115]
  · simp only [hs, decide_true, ite_true] at h
    simp (config := { decide := true }) only [ite_false, decide_false, Bool.false_eq_true] at h
    obtain ⟨a, ha, hav⟩ := spec_ok_exists flag_running
    obtain ⟨c, hc, hcv⟩ := spec_ok_exists flag_valid
    rw [ha, hc] at h
    simp only [bind_ok, lift] at h
    obtain ⟨⟨r0, v1⟩, hfb, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
      left; rw [← h.2]
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r1, o⟩, honce, h⟩ := bind_eq_ok h
      have hfl : s'.items.flags = o := by
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1 <;>
          subst hcf1 <;> simp only at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
          simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
      rcases once_out _ _ _ _ _ honce with ho | ho
      · left; rw [hfl, ho]
      · right
        refine ⟨hs, a ||| c, b, v1, ?_, hfb, by rw [hfl, ho]⟩
        rw [UScalar.val_or, hav, hcv]; decide
  · left
    simp only [hs, decide_false, Bool.false_eq_true, ite_false] at h
    crunch
    all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
    all_goals (first
      | rfl
      | (simp; done)
      | (have hc := check_items _ _ _ _ (by assumption); simp [hc]))

/-- What `RouterScan`'s `item` leaves as the version: the one before, or, for a `v` item, the text
`remaining` returned for the item's arguments. -/
theorem router_item_version (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.version = s.items.version ∨
      nats i.keyword.val = [118] ∧ ∃ (t : Str) (v1 : dir.lex.Args),
        dir.lex.Args.remaining { rest := i.args } = ok (t, v1) ∧ s'.items.version = some t := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, lit_a, lit_s, lit_v, lit_pr,
    lit_w, lit_p, lit_id, lit_stats] at h
  by_cases hs : nats i.keyword.val = [118]
  · simp only [hs, decide_true, ite_true] at h
    simp (config := { decide := true }) only [ite_false, decide_false, Bool.false_eq_true] at h
    obtain ⟨⟨t, v1⟩, hrem, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, o⟩, honce, h⟩ := bind_eq_ok h
    have hv : s'.items.version = o := by
      obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
      cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1 <;>
        subst hcf1 <;> simp only at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
        simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
    rcases once_out _ _ _ _ _ honce with ho | ho
    · left; rw [hv, ho]
    · right; exact ⟨hs, t, v1, hrem, by rw [hv, ho]⟩
  · left
    simp only [hs, decide_false, Bool.false_eq_true, ite_false] at h
    crunch
    all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
    all_goals (first
      | rfl
      | (simp; done)
      | (have hc := check_items _ _ _ _ (by assumption); simp [hc]))

/-- `remaining` is the arguments without their leading SP and TAB octets. -/
theorem remaining_spec (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) :
    OkSpec (dir.lex.Args.remaining a)
      (fun p => p.1.val = a.rest.val.dropWhile (fun y => isWs y.val)) := by
  unfold dir.lex.Args.remaining
  refine okSpec_bind (trim_spec a ha) ?_
  intro t ht
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨u, w⟩, hu, hx⟩ := bind_eq_ok hx
  simp only [core.mem.take] at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  simp only [ok.injEq, Prod.mk.injEq] at hu
  simp at hx
  rw [← hx, ← hu.1]; exact ht

theorem consensus_next_item_text (lexer : dir.lex.Lexer) (r : core.result.Result dir.lex.Item dir.ParseError)
    (l1 : dir.lex.Lexer) (h : dir.consensus.next_item lexer = ok (r, l1)) : l1.text = lexer.text := by
  unfold dir.consensus.next_item at h
  obtain ⟨⟨r0, l0⟩, h0, h⟩ := bind_eq_ok h
  have ht := (okSpec_of_eq (next_item_line lexer) h0).1
  crunch
  all_goals (simp at h; rw [← h.2]; exact ht)

set_option hygiene false in
/-- One `?` on a call returning a result and a value: an error ends the entry. -/
local macro "brpair" : tactic => `(tactic| (
  obtain ⟨⟨_ | _, _⟩, _, h⟩ := bind_eq_ok h
  all_goals obtain ⟨_, hcf', h⟩ := bind_eq_ok h
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf'
  all_goals subst hcf'
  all_goals try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done)
  all_goals try simp only at h))

/-- A `router_status` that returns an entry read its items with `section` from a lexer on the
same text, starting from no items, and took the entry's flags, version, weight, protocols and
addresses from what the section left. -/
theorem router_status_section (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ (l1 l2 : dir.lex.Lexer) (s0 s1 : dir.consensus.RouterScan), l1.text = lexer.text ∧
      s0.valid = scan.valid ∧ s0.items.flags = none ∧ s0.items.version = none ∧
      s0.items.protocols = none ∧ s0.items.weight = none ∧ s0.items.addresses.val = [] ∧
      dir.lex.section dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection l1 s0 =
        ok (.Ok (), l2, s1) ∧
      s1.items.flags = some rs.flags ∧ rs.version = s1.items.version ∧
      dir.consensus.weight s1.items.weight = ok (.Ok rs.weight) ∧
      s1.items.protocols = some rs.protocols ∧ rs.addresses = s1.items.addresses ∧
      s0.items.md_digest = none ∧ s1.items.md_digest = some rs.md_digest := by
  unfold dir.consensus.router_status at h
  obtain ⟨⟨r0, lexer1⟩, hni, h⟩ := bind_eq_ok h
  have hl1 := consensus_next_item_text lexer r0 lexer1 hni
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok item =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h  -- args
  brpair  -- nickname
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true] at h
  brpair  -- identity
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp at h
  | some rid =>
  simp only at h
  brpair
  brpair
  brpair
  brpair
  brpair
  obtain ⟨_ | _, _, h⟩ := bind_eq_ok h
  all_goals obtain ⟨_, hcf', h⟩ := bind_eq_ok h
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf'
  all_goals subst hcf'
  all_goals try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done)
  all_goals try simp only at h
  obtain ⟨ri, hri, h⟩ := bind_eq_ok h
  obtain ⟨⟨r9, lexer2, scan1⟩, hsec, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
  cases u
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨⟨items, ri1⟩, htake, h⟩ := bind_eq_ok h
  have hit : items = scan1.items := by
    simp only [core.mem.take] at htake
    obtain ⟨_, _, htake⟩ := bind_eq_ok htake
    simp only [ok.injEq, Prod.mk.injEq] at htake
    exact htake.1.symm
  subst hit
  have hri' : ri = ⟨none, alloc.vec.Vec.new _, none, none, none, none⟩ := by
    simp [dir.consensus.RouterItems.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at hri
    rw [← hri]
  rw [hri'] at hsec
  refine ⟨lexer1, lexer2, ⟨scan.valid, ⟨none, alloc.vec.Vec.new _, none, none, none, none⟩⟩, scan1, hl1, rfl, rfl, rfl, rfl, rfl, rfl, hsec, ?_⟩
  obtain ⟨r10, hr10, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases hfl : scan1.items.flags with
  | none =>
    rw [hfl] at hr10
    simp only [dir.consensus.required, ok.injEq] at hr10; subst hr10
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | some fb =>
  rw [hfl] at hr10
  simp only [dir.consensus.required, ok.injEq] at hr10; subst hr10
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨r11, hr11, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r11 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok wt =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨r12, hr12, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases hmo : scan1.items.md_digest with
  | none =>
    rw [hmo] at hr12
    simp only [dir.consensus.required, ok.injEq] at hr12; subst hr12
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | some d =>
  rw [hmo] at hr12
  simp only [dir.consensus.required, ok.injEq] at hr12; subst hr12
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨r13, hr13, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases hpo : scan1.items.protocols with
  | none =>
    rw [hpo] at hr13
    simp only [dir.consensus.required, ok.injEq] at hr13; subst hr13
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | some pt =>
  rw [hpo] at hr13
  simp only [dir.consensus.required, ok.injEq] at hr13; subst hr13
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨h, _⟩ := h
  subst h
  exact ⟨rfl, rfl, hr11, rfl, rfl, rfl, rfl⟩

/-! ## Lifting to the entry -/

theorem item_args_ascii {T : Str} {i : dir.lex.Item} (ha : asciiBounded (nats T.val))
    (hin : StrIn i.line T) (hk : KasShape i) : asciiBounded (nats i.args.val) := by
  have hl : asciiBounded (nats i.line.val) := asciiBounded_infix hin ha
  rw [kas_args i hk hl]
  exact asciiBounded_infix (List.drop_suffix _ _).isInfix hl

theorem ascii_s : ascii "s" = [115] := by decide
theorem ascii_v : ascii "v" = [118] := by decide

/-- The flags a router scan holds are the set of an `s` line of `T` (dir-spec §3.4.1), RUNNING
and VALID implied. -/
def FlagsFrom (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  ∀ b : Std.U16, sc.items.flags = some b → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "s" ∧ ∃ ws, Words (nats i.args.val) ws ∧ flagsRefusal ws = none ∧
      b.val = flagsOf (flagBit (ascii "Running") ||| flagBit (ascii "Valid")) ws

theorem router_item_flags_from (T : Str) (ha : asciiBounded (nats T.val)) (s : dir.consensus.RouterScan)
    (i : dir.lex.Item) (hs : FlagsFrom T s) (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => FlagsFrom T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ hx
  rcases router_item_flags s i r s' hx with he | ⟨hkw, imp, b, v1, himp, hfb, he⟩
  · intro b hb; rw [he] at hb; exact hs b hb
  · intro b' hb'
    rw [he] at hb'; simp only [Option.some.injEq] at hb'; subst hb'
    have hargs := item_args_ascii ha hin hk
    obtain ⟨ws, hw, hm⟩ := okSpec_of_eq (flag_bits_spec { rest := i.args } imp (toStr "s") hargs) hfb
    refine ⟨i, hin, by rw [ascii_s]; exact hkw, ws, hw, ?_⟩
    revert hm
    cases hr : flagsRefusal ws with
    | none =>
      rintro ⟨b'', hb'', hv⟩
      simp only [core.result.Result.Ok.injEq] at hb''; subst hb''
      refine ⟨rfl, ?_⟩
      have h3 : flagBit (ascii "Running") ||| flagBit (ascii "Valid") = 3072 := by decide
      rw [hv, himp, h3]
    | some k => cases k <;> intro hm <;> simp at hm

/-- An entry `router_status` returns has the flag set of an `s` line of the text (dir-spec
§3.4.1): the line's words are in lexical order, at most `flagsMax` of them, and the entry's flags
are their bits with RUNNING and VALID, which the client implies for every listed relay. -/
theorem router_status_flags (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "s" ∧
      ∃ ws, Words (nats i.args.val) ws ∧ flagsRefusal ws = none ∧
        rs.flags.val = flagsOf (flagBit (ascii "Running") ||| flagBit (ascii "Valid")) ws := by
  obtain ⟨l1, l2, s0, s1, hl1, -, hf0, -, -, -, -, hsec, hf1, -⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (FlagsFrom lexer.text) l1
    (fun s i hs hin hk => router_item_flags_from lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    (by intro b hb; rw [hf0] at hb; cases hb)) hsec).2
  exact hP rs.flags hf1

/-- The version a router scan holds is the text of a `v` line of `T` after the keyword and its
spaces (dir-spec §3.4.1). -/
def VersionFrom (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  ∀ t : Str, sc.items.version = some t → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "v" ∧ t.val = i.args.val.dropWhile (fun y => isWs y.val)

theorem router_item_version_from (T : Str) (ha : asciiBounded (nats T.val))
    (s : dir.consensus.RouterScan) (i : dir.lex.Item) (hs : VersionFrom T s)
    (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => VersionFrom T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ hx
  rcases router_item_version s i r s' hx with he | ⟨hkw, t, v1, hrem, he⟩
  · intro t ht; rw [he] at ht; exact hs t ht
  · intro t' ht'
    rw [he] at ht'; simp only [Option.some.injEq] at ht'; subst ht'
    have hargs := item_args_ascii ha hin hk
    have ht := okSpec_of_eq (remaining_spec { rest := i.args } hargs) hrem
    exact ⟨i, hin, by rw [ascii_v]; exact hkw, ht⟩

/-- An entry `router_status` returns has no version, or the text of a `v` line of the text after
the keyword and its spaces (dir-spec §3.4.1). -/
theorem router_status_version (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∀ t : Str, rs.version = some t → ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧
      nats i.keyword.val = ascii "v" ∧ t.val = i.args.val.dropWhile (fun y => isWs y.val) := by
  obtain ⟨l1, l2, s0, s1, hl1, -, -, hv0, -, -, -, hsec, -, hv1, -⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (VersionFrom lexer.text) l1
    (fun s i hs hin hk => router_item_version_from lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    (by intro t ht; rw [hv0] at ht; cases ht)) hsec).2
  intro t ht
  rw [hv1] at ht
  exact hP t ht

/-! ## The microdescriptor digest -/

theorem ascii_m : ascii "m" = [109] := by decide

/-- The microdescriptor digest a router scan holds is the base64 of the first argument of an `m`
line of `T` (dir-spec §3.4.1). -/
def MdLine (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  ∀ d, sc.items.md_digest = some d → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "m" ∧ ∃ t : Str, (nextArg (nats i.args.val)).1 = some (nats t.val) ∧
      dir.args.b64_fixed 32#usize t = ok (some d)

/-- An item other than `m` leaves the digest as it was. -/
theorem router_item_md_other (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (hm : nats i.keyword.val ≠ [109])
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.md_digest = s.items.md_digest := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m] at h
  simp only [hm, decide_false, Bool.false_eq_true, ite_false] at h
  crunch
  all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
  all_goals (first
    | rfl
    | (simp; done)
    | (have hc := check_items _ _ _ _ (by assumption); simp [hc]))

theorem router_item_md_line (T : Str) (ha : asciiBounded (nats T.val))
    (s : dir.consensus.RouterScan) (i : dir.lex.Item) (hs : MdLine T s)
    (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => MdLine T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ h
  by_cases hm : nats i.keyword.val = [109]
  · have hargs := item_args_ascii ha hin hk
    unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
    simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, hm, decide_true, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with t | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      have hn := (args_next_ok _ hargs _ t a1 hp).1
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs
      | some dg =>
        simp only at h
        obtain ⟨⟨r1, o1⟩, hon, h⟩ := bind_eq_ok h
        have hof := once_out _ _ _ _ _ hon
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        have hs' : s'.items.md_digest = o1 := by
          cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1 <;>
            subst hcf1 <;> simp only at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
            simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
        intro d hd
        rw [hs'] at hd
        rcases hof with hc | hc
        · exact hs d (by rw [← hc]; exact hd)
        · rw [hc, Option.some.injEq] at hd; subst hd
          exact ⟨i, hin, by rw [ascii_m]; exact hm, t, congrArg Prod.fst hn, ho⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs
  · intro d hd
    rw [router_item_md_other s i r s' hm h] at hd
    exact hs d hd

/-- A `router_status` that returns an entry took its microdescriptor digest from an `m` line of
the text (dir-spec §3.4.1): the digest is the base64 decoding of the line's first argument. -/
theorem router_status_m (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "m" ∧
      ∃ t : Str, (nextArg (nats i.args.val)).1 = some (nats t.val) ∧
        dir.args.b64_fixed 32#usize t = ok (some rs.md_digest) ∧
        _root_.ct_base64.EncodesEither rs.md_digest.val t.val := by
  obtain ⟨l1, l2, s0, s1, hl1, -, -, -, -, -, -, hsec, -, -, -, -, -, hm0, hm1⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (MdLine lexer.text) l1
    (fun s i hs hin hk => router_item_md_line lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    (by intro d hd; rw [hm0] at hd; cases hd)) hsec).2
  obtain ⟨i, hin, hkw, t, hn, ht⟩ := hP rs.md_digest hm1
  exact ⟨i, hin, hkw, t, hn, ht, b64_fixed_some _ _ _ ht⟩

end AnonRpcTor.Proofs.Dir
