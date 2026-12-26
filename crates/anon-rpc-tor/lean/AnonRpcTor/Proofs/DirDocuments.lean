/-
The document iterators `authcerts` and `microdescs` (`src/dir/lex.rs`, `Documents`,
`take_document`) and what each document they yield carries. dir-spec section 1.2 lets a response
hold several documents, each starting at its intro keyword. A parsed document is the netdoc's
`parse_document` from the iterator's position, and its text is the text it was read from. After a
refusal the iterator skips to the next intro keyword or stops. A certificate a later document
parses signs the text from its own start through its `dir-key-certification` line (dir-spec
section 3.1). A microdescriptor has its keys, exit policies and family ids.
-/
import AnonRpcTor.Proofs.DirLifetime
import AnonRpcTor.Proofs.DirCertDigest
import AnonRpcTor.Proofs.DirPolicy

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## A section never moves the lexer back -/

theorem section_step_mono {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.section_step inst l s) (fun x => x.2.1.text = l.text ∧ Inv x.2.1 ∧
      (x.1 = .Ok false → Stops inst x.2.1 x.2.2) ∧ l.position.val ≤ x.2.1.position.val) := by
  unfold dir.lex.section_step
  refine okSpec_bind (okSpec_eq _) (fun r hr => ?_)
  refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
  split
  · rename_i v
    have hrv := hcf v rfl
    subst hrv
    split
    · exact okSpec_ok ⟨rfl, h, fun _ => Or.inl hr, le_refl _⟩
    · rename_i kw
      refine okSpec_bind (okSpec_eq _) (fun b hb => ?_)
      split
      · rename_i hbt
        subst hbt
        exact okSpec_ok ⟨rfl, h, fun _ => Or.inr ⟨kw, hr, hb⟩, le_refl _⟩
      · refine okSpec_bind (okSpec_of_spec (next_item_spec l h ha)) ?_
        rintro ⟨r1, l1⟩ ⟨ht1, hinv1, hle1, -⟩
        okgo
  · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨rfl, h, by
      intro hx2; subst hx2; simp at hx, le_refl _⟩)

/-- `section_stop`, and the lexer it returns is no earlier than the one it started from. -/
theorem section_stop_mono {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text ∧ Inv x.2.1 ∧
      (x.1 = .Ok () → Stops inst x.2.1 x.2.2) ∧ l.position.val ≤ x.2.1.position.val) := by
  refine section_gen inst
    (fun l' s' out op => l'.text = l.text ∧ Inv l' ∧ (op = false → out = .Ok () → Stops inst l' s') ∧
      l.position.val ≤ l'.position.val)
    (fun l' s' out => l'.text = l.text ∧ Inv l' ∧ (out = .Ok () → Stops inst l' s') ∧
      l.position.val ≤ l'.position.val)
    ?_ ?_ l s ⟨rfl, h, by simp, le_refl _⟩
  · rintro l' s' out ⟨ht, hi, -, hle⟩
    refine okSpec_mono (section_step_mono inst l' s' hi (by rw [ht]; exact ha)) ?_
    rintro ⟨r, l'', s''⟩ ⟨ht', hi', hst, hle'⟩
    simp only at ht' hi' hst hle'
    rcases r with b | e
    · cases b
      · exact ⟨ht'.trans ht, hi', fun _ _ => hst rfl, le_trans hle hle'⟩
      · exact ⟨ht'.trans ht, hi', by simp, le_trans hle hle'⟩
    · exact ⟨ht'.trans ht, hi', by simp, le_trans hle hle'⟩
  · rintro l' s' out ⟨ht, hi, hst, hle⟩
    exact ⟨ht, hi, hst rfl, hle⟩

/-! ## A certificate signs the text from its own start -/

/-- What a certificate read from `p` signs: its digest is the SHA-1 of the text from `p` through
the LF that ends a `dir-key-certification` line. -/
def SignedFrom (T : Str) (p : Nat) (c : dir.authcert.AuthCert) : Prop :=
  ∃ pos le, p ≤ pos ∧ pos ≤ le ∧ le < T.length ∧ T.val[le]? = some 10#u8 ∧
    keywordOf (nats (strRange T pos le).val) = some (ascii "dir-key-certification") ∧
    octs c.signed_digest.val = Sha1.Spec.Bytes.sha1 (octs (strRange T p (le + 1)).val)

/-- From the text's start, `SignedFrom` is `SignedText`. -/
theorem signedFrom_zero (T : Str) (c : dir.authcert.AuthCert) (h : SignedFrom T 0 c) :
    SignedText T c := by
  obtain ⟨pos, le, -, hpl, hlt, hlf, hk, hd⟩ := h
  refine ⟨pos, le, hpl, hlt, hlf, hk, ?_⟩
  rw [hd, strRange_val, List.drop_zero, Nat.sub_zero]

theorem take_split_from (t : Str) (p pos le : Nat) (hp : p ≤ pos) (hpl : pos ≤ le)
    (hlt : le < t.length) (hlf : t.val[le]? = some 10#u8) :
    (strRange t p pos).val ++ (strRange t pos le).val ++ [10#u8] = (strRange t p (le + 1)).val := by
  rw [strRange_val, strRange_val, strRange_val]
  have hlt' : le < t.val.length := hlt
  have hx : (t.val.drop p)[le - p]? = some 10#u8 := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' (le_trans hp hpl)]; exact hlf
  have hlen : le - p < (t.val.drop p).length := by simp; omega
  rw [show le + 1 - p = (le - p) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hlen,
    Option.toList_some]
  rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at hx
  rw [hx]
  congr 1
  rw [show le - p = (pos - p) + (le - pos) by omega, List.take_add]
  congr 2
  rw [List.drop_drop]
  congr 1
  omega

theorem certgood_signed_from (T : Str) (p : Nat) (l2 : dir.lex.Lexer) (B : Str)
    (d : Array Std.U8 20#usize) (c : dir.authcert.AuthCert) (ht : l2.text = T) (hi : Inv l2)
    (hp : p ≤ l2.position.val) (hB : B = strRange T p l2.position.val) (hg : CertGood l2 B d)
    (hc : c.signed_digest = d) :
    SignedFrom T p c := by
  obtain ⟨hd, hlt, hlf, hk⟩ := hg
  subst ht hB hc
  refine ⟨l2.position.val, l2.line_end.val, hp, inv_le_end l2 hi, hlt, hlf, hk, ?_⟩
  rw [hd, take_split_from _ _ _ _ hp (inv_le_end l2 hi) hlt hlf]

/-- A certificate `parse_document` accepts from any position signs the text from there through
its `dir-key-certification` line. -/
theorem parse_document_signed_from (l0 : dir.lex.Lexer) (h : Inv l0)
    (ha : asciiBounded (nats (sv l0.text))) :
    OkSpec (dir.authcert.parse_document l0)
      (fun x => ∀ c, x.1 = .Ok c → SignedFrom l0.text l0.position.val c) := by
  unfold dir.authcert.parse_document
  rw [show dir.lex.Lexer.impl.position l0 = ok l0.position from rfl, bind_ok]
  refine okSpec_bind (okSpec_of_spec (next_item_spec l0 h ha)) ?_
  rintro ⟨r, l1⟩ ⟨ht1, hi1, hle1, -, -⟩
  simp only at ht1 hi1 hle1
  have ha1 : asciiBounded (nats (sv l1.text)) := by rw [ht1]; exact ha
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  split
  · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (okSpec_any _) ?_
  rintro ⟨r2, _⟩ _
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  split
  · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (section_stop_mono _ l1 _ hi1 ha1) ?_
  rintro ⟨r4, l2, f1⟩ ⟨ht2, hi2, hst2, hle2⟩
  simp only at ht2 hi2 hst2 hle2
  refine okSpec_bind (branch_ok _) (fun cf4 hcf4 => ?_)
  split
  swap; · okgo
  rename_i u
  have hr4 := hcf4 u rfl
  have hb0 : isCharBoundary l2.text l0.position.val = true := by rw [ht2, ht1]; exact h.2.1
  refine okSpec_bind (okSpec_of_spec (text_since_spec l2 l0.position hi2 (by omega) hb0))
    (fun body hbody => ?_)
  refine okSpec_bind (cert_section l2 f1 body hi2 (by rw [ht2]; exact ha1) (hst2 hr4)) ?_
  rintro ⟨r5, l3, C⟩ hC
  simp only at hC
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  split
  · okgo
  rename_i p hp
  obtain ⟨v, d⟩ := p
  refine okSpec_mono (p := fun x => ∀ c, x.1 = .Ok c → c.signed_digest = d) ?_ ?_
  · okgo
  · intro x hx c hc
    exact certgood_signed_from l0.text l0.position.val l2 body d c (ht2.trans ht1) hi2
      (by omega) (by rw [hbody, ht2, ht1]) (hC v d hp) (hx c hc)

/-! ## Frames -/

theorem authcert_parse_document_frame (l : dir.lex.Lexer) :
    OkSpec (dir.authcert.parse_document l) (fun x => x.2.text = l.text) := by
  unfold dir.authcert.parse_document
  okgo

theorem microdesc_parse_document_frame (l : dir.lex.Lexer) :
    OkSpec (dir.microdesc.parse_document l) (fun x => x.2.text = l.text) := by
  unfold dir.microdesc.parse_document
  okgo

/-- A certificate `parse_document` keeps the text and `Inv`. -/
theorem authcert_parse_document_inv (l0 : dir.lex.Lexer) (h : Inv l0)
    (ha : asciiBounded (nats (sv l0.text))) :
    OkSpec (dir.authcert.parse_document l0) (fun x => x.2.text = l0.text ∧ Inv x.2) := by
  unfold dir.authcert.parse_document
  rw [show dir.lex.Lexer.impl.position l0 = ok l0.position from rfl, bind_ok]
  refine okSpec_bind (okSpec_of_spec (next_item_spec l0 h ha)) ?_
  rintro ⟨r, l1⟩ ⟨ht1, hi1, -, -, -⟩
  simp only at ht1 hi1
  have ha1 : asciiBounded (nats (sv l1.text)) := by rw [ht1]; exact ha
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  split
  · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (okSpec_any _) ?_
  rintro ⟨r2, _⟩ _
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  split
  · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
  refine okSpec_bind (section_stop _ l1 _ hi1 ha1) ?_
  rintro ⟨r4, l2, f1⟩ ⟨ht2, hi2, -⟩
  simp only at ht2 hi2
  have ha2 : asciiBounded (nats (sv l2.text)) := by rw [ht2]; exact ha1
  refine okSpec_bind (branch_ok _) (fun cf4 hcf4 => ?_)
  split
  swap; · okgo
  refine okSpec_bind (okSpec_any _) (fun body _ => ?_)
  refine okSpec_bind (section_stop _ l2 _ hi2 ha2) ?_
  rintro ⟨r5, l3, C⟩ ⟨ht3, hi3, -⟩
  simp only at ht3 hi3
  have e3 : l3.text = l0.text := ht3.trans (ht2.trans ht1)
  okgo

/-! ## Skipping to the next document -/

theorem advance_spec (l : dir.lex.Lexer) (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.advance l) (fun x => x.2.text = l.text ∧ Inv x.2) := by
  unfold dir.lex.advance
  refine okSpec_bind (okSpec_of_spec (next_item_spec l h ha)) ?_
  rintro ⟨r, l1⟩ ⟨ht1, hi1, -⟩
  simp only at ht1 hi1
  rcases r with o | e
  · cases o <;> exact okSpec_ok ⟨ht1, hi1⟩
  · exact okSpec_ok ⟨ht1, hi1⟩

/-- One skip step keeps the text and `Inv`, and finds only an intro keyword. -/
theorem skip_step_spec {T : Type} (N : dir.lex.Netdoc T) (l : dir.lex.Lexer) (h : Inv l)
    (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.skip_step N l) (fun x => x.2.text = l.text ∧ Inv x.2 ∧
      (x.1 = .Found → dir.lex.at_intro N x.2 = ok (some true))) := by
  unfold dir.lex.skip_step
  refine okSpec_bind (okSpec_eq _) (fun o ho => ?_)
  rcases o with _ | b
  · exact okSpec_ok ⟨rfl, h, by intro e; cases e⟩
  · dsimp only
    split
    · rename_i hb
      subst hb
      exact okSpec_ok ⟨rfl, h, fun _ => ho⟩
    · refine okSpec_bind (advance_spec l h ha) ?_
      rintro ⟨b1, l1⟩ ⟨ht1, hi1⟩
      simp only at ht1 hi1
      cases b1 <;> exact okSpec_ok ⟨ht1, hi1, by intro e; cases e⟩

/-- `skip_to_intro` keeps the text and `Inv`; when it reports `true`, the lexer is at an intro
keyword of the netdoc. -/
theorem skip_to_intro_spec {T : Type} (N : dir.lex.Netdoc T) (l : dir.lex.Lexer) (h : Inv l)
    (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.skip_to_intro N l) (fun x => x.2.text = l.text ∧ Inv x.2 ∧
      (x.1 = true → dir.lex.at_intro N x.2 = ok (some true))) := by
  unfold dir.lex.skip_to_intro dir.lex.skip_to_intro_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨t, i, i1, st⟩, hl, h'⟩ := bind_eq_ok hx
  have hbody : ∀ (y : dir.lex.Skip × dir.lex.Lexer), (y.2.text = l.text ∧ Inv y.2 ∧
      (y.1 = .Found → dir.lex.at_intro N y.2 = ok (some true))) → ∀ r',
      dir.lex.skip_to_intro_loop.body N y.1 y.2 = ok r' → match r' with
      | .done z => (let lx : dir.lex.Lexer := ⟨z.1, z.2.1, z.2.2.1⟩
          lx.text = l.text ∧ Inv lx ∧ (z.2.2.2 = .Found → dir.lex.at_intro N lx = ok (some true)))
      | .cont y' => (y'.2.text = l.text ∧ Inv y'.2 ∧
          (y'.1 = .Found → dir.lex.at_intro N y'.2 = ok (some true))) := by
    rintro ⟨st0, lx⟩ ⟨hx1, hx2, hx3⟩ r' hr'
    unfold dir.lex.skip_to_intro_loop.body at hr'
    cases st0 with
    | Next =>
      obtain ⟨⟨st1, l1⟩, h1, hr'⟩ := bind_eq_ok hr'
      have hp := okSpec_of_eq (skip_step_spec N lx hx2 (by rw [hx1]; exact ha)) h1
      obtain ⟨p1, p2, p3⟩ := hp
      have : r' = .cont (st1, l1) := by
        revert hr'; simp; exact Eq.symm
      subst this
      exact ⟨p1.trans hx1, p2, p3⟩
    | Found =>
      have : r' = .done (lx.text, lx.position, lx.line_end, .Found) := by
        revert hr'; simp; exact Eq.symm
      subst this
      exact ⟨hx1, hx2, fun _ => hx3 rfl⟩
    | End =>
      have : r' = .done (lx.text, lx.position, lx.line_end, .End) := by
        revert hr'; simp; exact Eq.symm
      subst this
      exact ⟨hx1, hx2, by intro e; cases e⟩
  obtain ⟨e1, e2, e3⟩ := loop_partial
    (fun (y : dir.lex.Skip × dir.lex.Lexer) => y.2.text = l.text ∧ Inv y.2 ∧
      (y.1 = .Found → dir.lex.at_intro N y.2 = ok (some true)))
    (fun (y : Str × Std.Usize × Std.Usize × dir.lex.Skip) =>
      let lx : dir.lex.Lexer := ⟨y.1, y.2.1, y.2.2.1⟩
      lx.text = l.text ∧ Inv lx ∧ (y.2.2.2 = .Found → dir.lex.at_intro N lx = ok (some true)))
    _ (fun y hy r' hr' => by
      have := hbody y hy r' (by rcases y with ⟨a, b⟩; exact hr')
      cases r' <;> exact this) _ ⟨rfl, h, by intro e; cases e⟩ _ hl
  cases st <;> (have h2 : _ = x := cast ok.injEq h'; subst h2) <;>
    exact ⟨e1, e2, by simp [e3]⟩

/-! ## The iterator -/

/-- What the iterator keeps: its lexer reads the text it was made from, and meets `Inv`. -/
def DocInv {T : Type} (text : Str) (ds : dir.lex.Documents T) : Prop :=
  ds.lexer.text = text ∧ Lexer.Inv ds.lexer

/-- A netdoc whose `parse_document` keeps the text and `Inv`. -/
def KeepsInv {T : Type} (N : dir.lex.Netdoc T) : Prop :=
  ∀ l, Lexer.Inv l → asciiBounded (nats (sv l.text)) →
    OkSpec (N.parse_document l) (fun x => x.2.text = l.text ∧ Lexer.Inv x.2)

/-- `take_document` keeps `DocInv`. After a refusal, unless it has stopped, the iterator is at an
intro keyword of the netdoc: the next document starts where a document of its type starts. -/
theorem take_document_spec {T : Type} (N : dir.lex.Netdoc T) (hN : KeepsInv N) (text : Str)
    (ha : asciiBounded (nats (sv text))) (ds : dir.lex.Documents T) (hd : DocInv text ds) :
    OkSpec (dir.lex.take_document N ds) (fun x => DocInv text x.2 ∧
      ∀ doc e, x.1 = some doc → doc.parsed = .Err e →
        x.2.finished = true ∨ dir.lex.at_intro N x.2.lexer = ok (some true)) := by
  obtain ⟨ht, hI⟩ := hd
  have hal : asciiBounded (nats (sv ds.lexer.text)) := by rw [ht]; exact ha
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨o, ds'⟩ h
  unfold dir.lex.take_document at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨ht, hI⟩, by intro doc e hdoc; cases hdoc⟩
  simp only [bind_tc_eq, AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
  obtain ⟨start, -, i, -, m, -, h⟩ := h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨ht, hI⟩, fun _ _ _ _ => Or.inl rfl⟩
  simp only [bind_tc_eq, AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
  obtain ⟨⟨o1, lx⟩, hnd, h⟩ := h
  -- what `next_document` returns
  have hnd' : lx.text = text ∧ Lexer.Inv lx := by
    unfold dir.lex.next_document at hnd
    obtain ⟨pk, -, hnd⟩ := bind_eq_ok hnd
    rcases pk with ok' | e
    · cases ok' with
      | none => simp only [ok.injEq, Prod.mk.injEq] at hnd; rw [← hnd.2]; exact ⟨ht, hI⟩
      | some k =>
        obtain ⟨⟨r1, l1⟩, h1, hnd⟩ := bind_eq_ok hnd
        have hnd2 : (some r1, l1) = (o1, lx) := cast ok.injEq hnd
        rw [Prod.mk.injEq] at hnd2
        rw [← hnd2.2]
        obtain ⟨e1, e2⟩ := okSpec_of_eq (hN _ hI hal) h1
        exact ⟨e1.trans ht, e2⟩
    · simp only [ok.injEq, Prod.mk.injEq] at hnd; rw [← hnd.2]; exact ⟨ht, hI⟩
  obtain ⟨hlt, hli⟩ := hnd'
  have hall : asciiBounded (nats (sv lx.text)) := by rw [hlt]; exact ha
  simp only [Std.uncurry_apply_pair, AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
  obtain ⟨cf, hcf, h⟩ := h
  cases o1 with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf
    subst hcf
    simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      bind_ok, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨ht, hI⟩, by intro doc e hdoc; cases hdoc⟩
  | some r =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    cases r with
    | Ok t' =>
      simp only [bind_ok, Std.uncurry_apply_pair, AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨hlt, hli⟩, by intro doc e hdoc hp; simp only [Option.some.injEq] at hdoc; subst hdoc; cases hp⟩
    | Err e0 =>
      simp only [AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
      obtain ⟨⟨b, l2⟩, hb, h⟩ := h
      obtain ⟨⟨b1, l3⟩, hsk, hb⟩ := hb
      have hb2 : (decide ¬b1 = true, l3) = (b, l2) := cast ok.injEq hb
      rw [Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      obtain ⟨s1, s2, s3⟩ := okSpec_of_eq (skip_to_intro_spec N lx hli hall) hsk
      simp only at s1 s2 s3
      simp only [Std.uncurry_apply_pair, AnonRpcTor.Proofs.OnionInnerParse.bind_eq_ok_iff'] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨s1.trans hlt, s2⟩, fun doc e _ _ => ?_⟩
      cases b1
      · exact Or.inl rfl
      · exact Or.inr (s3 rfl)

set_option maxHeartbeats 2000000 in
/-- A microdescriptor `parse_document` keeps the text and `Inv`. -/
theorem microdesc_parse_document_inv (l0 : dir.lex.Lexer) (h : Lexer.Inv l0)
    (ha : asciiBounded (nats (sv l0.text))) :
    OkSpec (dir.microdesc.parse_document l0) (fun x => x.2.text = l0.text ∧ Lexer.Inv x.2) := by
  unfold dir.microdesc.parse_document
  refine okSpec_bind (okSpec_of_spec (next_item_spec l0 h ha)) ?_
  rintro ⟨r, l1⟩ ⟨ht1, hi1, -, -, -⟩
  simp only at ht1 hi1
  have ha1 : asciiBounded (nats (sv l1.text)) := by rw [ht1]; exact ha
  okgo [(section_stop _ l1 _ hi1 ha1)]

theorem authcert_keeps : KeepsInv dir.authcert.AuthCert.Insts.Anon_rpc_torDirLexNetdoc :=
  fun l h ha => authcert_parse_document_inv l h ha

theorem microdesc_keeps : KeepsInv dir.microdesc.Microdesc.Insts.Anon_rpc_torDirLexNetdoc :=
  fun l h ha => microdesc_parse_document_inv l h ha

/-- `authcerts` starts at the text's start, with `DocInv`. -/
theorem authcerts_spec (text : Str) :
    OkSpec (dir.authcert.authcerts text) (fun ds => DocInv text ds ∧
      ds.lexer.position.val = 0 ∧ ds.finished = false) := by
  unfold dir.authcert.authcerts dir.lex.Documents.new
  refine (okSpec_iff _ _).mpr ?_
  intro ds h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, hd⟩ := bind_eq_ok hd
  have hl' := okSpec_of_eq (okSpec_of_spec (Lexer.new_spec text)) hl
  simp only [ok.injEq] at hd h
  subst hd h
  exact ⟨⟨hl'.1, hl'.2.2⟩, hl'.2.1, rfl⟩

/-- `microdescs` starts at the text's start, with `DocInv`. -/
theorem microdescs_spec (text : Str) :
    OkSpec (dir.microdesc.microdescs text) (fun ds => DocInv text ds ∧
      ds.lexer.position.val = 0 ∧ ds.finished = false) := by
  unfold dir.microdesc.microdescs dir.lex.Documents.new
  refine (okSpec_iff _ _).mpr ?_
  intro ds h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, hd⟩ := bind_eq_ok hd
  have hl' := okSpec_of_eq (okSpec_of_spec (Lexer.new_spec text)) hl
  simp only [ok.injEq] at hd h
  subst hd h
  exact ⟨⟨hl'.1, hl'.2.2⟩, hl'.2.1, rfl⟩

/-- A certificate the iterator yields signs the text from the iterator's position, which is where
the document's text starts, through its `dir-key-certification` line. -/
theorem authcert_document_signed (text : Str) (ha : asciiBounded (nats (sv text)))
    (ds ds' : dir.lex.Documents dir.authcert.AuthCert) (hd : DocInv text ds)
    (doc : dir.lex.Document dir.authcert.AuthCert) (c : dir.authcert.AuthCert)
    (h : dir.lex.take_document dir.authcert.AuthCert.Insts.Anon_rpc_torDirLexNetdoc ds =
      ok (some doc, ds')) (hp : doc.parsed = .Ok c) :
    SignedFrom text ds.lexer.position.val c := by
  obtain ⟨-, l', hpd, -⟩ := AnonRpcTor.Proofs.DirLifetime.take_document_ok _ _ _ _ _ h hp
  obtain ⟨ht, hI⟩ := hd
  have := okSpec_of_eq (parse_document_signed_from ds.lexer hI (by rw [ht]; exact ha)) hpd c rfl
  rwa [ht] at this

/-- A microdescriptor the iterator yields has the keys `parse_document_keys` states and the
policies and family ids `parse_document_fields` states. -/
theorem microdesc_document_ok (ds ds' : dir.lex.Documents dir.microdesc.Microdesc)
    (doc : dir.lex.Document dir.microdesc.Microdesc) (md : dir.microdesc.Microdesc)
    (h : dir.lex.take_document dir.microdesc.Microdesc.Insts.Anon_rpc_torDirLexNetdoc ds =
      ok (some doc, ds')) (hp : doc.parsed = .Ok md) :
    ∃ l', dir.microdesc.parse_document ds.lexer = ok (.Ok md, l') ∧
    ((∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ntor_onion_key) ∧
      _root_.ct_base64.EncodesEither md.ntor_onion_key.val t.val) ∧
    (∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ed25519_id) ∧
      _root_.ct_base64.EncodesEither md.ed25519_id.val t.val)) := by
  obtain ⟨-, l', hpd, -⟩ := AnonRpcTor.Proofs.DirLifetime.take_document_ok _ _ _ _ _ h hp
  exact ⟨l', hpd, parse_document_keys _ _ _ hpd⟩

/-- A microdescriptor `Microdesc::parse` accepts is `parse_document` from the start of that very
text, so `parse_document_keys` and `parse_document_fields` (with the text's `asciiBounded`) hold
of it. -/
theorem microdesc_parse_document (text : Str) (md : dir.microdesc.Microdesc)
    (h : dir.microdesc.Microdesc.parse text = ok (.Ok md)) :
    ∃ l l', l.text = text ∧ l.position.val = 0 ∧
      dir.microdesc.parse_document l = ok (.Ok md, l') := by
  unfold dir.microdesc.Microdesc.parse at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨-, l, l', hl, hpd, -⟩ := AnonRpcTor.Proofs.DirLifetime.parse_single_ok _ _ _ _ h
  have hl' := okSpec_of_eq (okSpec_of_spec (Lexer.new_spec text)) hl
  exact ⟨l, l', hl'.1, hl'.2.1, hpd⟩

/-! ## A verified certificate's keys -/

/-- `VerifiedAuthCert::cert` is the certificate `verify` checked. -/
theorem verified_cert_spec (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert) (h : dir.authcert.AuthCert.verify c now = ok (.Ok v)) :
    dir.authcert.VerifiedAuthCert.impl.cert v = ok c := by
  obtain ⟨_, _, _, hc, -⟩ := authcert_verify_correct c now v h
  rw [← hc]; rfl

/-- Of a certificate `verify` accepts: the identity key's DER hashes (SHA-1) to the fingerprint
of a trusted authority, the signing key's DER hashes to the verified signing key digest, and
`signing_key_digest` returns that digest (dir-spec section 3.1, `fingerprint`). -/
theorem verified_keys (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert) (h : dir.authcert.AuthCert.verify c now = ok (.Ok v)) :
    (∃ der, dir.authcert.AuthCert.identity_key_der c = ok der ∧
      octs c.fingerprint.val = Sha1.Spec.Bytes.sha1 (octs der.val)) ∧
    (∃ der, dir.authcert.AuthCert.signing_key_der c = ok der ∧
      octs v.signing_key_digest.val = Sha1.Spec.Bytes.sha1 (octs der.val)) ∧
    dir.authcert.AuthCert.signing_key_digest c = ok v.signing_key_digest := by
  obtain ⟨_, _, _, _, hid, -, -, -, hsk⟩ := authcert_verify_correct c now v h
  obtain ⟨_, _, _, _, -, -, -, -, hdig⟩ := authcert_verify_sound c now v h
  exact ⟨hid, hsk, hdig⟩

end AnonRpcTor.Proofs.Dir
