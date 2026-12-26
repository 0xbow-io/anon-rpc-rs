/-
An authority key certificate's `signed_digest` (`src/dir/authcert.rs`) is the SHA-1 of the
certificate's text from its start through the `dir-key-certification` line and its LF (dir-spec
§3.1), so `authcert_verify_correct`'s RSA check is over the text the document carries.
-/
import AnonRpcTor.Proofs.DirLexItem

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

/-- `section` keeps any invariant of its loop state that each step keeps; `Post` holds when the
loop ends. -/
theorem section_gen {S : Type} (inst : dir.lex.Section S)
    (I : dir.lex.Lexer → S → core.result.Result Unit dir.ParseError → Bool → Prop)
    (Post : dir.lex.Lexer → S → core.result.Result Unit dir.ParseError → Prop)
    (hstep : ∀ l s out, I l s out true → OkSpec (dir.lex.section_step inst l s) (fun x =>
      match x.1 with
      | .Ok true => I x.2.1 x.2.2 out true
      | .Ok false => I x.2.1 x.2.2 out false
      | .Err e => I x.2.1 x.2.2 (.Err e) false))
    (hdone : ∀ l s out, I l s out false → Post l s out)
    (l : dir.lex.Lexer) (s : S) (h0 : I l s (.Ok ()) true) :
    OkSpec (dir.lex.section inst l s) (fun x => Post x.2.1 x.2.2 x.1) := by
  unfold dir.lex.section dir.lex.section_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨t, i, i1, s1, o⟩, hl, h⟩ := bind_eq_ok hx
  change ok (o, ({ text := t, position := i, line_end := i1 } : dir.lex.Lexer), s1) = ok x at h
  rw [ok.injEq] at h
  subst h
  refine loop_partial
    (fun (x : dir.lex.Lexer × S × core.result.Result Unit dir.ParseError × Bool) =>
      I x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun (y : Str × Std.Usize × Std.Usize × S × core.result.Result Unit dir.ParseError) =>
      Post ⟨y.1, y.2.1, y.2.2.1⟩ y.2.2.2.1 y.2.2.2.2) _ ?_ _ h0 _ hl
  rintro ⟨lx, sx, ox, opx⟩ hI r' hr'
  unfold dir.lex.section_loop.body at hr'
  cases opx with
  | false =>
    simp at hr'; subst hr'
    exact hdone lx sx ox hI
  | true =>
    simp only [ite_true] at hr'
    obtain ⟨⟨r3, l3, s3⟩, h3, hr'⟩ := bind_eq_ok hr'
    have hp := okSpec_of_eq (hstep lx sx ox hI) h3
    cases r3 with
    | Ok b =>
      cases b <;> simp at hr' <;> subst hr' <;> exact hp
    | Err e => simp at hr'; subst hr'; exact hp

/-- The section stops at a line with no keyword left or with a keyword it stops at. -/
def Stops {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S) : Prop :=
  dir.lex.Lexer.peek_keyword l = ok (.Ok none) ∨
    ∃ kw, dir.lex.Lexer.peek_keyword l = ok (.Ok (some kw)) ∧ inst.stops_at s kw = ok true

/-- One step of a section keeps the text and `Inv`, and stops only where `Stops` holds. -/
theorem section_step_stop {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.section_step inst l s) (fun x => x.2.1.text = l.text ∧ Inv x.2.1 ∧
      (x.1 = .Ok false → Stops inst x.2.1 x.2.2)) := by
  unfold dir.lex.section_step
  refine okSpec_bind (okSpec_eq _) (fun r hr => ?_)
  refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
  split
  · rename_i v
    have hrv := hcf v rfl
    subst hrv
    split
    · exact okSpec_ok ⟨rfl, h, fun _ => Or.inl hr⟩
    · rename_i kw
      refine okSpec_bind (okSpec_eq _) (fun b hb => ?_)
      split
      · rename_i hbt
        subst hbt
        exact okSpec_ok ⟨rfl, h, fun _ => Or.inr ⟨kw, hr, hb⟩⟩
      · refine okSpec_bind (okSpec_of_spec (next_item_spec l h ha)) ?_
        rintro ⟨r1, l1⟩ ⟨ht1, hinv1, -⟩
        okgo
  · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨rfl, h, by
      intro hx2; subst hx2; simp at hx⟩)


/-- `args::object` returns data only for an item with an object. -/
theorem args_object_some (i : dir.lex.Item) (k a b : Str) :
    OkSpec (dir.args.object i k a b) (fun r => ∀ v, r = .Ok v → i.object ≠ none) := by
  unfold dir.args.object
  split
  · exact okSpec_ok (by rintro v ⟨⟩)
  · rename_i o ho
    refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
    split
    · refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
      split
      · exact okSpec_ok (by rintro v ⟨⟩)
      · exact okSpec_ok (fun _ _ => by rw [ho]; simp)
    · exact okSpec_ok (fun _ _ => by rw [ho]; simp)

/-- The certification item, before one is found: it records the SHA-1 of the body, the item's
line and an LF, and only for an item with an object; a `dir-key-certification` item it accepts is
recorded. -/
theorem cert_item_none (C : dir.authcert.Certification) (i : dir.lex.Item) (hC : C.found = none) :
    OkSpec (dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.item C i) (fun x =>
      x.2.body = C.body ∧
      (∀ v d, x.2.found = some (v, d) → i.object ≠ none ∧
        octs d.val = Sha1.Spec.Bytes.sha1 (octs (C.body.val ++ i.line.val ++ [10#u8]))) ∧
      (x.1 = .Ok () → sv i.keyword = sv dir.authcert.CERTIFICATION → x.2.found ≠ none)) := by
  unfold dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.item
  rw [str_ne_eq, bind_ok]
  by_cases hk : sv i.keyword = sv dir.authcert.CERTIFICATION
  · simp only [hk, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
    refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
    refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
    split
    · refine okSpec_bind (args_object_some _ _ _ _) (fun r1 hr1 => ?_)
      refine okSpec_bind (branch_ok _) (fun cf1 hcf1 => ?_)
      split
      · rename_i val
        have hobj := hr1 val (hcf1 val rfl)
        refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
        refine okSpec_bind (branch_ok _) (fun cf2 _ => ?_)
        split
        · refine okSpec_bind (okSpec_of_spec Sha1.new_spec) (fun h0 hA0 => ?_)
          rw [as_bytes_bind]
          refine okSpec_bind (okSpec_of_spec (Sha1.update_spec [] h0 _ hA0)) (fun h1 hA1 => ?_)
          rw [as_bytes_bind]
          refine okSpec_bind (okSpec_of_spec (Sha1.update_spec _ h1 _ hA1)) (fun h2 hA2 => ?_)
          rw [show lift (Array.to_slice (Array.make 1#usize [10#u8])) =
            ok (Array.to_slice (Array.make 1#usize [10#u8])) from rfl, bind_ok]
          refine okSpec_bind (okSpec_of_spec (Sha1.update_spec _ h2 _ hA2)) (fun h3 hA3 => ?_)
          refine okSpec_bind (okSpec_of_spec (Sha1.finalize_spec _ h3 hA3)) (fun a1 ha1 => ?_)
          rw [hC]
          simp only [dir.authcert.once, core.option.Option.is_some, Option.isSome_none,
            Bool.false_eq_true, ite_false, bind_ok]
          refine okSpec_ok (x := ((.Ok () : core.result.Result Unit dir.ParseError),
            ({ body := C.body, found := some (val, a1) } : dir.authcert.Certification))) ?_
          refine ⟨rfl, ?_, fun _ _ => by simp⟩
          rintro v d hvd
          simp only [Option.some.injEq, Prod.mk.injEq] at hvd
          obtain ⟨rfl, rfl⟩ := hvd
          refine ⟨hobj, ?_⟩
          simp only [octs, ← sha1_w8]
          rw [ha1, Sha1.SpecBytes.sha1_eq, List.nil_append]
          rfl
        · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨rfl, by simp [hC],
            by intro hx2; subst hx2; simp at hx⟩)
      · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨rfl, by simp [hC],
          by intro hx2; subst hx2; simp at hx⟩)
    · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨rfl, by simp [hC],
        by intro hx2; subst hx2; simp at hx⟩)
  · simp only [hk, not_false_eq_true, decide_true, ite_true]
    exact okSpec_ok ⟨rfl, by simp [hC], fun _ h => h.elim⟩

theorem once_some {T : Type} (p : T) (v : T) (k : Str) :
    OkSpec (dir.authcert.once (some p) v k) (fun x => x.2 = some p) := by
  unfold dir.authcert.once
  exact okSpec_ok rfl

/-- The certification item, once one is found, keeps it and the body. -/
theorem cert_item_some (C : dir.authcert.Certification) (i : dir.lex.Item) (p)
    (hC : C.found = some p) :
    OkSpec (dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.item C i) (fun x =>
      x.2.body = C.body ∧ x.2.found = some p) := by
  unfold dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.item
  rw [hC]
  okgo [(once_some _ _ _)]

theorem okSpec_and {α : Type} {m : Result α} {p q : α → Prop} (h1 : OkSpec m p)
    (h2 : OkSpec m q) : OkSpec m (fun a => p a ∧ q a) :=
  (okSpec_iff _ _).mpr (fun _ hm => ⟨okSpec_of_eq h1 hm, okSpec_of_eq h2 hm⟩)

/-- A section keeps the text and `Inv`, and when it ends without an error it stops where
`Stops` holds. -/
theorem section_stop {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (h : Inv l) (ha : asciiBounded (nats (sv l.text))) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text ∧ Inv x.2.1 ∧
      (x.1 = .Ok () → Stops inst x.2.1 x.2.2)) := by
  refine section_gen inst
    (fun l' s' out op => l'.text = l.text ∧ Inv l' ∧ (op = false → out = .Ok () → Stops inst l' s'))
    (fun l' s' out => l'.text = l.text ∧ Inv l' ∧ (out = .Ok () → Stops inst l' s'))
    ?_ ?_ l s ⟨rfl, h, by simp⟩
  · rintro l' s' out ⟨ht, hi, -⟩
    refine okSpec_mono (section_step_stop inst l' s' hi (by rw [ht]; exact ha)) ?_
    rintro ⟨r, l'', s''⟩ ⟨ht', hi', hst⟩
    simp only at ht' hi' hst
    rcases r with b | e
    · cases b
      · exact ⟨ht'.trans ht, hi', fun _ _ => hst rfl⟩
      · exact ⟨ht'.trans ht, hi', by simp⟩
    · exact ⟨ht'.trans ht, hi', by simp⟩
  · rintro l' s' out ⟨ht, hi, hst⟩
    exact ⟨ht, hi, hst rfl⟩

/-- Where a section stops, its step returns `Ok false` and changes nothing. -/
theorem stops_step {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (h : Stops inst l s) : dir.lex.section_step inst l s = ok (.Ok false, l, s) := by
  unfold dir.lex.section_step
  rcases h with hpk | ⟨kw, hpk, hb⟩
  · rw [hpk, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · rw [hpk, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hb, ite_true]

theorem intro_cert_ne : sv dir.authcert.CERTIFICATION ≠ sv dir.authcert.INTRO := by
  unfold dir.authcert.CERTIFICATION dir.authcert.INTRO sv; decide +kernel

theorem cert_val : nats (sv dir.authcert.CERTIFICATION) = ascii "dir-key-certification" := by
  unfold dir.authcert.CERTIFICATION sv; decide +kernel

/-- The fields section stops at `dir-key-certificate-version` or `dir-key-certification`. -/
theorem fields_stops_at (f : dir.authcert.Fields) (kw : Str)
    (h : dir.authcert.Fields.Insts.Anon_rpc_torDirLexSection.stops_at f kw = ok true) :
    sv kw = sv dir.authcert.INTRO ∨ sv kw = sv dir.authcert.CERTIFICATION := by
  unfold dir.authcert.Fields.Insts.Anon_rpc_torDirLexSection.stops_at at h
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at h
  by_cases h1 : kw.val = dir.authcert.INTRO.val
  · exact Or.inl h1
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, ok.injEq,
      decide_eq_true_eq] at h
    exact Or.inr h

/-- An item `nextItem` reads with an object ends its line with an LF: the line's end is inside
the text, at an LF. -/
theorem object_line_lf (l : dir.lex.Lexer) (h : Inv l) (it : Item) (q : Nat)
    (hni : nextItem (nats (sv l.text)) l.position.val = (.ok (some it), q))
    (hobj : it.object ≠ none) :
    l.line_end.val < l.text.length ∧ l.text.val[l.line_end.val]? = some 10#u8 := by
  obtain ⟨hp, hb, he⟩ := h
  by_cases hge : (sv l.text).length ≤ l.position.val
  · have hnil : (sv l.text).drop l.position.val = [] := List.drop_eq_nil_of_le hge
    unfold nextItem at hni
    rw [← nats_drop, hnil] at hni
    simp [nats, peekLine] at hni
  · have hne : nats (l.text.val.drop l.position.val) ≠ [] := by
      simp [nats, sv] at hge ⊢; omega
    have hbs : strBoundary l.text l.position.val = true := hb
    cases hk : (l.text.val.drop l.position.val).findIdx? (fun b => b.val == 0x0A) with
    | none =>
      exfalso
      unfold nextItem at hni
      rw [← nats_drop] at hni
      have hpk : peekLine (nats ((sv l.text).drop l.position.val)) =
          some (nats ((sv l.text).drop l.position.val),
            (nats ((sv l.text).drop l.position.val)).length) := by
        show peekLine (nats (l.text.val.drop l.position.val)) = _
        simp only [peekLine, hne, ite_false, findIdx_nats, hk]
        rfl
      rw [hpk] at hni
      simp only at hni
      split at hni
      · simp at hni
      · have hdrop : List.drop (l.position.val + (nats ((sv l.text).drop l.position.val)).length)
            (nats (sv l.text)) = [] := by
          simp [nats, sv]; omega
        rw [hdrop] at hni
        simp only [List.head?_nil, reduceCtorEq, ite_false, Prod.mk.injEq, Except.ok.injEq,
          Option.some.injEq] at hni
        exact hobj (by rw [← hni.1])
    | some k =>
      obtain ⟨hklt, hkv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
      simp only [List.length_drop] at hklt
      have hle : l.line_end.val = l.position.val + k := by rw [he]; simp [nl, hbs, hk]
      refine ⟨by rw [hle]; simp only [Slice.length]; omega, ?_⟩
      rw [hle]
      have hx : l.text.val[l.position.val + k]? = some (l.text.val.drop l.position.val)[k] := by
        rw [List.getElem_drop]; exact List.getElem?_eq_getElem _
      rw [hx]
      congr 1
      apply UScalar.eq_of_val_eq
      simpa using hkv

/-- `nextItem`'s item has the keyword `keywordOf` takes from the line at the position. -/
theorem nextItem_keyword (t : List Nat) (pos : Nat) (L : List Nat) (n : Nat) (k : List Nat)
    (hpk : peekLine (t.drop pos) = some (L, n)) (hk : keywordOf L = some k) (it : Item) (q : Nat)
    (h : nextItem t pos = (.ok (some it), q)) : it.keyword = k := by
  unfold nextItem at h
  rw [hpk] at h
  simp only [hk] at h
  split at h
  · split at h
    · simp at h
    · simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
      rw [← h.1]
  · simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
    rw [← h.1]

/-- The certification section's record: the SHA-1 of the body, the line at `l2` and an LF, where
that line ends at an LF of the text and has the keyword `dir-key-certification`. -/
def CertGood (l2 : dir.lex.Lexer) (B : Str) (d : Array Std.U8 20#usize) : Prop :=
  octs d.val = Sha1.Spec.Bytes.sha1 (octs (B.val ++
    (strRange l2.text l2.position.val l2.line_end.val).val ++ [10#u8])) ∧
  l2.line_end.val < l2.text.length ∧ l2.text.val[l2.line_end.val]? = some 10#u8 ∧
  keywordOf (nats (strRange l2.text l2.position.val l2.line_end.val).val) =
    some (ascii "dir-key-certification")

/-- The certification section's loop state: until a certification is recorded the lexer is still
at `l2`, and a recorded one is `CertGood`. -/
def CertInv (l2 : dir.lex.Lexer) (B : Str) (l : dir.lex.Lexer) (C : dir.authcert.Certification)
    (_out : core.result.Result Unit dir.ParseError) (op : Bool) : Prop :=
  l.text = l2.text ∧ Inv l ∧ C.body = B ∧ (∀ v d, C.found = some (v, d) → CertGood l2 B d) ∧
    (C.found = none → op = true → l = l2)

theorem cert_stops_at (C : dir.authcert.Certification) (kw : Str) :
    dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.stops_at C kw =
      ok (decide (sv kw = sv dir.authcert.INTRO)) := by
  unfold dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.stops_at
  rfl

theorem cert_step (l2 : dir.lex.Lexer) (f : dir.authcert.Fields) (B : Str) (h2 : Inv l2)
    (ha : asciiBounded (nats (sv l2.text)))
    (hst : Stops dir.authcert.Fields.Insts.Anon_rpc_torDirLexSection l2 f)
    (l : dir.lex.Lexer) (C : dir.authcert.Certification) (out : core.result.Result Unit dir.ParseError)
    (hJ : CertInv l2 B l C out true) :
    OkSpec (dir.lex.section_step dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection l C)
      (fun x => match x.1 with
        | .Ok true => CertInv l2 B x.2.1 x.2.2 out true
        | .Ok false => CertInv l2 B x.2.1 x.2.2 out false
        | .Err e => CertInv l2 B x.2.1 x.2.2 (.Err e) false) := by
  obtain ⟨ht, hi, hb, hg, hn⟩ := hJ
  have ha' : asciiBounded (nats (sv l.text)) := by rw [ht]; exact ha
  cases hf : C.found with
  | some p =>
    have A := section_step_stop dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection l C hi ha'
    have Bp := section_step_frame dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection
      (fun C' => C'.body = B ∧ C'.found = some p)
      (fun s i ⟨h1, h2⟩ => okSpec_mono (cert_item_some s i p h2)
        (fun x ⟨e1, e2⟩ => ⟨e1.trans h1, e2⟩)) l C ⟨hb, hf⟩
    refine okSpec_mono (okSpec_and A Bp) ?_
    rintro ⟨r, l', C'⟩ ⟨⟨ht', hi', -⟩, -, hb', hf'⟩
    simp only at ht' hi' hb' hf'
    have hg' : ∀ v d, C'.found = some (v, d) → CertGood l2 B d := by
      intro v d hvd; rw [hf'] at hvd; exact hg v d (by rw [hf]; exact hvd)
    have hn' : ∀ op, C'.found = none → op = true → l' = l2 := by
      intro _ hnone; rw [hf'] at hnone; cases hnone
    rcases r with (_ | _) | e
    · exact ⟨ht'.trans ht, hi', hb', hg', hn' _⟩
    · exact ⟨ht'.trans ht, hi', hb', hg', hn' _⟩
    · exact ⟨ht'.trans ht, hi', hb', hg', hn' _⟩
  | none =>
    have hl := hn hf rfl
    subst hl
    have hdone : Stops dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection l C →
        OkSpec (dir.lex.section_step dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection l C)
          (fun x => match x.1 with
            | .Ok true => CertInv l B x.2.1 x.2.2 out true
            | .Ok false => CertInv l B x.2.1 x.2.2 out false
            | .Err e => CertInv l B x.2.1 x.2.2 (.Err e) false) := by
      intro hs
      rw [stops_step _ _ _ hs]
      exact okSpec_ok ⟨rfl, hi, hb, by simp [hf], by simp⟩
    rcases hst with hpk | ⟨kw, hpk, hkw⟩
    · exact hdone (Or.inl hpk)
    · rcases fields_stops_at f kw hkw with hI | hCe
      · exact hdone (Or.inr ⟨kw, hpk, (cert_stops_at C kw).trans (by simp [hI])⟩)
      · have hpos : l.position.val < (sv l.text).length := by
          by_contra hge
          obtain ⟨r, hr, hkm⟩ := spec_ok_exists (peek_keyword_spec l hi ha)
          rw [hpk, ok.injEq] at hr
          subst hr
          have hnil : (sv l.text).drop l.position.val = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil] at hkm
          simp [KeywordMatch, nats, peekLine] at hkm
        obtain ⟨i0, n, -, -, hpkl, -, -⟩ := line_at l hi ha hpos
        obtain ⟨r, hr, hkm⟩ := spec_ok_exists (peek_keyword_spec l hi ha)
        rw [hpk, ok.injEq] at hr
        subst hr
        rw [hpkl] at hkm
        simp only [KeywordMatch] at hkm
        obtain ⟨k, hkS, hkk⟩ : ∃ k, keywordOf (nats (sv (strRange l.text l.position.val
            l.line_end.val))) = some k ∧ nats (sv kw) = k := by
          split at hkm
          · cases hkm
          · rename_i k hk
            obtain ⟨s, hs, hsk⟩ := hkm
            cases hs
            exact ⟨k, hk, hsk⟩
        unfold dir.lex.section_step
        rw [hpk, bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hstp : dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection.stops_at C kw =
            ok false := by
          rw [cert_stops_at, hCe]; simp [intro_cert_ne]
        simp only [hstp, bind_ok,
          Bool.false_eq_true, ite_false]
        refine okSpec_bind (okSpec_of_spec (next_item_spec l hi ha)) ?_
        rintro ⟨r1, l1⟩ ⟨ht1, hi1, -, hm, hline⟩
        simp only at ht1 hi1 hm hline
        refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
        split
        · rename_i v
          have hr1 := hcf v rfl
          split
          · exact okSpec_ok ⟨ht1, hi1, hb, by simp [hf], by simp⟩
          · rename_i i
            cases hni : nextItem (nats (sv l.text)) l.position.val with
            | mk m q =>
            rw [hni] at hm
            simp only [ItemMatch] at hm
            obtain ⟨-, hm⟩ := hm
            rcases m with e | _ | it
            · rw [hr1] at hm; cases hm
            · rw [hr1] at hm; cases hm
            · obtain ⟨i', hi', hii⟩ := hm
              rw [hr1] at hi'
              cases hi'
              have hkwi : sv i.keyword = sv dir.authcert.CERTIFICATION := by
                have h1 := hii.1
                have h2 := nextItem_keyword _ _ _ _ _ (by rw [← nats_drop]; exact hpkl) hkS it q hni
                apply nats_inj'.mp
                rw [h1, h2, ← hkk, hCe]
              have hobj : i.object ≠ none → it.object ≠ none := by
                intro hob hit
                have h4 := hii.2.2.2
                rw [hit] at h4
                cases hio : i.object with
                | none => exact hob hio
                | some _ => rw [hio] at h4; exact h4
              refine okSpec_bind (cert_item_none C i hf) ?_
              rintro ⟨r2, C'⟩ ⟨hb', hgood, hrec⟩
              simp only at hb' hgood hrec
              have hg' : ∀ v d, C'.found = some (v, d) → CertGood l B d := by
                intro v d hvd
                obtain ⟨hob, hd⟩ := hgood v d hvd
                obtain ⟨hlt, hlf⟩ := object_line_lf l hi it q hni (hobj hob)
                refine ⟨?_, hlt, hlf, ?_⟩
                · rw [hd, hb, hline i hr1]
                · have : keywordOf (nats (strRange l.text l.position.val l.line_end.val).val) =
                      some k := hkS
                  rw [this, ← hkk, hCe, cert_val]
              refine okSpec_bind (branch_ok _) (fun cf2 hcf2 => ?_)
              split
              · rename_i u
                have hr2 := hcf2 u rfl
                exact okSpec_ok ⟨ht1, hi1, hb'.trans hb, hg',
                  fun hnone => absurd hnone (hrec (by rw [hr2]) hkwi)⟩
              · exact okSpec_bind (okSpec_eq _) (fun x hx => by
                  obtain ⟨e, -, rfl⟩ := (from_residual_same _ _).mp hx
                  exact okSpec_ok ⟨ht1, hi1, hb'.trans hb, hg', by simp⟩)
        · exact okSpec_bind (okSpec_eq _) (fun x hx => by
            obtain ⟨e, -, rfl⟩ := (from_residual_same _ _).mp hx
            exact okSpec_ok ⟨ht1, hi1, hb, by simp [hf], by simp⟩)

/-- The certification section from where the fields stop: a certification it records is
`CertGood`. -/
theorem cert_section (l2 : dir.lex.Lexer) (f : dir.authcert.Fields) (B : Str) (h2 : Inv l2)
    (ha : asciiBounded (nats (sv l2.text)))
    (hst : Stops dir.authcert.Fields.Insts.Anon_rpc_torDirLexSection l2 f) :
    OkSpec (dir.lex.section dir.authcert.Certification.Insts.Anon_rpc_torDirLexSection l2
      { body := B, found := none })
      (fun x => ∀ v d, x.2.2.found = some (v, d) → CertGood l2 B d) :=
  section_gen _ (CertInv l2 B) (fun _ C _ => ∀ v d, C.found = some (v, d) → CertGood l2 B d)
    (fun l C out hJ => cert_step l2 f B h2 ha hst l C out hJ)
    (fun _ _ _ hJ => hJ.2.2.2.1) l2 _ ⟨rfl, h2, rfl, by simp, fun _ _ => rfl⟩

theorem inv_le_end (l : dir.lex.Lexer) (h : Inv l) : l.position.val ≤ l.line_end.val := by
  obtain ⟨hp, -, he⟩ := h
  rw [he]
  unfold nl
  split
  · split
    · omega
    · exact hp
  · exact hp

/-- The text through the LF at `le`, split at `pos`. -/
theorem take_split (t : Str) (pos le : Nat) (hpl : pos ≤ le) (hlt : le < t.length)
    (hlf : t.val[le]? = some 10#u8) :
    (strRange t 0 pos).val ++ (strRange t pos le).val ++ [10#u8] = t.val.take (le + 1) := by
  rw [strRange_val, strRange_val, List.drop_zero, Nat.sub_zero]
  have hlt' : le < t.val.length := hlt
  rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at hlf
  rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some, hlf]
  congr 1
  rw [← List.take_add, Nat.add_sub_cancel' hpl]

/-- What an accepted certificate signs: its digest is the SHA-1 of the text up to and including
the LF that ends a `dir-key-certification` line. -/
def SignedText (T : Str) (c : dir.authcert.AuthCert) : Prop :=
  ∃ pos le, pos ≤ le ∧ le < T.length ∧ T.val[le]? = some 10#u8 ∧
    keywordOf (nats (strRange T pos le).val) = some (ascii "dir-key-certification") ∧
    octs c.signed_digest.val = Sha1.Spec.Bytes.sha1 (octs (T.val.take (le + 1)))

theorem certgood_signed (T : Str) (l2 : dir.lex.Lexer) (B : Str) (d : Array Std.U8 20#usize)
    (c : dir.authcert.AuthCert) (ht : l2.text = T) (hi : Inv l2)
    (hB : B = strRange T 0 l2.position.val) (hg : CertGood l2 B d) (hc : c.signed_digest = d) :
    SignedText T c := by
  obtain ⟨hd, hlt, hlf, hk⟩ := hg
  subst ht hB hc
  refine ⟨l2.position.val, l2.line_end.val, inv_le_end l2 hi, hlt, hlf, hk, ?_⟩
  rw [hd, take_split _ _ _ (inv_le_end l2 hi) hlt hlf]

/-- A certificate `parse_document` accepts from the start of the text signs the text through
its `dir-key-certification` line. -/
theorem parse_document_signed (l0 : dir.lex.Lexer) (h : Inv l0) (h0 : l0.position.val = 0)
    (ha : asciiBounded (nats (sv l0.text))) :
    OkSpec (dir.authcert.parse_document l0) (fun x => ∀ c, x.1 = .Ok c → SignedText l0.text c) := by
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
  rintro ⟨r4, l2, f1⟩ ⟨ht2, hi2, hst2⟩
  simp only at ht2 hi2 hst2
  refine okSpec_bind (branch_ok _) (fun cf4 hcf4 => ?_)
  split
  swap; · okgo
  rename_i u
  have hr4 := hcf4 u rfl
  refine okSpec_bind (okSpec_of_spec (text_since_spec l2 l0.position hi2 (by omega)
    (by simp [isCharBoundary, h0]))) (fun body hbody => ?_)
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
    exact certgood_signed l0.text l2 body d c (ht2.trans ht1) hi2
      (by rw [hbody, ht2, ht1, h0]) (hC v d hp) (hx c hc)

/-- `AuthCert::parse` accepts a certificate whose signed digest is the SHA-1 of the text through
the LF that ends its `dir-key-certification` line (dir-spec §3.1). -/
theorem authcert_parse_signed (T : Str) (c : dir.authcert.AuthCert)
    (ha : asciiBounded (nats (sv T))) (h : dir.authcert.AuthCert.parse T = ok (.Ok c)) :
    SignedText T c := by
  unfold dir.authcert.AuthCert.parse at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  refine okSpec_of_eq (p := fun r => ∀ c, r = .Ok c → SignedText T c) ?_ h c rfl
  unfold dir.lex.parse_single
  refine okSpec_bind (len_ok _) (fun _ _ => ?_)
  split
  · exact okSpec_ok (by rintro c ⟨⟩)
  · refine okSpec_bind (okSpec_of_spec (Lexer.new_spec T)) ?_
    rintro l ⟨hl, hp, hi⟩
    refine okSpec_bind (parse_document_signed l hi hp (by rw [hl]; exact ha)) ?_
    rintro ⟨r, l1⟩ hr
    rw [hl] at hr
    refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
    split
    · rename_i v
      have hv := hr v (hcf v rfl)
      refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
      refine okSpec_bind (branch_ok _) (fun _ _ => ?_)
      split
      · split
        · exact okSpec_ok (by rintro c ⟨⟩; exact hv)
        · exact okSpec_ok (by rintro c ⟨⟩)
      · exact okSpec_from_residual _ (by intro e; simp)
    · exact okSpec_from_residual _ (by intro e; simp)

/-- `authcert_verify_correct` for a parsed certificate, with the signed digest derived from the
text: the identity key's signature covers the SHA-1 of the text through the
`dir-key-certification` line. -/
theorem authcert_parse_verify_correct (T : Str) (c : dir.authcert.AuthCert) (now : Std.U64)
    (v : dir.authcert.VerifiedAuthCert) (ha : asciiBounded (nats (sv T)))
    (hp : dir.authcert.AuthCert.parse T = ok (.Ok c))
    (h : dir.authcert.AuthCert.verify c now = ok (.Ok v)) :
    SignedText T c ∧
    ∃ ids, dir.authority.v3idents = ok ids ∧ c.fingerprint ∈ ids.val ∧ v.cert = c ∧
    (∃ der, dir.der.RsaPublicKey.impl.der c.identity_key = ok der ∧
      octs c.fingerprint.val = Sha1.Spec.Bytes.sha1 (octs der.val)) ∧
    (∃ len s1, dir.args.object_bytes c.crosscert (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      ∃ m, dir.der.RsaPublicKey.modulus c.signing_key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
        (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct c.fingerprint.val) (RsaVerify.oct sg.val) = .ok ()) ∧
    (∃ len s1, dir.args.object_bytes c.certification
        (Array.to_slice (Array.repeat 512#usize 0#u8)) = ok (some len, s1) ∧
      ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
      ∃ m, dir.der.RsaPublicKey.modulus c.identity_key = ok m ∧
      Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
        (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT))
        (RsaVerify.oct c.signed_digest.val) (RsaVerify.oct sg.val) = .ok ()) ∧
    Spec.Dir.certLifetime c.published_s.val c.expires_s.val now.val = Spec.Dir.Lifetime.live ∧
    (∃ der, dir.der.RsaPublicKey.impl.der c.signing_key = ok der ∧
      octs v.signing_key_digest.val = Sha1.Spec.Bytes.sha1 (octs der.val)) :=
  ⟨authcert_parse_signed T c ha hp, authcert_verify_correct c now v h⟩
end AnonRpcTor.Proofs.Dir
