import X509Verify.Proofs.Certificate
import X509.Spec.Path

/-!
# GeneralName (RFC 5280 §4.2.1.6)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- A parser that reads any one element and decodes it with `q`. -/
def AnyElement {β : Type} (q : X509.Spec.Der.Tlv → Except X509.Spec.Error β) (p : Parser β) : Prop :=
  ∀ s, p s = (liftDer (readTlv s) >>= fun x => q x.1 >>= fun b => .ok (b, x.2))

theorem AnyElement.inv {β : Type} {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {p : Parser β}
    (h : AnyElement q p) {s : Bytes} {x : β × Bytes} (hx : p s = .ok x) :
    ∃ t, readTlv s = .ok (t, x.2) ∧ q t = .ok x.1 := by
  rw [h s] at hx
  obtain ⟨⟨t, r⟩, h1, h2⟩ := bind_ok_inv hx
  obtain ⟨b, h3, h4⟩ := bind_ok_inv h2
  cases h4
  exact ⟨t, liftDer_inv h1, h3⟩

theorem AnyElement.parts {β : Type} {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β}
    {p : Parser β} (hp : AnyElement q p) {l : List β} {s : Bytes} (h : Taken p l s []) :
    ∃ ts, Elems s ts ∧ List.Forall₂ (fun t b => q t = .ok b) ts l := by
  generalize hr : ([] : Bytes) = r at h
  induction h with
  | nil s => subst hr; exact ⟨[], .nil _, .nil⟩
  | cons hs h _ ih =>
    obtain ⟨ts, h1, h2⟩ := ih hr
    obtain ⟨t, ht, he⟩ := hp.inv h
    subst hr
    exact ⟨t :: ts, .cons hs (by simp only [ht]; rfl) h1, .cons he h2⟩

def gnOf : extensions.GeneralName → GeneralName
  | .Rfc822 s => .rfc822Name (bytes s.val)
  | .Dns s => .dnsName (bytes s.val)
  | .Directory n => .directoryName (nameOf n)
  | .Uri s => .uri (bytes s.val)
  | .Ip s => .ipAddress (bytes s.val)
  | .Other n e => .other n.val (bytes e.val)

/-- A general name that decoded. -/
def GnOk : extensions.GeneralName → Prop
  | .Directory n => NameOk n
  | _ => True

/-- What a general name's element holds. -/
def gnIn (tlv : X509.Spec.Der.Tlv) : Except X509.Spec.Error GeneralName := do
  let t := tlv.tag
  if t.cls ≠ .contextSpecific then throw (.der .unexpectedTag)
  if t = ctx 1 then .rfc822Name <$> X509.Spec.ia5 tlv.contents
  else if t = ctx 2 then .dnsName <$> X509.Spec.ia5 tlv.contents
  else if t = ctxC 4 then .directoryName <$> parseAll X509.Spec.name tlv.contents
  else if t = ctx 6 then .uri <$> X509.Spec.ia5 tlv.contents
  else if t = ctx 7 then pure (.ipAddress tlv.contents)
  else if t = ctxC 0 ∨ t = ctxC 3 ∨ t = ctxC 5 then do
    discard (decodeElement tlv)
    pure (.other t.number tlv.encoding)
  else if t = ctx 8 then do
    discard (liftDer (decodeOid tlv.contents))
    pure (.other 8 tlv.encoding)
  else throw (.der .unexpectedTag)

theorem general_name_one : AnyElement gnIn generalName := by
  intro s
  unfold generalName gnIn
  congr 1
  funext ⟨t, r⟩
  simp only
  by_cases h : t.tag.cls ≠ .contextSpecific
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h]; split_ifs <;> first | rfl | (cases h2 : decodeElement t <;> rfl) |
      (cases h2 : liftDer (decodeOid t.contents) <;> rfl)

theorem ia5_spec (c : Slice Std.U8) :
    extensions.ia5 c ⦃ x => Match (fun a b => a = c ∧ b = bytes c.val) x
      (X509.Spec.ia5 (bytes c.val)) ⦄ := by
  unfold extensions.ia5 core.slice.ascii.SliceU8.is_ascii X509.Spec.ia5
  have : (bytes c.val).all (fun b => decide (b.toNat < 128)) = decide (∀ b ∈ c.val, b.val < 0x80) := by
    rw [Bool.eq_iff_iff]; simp [bytes, byte_toNat]
  rw [this]
  by_cases h : ∀ b ∈ c.val, b.val < 0x80
  · rw [decide_eq_true h]; simp [cert_pure_eq]
  · rw [decide_eq_false h]; simp [cert_throw_eq, errE]

theorem class_ne (a b : der.Class) :
    core.cmp.PartialEq.ne.trait_default der.Class.Insts.CoreCmpPartialEqClass a b =
      ok (!decide (cls a = cls b)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      der.Class.Insts.CoreCmpPartialEqClass.eq, cls, der.Class.read_discriminant]

theorem number_cases (t : der.Tag) :
    (∃ n ∈ ([⟨0#32⟩, ⟨1#32⟩, ⟨2#32⟩, ⟨3#32⟩, ⟨4#32⟩, ⟨5#32⟩, ⟨6#32⟩, ⟨7#32⟩, ⟨8#32⟩] : List Std.U32), t.number = n) ∨
      8 < t.number.val := by
  by_cases h8 : 8 < t.number.val
  · exact .inr h8
  · refine .inl ?_
    have : ∀ n : Std.U32, t.number.val = n.val → t.number = n := fun n h => UScalar.eq_of_val_eq h
    have hc : t.number.val = 0 ∨ t.number.val = 1 ∨ t.number.val = 2 ∨ t.number.val = 3 ∨
      t.number.val = 4 ∨ t.number.val = 5 ∨ t.number.val = 6 ∨ t.number.val = 7 ∨
      t.number.val = 8 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h
    exacts [⟨⟨0#32⟩, by simp, this _ h⟩, ⟨⟨1#32⟩, by simp, this _ h⟩, ⟨⟨2#32⟩, by simp, this _ h⟩,
      ⟨⟨3#32⟩, by simp, this _ h⟩, ⟨⟨4#32⟩, by simp, this _ h⟩, ⟨⟨5#32⟩, by simp, this _ h⟩,
      ⟨⟨6#32⟩, by simp, this _ h⟩, ⟨⟨7#32⟩, by simp, this _ h⟩, ⟨⟨8#32⟩, by simp, this _ h⟩]

/-- The tag comparisons of a general name with a tag number from 0 to 8. -/
macro "tag_simps" : tactic => `(tactic| simp only [class_ne, decide_true, Bool.not_true, bind_ok,
          Bool.false_eq_true, ite_false, ite_true, elt, tag, cls, ctx, ctxC, ne_eq, not_true,
          Tag.mk.injEq, true_and, false_and, reduceCtorEq, gnIn,
          show (⟨0#32⟩ : Std.U32).val = 0 from rfl, show (⟨1#32⟩ : Std.U32).val = 1 from rfl,
          show (⟨2#32⟩ : Std.U32).val = 2 from rfl, show (⟨3#32⟩ : Std.U32).val = 3 from rfl,
          show (⟨4#32⟩ : Std.U32).val = 4 from rfl, show (⟨5#32⟩ : Std.U32).val = 5 from rfl,
          show (⟨6#32⟩ : Std.U32).val = 6 from rfl, show (⟨7#32⟩ : Std.U32).val = 7 from rfl,
          show (⟨8#32⟩ : Std.U32).val = 8 from rfl, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
          UScalar.mk.injEq, BitVec.reduceEq, imp_self, not_false_eq_true, implies_true,
          OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, or_false, false_or])

macro "tag_simps_at " h:ident : tactic => `(tactic| simp only [class_ne, decide_true, Bool.not_true, bind_ok,
          Bool.false_eq_true, ite_false, ite_true, elt, tag, cls, ctx, ctxC, ne_eq, not_true,
          Tag.mk.injEq, true_and, false_and, reduceCtorEq, gnIn,
          show (⟨0#32⟩ : Std.U32).val = 0 from rfl, show (⟨1#32⟩ : Std.U32).val = 1 from rfl,
          show (⟨2#32⟩ : Std.U32).val = 2 from rfl, show (⟨3#32⟩ : Std.U32).val = 3 from rfl,
          show (⟨4#32⟩ : Std.U32).val = 4 from rfl, show (⟨5#32⟩ : Std.U32).val = 5 from rfl,
          show (⟨6#32⟩ : Std.U32).val = 6 from rfl, show (⟨7#32⟩ : Std.U32).val = 7 from rfl,
          show (⟨8#32⟩ : Std.U32).val = 8 from rfl, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
          UScalar.mk.injEq, BitVec.reduceEq, imp_self, not_false_eq_true, implies_true,
          OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, or_false, false_or] at $h:ident)

theorem general_name_spec {r : reader.Reader} (h : InBounds r) :
    extensions.general_name r ⦃ x =>
      Reads (fun a b => b = gnOf a ∧ GnOk a) x (generalName (left r)) ⦄ := by
  unfold extensions.general_name
  rw [general_name_one]
  reads (any_spec h) with e s r1 hs1 hr1 hb1
  obtain ⟨rfl, hw⟩ := hr1
  unfold gnIn
  obtain ⟨⟨c, k, n⟩, contents, encoding⟩ := e
  cases c
  case ContextSpecific =>
    rcases number_cases ⟨.ContextSpecific, k, n⟩ with ⟨m, hm, hn⟩ | hn
    · simp only at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases k
      all_goals
        tag_simps
        try accepted
      all_goals first
        | (refused <;> rfl)
        | (agrees (decode_spec encoding) with u v h3 h4
           simp only [cert_discard_ok, cert_discard_err, cert_bind_ok, cert_bind_err, WP.spec_ok,
             Reads, match_ok_ok]
           exact ⟨⟨rfl, trivial⟩, hb1, trivial⟩)
        | (agrees (check_oid_spec contents) with u v h3 h4
           simp only [cert_discard_ok, cert_discard_err, cert_bind_ok, cert_bind_err, WP.spec_ok,
             Reads, match_ok_ok]
           exact ⟨⟨rfl, trivial⟩, hb1, trivial⟩)
        | (matches (ia5_spec contents) with u v h3 h4
           obtain ⟨rfl, rfl⟩ := h4
           simp only [WP.spec_ok, Reads, match_ok_ok]
           exact ⟨⟨rfl, trivial⟩, hb1, trivial⟩)
        | (reads (name_spec (inBounds_new contents)) with u v r2 h3 h4 hb2
           obtain ⟨rfl, hok, -⟩ := h4
           finishes hb2
           simp only [WP.spec_ok, Reads, match_ok_ok]
           exact ⟨⟨rfl, hok⟩, hb1, trivial⟩)
        | (simp only [WP.spec_ok, Reads, match_ok_ok]; exact ⟨⟨rfl, trivial⟩, hb1, trivial⟩)
    · simp only at hn
      have hv : ∀ m : Nat, m ≤ 8 → n.val ≠ m := fun m hm => by omega
      have hne : ∀ m : Std.U32, m.val ≤ 8 → n ≠ m := fun m hm h => by rw [h] at hn; omega
      cases k <;>
        simp only [class_ne, decide_true, Bool.not_true, bind_ok, Bool.false_eq_true, ite_false,
          ite_true, elt, tag, cls, ctx, ctxC, ne_eq, not_true, Tag.mk.injEq, true_and, false_and,
          reduceCtorEq, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega),
          hv 4 (by omega), hv 5 (by omega), hv 6 (by omega), hv 7 (by omega), hv 8 (by omega),
          hne ⟨0#32⟩ (by decide), hne ⟨1#32⟩ (by decide), hne ⟨2#32⟩ (by decide),
          hne ⟨3#32⟩ (by decide), hne ⟨4#32⟩ (by decide), hne ⟨5#32⟩ (by decide),
          hne ⟨6#32⟩ (by decide), hne ⟨7#32⟩ (by decide), hne ⟨8#32⟩ (by decide), imp_self,
          implies_true, or_false] <;>
        refused <;> rfl
  all_goals
    simp only [class_ne, cls, elt, tag, reduceCtorEq, decide_false, Bool.not_false, bind_ok, ite_true,
      ne_eq, not_false_eq_true]
    refused <;> rfl

/-- A general name read again from a list that decoded is the one that decoded. -/
theorem checked_general_name_spec (e : reader.Element) {b : GeneralName}
    (h : gnIn (elt e) = .ok b) :
    extensions.checked_general_name e ⦃ x => ∃ a, x = .Ok a ∧ gnOf a = b ∧ GnOk a ⦄ := by
  have ia : ∀ c d, X509.Spec.ia5 c = .ok d → d = c := by
    intro c d h
    unfold X509.Spec.ia5 at h
    by_cases hc : c.all (·.toNat < 128)
    · rw [ite_eq_left hc] at h; cases h; rfl
    · rw [ite_eq_right hc] at h; cases h
  have ia' : ∀ (f : Bytes → GeneralName) c, (f <$> X509.Spec.ia5 c) = .ok b → f c = b := by
    intro f c h
    cases hd : X509.Spec.ia5 c with
    | error e => rw [hd] at h; cases h
    | ok d => rw [hd, cert_map_ok] at h; rw [← ia c d hd]; simpa using h
  unfold extensions.checked_general_name
  obtain ⟨⟨c, k, n⟩, contents, encoding⟩ := e
  cases c
  case ContextSpecific =>
    rcases number_cases ⟨.ContextSpecific, k, n⟩ with ⟨m, hm, hn⟩ | hn
    · simp only at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases k
      all_goals
        tag_simps_at h
        try tag_simps
      all_goals first
        | (exfalso; cases h; done)
        | (simp only [WP.spec_ok]; exact ⟨_, rfl, ia' _ _ h, trivial⟩)
        | (simp only [WP.spec_ok]; cases h; exact ⟨_, rfl, rfl, trivial⟩)
        | (simp only [WP.spec_ok]
           obtain ⟨_, _, h⟩ := bind_ok_inv h; cases h; exact ⟨_, rfl, rfl, trivial⟩)
        | skip
      cases hn : parseAll X509.Spec.name (bytes contents.val) with
      | error e => rw [hn] at h; cases h
      | ok m =>
        rw [hn, cert_map_ok] at h
        cases h
        obtain ⟨t, h1, h2⟩ := name_one.inv (parseAll_inv hn)
        simp only at h1 h2
        accepted
        refine WP.spec_bind (any_spec (inBounds_new contents)) ?_
        rintro ⟨x, r1⟩ hx
        rw [left_new, h1] at hx
        rcases reads_cases hx with ⟨o, tb, rfl, hs, ⟨rfl, how⟩, hb1⟩ | ⟨e, rfl, hs⟩
        rotate_left
        · cases hs
        simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        accepted
        simp only [WP.spec_ok]
        obtain ⟨l, h3, h4⟩ := bind_ok_inv h2.2
        cases h4
        simp only [elt_contents] at h3
        exact ⟨_, rfl, by simp [gnOf, nameOf, h3, okOr, elt], by simp [GnOk, NameOk, nameOf, h3, okOr]⟩
    · simp only at hn
      have hv : ∀ m : Nat, m ≤ 8 → n.val ≠ m := fun m hm => by omega
      exfalso
      cases k <;>
        simp [gnIn, elt, tag, cls, ctx, ctxC, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega),
          hv 3 (by omega), hv 4 (by omega), hv 5 (by omega), hv 6 (by omega), hv 7 (by omega),
          hv 8 (by omega), cert_throw_eq] at h
  all_goals
    simp [gnIn, elt, tag, cls, cert_throw_eq, cert_bind_err] at h

end X509Verify
