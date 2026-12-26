import X509Verify.Proofs.Encoding
import X509Verify.Proofs.Walk
import X509Verify.Proofs.Times

/-!
# The reader is the specification's parser

`reader.Reader` keeps a position in its input, and the specification's `Parser` is a function of
the octets left. `Reads` says that a Rust function which advances a reader returns what a parser
returns on the same octets: related values with the same octets left, or the same refusal.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Errors -/

def pssErr : rsa_verify.x509.ParamsError → Rsa.Spec.X509.ParamsError
  | .HashUnknown => .hashUnknown
  | .HashParameters => .hashParameters
  | .MaskGenUnknown => .maskGenUnknown
  | .MaskGenParameters => .maskGenParameters
  | .SaltLengthNegative => .saltLengthNegative
  | .TrailerField => .trailerField

def algErr : rsa_verify.x509.AlgorithmError → Rsa.Spec.X509.AlgorithmError
  | .UnknownAlgorithm => .unknownAlgorithm
  | .Parameters => .parameters
  | .Pss e => .pss (pssErr e)

def useErr : rsa_verify.x509.UseError → Rsa.Spec.X509.UseError
  | .PssKeyOnly => .pssKeyOnly
  | .HashDiffers => .hashDiffers
  | .MgfHashDiffers => .mgfHashDiffers
  | .SaltLengthShorter => .saltLengthShorter

/-- The specification's refusal for each Rust one. -/
def errE : error.Error → X509.Spec.Error
  | .Der e => .der (err e)
  | .Version => .version
  | .SignatureAlgorithmMismatch => .signatureAlgorithmMismatch
  | .EmptyRdn => .emptyRdn
  | .EmptyList => .emptyList
  | .DuplicateExtension => .duplicateExtension
  | .PathLenNegative => .pathLenNegative
  | .KeyUsageEmpty => .keyUsageEmpty
  | .IpAddressLength => .ipAddressLength
  | .IpMask => .ipMask
  | .NameConstraintsEmpty => .nameConstraintsEmpty
  | .NameConstraintsMinMax => .nameConstraintsMinMax
  | .DnsConstraintMalformed => .dnsConstraintMalformed
  | .Ia5String => .ia5String
  | .UnsupportedAlgorithm => .unsupportedAlgorithm
  | .AlgorithmParameters => .algorithmParameters
  | .AlgorithmMismatch => .algorithmMismatch
  | .PublicKeyEncoding => .publicKeyEncoding
  | .RsaKeyPolicy => .rsaKeyPolicy
  | .RsaAlgorithm e => .rsaAlgorithm (algErr e)
  | .RsaUse e => .rsaUse (useErr e)
  | .BadSignature => .badSignature
  | .VersionNotV3 => .versionNotV3
  | .NotYetValid => .notYetValid
  | .Expired => .expired
  | .IssuerMismatch => .issuerMismatch
  | .NameNotPermitted => .nameNotPermitted
  | .NameExcluded => .nameExcluded
  | .UnsupportedNameConstraint => .unsupportedNameConstraint
  | .NotCa => .notCa
  | .PathLenExceeded => .pathLenExceeded
  | .KeyCertSignMissing => .keyCertSignMissing
  | .UnknownCriticalExtension => .unknownCriticalExtension
  | .CaUsedAsEndEntity => .caUsedAsEndEntity
  | .DigitalSignatureMissing => .digitalSignatureMissing
  | .ServerAuthMissing => .serverAuthMissing
  | .HostnameMismatch => .hostnameMismatch
  | .ReferenceIdentifier => .referenceIdentifier
  | .UnknownIssuer => .unknownIssuer
  | .PathBudget => .pathBudget
  | .NameConstraintBudget => .nameConstraintBudget
  | .MtcAlgorithm => .mtcAlgorithm
  | .MtcProofEncoding => .mtcProofEncoding
  | .MtcSerial => .mtcSerial
  | .MtcRevoked => .mtcRevoked
  | .MtcIssuer => .mtcIssuer
  | .MtcEntryTooLarge => .mtcEntryTooLarge
  | .MtcInclusionProof => .mtcInclusionProof
  | .MtcSubtreeHash => .mtcSubtreeHash
  | .MtcCosigners => .mtcCosigners

theorem errE_der (e : der.DerError) : errE (.Der e) = .der (err e) := rfl

/-! ## Agreement -/

/-- A Rust result and a result of the certificate layer agree: related values, or the same
refusal. -/
def Match {α β : Type} (rel : α → β → Prop) :
    core.result.Result α error.Error → Except X509.Spec.Error β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error e' => errE e = e'
  | _, _ => False

@[simp] theorem match_ok_ok {α β : Type} (rel : α → β → Prop) (a : α) (b : β) :
    Match rel (.Ok a) (.ok b) ↔ rel a b := Iff.rfl
@[simp] theorem match_err_err {α β : Type} (rel : α → β → Prop) (e : error.Error)
    (e' : X509.Spec.Error) : Match rel (.Err e) (.error e') ↔ errE e = e' := Iff.rfl
@[simp] theorem match_ok_err {α β : Type} (rel : α → β → Prop) (a : α) (e' : X509.Spec.Error) :
    ¬ Match rel (.Ok a) (.error e') := id
@[simp] theorem match_err_ok {α β : Type} (rel : α → β → Prop) (e : error.Error) (b : β) :
    ¬ Match rel (.Err e) (.ok b) := id

theorem match_cases {α β : Type} {rel : α → β → Prop} {x : core.result.Result α error.Error}
    {s : Except X509.Spec.Error β} (h : Match rel x s) :
    (∃ a b, x = .Ok a ∧ s = .ok b ∧ rel a b) ∨ ∃ e, x = .Err e ∧ s = .error (errE e) := by
  rcases x with a | e <;> rcases s with e' | b
  · exact absurd h id
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, congrArg Except.error (Eq.symm h)⟩
  · exact absurd h id

theorem agrees_cases {α β : Type} {rel : α → β → Prop} {x : core.result.Result α der.DerError}
    {s : Except X509.Spec.Der.Error β} (h : Agrees rel x s) :
    (∃ a b, x = .Ok a ∧ s = .ok b ∧ rel a b) ∨ ∃ e, x = .Err e ∧ s = .error (err e) := by
  rcases x with a | e <;> rcases s with e' | b
  · exact absurd h id
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, congrArg Except.error (Eq.symm h)⟩
  · exact absurd h id

/-! ## The reader -/

/-- The octets a reader has left. -/
def left (r : reader.Reader) : Bytes := suffix r.input r.pos.val

/-- The reader's position is inside its input. -/
def InBounds (r : reader.Reader) : Prop := r.pos.val ≤ r.input.length

/-- What a Rust function that advances a reader returns is what the parser returned on the octets
the reader had left. -/
def Reads {α β : Type} (rel : α → β → Prop)
    (x : core.result.Result α error.Error × reader.Reader) (s : Except X509.Spec.Error (β × Bytes)) :
    Prop :=
  Match (fun a b => rel a b.1 ∧ InBounds x.2 ∧ left x.2 = b.2) x.1 s

theorem reads_cases {α β : Type} {rel : α → β → Prop} {x : core.result.Result α error.Error}
    {r : reader.Reader} {s : Except X509.Spec.Error (β × Bytes)} (h : Reads rel (x, r) s) :
    (∃ a b, x = .Ok a ∧ s = .ok (b, left r) ∧ rel a b ∧ InBounds r) ∨
      ∃ e, x = .Err e ∧ s = .error (errE e) := by
  rcases match_cases h with ⟨a, ⟨b, rest⟩, h1, h2, h3, h4, h5⟩ | h
  · simp only at h5
    exact .inl ⟨a, b, h1, by rw [h2, ← h5], h3, h4⟩
  · exact .inr h

/-- The specification's element for a Rust one. -/
def elt (e : reader.Element) : X509.Spec.Der.Tlv := ⟨tag e.tag, bytes e.contents.val, bytes e.encoding.val⟩

theorem elt_tag (e : reader.Element) : (elt e).tag = tag e.tag := rfl
theorem elt_contents (e : reader.Element) : (elt e).contents = bytes e.contents.val := rfl
theorem elt_encoding (e : reader.Element) : (elt e).encoding = bytes e.encoding.val := rfl

theorem new_spec (input : Slice Std.U8) :
    reader.Reader.new input = ok { input, pos := 0#usize } := rfl

theorem left_new (input : Slice Std.U8) : left { input, pos := 0#usize } = bytes input.val := by
  simp [left, suffix]

theorem inBounds_new (input : Slice Std.U8) : InBounds { input, pos := 0#usize } := by
  simp [InBounds]

/-! ## The parser's operations on octets -/

section
variable {α β : Type}

theorem parser_bind (p : Parser α) (q : α → Parser β) (s : Bytes) :
    (p >>= q) s = (p s >>= fun x => q x.1 x.2) := rfl
theorem parser_pure (a : α) (s : Bytes) : (pure a : Parser α) s = .ok (a, s) := rfl
theorem parser_throw (e : X509.Spec.Error) (s : Bytes) : (throw e : Parser α) s = .error e := rfl
theorem parser_lift (m : Except X509.Spec.Error α) (s : Bytes) :
    (StateT.lift m : Parser α) s = (m >>= fun a => .ok (a, s)) := rfl
theorem parser_monadLift (m : Except X509.Spec.Error α) (s : Bytes) :
    (liftM m : Parser α) s = (m >>= fun a => .ok (a, s)) := rfl
theorem parser_get (s : Bytes) : (get : Parser Bytes) s = .ok (s, s) := rfl
theorem parser_map (f : α → β) (p : Parser α) (s : Bytes) :
    (f <$> p) s = (p s >>= fun x => .ok (f x.1, x.2)) := rfl
theorem parser_discard (p : Parser α) (s : Bytes) :
    (discard p) s = (p s >>= fun x => .ok (PUnit.unit, x.2)) := rfl
theorem decodeElement_eq (t : X509.Spec.Der.Tlv) :
    decodeElement t = liftDer (Der.decode t.encoding) := rfl
theorem cert_bind_ok (a : α) (f : α → Except X509.Spec.Error β) : (Except.ok a >>= f) = f a := rfl
theorem cert_bind_err (e : X509.Spec.Error) (f : α → Except X509.Spec.Error β) :
    (Except.error e >>= f) = .error e := rfl
theorem cert_map_ok (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except X509.Spec.Error α)) = .ok (f a) := rfl
theorem cert_map_err (f : α → β) (e : X509.Spec.Error) :
    (f <$> (Except.error e : Except X509.Spec.Error α)) = .error e := rfl
theorem cert_pure_eq (a : α) : (pure a : Except X509.Spec.Error α) = .ok a := rfl
theorem cert_throw_eq (e : X509.Spec.Error) : (throw e : Except X509.Spec.Error α) = .error e := rfl
theorem cert_discard_ok (a : α) :
    (discard (Except.ok a : Except X509.Spec.Error α)) = .ok PUnit.unit := rfl
theorem cert_discard_err (e : X509.Spec.Error) :
    (discard (Except.error e : Except X509.Spec.Error α)) = .error e := rfl
theorem liftDer_ok (a : α) : liftDer (.ok a) = .ok a := rfl
theorem liftDer_err (e : X509.Spec.Der.Error) : liftDer (.error e : Except _ α) = .error (.der e) := rfl
theorem parser_ite (c : Prop) [Decidable c] (p q : Parser α) (s : Bytes) :
    (if c then p else q) s = if c then p s else q s := by split <;> rfl

theorem parseAll_eq (p : Parser α) (s : Bytes) :
    parseAll p s = (p s >>= fun x => if x.2 = [] then .ok x.1 else .error (.der .trailingData)) := by
  unfold parseAll
  cases p s with
  | error e => rfl
  | ok x => obtain ⟨a, rest⟩ := x; cases rest <;> rfl

theorem peekTag_nil : peekTag [] = .ok (none, []) := rfl

theorem peekTag_eq (s : Bytes) (h : s ≠ []) :
    peekTag s = (liftDer (decodeTag s) >>= fun x => .ok (some x.1, s)) := by
  cases s with
  | nil => exact absurd rfl h
  | cons b s => rfl

theorem element_eq (t : X509.Spec.Der.Tag) (s : Bytes) :
    element t s = (liftDer (readTlv s) >>= fun x =>
      if x.1.tag ≠ t then .error (.der .unexpectedTag) else .ok x) := by
  unfold element
  cases readTlv s with
  | error e => rfl
  | ok x =>
    obtain ⟨tlv, after⟩ := x
    simp only [liftDer_ok, cert_bind_ok]
    split <;> rfl

end

/-- The parser operations run on octets. -/
macro "spec_run" : tactic => `(tactic| simp only [parser_bind, parser_pure, parser_throw,
  parser_lift, parser_monadLift, parser_get, parser_map, parser_ite, cert_bind_ok,
  cert_bind_err, cert_map_ok, cert_map_err, cert_pure_eq, cert_throw_eq, liftDer_ok,
  liftDer_err])

/-- `?` on an `Err` that a reader function returned: both sides refuse with it. -/
macro "refused" : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, error.Error.Insts.CoreConvertFromDerError,
    error.Error.Insts.CoreConvertFromDerError.from, WP.spec_ok, Reads, parser_bind,
    parser_map, cert_bind_err, cert_map_err, cert_discard_err, liftDer_err, liftDer_ok, cert_bind_ok,
    match_err_err, errE_der, WP.uncurry'_pair,
    Aeneas.Std.uncurry_apply_pair]))

/-- `?` on an `Ok`: both sides continue. -/
macro "accepted" : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, parser_bind,
    parser_pure, parser_throw, parser_lift, parser_monadLift, parser_get, parser_map, parser_ite,
    cert_bind_ok, cert_map_ok, cert_discard_ok, cert_pure_eq, cert_throw_eq, liftDer_ok, parseAll_eq, new_spec,
    parser_discard, decodeElement_eq,
    elt_tag, elt_contents, elt_encoding, WP.uncurry'_pair,
    Aeneas.Std.uncurry_apply_pair]))

/-- The next step reads: `t : … ⦃ x => Reads rel x s ⦄`. The refusal closes on its own. -/
macro "reads " t:term " with " a:ident b:ident r:ident hs:ident hr:ident hb:ident : tactic =>
  `(tactic| (
    refine WP.spec_bind $t ?_
    rintro ⟨x, $r⟩ h
    rcases reads_cases h with ⟨$a, $b, hx, $hs, $hr, $hb⟩ | ⟨e, hx, $hs⟩
    all_goals subst hx
    rotate_left
    · (try simp only [left_new] at $hs:ident); (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); refused
    clear h
    (try simp only [left_new] at $hs:ident); (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); accepted))

/-- The next step decides on contents octets: `t : … ⦃ x => Agrees rel x s ⦄`. -/
macro "agrees " t:term " with " a:ident b:ident hs:ident hr:ident : tactic =>
  `(tactic| (
    refine WP.spec_bind $t ?_
    intro x h
    rcases agrees_cases h with ⟨$a, $b, hx, $hs, $hr⟩ | ⟨e, hx, $hs⟩
    all_goals subst hx
    rotate_left
    · (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); refused
    clear h
    (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); accepted))

/-- The next step returns a result of the certificate layer: `t : … ⦃ x => Match rel x s ⦄`. -/
macro "matches " t:term " with " a:ident b:ident hs:ident hr:ident : tactic =>
  `(tactic| (
    refine WP.spec_bind $t ?_
    intro x h
    rcases match_cases h with ⟨$a, $b, hx, $hs, $hr⟩ | ⟨e, hx, $hs⟩
    all_goals subst hx
    rotate_left
    · (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); refused
    clear h
    (try simp only [elt_tag, elt_contents, elt_encoding, $hs:ident]); accepted))

/-! ## Elements -/

/-- An element kept with the octets it was read from: its encoding reads as it. -/
def Whole (e : reader.Element) : Prop := readTlv (bytes e.encoding.val) = .ok (elt e, [])

def eltRel (e : reader.Element) (t : X509.Spec.Der.Tlv) : Prop := t = elt e ∧ Whole e

theorem tag_eq_iff (a b : der.Tag) : tag a = tag b ↔ a = b := by
  obtain ⟨ac, ak, an⟩ := a
  obtain ⟨bc, bk, bn⟩ := b
  constructor
  · intro h
    simp only [tag, X509.Spec.Der.Tag.mk.injEq] at h
    obtain ⟨hc, hk, hn⟩ := h
    have : ac = bc := by cases ac <;> cases bc <;> simp_all [cls]
    simp [this, hk, UScalar.eq_of_val_eq hn]
  · rintro h; rw [h]

theorem tag_eq (a b : der.Tag) :
    der.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok (decide (tag a = tag b)) := by
  obtain ⟨ac, ak, an⟩ := a
  obtain ⟨bc, bk, bn⟩ := b
  have hv : an.val = bn.val ↔ an = bn := ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩
  unfold der.Tag.Insts.CoreCmpPartialEqTag.eq der.Class.Insts.CoreCmpPartialEqClass.eq
  by_cases hk : ak = bk <;> by_cases hn : an = bn <;> cases ac <;> cases bc <;>
    simp [tag, cls, hv, hk, hn, read_discriminant, der.Class.read_discriminant]

theorem tag_ne (a b : der.Tag) :
    core.cmp.PartialEq.ne.trait_default der.Tag.Insts.CoreCmpPartialEqTag a b =
      ok (!decide (tag a = tag b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, tag_eq]

theorem left_eq_nil {r : reader.Reader} (h : InBounds r) : left r = [] ↔ r.pos.val = r.input.length := by
  simp only [left, suffix, List.drop_eq_nil_iff, bytes_length, InBounds] at *
  have : r.input.val.length = r.input.length := rfl
  omega

theorem is_empty_spec {r : reader.Reader} (h : InBounds r) :
    reader.Reader.is_empty r = ok (decide (left r = [])) := by
  unfold reader.Reader.is_empty
  simp only [left_eq_nil h]
  congr 1
  simp only [decide_eq_decide]
  constructor
  · intro h; rw [h]; simp
  · intro h; apply UScalar.eq_of_val_eq; rw [h]; simp

theorem finish_spec {r : reader.Reader} (h : InBounds r) :
    reader.Reader.finish r ⦃ x => x = .Ok () ∧ left r = [] ∨
      x = .Err (.Der .TrailingData) ∧ left r ≠ [] ⦄ := by
  unfold reader.Reader.finish
  rw [is_empty_spec h, bind_ok]
  by_cases hl : left r = [] <;> simp [hl]

/-- The next step refuses octets left over. -/
macro "finishes " hb:term : tactic =>
  `(tactic| (
    refine WP.spec_bind (finish_spec $hb) ?_
    rintro x (⟨hx, hl⟩ | ⟨hx, hl⟩)
    all_goals subst hx
    rotate_left
    · first
      | exact absurd (by assumption) hl
      | (simp only [hl, ite_false, cert_bind_err, cert_bind_ok]; refused; try rfl)
    simp only [hl, ite_true]; accepted))

theorem any_spec {r : reader.Reader} (h : InBounds r) :
    reader.Reader.any r ⦃ x => Reads eltRel x (liftDer (readTlv (left r))) ⦄ := by
  unfold reader.Reader.any
  refine WP.spec_bind (read_tlv_spec r.input r.pos) ?_
  intro x hx
  rcases agrees_cases hx with ⟨t, ⟨s, rest⟩, rfl, hs, hr⟩ | ⟨e, rfl, hs⟩
  rotate_left
  · simp only [left, hs]; refused
  obtain ⟨htag, hst, hce, hel, hcon, henc, hrest⟩ := hr
  simp only at htag hcon henc hrest
  simp only [left, hs]
  accepted
  have hsc : t.start.val ≤ t.contents.val := by
    -- The contents end where the encoding does, so a start past them would make them longer.
    obtain ⟨hd, hne, hd'⟩ := (readTlv_prefix _ _ _ hs).2.1
    have hl := congrArg List.length hd'
    have h0 : 0 < hd.length := List.length_pos_iff.mpr hne
    rw [List.length_append, hcon, henc] at hl
    simp only [suffix, List.length_take, List.length_drop, bytes_length] at hl
    have : r.input.val.length = r.input.length := rfl
    omega
  step as ⟨c, hc⟩
  step as ⟨en, hen⟩
  have e1 : bytes c.val = s.contents := by
    rw [hc, bytes_slice, hcon]
  have e2 : bytes en.val = s.encoding := by
    rw [hen, bytes_slice, henc]
  have e3 : elt { tag := t.tag, contents := c, encoding := en } = s := by
    simp only [elt, htag, e1, e2]
  refine ⟨⟨e3.symm, ?_⟩, ?_, ?_⟩
  · simp only [Whole, e3, e2]
    exact readTlv_self hs
  · simpa [InBounds] using hel
  · exact hrest.symm


/-! ## Tags -/

theorem tag_SEQUENCE : tag der.SEQUENCE = tagSequence := by simp [der.SEQUENCE, tag, cls, tagSequence, univC]
theorem tag_SET : tag der.SET = tagSet := by simp [der.SET, tag, cls, tagSet, univC]

/-- A universal primitive tag. -/
def utag (n : Std.U32) : der.Tag := { «class» := .Universal, constructed := false, number := n }

theorem tag_utag (n : Std.U32) : tag (utag n) = univ n.val := rfl

theorem universal_spec (n : Std.U32) : der.Tag.universal n = ok (utag n) := rfl

/-- A context-specific tag, primitive or constructed. -/
def ctag (c : Bool) (n : Std.U32) : der.Tag :=
  { «class» := .ContextSpecific, constructed := c, number := n }

theorem tag_ctag (n : Std.U32) : tag (ctag false n) = ctx n.val := rfl
theorem tag_ctagC (n : Std.U32) : tag (ctag true n) = ctxC n.val := rfl

theorem context_spec (n : Std.U32) : der.Tag.context n = ok (ctag false n) := rfl
theorem context_constructed_spec (n : Std.U32) :
    der.Tag.context_constructed n = ok (ctag true n) := rfl

/-- The tag constants, as values. -/
macro "tags" : tactic => `(tactic| simp only [der.OID, der.INTEGER, der.BOOLEAN, der.BIT_STRING,
  der.OCTET_STRING, der.NULL, der.UTC_TIME, der.GENERALIZED_TIME, der.RELATIVE_OID, universal_spec,
  context_spec, context_constructed_spec, bind_ok, bind_tc_ok])

theorem element_spec {r : reader.Reader} (h : InBounds r) (t : der.Tag) {T : X509.Spec.Der.Tag}
    (ht : tag t = T) :
    reader.Reader.element r t ⦃ x =>
      Reads (fun a b => eltRel a b ∧ b.tag = T) x (element T (left r)) ⦄ := by
  unfold reader.Reader.element
  rw [element_eq]
  reads (any_spec h) with e s r1 hs hr hb
  obtain ⟨rfl, hw⟩ := hr
  rw [tag_ne, bind_ok, ht]
  by_cases h : tag e.tag = T
  · simp [h, Reads, eltRel, elt_tag, hw, hb]
  · simp [h, Reads, errE, err, elt_tag]

theorem decodeTag_ne {s : Bytes} (h : s ≠ []) : peekTag s =
    (liftDer (decodeTag s) >>= fun x => .ok (some x.1, s)) := peekTag_eq s h

/-- `peek_tag` keeps the reader where it is. -/
theorem peek_tag_spec {r : reader.Reader} (h : InBounds r) :
    reader.Reader.peek_tag r ⦃ x => Match (fun a b => b = (a.map tag, left r)) x
      (peekTag (left r)) ⦄ := by
  unfold reader.Reader.peek_tag
  rw [is_empty_spec h, bind_ok]
  by_cases hl : left r = []
  · simp [hl, peekTag_nil]
  · rw [peekTag_eq _ hl]
    simp only [hl, decide_false, Bool.false_eq_true, ite_false]
    refine WP.spec_bind (decode_tag_spec r.input r.pos) ?_
    intro x hx
    rcases agrees_cases hx with ⟨t, b, rfl, hs, hr⟩ | ⟨e, rfl, hs⟩
    rotate_left
    · simp only [left, hs]; refused
    obtain ⟨t, n⟩ := t
    simp only [left, hs]
    accepted
    simp [hr.1]

/-- An `OPTIONAL` element, as the specification's. -/
def optRel (T : X509.Spec.Der.Tag) (a : Option reader.Element) (b : Option X509.Spec.Der.Tlv) :
    Prop :=
  b = a.map elt ∧ ∀ e, a = some e → Whole e ∧ tag e.tag = T

theorem optionalElement_eq (T : X509.Spec.Der.Tag) (s : Bytes) :
    optionalElement T s = (peekTag s >>= fun x => match x.1 with
      | some t' => if t' = T then (element T x.2 >>= fun y => .ok (some y.1, y.2)) else .ok (none, x.2)
      | none => .ok (none, x.2)) := by
  unfold optionalElement
  rw [parser_bind]
  congr 1
  funext ⟨o, s'⟩
  cases o with
  | none => rfl
  | some t' => simp only; split <;> rfl

theorem optional_spec {r : reader.Reader} (h : InBounds r) (t : der.Tag) {T : X509.Spec.Der.Tag}
    (ht : tag t = T) :
    reader.Reader.optional r t ⦃ x => Reads (optRel T) x (optionalElement T (left r)) ⦄ := by
  unfold reader.Reader.optional
  rw [optionalElement_eq]
  matches (peek_tag_spec h) with a b hs hr
  subst hr
  cases a with
  | none => simp [Reads, optRel, h]
  | some t' =>
    simp only [Option.map_some]
    rw [tag_eq, bind_ok, ht]
    by_cases hT : tag t' = T
    · simp only [hT, decide_true, ite_true]
      reads (element_spec h t ht) with e s r1 hs1 hr1 hb1
      obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
      simp [Reads, optRel, hw, hb1]
      exact hT
    · simp [hT, Reads, optRel, h]

/-- The next element of tag `T` read alone, as `parseAll (element T)`. -/
theorem only_spec (input : Slice Std.U8) (t : der.Tag) {T : X509.Spec.Der.Tag} (ht : tag t = T) :
    reader.Reader.only input t ⦃ x =>
      Match (fun a b => eltRel a b ∧ b.tag = T) x (parseAll (element T) (bytes input.val)) ⦄ := by
  unfold reader.Reader.only
  accepted
  reads (element_spec (inBounds_new input) t ht) with e s r1 hs1 hr1 hb1
  finishes hb1
  simpa using hr1

/-! ## Values read from elements -/

/-- The value of contents octets that `check_integer` accepted. -/
def intOf (c : Slice Std.U8) : Int := ((decodeInteger (bytes c.val)).toOption).getD 0

/-- The arcs of contents octets that `check_oid` accepted. -/
def arcs (c : Slice Std.U8) : List Nat := ((decodeOid (bytes c.val)).toOption).getD []

theorem integer_spec {r : reader.Reader} (h : InBounds r) :
    reader.integer r ⦃ x => Reads (fun a b => b = intOf a ∧ decodeInteger (bytes a.val) = .ok b) x
      (integer (left r)) ⦄ := by
  unfold reader.integer integer
  tags
  accepted
  reads (element_spec h (utag 2#u32) (T := tagInteger) rfl) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  agrees (check_integer_spec e.contents) with u v hs2 hr2
  simp [Reads, hb1, intOf, hs2, Except.toOption]

theorem oid_spec {r : reader.Reader} (h : InBounds r) :
    reader.oid r ⦃ x => Reads (fun a b => b = arcs a ∧ decodeOid (bytes a.val) = .ok b) x
      (oid (left r)) ⦄ := by
  unfold reader.oid oid
  tags
  accepted
  reads (element_spec h (utag 6#u32) (T := tagOid) rfl) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  agrees (check_oid_spec e.contents) with u v hs2 hr2
  simp [Reads, hb1, arcs, hs2, Except.toOption]

/-- The specification's bit string for a Rust one. -/
def bitsOf (b : der.BitString) : BitString := ⟨b.unused.val, bytes b.bytes.val⟩

/-- A bit string `decode_bit_string` returned. -/
def BitsOk (b : der.BitString) : Prop := ∃ c, decodeBitString c = .ok (bitsOf b)

def bitsRel (a : der.BitString) (b : BitString) : Prop := b = bitsOf a ∧ BitsOk a

theorem bits_of_rel {a : der.BitString} {b : BitString} (h : bitRel a b) : b = bitsOf a := by
  cases b; simp only [bitRel] at h; simp [bitsOf, h.1, h.2]

theorem bit_string_spec {r : reader.Reader} (h : InBounds r) :
    reader.bit_string r ⦃ x => Reads bitsRel x (bitString (left r)) ⦄ := by
  unfold reader.bit_string bitString
  tags
  accepted
  reads (element_spec h (utag 3#u32) (T := tagBitString) rfl) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  agrees (decode_bit_string_spec e.contents) with u v hs2 hr2
  obtain rfl := bits_of_rel hr2
  simp only [Reads, WP.spec_ok, match_ok_ok]
  exact ⟨⟨rfl, _, hs2⟩, hb1, trivial⟩

end X509Verify
