import TlsClient.Funs
import TlsClient.Proofs.Reach

/-!
# The trust store

What a `ServerVerifier` owes (`TrustLaw`), and that each one the crate has meets it. `Roots` builds
every trust anchor with `TrustAnchor::from_certificate` from a certificate that decoded, so
`X509Verify.verify_server_spec` applies to its anchors, and `Reach` shows that the roots it leaves
out can't change the answer.
-/

open Aeneas Aeneas.Std Result
open X509.Spec X509.Spec.Der X509Verify
open tls_client

namespace TlsClient.TrustP

/-- The specification's answer to a presented chain: the end entity, the other certificates, the
time and the server's reference identifier. -/
abbrev Answer := Bytes → List Bytes → DateTime → ReferenceId → Except X509.Spec.Error Unit

/-- What the client needs of its trust store: on every chain a Certificate message can carry, and
with any sound signature verifier, it answers as `answer`. -/
def TrustLaw {T : Type} (inst : verify.ServerVerifier T) (trust : T) (answer : Answer) : Prop :=
  ∀ {V : Type} (vinst : x509_verify.signature.Verifier V) (v : V), Sound vinst v →
    ∀ (ee : Slice Std.U8) (inters : Slice (Slice Std.U8)) (server : x509_verify.path.ReferenceId)
      (now : x509_verify.der.DateTime), inters.length ≤ 16 →
      inst.verify_chain vinst trust v ee inters server now ⦃ x =>
        Match (fun _ _ => True) x
          (answer (bytes ee.val) (octetsOf inters) (dateTime now) (refOf server)) ⦄

/-! ## Mozilla's applied constraints -/

/-- The rows of `MOZILLA_APPLIED` as octets: a root's subject and key encodings and the
NameConstraints value Mozilla applies to that root beside any its certificate carries. The roots
oracle (`crates/anon-rpc-tor-wasm/roots/oracle`) checks the rows against webpki-roots. -/
def mozillaApplied : List (Bytes × Bytes × Bytes) :=
  roots.applied.MOZILLA_APPLIED.val.map fun r =>
    (bytes r.subject.val, bytes r.spki.val, bytes r.constraints.val)

/-- Whether a row names a certificate's subject and key. -/
def names (c : X509.Spec.Certificate) (r : Bytes × Bytes × Bytes) : Bool :=
  decide (r.1 = c.tbs.subject.encoding) && decide (r.2.1 = c.tbs.spki.encoding)

/-- The constraints Mozilla applies to a root certificate: those of the first row that names it. -/
def appliedOf (c : X509.Spec.Certificate) : Option Bytes :=
  (mozillaApplied.find? (names c)).map fun r => r.2.2

theorem applied_row {i : Nat} {row : roots.applied.Applied}
    (h : roots.applied.MOZILLA_APPLIED.val[i]? = some row) :
    mozillaApplied[i]? = some (bytes row.subject.val, bytes row.spki.val, bytes row.constraints.val) := by
  simp [mozillaApplied, List.getElem?_map, h]

theorem holds_at_spec (c : x509_verify.cert.Certificate) (i : Std.Usize) (hi : i.val < 1) :
    roots.applied.Holds.Insts.X509_verifyScanTest.at c i ⦃ b =>
      b = match mozillaApplied[i.val]? with
        | some r => names (certOf c) r
        | none => false ⦄ := by
  obtain ⟨row, hrow⟩ := array_some roots.applied.MOZILLA_APPLIED (i := i.val) (by simpa using hi)
  unfold roots.applied.Holds.Insts.X509_verifyScanTest.at
  rw [array_get hrow, applied_row hrow]
  have e1 : (certOf c).tbs.subject.encoding = bytes c.tbs.subject.encoding.val := rfl
  have e2 : (certOf c).tbs.spki.encoding = bytes c.tbs.spki.encoding.val := rfl
  simp only [bind_ok, slice_eq_spec, names, e1, e2]
  by_cases h1 : bytes row.subject.val = bytes c.tbs.subject.encoding.val <;> simp [h1, WP.spec_ok]

/-- **`applied_constraints` finds the constraints Mozilla applies to a certificate**, by its
subject and key. -/
theorem applied_constraints_spec (c : x509_verify.cert.Certificate) :
    roots.applied.applied_constraints c ⦃ o =>
      o.map (fun s => bytes s.val) = appliedOf (certOf c) ⦄ := by
  have hlen : roots.applied.MOZILLA_APPLIED.val.length = 1 := by
    simpa using roots.applied.MOZILLA_APPLIED.property
  have hml : mozillaApplied.length = 1 := by simp [mozillaApplied, hlen]
  unfold roots.applied.applied_constraints
  simp only [lift, bind_ok]
  refine WP.spec_bind (position_spec roots.applied.Holds.Insts.X509_verifyScanTest c _
    (fun i => match mozillaApplied[i]? with | some r => names (certOf c) r | none => false)
    (fun i hi => holds_at_spec c i (by simpa [Array.to_slice, Slice.len, hlen] using hi))) ?_
  intro o ho
  have hcount : (Slice.len (Array.to_slice roots.applied.MOZILLA_APPLIED)).val = 1 := by
    simp [Array.to_slice, Slice.len, hlen]
  cases o with
  | none =>
    simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      tls_client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      WP.spec_ok, Option.map_none]
    symm
    unfold appliedOf
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have := ho k (by rw [hcount]; omega)
    rw [List.getElem?_eq_getElem hk] at this
    simpa using this
  | some k =>
    obtain ⟨hk, hf, -⟩ := ho
    rw [hcount] at hk
    simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    obtain ⟨row, hrow⟩ := array_some roots.applied.MOZILLA_APPLIED (i := k.val) (by simpa using hk)
    rw [array_get hrow]
    try simp only [bind_ok]
    rw [WP.spec_ok]
    try simp only [Option.map_some]
    have hm := applied_row hrow
    rw [hm] at hf
    have hk0 : k.val = 0 := by omega
    unfold appliedOf
    have hfirst : mozillaApplied.find? (names (certOf c)) =
        some (bytes row.subject.val, bytes row.spki.val, bytes row.constraints.val) := by
      rw [hk0] at hm
      obtain ⟨r, rest, he⟩ : ∃ r rest, mozillaApplied = r :: rest := by
        cases h : mozillaApplied with
        | nil => simp [h] at hml
        | cons r rest => exact ⟨r, rest, rfl⟩
      rw [he] at hm ⊢
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp [hf]
    rw [hfirst]
    rfl

/-! ## One root -/

/-- The anchor of a root certificate's octets, with the constraints Mozilla applies to it. -/
def anchorOf (der : Bytes) : Except X509.Spec.Error TrustAnchor := do
  let c ← X509.Spec.Certificate.decode der
  let a ← TrustAnchor.ofCertificate c
  match appliedOf c with
  | none => pure a
  | some nc => pure { a with applied := some (← X509.Spec.NameConstraints.decode nc) }

theorem anchor_subject {c : X509.Spec.Certificate} {a : TrustAnchor}
    (h : TrustAnchor.ofCertificate c = .ok a) : a.subject = c.tbs.subject := by
  unfold TrustAnchor.ofCertificate at h
  cases he : Extensions.decode c.tbs with
  | error e => rw [he, cert_bind_err] at h; cases h
  | ok e => rw [he, cert_bind_ok, cert_pure_eq] at h; cases h; rfl

/-- The octets a root holds, borrowed from a prepared table or copied. -/
def octetsSlice : roots.Octets → Slice Std.U8
  | .Borrowed s => s
  | .Owned v => alloc.vec.Vec.deref v

theorem octets_eq (o : roots.Octets) : roots.octets o = ok (octetsSlice o) := by
  cases o <;> rfl

/-- The name a root holds. -/
def rootName (r : roots.Root) : x509_verify.cert.Name :=
  ⟨octetsSlice r.rdns, octetsSlice r.subject⟩

/-- A root stands for an anchor: its octets decode to that anchor, whose subject it copied, and
it copied the constraints Mozilla applies to it. -/
structure RootOk (r : roots.Root) (a : TrustAnchor) : Prop where
  anchor : anchorOf (bytes (octetsSlice r.der).val) = .ok a
  applied : ∃ c, X509.Spec.Certificate.decode (bytes (octetsSlice r.der).val) = .ok c ∧
    r.applied.map (fun v => bytes (octetsSlice v).val) = appliedOf c
  nameOk : NameOk (rootName r)
  subject : a.subject = nameOf (rootName r)

/-- A trust store stands for a list of anchors, in order: its prepared roots, then those it
added. -/
def RootsRep (self : roots.RootStore) (anchors : List TrustAnchor) : Prop :=
  List.Forall₂ RootOk (self.prepared.val ++ self.list.val) anchors

/-- `RootStore::new` trusts nothing. -/
theorem roots_new : roots.RootStore.new ⦃ s => RootsRep s [] ∧ s.list.length = 0 ⦄ := by
  unfold roots.RootStore.new
  simp only [lift, Array.to_slice, bind_ok, WP.spec_ok]
  exact ⟨by unfold RootsRep; simp [alloc.vec.Vec.new, Std.Array.empty], by simp [alloc.vec.Vec.new]⟩

theorem deref_val {A : Type} (v : alloc.vec.Vec A) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem to_vec_spec (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ v => v.val = s.val ⦄ := by
  refine WP.spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s
    (by simp [core.clone.CloneU8])) ?_
  intro v hv
  rw [hv]; simp [alloc.vec.Vec.val]

theorem anchor_of_eq {der : Bytes} {c : X509.Spec.Certificate} {a : TrustAnchor}
    (hd : X509.Spec.Certificate.decode der = .ok c) (ha : TrustAnchor.ofCertificate c = .ok a) :
    anchorOf der = match appliedOf c with
      | none => .ok a
      | some nc => (X509.Spec.NameConstraints.decode nc).map fun n => { a with applied := some n } := by
  unfold anchorOf
  rw [hd, cert_bind_ok, ha, cert_bind_ok]
  cases appliedOf c with
  | none => rfl
  | some nc =>
    simp only
    cases X509.Spec.NameConstraints.decode nc <;> rfl

/-- The root `Roots::add` pushes, once its octets decoded to `c`. -/
theorem push_root {self : roots.RootStore} {anchors : List TrustAnchor} (h : RootsRep self anchors)
    (der : alloc.vec.Vec Std.U8) (c : x509_verify.cert.Certificate) (hc : CertOk c)
    (hs : X509.Spec.Certificate.decode (bytes der.val) = .ok (certOf c))
    (applied : Option roots.Octets) {a : TrustAnchor}
    (happ : applied.map (fun v => bytes (octetsSlice v).val) = appliedOf (certOf c))
    (ha : anchorOf (bytes der.val) = .ok a) (hsub : a.subject = (certOf c).tbs.subject)
    (hroom : self.list.length < Usize.max) :
    (do
      let rdns ← alloc.slice.Slice.to_vec core.clone.CloneU8 c.tbs.subject.rdns
      let subject ← alloc.slice.Slice.to_vec core.clone.CloneU8 c.tbs.subject.encoding
      let v ← alloc.vec.Vec.push self.list
        ({ der := .Owned der, rdns := .Owned rdns, subject := .Owned subject, applied } : roots.Root)
      ok ((core.result.Result.Ok () : core.result.Result Unit x509_verify.error.Error),
        { self with list := v })) ⦃ x => RootsRep x.2 (anchors ++ [a]) ∧
          x.2.list.length = self.list.length + 1 ∧ x.1 = .Ok () ⦄ := by
  refine WP.spec_bind (to_vec_spec _) ?_
  intro rdns hrdns
  refine WP.spec_bind (to_vec_spec _) ?_
  intro subject hsubject
  refine WP.spec_bind (alloc.vec.Vec.push_spec self.list _ hroom) ?_
  intro v hv
  simp only [WP.spec_ok]
  have hname : rootName ⟨.Owned der, .Owned rdns, .Owned subject, applied⟩ = c.tbs.subject := by
    show (⟨alloc.vec.Vec.deref rdns, alloc.vec.Vec.deref subject⟩ : x509_verify.cert.Name) = _
    rw [show alloc.vec.Vec.deref rdns = c.tbs.subject.rdns from
        slice_ext (by rw [deref_val]; exact hrdns),
      show alloc.vec.Vec.deref subject = c.tbs.subject.encoding from
        slice_ext (by rw [deref_val]; exact hsubject)]
  refine ⟨?_, by simp [alloc.vec.Vec.length, hv], by simp⟩
  unfold RootsRep
  simp only [hv, ← List.append_assoc]
  refine List.rel_append h (.cons ⟨by simpa [octetsSlice, deref_val] using ha,
    ⟨certOf c, by simpa [octetsSlice, deref_val] using hs, happ⟩, ?_, ?_⟩ .nil)
  · rw [hname]; exact hc.tbs.subject
  · rw [hname, hsub]; rfl

/-- **`Roots::add` trusts exactly the certificates that make a trust anchor**, with the
constraints Mozilla applies to it, and leaves the store alone when it refuses one. -/
theorem roots_add {self : roots.RootStore} {anchors : List TrustAnchor} (h : RootsRep self anchors)
    (der : alloc.vec.Vec Std.U8) (hroom : self.list.length < Usize.max) :
    roots.RootStore.add self der ⦃ x => match x.1 with
      | .Ok _ => ∃ a, anchorOf (bytes der.val) = .ok a ∧ RootsRep x.2 (anchors ++ [a]) ∧
          x.2.list.length = self.list.length + 1
      | .Err e => anchorOf (bytes der.val) = .error (errE e) ∧ x.2 = self ⦄ := by
  unfold roots.RootStore.add
  refine WP.spec_bind (certificate_decode_spec (alloc.vec.Vec.deref der)) ?_
  intro x hx
  rcases match_cases hx with ⟨c, b, rfl, hs, rfl, hc⟩ | ⟨e, rfl, hs⟩
  swap
  · rw [deref_val] at hs
    unfold anchorOf
    rw [hs]; refused; exact ⟨trivial, trivial⟩
  rw [deref_val] at hs
  accepted
  refine WP.spec_bind (from_certificate_spec c hc) ?_
  intro x hx
  rcases match_cases hx with ⟨t, a, rfl, ha, hr⟩ | ⟨e, rfl, ha⟩
  swap
  · unfold anchorOf
    rw [hs, cert_bind_ok, ha]; refused; exact ⟨trivial, trivial⟩
  accepted
  have hsub : a.subject = (certOf c).tbs.subject := anchor_subject ha
  have heq := anchor_of_eq hs ha
  refine WP.spec_bind (applied_constraints_spec c) ?_
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    rw [← ho] at heq
    simp only at heq ⊢
    refine WP.spec_mono (push_root h der c hc hs none (by simpa using ho) heq hsub hroom) ?_
    rintro ⟨r, s'⟩ ⟨h1, h2, h3⟩
    simp only at h3; subst h3
    exact ⟨a, heq, h1, h2⟩
  | some k =>
    simp only [Option.map_some] at ho
    rw [← ho] at heq
    simp only at heq ⊢
    refine WP.spec_bind (name_constraints_decode_spec k) ?_
    intro y hy
    rcases match_cases hy with ⟨n, n', rfl, hd, hn⟩ | ⟨e, rfl, hd⟩
    swap
    · rw [hd] at heq
      refused
      exact ⟨heq, trivial⟩
    rw [hd] at heq
    accepted
    have hv' : (some (roots.Octets.Borrowed k)).map (fun v => bytes (octetsSlice v).val) =
        appliedOf (certOf c) := by
      rw [← ho]; simp [octetsSlice]
    refine WP.spec_mono
      (push_root h der c hc hs (some (.Borrowed k)) hv' heq (by rw [← hsub]) hroom) ?_
    rintro ⟨r, s'⟩ ⟨h1, h2, h3⟩
    simp only at h3; subst h3
    exact ⟨_, heq, h1, h2⟩

/-- Adds certificates in order and leaves out each one that `add` refuses. -/
def addAll (self : roots.RootStore) : List (alloc.vec.Vec Std.U8) → Result roots.RootStore
  | [] => ok self
  | der :: ders => do
    let (_, self) ← roots.RootStore.add self der
    addAll self ders

/-- **A trust store that `add` built holds the anchors of the certificates it took, and no
others.** -/
theorem roots_built (ders : List (alloc.vec.Vec Std.U8)) : ∀ {self : roots.RootStore}
    {anchors : List TrustAnchor}, RootsRep self anchors →
    self.list.length + ders.length ≤ Usize.max →
    addAll self ders ⦃ s => RootsRep s
      (anchors ++ ders.filterMap fun der => (anchorOf (bytes der.val)).toOption) ⦄ := by
  induction ders with
  | nil => intro self anchors h _; simpa [addAll] using h
  | cons der ders ih =>
    intro self anchors h hroom
    simp only [List.length_cons] at hroom
    unfold addAll
    refine WP.spec_bind (roots_add h der (by omega)) ?_
    rintro ⟨x, self'⟩ hx
    cases x with
    | Ok u =>
      obtain ⟨a, ha, hr, hl⟩ := hx
      refine WP.spec_mono (ih hr (by simp only at hl; omega)) ?_
      intro s hs
      simpa [ha, Except.toOption, List.filterMap_cons] using hs
    | Err e =>
      obtain ⟨ha, hs⟩ := hx
      simp only at hs
      subst hs
      refine WP.spec_mono (ih h (by omega)) ?_
      intro s hs
      simpa [ha, Except.toOption, List.filterMap_cons] using hs

theorem root_anchor {r : roots.Root} {a : TrustAnchor} (h : RootOk r a) :
    roots.Root.anchor r ⦃ x => ∃ t, x = .Ok t ∧ AnchorRel t a ⦄ := by
  have hd := h.anchor
  obtain ⟨c0, hc0, happ⟩ := h.applied
  unfold roots.Root.anchor
  rw [octets_eq, bind_ok]
  refine WP.spec_bind (certificate_decode_spec (octetsSlice r.der)) ?_
  intro x hx
  rcases match_cases hx with ⟨c, b, rfl, hs, rfl, hc⟩ | ⟨e, rfl, hs⟩
  swap
  · unfold anchorOf at hd
    rw [hs, cert_bind_err] at hd; cases hd
  rw [hs] at hc0
  cases hc0
  accepted
  refine WP.spec_bind (from_certificate_spec c hc) ?_
  intro x hx
  rcases match_cases hx with ⟨t, a0, rfl, ha0, hr⟩ | ⟨e, rfl, ha0⟩
  swap
  · unfold anchorOf at hd
    rw [hs, cert_bind_ok, ha0, cert_bind_err] at hd; cases hd
  accepted
  rw [anchor_of_eq hs ha0] at hd
  cases hap : r.applied with
  | none =>
    rw [hap] at happ
    simp only [Option.map_none] at happ
    rw [← happ] at hd
    simp only at hd
    cases hd
    simp only [WP.spec_ok]
    exact ⟨t, rfl, hr⟩
  | some v =>
    rw [hap] at happ
    simp only [Option.map_some] at happ
    rw [← happ] at hd
    simp only at hd
    simp only [octets_eq, bind_ok]
    refine WP.spec_bind (name_constraints_decode_spec (octetsSlice v)) ?_
    intro y hy
    rcases match_cases hy with ⟨n, n', rfl, hn, hrel⟩ | ⟨e, rfl, hn⟩
    swap
    · rw [hn] at hd; cases hd
    rw [hn] at hd
    simp only [Except.map] at hd
    cases hd
    accepted
    refine WP.spec_bind (with_applied_constraints_spec hr hrel) ?_
    intro t1 ht1
    simp only [WP.spec_ok]
    exact ⟨t1, rfl, ht1⟩

/-! ## The issuers a server presented -/

/-- The issuers noted once the intermediates below `i` were read: names that decoded, among them
the issuer of the end entity `ee` and of each of those intermediates. -/
structure Noted (ee : X509.Spec.Certificate) (inters : List Bytes) (i : Nat) (s : roots.Issuers) :
    Prop where
  len : 1 ≤ s.len.val ∧ s.len.val ≤ i + 1
  names : ∀ (k : Nat) (n : x509_verify.cert.Name), s.names.val[k]? = some n → NameOk n
  first : ∃ n, s.names.val[0]? = some n ∧ nameOf n = ee.tbs.issuer
  rest : ∀ (j : Nat) (b : Bytes), j < i → inters[j]? = some b →
    ∀ c, X509.Spec.Certificate.decode b = .ok c →
      ∃ k n, k < s.len.val ∧ s.names.val[k]? = some n ∧ nameOf n = c.tbs.issuer

theorem note_issuer {ee : X509.Spec.Certificate} (inters : Slice (Slice Std.U8))
    (hlen : inters.length ≤ 16) (i : Std.Usize) (s : roots.Issuers)
    (hi : i.val < (Slice.len inters).val) (h : Noted ee (octetsOf inters) i.val s) :
    roots.Intermediates.Insts.X509_verifyScanStepIssuers.at inters i s ⦃ x =>
      match x.1 with
      | .Ok _ => Noted ee (octetsOf inters) (i.val + 1) x.2
      | .Err _ => False ⦄ := by
  have hi : i.val < inters.val.length := by simpa using hi
  have hl : inters.val.length ≤ 16 := by simpa using hlen
  unfold roots.Intermediates.Insts.X509_verifyScanStepIssuers.at
  rw [index_some (List.getElem?_eq_getElem hi)]
  simp only [bind_ok]
  have hb : (octetsOf inters)[i.val]? = some (bytes inters.val[i.val].val) := by
    unfold octetsOf; simp [hi]
  refine WP.spec_bind (certificate_decode_spec inters.val[i.val]) ?_
  intro x hx
  rcases match_cases hx with ⟨c, b, rfl, hs, rfl, hc⟩ | ⟨e, rfl, hs⟩
  · have hn : s.len.val < (17#usize : Std.Usize).val := by have := h.len; simp; omega
    simp only [array_set _ _ _ hn, bind_ok]
    step as ⟨n, hn1⟩
    refine ⟨⟨by simp only [hn1]; omega, by simp only [hn1]; have := h.len; omega⟩, ?_, ?_, ?_⟩
    · intro k m hk
      rw [set_get _ _ _ _ hn] at hk
      split at hk
      · cases hk; exact hc.tbs.issuer
      · exact h.names k m hk
    · obtain ⟨m, h1, h2⟩ := h.first
      refine ⟨m, ?_, h2⟩
      rw [set_get _ _ _ _ hn, ite_eq_right (by have := h.len; omega)]; exact h1
    · intro j b hj hjb d hd
      by_cases he : j = i.val
      · subst he
        rw [hb] at hjb
        cases hjb
        rw [hs] at hd
        cases hd
        exact ⟨s.len.val, _, by simp only [hn1]; omega, by
          rw [set_get _ _ _ _ hn, ite_eq_left rfl], rfl⟩
      · obtain ⟨k, m, h1, h2, h3⟩ := h.rest j b (by omega) hjb d hd
        refine ⟨k, m, by simp only [hn1]; omega, ?_, h3⟩
        rw [set_get _ _ _ _ hn, ite_eq_right (by omega)]; exact h2
  · simp only [WP.spec_ok]
    refine ⟨⟨h.len.1, by have := h.len; omega⟩, h.names, h.first, fun j b hj hjb d hd => ?_⟩
    by_cases he : j = i.val
    · subst he
      rw [hb] at hjb
      cases hjb
      rw [hs] at hd
      cases hd
    · exact h.rest j b (by omega) hjb d hd

/-! ## The anchors a chain can reach -/

/-- Whether one of the noted issuers is the anchor's name. -/
def reached (s : roots.Issuers) (a : TrustAnchor) : Bool :=
  (List.range s.len.val).any fun k => match s.names.val[k]? with
    | some n => a.subject.matchesUpTo (some 16) (nameOf n)
    | none => false

theorem named_spec (s : roots.Issuers) (hlen : s.len.val ≤ 17)
    (hn : ∀ (k : Nat) (n : x509_verify.cert.Name), s.names.val[k]? = some n → NameOk n)
    {r : roots.Root} {a : TrustAnchor} (h : RootOk r a) :
    x509_verify.scan.position roots.Named.Insts.X509_verifyScanTest
      { issuers := s, subject := rootName r } s.len ⦃ o =>
        core.option.Option.is_some o = reached s a ⦄ := by
  refine WP.spec_mono (position_spec roots.Named.Insts.X509_verifyScanTest _ s.len
    (fun k => match s.names.val[k]? with
      | some n => a.subject.matchesUpTo (some 16) (nameOf n)
      | none => false) ?_) ?_
  · intro i hi
    obtain ⟨n, hget⟩ := array_some s.names (i := i.val) (by simp; omega)
    show roots.Named.Insts.X509_verifyScanTest.at _ i ⦃ _ ⦄
    unfold roots.Named.Insts.X509_verifyScanTest.at
    rw [array_get hget]
    simp only [bind_ok, hget]
    rw [h.subject]
    exact name_matches_spec _ _ h.nameOk (hn _ _ hget)
  · intro o ho
    unfold reached
    cases o with
    | some k =>
      simp only at ho
      symm
      rw [show core.option.Option.is_some (some k) = true from rfl, List.any_eq_true]
      exact ⟨k.val, List.mem_range.mpr ho.1, ho.2.1⟩
    | none =>
      simp only at ho
      symm
      rw [show core.option.Option.is_some (none : Option Std.Usize) = false from rfl,
        List.any_eq_false]
      intro k hk
      rw [ho k (List.mem_range.mp hk)]; simp

/-- One root of a pass over `trusted`, after the anchors `base` an earlier pass kept. -/
theorem reach_step (s : roots.Issuers) (hlen : s.len.val ≤ 17)
    (hn : ∀ (k : Nat) (n : x509_verify.cert.Name), s.names.val[k]? = some n → NameOk n)
    (trusted : Slice roots.Root) {anchors : List TrustAnchor}
    (h : List.Forall₂ RootOk trusted.val anchors) (base : List TrustAnchor)
    (hbase : base.length + trusted.val.length ≤ Usize.max) (i : Std.Usize)
    (out : alloc.vec.Vec x509_verify.path.TrustAnchor) (hi : i.val < trusted.val.length)
    (hinv : out.val.length ≤ base.length + i.val ∧
      List.Forall₂ AnchorRel out.val (base ++ (anchors.take i.val).filter (reached s))) :
    roots.Reach.Insts.X509_verifyScanStepVecTrustAnchor.at
      { trusted, issuers := s } i out ⦃ x =>
      match x.1 with
      | .Ok _ => x.2.val.length ≤ base.length + (i.val + 1) ∧
          List.Forall₂ AnchorRel x.2.val (base ++ (anchors.take (i.val + 1)).filter (reached s))
      | .Err _ => False ⦄ := by
  obtain ⟨hl, hf⟩ := hinv
  have hal : i.val < anchors.length := by rw [← List.Forall₂.length_eq h]; exact hi
  have hr : RootOk trusted.val[i.val] anchors[i.val] := by
    exact List.Forall₂.get h hi hal
  have ht : (anchors.take (i.val + 1)).filter (reached s) =
      (anchors.take i.val).filter (reached s) ++
        if reached s anchors[i.val] then [anchors[i.val]] else [] := by
    rw [List.take_succ_eq_append_getElem hal, List.filter_append, List.filter_cons, List.filter_nil]
  rw [ht]
  unfold roots.Reach.Insts.X509_verifyScanStepVecTrustAnchor.at
  simp only
  rw [show Slice.index_usize trusted i = ok trusted.val[i.val] from
    index_some (List.getElem?_eq_getElem hi)]
  simp only [bind_ok, roots.Root.name, octets_eq]
  refine WP.spec_bind (named_spec s hlen hn hr) ?_
  intro o ho
  simp only [ho]
  cases reached s anchors[i.val] with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok, List.append_nil]
    exact ⟨by omega, hf⟩
  | true =>
    simp only [ite_true]
    refine WP.spec_bind (root_anchor hr) ?_
    rintro _ ⟨t, rfl, hrel⟩
    accepted
    refine WP.spec_bind (alloc.vec.Vec.push_spec out t (by
      show out.val.length < _; omega)) ?_
    intro v hv
    simp only [WP.spec_ok, hv]
    exact ⟨by simp; omega, by
      rw [← List.append_assoc]; exact List.rel_append hf (.cons hrel .nil)⟩

/-! ## The trust stores -/

set_option maxHeartbeats 1000000 in
/-- **A `RootStore` answers as `verifyServer` does over the anchors of every root it holds**,
prepared or added, the ones it doesn't decode included. Its two lists fit in one vector of
anchors. -/
theorem roots_law {self : roots.RootStore} {anchors : List TrustAnchor} (h : RootsRep self anchors)
    (hroom : self.prepared.val.length + self.list.val.length ≤ Usize.max) :
    TrustLaw roots.RootStore.Insts.Tls_clientVerifyServerVerifier self (verifyServer anchors) := by
  intro V vinst v hv ee inters server now hlen
  have hl : inters.val.length ≤ 16 := by simpa using hlen
  show roots.RootStore.Insts.Tls_clientVerifyServerVerifier.verify_chain vinst self v ee inters
    server now ⦃ _ ⦄
  unfold roots.RootStore.Insts.Tls_clientVerifyServerVerifier.verify_chain
  simp only
  rw [ite_eq_right (by simp [messages.MAX_CERTIFICATES]; scalar_tac)]
  refine WP.spec_bind (certificate_decode_spec ee) ?_
  intro x hx
  rcases match_cases hx with ⟨c, b, rfl, hs, rfl, hc⟩ | ⟨e, rfl, hs⟩
  swap
  · rw [verifyServer_eq, hs]; refused
  accepted
  refine WP.spec_bind (each_spec roots.Intermediates.Insts.X509_verifyScanStepIssuers inters
    0#usize (Slice.len inters) _ (by simp) (Noted (certOf c) (octetsOf inters)) (fun _ _ => False)
    ?_ (fun i s _ hi hinv => note_issuer inters hlen i s hi hinv)) ?_
  · refine ⟨⟨by simp, by simp⟩, ?_, ⟨c.tbs.issuer, by simp [Array.repeat], rfl⟩, by simp⟩
    intro k n hk
    have : n = c.tbs.issuer := by
      have := List.mem_of_getElem? hk
      simpa [Array.repeat] using this
    rw [this]; exact hc.tbs.issuer
  rintro ⟨x, s⟩ hx
  cases x with
  | Err e => exact hx.elim
  | Ok u =>
  simp only at hx
  accepted
  have hsl : s.len.val ≤ 17 := by have := hx.len; simp at this; omega
  have hp : List.Forall₂ RootOk self.prepared.val (anchors.take self.prepared.val.length) := by
    simpa using List.forall₂_take self.prepared.val.length h
  have hq : List.Forall₂ RootOk (alloc.vec.Vec.deref self.list).val
      (anchors.drop self.prepared.val.length) := by
    rw [deref_val]; simpa using List.forall₂_drop self.prepared.val.length h
  refine WP.spec_bind (each_spec roots.Reach.Insts.X509_verifyScanStepVecTrustAnchor
    { trusted := self.prepared, issuers := s } 0#usize (Slice.len self.prepared) _ (by simp)
    (fun i out => out.val.length ≤ ([] : List TrustAnchor).length + i ∧ List.Forall₂ AnchorRel
      out.val ([] ++ ((anchors.take self.prepared.val.length).take i).filter (reached s)))
    (fun _ _ => False) ?_ (fun i out _ hi hinv => reach_step s hsl hx.names self.prepared hp []
      (by simpa using self.prepared.property) i out (by simpa using hi) hinv)) ?_
  · simp [alloc.vec.Vec.new]
  rintro ⟨x, first⟩ hfirst
  cases x with
  | Err e => exact hfirst.elim
  | Ok u =>
  simp only [Slice.len_val, List.take_take, Nat.min_self, List.nil_append, List.length_nil,
    Nat.zero_add] at hfirst
  accepted
  have hbase : ((anchors.take self.prepared.val.length).filter (reached s)).length +
      (alloc.vec.Vec.deref self.list).val.length ≤ Usize.max := by
    have h1 := List.length_filter_le (reached s) (anchors.take self.prepared.val.length)
    have h2 := List.length_take_le self.prepared.val.length anchors
    rw [deref_val]; omega
  refine WP.spec_bind (each_spec roots.Reach.Insts.X509_verifyScanStepVecTrustAnchor
    { trusted := alloc.vec.Vec.deref self.list, issuers := s } 0#usize
    (alloc.vec.Vec.len self.list) _ (by simp)
    (fun i out => out.val.length ≤
        ((anchors.take self.prepared.val.length).filter (reached s)).length + i ∧
      List.Forall₂ AnchorRel out.val ((anchors.take self.prepared.val.length).filter (reached s) ++
        ((anchors.drop self.prepared.val.length).take i).filter (reached s)))
    (fun _ _ => False) ?_ (fun i out _ hi hinv => reach_step s hsl hx.names _ hq _ hbase i out
      (by simpa [deref_val] using hi) hinv)) ?_
  · refine ⟨by rw [List.Forall₂.length_eq hfirst.2]; simp, by simpa using hfirst.2⟩
  rintro ⟨x, out⟩ ho
  cases x with
  | Err e => exact ho.elim
  | Ok u =>
  simp only at ho
  accepted
  have hall : (anchors.drop self.prepared.val.length).take (alloc.vec.Vec.len self.list).val =
      anchors.drop self.prepared.val.length := by
    apply List.take_of_length_le
    rw [← List.Forall₂.length_eq hq, deref_val]; simp
  rw [hall, ← List.filter_append, List.take_append_drop] at ho
  rw [← verifyServer_filter anchors (bytes ee.val) (octetsOf inters) (dateTime now) (refOf server)
    (reached s) ?_]
  · exact verify_server_spec hv (alloc.vec.Vec.deref out) (by rw [deref_val]; exact ho.2) ee
      inters now server
  · intro b hb d hd a ha
    have hat : ∃ k n, k < s.len.val ∧ s.names.val[k]? = some n ∧ nameOf n = d.tbs.issuer := by
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hs] at hd
        cases hd
        obtain ⟨n, h1, h2⟩ := hx.first
        exact ⟨0, n, by have := hx.len; omega, h1, h2⟩
      · obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
        have hjl : j < inters.val.length := by simpa [octetsOf] using hj
        exact hx.rest j b (by simpa using hjl) (by rw [List.getElem?_eq_getElem hj, hjb]) d hd
    obtain ⟨k, n, h1, h2, h3⟩ := hat
    unfold reached
    rw [List.any_eq_true]
    refine ⟨k, List.mem_range.mpr h1, ?_⟩
    simp only [h2, h3]; exact ha

/-- A store with nothing prepared answers as `verifyServer` does with no other condition: its roots
are one vector. -/
theorem roots_law_added {self : roots.RootStore} {anchors : List TrustAnchor}
    (h : RootsRep self anchors) (hp : self.prepared.val = []) :
    TrustLaw roots.RootStore.Insts.Tls_clientVerifyServerVerifier self (verifyServer anchors) :=
  roots_law h (by rw [hp]; simpa using self.list.property)

/-- `RootStore::prepared` stands for the anchors its table stands for, and adds none. -/
theorem roots_prepared (table : Slice roots.Root) {anchors : List TrustAnchor}
    (h : List.Forall₂ RootOk table.val anchors) :
    roots.RootStore.impl.prepared table ⦃ s => RootsRep s anchors ∧ s.list.length = 0 ⦄ := by
  unfold roots.RootStore.impl.prepared
  simp only [WP.spec_ok]
  exact ⟨by unfold RootsRep; simpa [alloc.vec.Vec.new] using h, by simp [alloc.vec.Vec.new]⟩

/-- `WebPkiVerifier` answers as `verifyServer` does over its anchors, when the caller built them
with `from_certificate` or `from_mtc_ca`. -/
theorem web_pki_law (self : verify.WebPkiVerifier) {anchors : List TrustAnchor}
    (h : List.Forall₂ AnchorRel self.anchors.val anchors) :
    TrustLaw verify.WebPkiVerifier.Insts.Tls_clientVerifyServerVerifier self
      (verifyServer anchors) :=
  fun _ _ hv ee inters server now _ => verify_server_spec hv self.anchors h ee inters now server

/-- The first answer when it accepts, and the second otherwise. -/
def either (first second : Answer) : Answer := fun ee inters time ref =>
  match first ee inters time ref with
  | .ok () => .ok ()
  | .error _ => second ee inters time ref

/-- `Either` accepts what either of its trust stores accepts. -/
theorem either_law {A B : Type} {ia : verify.ServerVerifier A} {ib : verify.ServerVerifier B}
    {t : verify.Either A B} {first second : Answer} (ha : TrustLaw ia t.first first)
    (hb : TrustLaw ib t.second second) :
    TrustLaw (verify.Either.Insts.Tls_clientVerifyServerVerifier ia ib) t
      (either first second) := by
  intro V vinst v hv ee inters server now hlen
  show verify.Either.Insts.Tls_clientVerifyServerVerifier.verify_chain ia ib vinst t v ee inters
    server now ⦃ _ ⦄
  unfold verify.Either.Insts.Tls_clientVerifyServerVerifier.verify_chain either
  refine WP.spec_bind (ha vinst v hv ee inters server now hlen) ?_
  intro x hx
  rcases match_cases hx with ⟨_, _, rfl, hs, -⟩ | ⟨e, rfl, hs⟩
  · rw [hs]; simp only [WP.spec_ok]; trivial
  · rw [hs]; exact hb vinst v hv ee inters server now hlen

/-- `Either` of two lists of roots trusts both lists: a chain is accepted exactly when the
specification accepts it over one list or the other. -/
theorem either_ok {first second : Answer} {ee : Bytes} {inters : List Bytes} {time : DateTime}
    {ref : ReferenceId} : either first second ee inters time ref = .ok () ↔
      first ee inters time ref = .ok () ∨ second ee inters time ref = .ok () := by
  unfold either
  cases first ee inters time ref with
  | ok u => simp
  | error e => simp

/-- An `Arc` answers as its referent. -/
theorem arc_law {T : Type} {inst : verify.ServerVerifier T} {t : T} {answer : Answer}
    (h : TrustLaw inst t answer) :
    TrustLaw (alloc.sync.Arc.Insts.Tls_clientVerifyServerVerifier inst) t answer := by
  intro V vinst v hv ee inters server now hlen
  show alloc.sync.Arc.Insts.Tls_clientVerifyServerVerifier.verify_chain inst vinst t v ee inters
    server now ⦃ _ ⦄
  unfold alloc.sync.Arc.Insts.Tls_clientVerifyServerVerifier.verify_chain
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_ok]
  exact h vinst v hv ee inters server now hlen

end TlsClient.TrustP
