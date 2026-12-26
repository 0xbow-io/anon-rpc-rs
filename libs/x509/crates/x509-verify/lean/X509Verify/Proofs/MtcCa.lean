import X509Verify.Proofs.CaName
import X509Verify.Proofs.Size
import X509Verify.Proofs.Signature

/-!
# The Merkle Tree CA (draft-ietf-plants-merkle-tree-certs-09 §5.5, §7.1)

`caOf` is the specification's CA for a decoder's `MtcCa`: the CA's own cosigner comes first, and
the serial numbers outside the CA certificate's range are two revoked ranges.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

/-! ## Serial numbers -/

theorem u64_try_from (v : Std.U128) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from v ⦃ r =>
      if v.val < 2 ^ 64 then ∃ u : Std.U64, r = .Ok u ∧ u.val = v.val else r = .Err () ⦄ := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
  have hn : UScalarTy.U64.numBits = 64 := rfl
  by_cases h : v.val < 2 ^ 64
  · rw [ite_eq_left (show v.val ≤ UScalar.max .U64 by simp only [UScalar.max, hn]; omega)]
    simp only [WP.spec_ok]
    rw [ite_eq_left h]
    exact ⟨_, rfl, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h⟩
  · rw [ite_eq_right (show ¬v.val ≤ UScalar.max .U64 by simp only [UScalar.max, hn]; omega)]
    simp only [WP.spec_ok]
    rw [ite_eq_right h]
    exact trivial

theorem serial_number_spec (c : Slice Std.U8) (i : Int) (h : decodeInteger (bytes c.val) = .ok i) :
    mtc.serial_number c ⦃ o =>
      if 0 ≤ i ∧ i < 2 ^ 64 then ∃ u : Std.U64, o = some u ∧ (u.val : Int) = i else o = none ⦄ := by
  unfold mtc.serial_number
  refine WP.spec_bind (integer_to_u128_spec c i h) ?_
  intro o ho
  by_cases hc : 0 ≤ i ∧ i < 2 ^ 128
  · rw [ite_eq_left hc] at ho
    cases o with
    | none => cases ho
    | some v =>
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [branch_bind_some]
      refine WP.spec_bind (u64_try_from v) ?_
      intro r hr
      by_cases h6 : v.val < 2 ^ 64
      · rw [ite_eq_left h6] at hr
        obtain ⟨u, rfl, hu⟩ := hr
        simp only [core.result.Result.ok, WP.spec_ok]
        rw [ite_eq_left (by omega)]
        exact ⟨u, rfl, by omega⟩
      · rw [ite_eq_right h6] at hr
        subst hr
        simp only [core.result.Result.ok, WP.spec_ok]
        rw [ite_eq_right (by omega)]
        exact trivial
  · rw [ite_eq_right hc] at ho
    cases o with
    | some v => cases ho
    | none =>
      simp only [branch_bind_none, residual_none, WP.spec_ok]
      rw [ite_eq_right (by omega)]
      exact trivial

theorem shl_48 : (1#u64 <<< 48#i32 : Result Std.U64) ⦃ i => i.val = 2 ^ 48 ⦄ := by
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec 1#u64 48#i32 (by simp) (by simp)) ?_
  rintro i ⟨h, -⟩
  rw [h]
  simp [U64.size, U64.numBits]

theorem logged_serial_spec (c : Slice Std.U8) (i : Int) (h : decodeInteger (bytes c.val) = .ok i) :
    mtc.logged_serial c ⦃ r =>
      if 2 ^ 48 ≤ i ∧ i < 2 ^ 64 then ∃ u : Std.U64, r = .Ok u ∧ (u.val : Int) = i
      else r = .Err .MtcIssuer ⦄ := by
  unfold mtc.logged_serial
  refine WP.spec_bind (serial_number_spec c i h) ?_
  intro o ho
  by_cases hc : 0 ≤ i ∧ i < 2 ^ 64
  · rw [ite_eq_left hc] at ho
    obtain ⟨u, rfl, hu⟩ := ho
    simp only
    refine WP.spec_bind shl_48 ?_
    intro m hm
    by_cases h4 : 2 ^ 48 ≤ i
    · rw [ite_eq_left (show u ≥ m by scalar_tac)]
      simp only [WP.spec_ok]
      rw [ite_eq_left (And.intro h4 hc.2)]
      exact ⟨u, rfl, hu⟩
    · rw [ite_eq_right (show ¬u ≥ m by scalar_tac)]
      simp only [WP.spec_ok]
      rw [ite_eq_right (by omega)]
      exact trivial
  · rw [ite_eq_right hc] at ho
    subst ho
    simp only [WP.spec_ok]
    rw [ite_eq_right (by omega)]
    exact trivial

/-! ## The CA -/

def cosignerOf (c : mtc.Cosigner) : X509.Spec.Mtc.Cosigner :=
  ⟨bytes c.id.val, spkiOf c.key, algOf c.algorithm⟩

/-- A cosigner whose key and algorithm decoded. -/
structure CosignerOk (c : mtc.Cosigner) : Prop where
  key : SpkiOk c.key
  algorithm : AlgOk c.algorithm

def subtreeOf (t : mtc.TrustedSubtree) : X509.Spec.Mtc.TrustedSubtree :=
  ⟨t.log_number.val, t.start.val, t.«end».val, bytes t.hash.val⟩

/-- The IDs in a list. -/
def idsOf (l : Slice (Slice Std.U8)) : List Bytes := l.val.map fun s => bytes s.val

def policyOf (ca : mtc.MtcCa) : X509.Spec.Mtc.CosignerPolicy where
  required := match ca.policy.required with
    | none => [bytes ca.ca_id.val]
    | some ids => idsOf ids
  quorum := ca.policy.quorum.val
  quorumOf := idsOf ca.policy.quorum_of

def caOf (ca : mtc.MtcCa) : X509.Spec.Mtc.MtcCa where
  caId := bytes ca.ca_id.val
  cosigners := cosignerOf ca.ca_cosigner :: ca.cosigners.val.map cosignerOf
  policy := policyOf ca
  trustedSubtrees := ca.trusted_subtrees.val.map subtreeOf
  revoked := (0, ca.min_serial.val) :: (ca.max_serial.val + 1, 2 ^ 64) ::
    ca.revoked.val.map fun r => (r.1.val, r.2.val)

/-- A CA from `MtcCa::from_certificate`, with cosigners whose keys and algorithms decoded. -/
structure CaOk (ca : mtc.MtcCa) : Prop where
  «name» : NameOk ca.«name»
  whole : NameWhole ca.«name»
  id : caIdOfName (nameOf ca.«name») = some (bytes ca.ca_id.val)
  own : CosignerOk ca.ca_cosigner
  own_id : bytes ca.ca_cosigner.id.val = bytes ca.ca_id.val
  cosigners : ∀ c ∈ ca.cosigners.val, CosignerOk c

/-- The fields of the `MTCCertificationAuthority`. -/
def CaFields (a : cert.AlgorithmIdentifier × Slice Std.U8 × Slice Std.U8)
    (b : AlgorithmIdentifier × Int × Int) : Prop :=
  b.1 = algOf a.1 ∧ AlgOk a.1 ∧ decodeInteger (bytes a.2.1.val) = .ok b.2.1 ∧
    decodeInteger (bytes a.2.2.val) = .ok b.2.2

/-- What the SEQUENCE of an `MTCCertificationAuthority` holds, as `MtcCa.ofCertificate` reads it. -/
def caFields : Parser (AlgorithmIdentifier × Int × Int) :=
  do pure (← algorithmIdentifier, ← integer, ← integer)

/-- The `MTCCertificationAuthority`, as `MtcCa.ofCertificate` reads it. -/
def caExtension : Parser (AlgorithmIdentifier × Int × Int) := do
  let s ← element tagSequence
  StateT.lift <| parseAll caFields s.contents

theorem ca_fields_spec (c : Slice Std.U8) :
    mtc.ca_fields c ⦃ x => Match CaFields x (parseAll caFields (bytes c.val)) ⦄ := by
  unfold mtc.ca_fields caFields
  accepted
  reads (algorithm_identifier_spec (inBounds_new c)) with a a' r1 hs1 hr1 hb1
  obtain ⟨rfl, ha⟩ := hr1
  reads (integer_spec hb1) with m m' r2 hs2 hr2 hb2
  reads (integer_spec hb2) with n n' r3 hs3 hr3 hb3
  finishes hb3
  simp only [WP.spec_ok, match_ok_ok]
  exact ⟨rfl, ha, hr2.2, hr3.2⟩

theorem ca_extension_spec (v : Slice Std.U8) :
    mtc.ca_extension v ⦃ x => Match CaFields x (parseAll caExtension (bytes v.val)) ⦄ := by
  unfold mtc.ca_extension caExtension
  accepted
  reads (element_spec (inBounds_new v) der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  have hf := ca_fields_spec e.contents
  rw [parseAll_eq] at hf
  matches hf with a b hs2 hr2
  finishes hb1
  simp only [WP.spec_ok, match_ok_ok]
  exact hr2

theorem pe_mtc : decodeOid (bytes mtc.ID_PE_MTC_CA_SHA256.val) = .ok idPeMtcCaSha256 := by
  oid_const mtc.ID_PE_MTC_CA_SHA256 [43, 6, 1, 5, 5, 7, 1, 38]

theorem ofCertificate_eq (c : Certificate) : X509.Spec.Mtc.MtcCa.ofCertificate c = (do
    let t := c.tbs
    let some caId := caIdOfName t.subject | throw .mtcIssuer
    let some e := t.extension? idPeMtcCaSha256 | throw .mtcIssuer
    if !e.critical then throw .mtcIssuer
    let (sigAlg, minSerial, maxSerial) ← parseAll caExtension e.value
    let lo : Int := 2 ^ 48
    let hi : Int := 2 ^ 64 - 1
    if minSerial < lo ∨ minSerial > hi ∨ maxSerial < lo ∨ maxSerial > hi then throw .mtcIssuer
    pure ⟨caId, [⟨caId, t.spki, sigAlg⟩], ⟨[caId], 0, []⟩, [],
      [(0, minSerial.toNat), (maxSerial.toNat + 1, 2 ^ 64)]⟩) := rfl

/-- `MtcCa::from_certificate` is the specification's `MtcCa.ofCertificate`. -/
theorem mtc_ca_from_certificate_spec (c : cert.Certificate) (h : CertOk c) :
    mtc.MtcCa.from_certificate c ⦃ x =>
      Match (fun a b => b = caOf a ∧ CaOk a) x (X509.Spec.Mtc.MtcCa.ofCertificate (certOf c)) ⦄ := by
  unfold mtc.MtcCa.from_certificate
  rw [ofCertificate_eq]
  refine WP.spec_bind (ca_id_of_name_spec _ h.tbs.subject) ?_
  intro o ho
  have e1 : (certOf c).tbs.subject = nameOf c.tbs.subject := rfl
  simp only [e1, ← ho]
  cases o with
  | none => simp [errE, cert_throw_eq]
  | some id =>
  simp only [Option.map_some]
  refine WP.spec_bind (find_spec _ h.tbs.extensions _ pe_mtc) ?_
  rintro _ ⟨o, rfl, hf, hok⟩
  have e2 : (certOf c).tbs.extension? idPeMtcCaSha256 = o.map extOf := hf
  simp only [e2, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases o with
  | none => simp [errE, cert_throw_eq]
  | some e =>
  simp only [Option.map_some]
  have e3 : (extOf e).critical = e.critical := rfl
  have e4 : (extOf e).value = bytes e.value.val := rfl
  rw [e3, e4]
  cases e.critical with
  | false => simp [errE, cert_throw_eq, cert_bind_err]
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  have hx := ca_extension_spec e.value
  refine WP.spec_bind hx ?_
  intro x hx
  rcases match_cases hx with ⟨a, b, rfl, hs2, hr2⟩ | ⟨e, rfl, hs2⟩
  swap
  · rw [hs2]; refused
  rw [hs2]
  obtain ⟨ai, mn, mx⟩ := a
  obtain ⟨ai', mn', mx'⟩ := b
  obtain ⟨rfl, hai, hmn, hmx⟩ := hr2
  simp only at hmn hmx
  accepted
  refine WP.spec_bind (logged_serial_spec mn mn' hmn) ?_
  intro r hr
  by_cases h1 : 2 ^ 48 ≤ mn' ∧ mn' < 2 ^ 64
  swap
  · rw [ite_eq_right h1] at hr
    subst hr
    refused
    rw [ite_eq_left (by omega)]
    simp [errE, cert_bind_err]
  rw [ite_eq_left h1] at hr
  obtain ⟨u, rfl, hu⟩ := hr
  accepted
  refine WP.spec_bind (logged_serial_spec mx mx' hmx) ?_
  intro r hr
  by_cases h2 : 2 ^ 48 ≤ mx' ∧ mx' < 2 ^ 64
  swap
  · rw [ite_eq_right h2] at hr
    subst hr
    refused
    rw [ite_eq_left (by omega)]
    simp [errE, cert_bind_err]
  rw [ite_eq_left h2] at hr
  obtain ⟨w, rfl, hw⟩ := hr
  accepted
  rw [ite_eq_right (by omega)]
  simp only [lift, bind_ok, WP.spec_ok, match_ok_ok, cert_bind_ok]
  have hnil : ∀ {α : Type}, (Array.to_slice (Std.Array.empty α)).val = [] := by
    intro α; simp [Array.to_slice, Std.Array.empty]
  refine ⟨?_, ⟨h.tbs.subject, h.tbs.subject_whole, ho.symm, ⟨h.tbs.spki, hai⟩, rfl, by rw [hnil]; simp⟩⟩
  simp only [caOf, policyOf, idsOf, hnil, List.map_nil]
  have e5 : mn'.toNat = u.val := by omega
  have e6 : mx'.toNat = w.val := by omega
  rw [e5, e6]
  rfl

/-! ## Lookups -/

/-- The first index whose element passes `p`, as `scan::position` finds it. -/
theorem position_find {α : Type} (l : List α) (p : α → Bool) (o : Option Std.Usize)
    (h : match o with
      | some k => k.val < l.length ∧ (l[k.val]?).any p = true ∧ ∀ j < k.val, (l[j]?).any p = false
      | none => ∀ j < l.length, (l[j]?).any p = false) :
    l.find? p = o.bind fun k => l[k.val]? := by
  cases o with
  | none =>
    rw [Option.bind_none, List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have := h j hj
    rw [List.getElem?_eq_getElem hj] at this
    simpa using this
  | some k =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [Option.bind_some, List.getElem?_eq_getElem h1, List.find?_eq_some_iff_getElem]
    rw [List.getElem?_eq_getElem h1] at h2
    refine ⟨by simpa using h2, k.val, h1, rfl, ?_⟩
    intro j hj
    have := h3 j hj
    rw [List.getElem?_eq_getElem (by omega)] at this
    simpa using this

theorem cosigner_spec (ca : mtc.MtcCa) (h : CaOk ca) (id : Slice Std.U8) :
    mtc.MtcCa.cosigner ca id ⦃ o =>
      o.map cosignerOf = (caOf ca).cosigners.find? (·.id == bytes id.val) ∧
      ∀ c, o = some c → CosignerOk c ⦄ := by
  unfold mtc.MtcCa.cosigner
  rw [slice_eq_spec, bind_ok]
  simp only [caOf, List.find?_cons]
  have e1 : (cosignerOf ca.ca_cosigner).id = bytes ca.ca_cosigner.id.val := rfl
  rw [e1]
  by_cases hid : bytes ca.ca_cosigner.id.val = bytes id.val
  · rw [ite_eq_left (decide_eq_true hid)]
    simp only [WP.spec_ok, hid, beq_self_eq_true, Option.map_some, true_and]
    rintro c ⟨⟩; exact h.own
  · rw [ite_eq_right (by simpa using hid)]
    rw [show (bytes ca.ca_cosigner.id.val == bytes id.val) = false by simpa using hid]
    have hl : (Slice.len ca.cosigners).val = ca.cosigners.val.length := by simp [Slice.length]
    dsimp only
    refine WP.spec_bind (position_spec _ _ _
      (fun j => (ca.cosigners.val[j]?).any fun c => bytes c.id.val == bytes id.val) ?_) ?_
    · intro i hi
      change mtc.HasId.Insts.X509_verifyScanTest.at _ i ⦃ _ ⦄
      unfold mtc.HasId.Insts.X509_verifyScanTest.at
      dsimp only
      rw [hl] at hi
      step as ⟨c, hc⟩
      rw [slice_eq_spec]
      simp only [WP.spec_ok]
      rw [List.getElem?_eq_getElem hi, Option.any_some, hc, beq_eq_decide]
    · intro o ho
      rw [hl] at ho
      have hf := position_find ca.cosigners.val (fun c => bytes c.id.val == bytes id.val) o ho
      have hm : (ca.cosigners.val.map cosignerOf).find? (·.id == bytes id.val) =
          (ca.cosigners.val.find? fun c => bytes c.id.val == bytes id.val).map cosignerOf := by
        rw [List.find?_map]; rfl
      rw [hm, hf]
      cases o with
      | none => simp only [branch_bind_none, residual_none, WP.spec_ok]; simp
      | some k =>
        simp only [branch_bind_some, Option.bind_some]
        have hk := ho.1
        step as ⟨c, hc⟩
        rw [List.getElem?_eq_getElem hk, hc]
        exact ⟨rfl, by rintro _ ⟨⟩; exact h.cosigners _ (List.getElem_mem hk)⟩

theorem in_ranges_spec (ranges : Slice (Std.U128 × Std.U128)) (v : Std.U128) :
    mtc.in_ranges ranges v ⦃ b =>
      b = ranges.val.any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val) ⦄ := by
  unfold mtc.in_ranges mtc.in_ranges_loop
  have hl : (Slice.len ranges).val = ranges.val.length := by simp [Slice.length]
  apply loop.spec_decr_nat (fun i : Std.Usize => ranges.val.length - i.val)
    (fun i => i.val ≤ ranges.val.length ∧
      ((ranges.val.any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val)) =
        (ranges.val.drop i.val).any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val)))
  · rintro i ⟨hi, he⟩
    unfold mtc.in_ranges_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < ranges.val.length := by scalar_tac
      step as ⟨p, hp⟩
      rw [List.drop_eq_getElem_cons hlt', List.any_cons, ← hp] at he
      obtain ⟨lo, hi'⟩ := p
      have next : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := usize_succ (n := Slice.len ranges) (by omega)
      have hcont : decide (lo.val ≤ v.val ∧ v.val < hi'.val) = false →
          (do let i2 ← i + 1#usize; ok (ControlFlow.cont i2) : Result (ControlFlow Std.Usize Bool)) ⦃ r =>
            match r with
            | .done b => b = ranges.val.any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val)
            | .cont j => j.val ≤ ranges.val.length ∧
              ((ranges.val.any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val)) =
                (ranges.val.drop j.val).any fun r => decide (r.1.val ≤ v.val ∧ v.val < r.2.val)) ∧
              ranges.val.length - j.val < ranges.val.length - i.val ⦄ := by
        intro hf
        refine WP.spec_bind next ?_
        intro j hj
        simp only [WP.spec_ok]
        simp only [hf, Bool.false_or] at he
        exact ⟨by omega, by rw [he, hj], by omega⟩
      simp only [uncurry_apply_pair]
      split
      · split
        · simp only [WP.spec_ok]
          rw [he]
          rw [decide_eq_true (show lo.val ≤ v.val ∧ v.val < hi'.val from ⟨by scalar_tac, by scalar_tac⟩)]
          rfl
        · exact WP.spec_mono (hcont (decide_eq_false (by scalar_tac))) (by rintro (_ | _) h <;> exact h)
      · exact WP.spec_mono (hcont (decide_eq_false (by scalar_tac))) (by rintro (_ | _) h <;> exact h)
    · rename_i hge
      simp only [WP.spec_ok]
      rw [he, List.drop_of_length_le (by scalar_tac)]; rfl
  · exact ⟨by simp, by simp⟩

/-- `MtcCa::revoked` is the specification's test of its revoked ranges. -/
theorem revoked_spec (ca : mtc.MtcCa) (serial : Std.U64) :
    mtc.MtcCa.impl.revoked ca serial ⦃ b =>
      b = (caOf ca).revoked.any fun (lo, hi) => lo ≤ serial.val ∧ serial.val < hi ⦄ := by
  unfold mtc.MtcCa.impl.revoked
  have h64 : serial.val < 2 ^ 64 := serial.hBounds
  have h0 : (caOf ca).revoked.any (fun (lo, hi) => decide (lo ≤ serial.val ∧ serial.val < hi)) =
      (decide (serial.val < ca.min_serial.val) || (decide (ca.max_serial.val < serial.val) ||
        ca.revoked.val.any fun r => decide (r.1.val ≤ serial.val ∧ serial.val < r.2.val))) := by
    simp only [caOf, List.any_cons, List.any_map]
    rw [show decide (0 ≤ serial.val ∧ serial.val < ca.min_serial.val) =
        decide (serial.val < ca.min_serial.val) by rw [decide_eq_decide]; omega,
      show decide (ca.max_serial.val + 1 ≤ serial.val ∧ serial.val < 2 ^ 64) =
        decide (ca.max_serial.val < serial.val) by rw [decide_eq_decide]; omega]
    rfl
  rw [h0]
  split
  · rename_i h
    simp only [WP.spec_ok]
    rw [decide_eq_true (show serial.val < ca.min_serial.val by scalar_tac)]; rfl
  · rename_i h
    rw [decide_eq_false (show ¬serial.val < ca.min_serial.val by scalar_tac), Bool.false_or]
    split
    · rename_i h
      simp only [WP.spec_ok]
      rw [decide_eq_true (show ca.max_serial.val < serial.val by scalar_tac)]; rfl
    · rename_i h
      rw [decide_eq_false (show ¬ca.max_serial.val < serial.val by scalar_tac), Bool.false_or]
      simp only [lift, bind_ok]
      exact in_ranges_spec ca.revoked _

theorem trusted_subtree_spec (l : Slice mtc.TrustedSubtree) (log start stop : Std.U64) :
    mtc.trusted_subtree l log start stop ⦃ o =>
      (∀ k, o = some k → k.val < l.val.length) ∧
      (l.val.map subtreeOf).find? (fun s => s.logNumber = log.val ∧ s.start = start.val ∧
        s.stop = stop.val) = o.bind fun k => (l.val[k.val]?).map subtreeOf ⦄ := by
  unfold mtc.trusted_subtree mtc.trusted_subtree_loop
  have hl : (Slice.len l).val = l.val.length := by simp [Slice.length]
  generalize hp : (fun s : X509.Spec.Mtc.TrustedSubtree =>
    decide (s.logNumber = log.val ∧ s.start = start.val ∧ s.stop = stop.val)) = p
  have hp' : ∀ t : mtc.TrustedSubtree, p (subtreeOf t) =
      decide (t.log_number = log ∧ t.start = start ∧ t.«end» = stop) := by
    intro t
    rw [← hp, decide_eq_decide]
    simp only [subtreeOf, UScalar.eq_equiv]
  apply loop.spec_decr_nat (fun i : Std.Usize => l.val.length - i.val)
    (fun i => i.val ≤ l.val.length ∧ ∀ j < i.val, (l.val[j]?).any (fun t => p (subtreeOf t)) = false)
  · rintro i ⟨hi, he⟩
    unfold mtc.trusted_subtree_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < l.val.length := by scalar_tac
      step as ⟨s, hs⟩
      have hg : l.val[i.val]? = some s := by rw [List.getElem?_eq_getElem hlt', hs]
      have hcont : p (subtreeOf s) = false →
          (do let i2 ← i + 1#usize; ok (ControlFlow.cont i2) :
            Result (ControlFlow Std.Usize (Option Std.Usize))) ⦃ r => match r with
            | .done o => (∀ k, o = some k → k.val < l.val.length) ∧
              (l.val.map subtreeOf).find? p = o.bind fun k => (l.val[k.val]?).map subtreeOf
            | .cont j => j.val ≤ l.val.length ∧
              (∀ m < j.val, (l.val[m]?).any (fun t => p (subtreeOf t)) = false) ∧
              l.val.length - j.val < l.val.length - i.val ⦄ := by
        intro hf
        refine WP.spec_bind (usize_succ (n := Slice.len l) (by omega)) ?_
        intro j hj
        simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        intro m hm
        by_cases hmi : m = i.val
        · rw [hmi, hg, Option.any_some, hf]
        · exact he m (by omega)
      rw [hp'] at hcont
      split
      · split
        · split
          · rename_i h1 h2 h3
            simp only [WP.spec_ok]
            refine ⟨by rintro _ ⟨⟩; exact hlt', ?_⟩
            rw [List.find?_map, position_find l.val (p ∘ subtreeOf) (some i) ⟨hlt', ?_, he⟩]
            · simp only [Option.bind_some]
            · rw [hg, Option.any_some, Function.comp, hp', decide_eq_true ⟨h1, h2, h3⟩]
          · rename_i h
            exact WP.spec_mono (hcont (decide_eq_false fun e => h e.2.2)) (by rintro (_ | _) h <;> exact h)
        · rename_i h
          exact WP.spec_mono (hcont (decide_eq_false fun e => h e.2.1)) (by rintro (_ | _) h <;> exact h)
      · rename_i h
        exact WP.spec_mono (hcont (decide_eq_false fun e => h e.1)) (by rintro (_ | _) h <;> exact h)
    · rename_i hge
      have : i.val = l.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      rw [List.find?_map, position_find l.val (p ∘ subtreeOf) none (by rw [← this]; exact he)]
      rfl
  · exact ⟨by simp, by simp⟩

end X509Verify
