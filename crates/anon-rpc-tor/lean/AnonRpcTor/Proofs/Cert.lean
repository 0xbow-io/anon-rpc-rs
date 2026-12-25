/-
`cert.rs` against `Spec.Cert` (cert-spec sections 2.1–2.3). The parsers are proved total and
equal to the specification's; `verify` is proved to refuse every expired certificate before it
reaches the Ed25519 check.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Proofs.Relay
import AnonRpcTor.Spec.Cert

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Cert

open AnonRpcTor.Spec AnonRpcTor.Proofs

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `CertType`'s `repr(u8)` values: cert-spec's CERT_TYPE numbers. -/
def typeNum : cert.CertType → Nat
  | .IdentityVSigning => 4
  | .SigningVTlsCert => 5
  | .SigningVLinkAuth => 6
  | .BlindedIdVSigning => 8
  | .HsIpVSigning => 9
  | .NtorCcIdentity => 10
  | .HsIpCcSigning => 11

/-- `of_type` keeps a certificate of the expected type and refuses any other with `WrongType`. -/
theorem of_type_spec (c : cert.EdCert) (t : cert.CertType) :
    cert.EdCert.of_type c t ⦃ r =>
      r = if c.cert_type.val = typeNum t then .Ok c else .Err .WrongType ⦄ := by
  unfold cert.EdCert.of_type
  have hv : (UScalar.cast .U8 (read_discriminant t)).val = typeNum t := by cases t <;> rfl
  have he : (c.cert_type = UScalar.cast .U8 (read_discriminant t)) ↔ c.cert_type.val = typeNum t :=
    by rw [← hv]; exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  simp only [lift, bind_ok, he]
  split <;> simp

/-- A signer lookup's result as the specification's. -/
def signerView : core.result.Result (Array Std.U8 32#usize) cert.CertError →
    Except Spec.Cert.SignerErr (List Nat)
  | .Ok k => .ok (nats k.val)
  | .Err .SignerMismatch => .error .mismatch
  | .Err _ => .error .missing

/-- Section 2.2's signer rule: `signer` is `Spec.Cert.signer` on the known and included keys. -/
theorem signer_spec (c : cert.EdCert) (known : Option (Array Std.U8 32#usize)) :
    cert.EdCert.signer c known ⦃ r =>
      signerView r = Spec.Cert.signer (known.map (nats ·.val)) (c.signed_with.map (nats ·.val)) ∧
      ∀ e, r = .Err e → e = .SignerMismatch ∨ e = .MissingSigner ⦄ := by
  unfold cert.EdCert.signer
  rcases known with _ | k <;> rcases hs : c.signed_with with _ | i <;>
    simp [Spec.Cert.signer, signerView, core.array.equality.PartialEqArray.ne, array_u8_eq]
  by_cases h : k = i
  · subst h; simp
  · have : ¬ nats k.val = nats i.val := by
      rw [(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
      exact fun e => h (Std.Array.ext _ _ e)
    have h' : ¬ k.val = i.val := fun e => h (Std.Array.ext _ _ e)
    simp [h', this]

/-- `expires_s` is `EXPIRATION_DATE` hours in seconds; a `u32` of hours never overflows. -/
theorem expires_s_spec (c : cert.EdCert) :
    cert.EdCert.expires_s c ⦃ e => e.val = c.expiration_hours.val * 3600 ⦄ := by
  unfold cert.EdCert.expires_s
  simp only [lift, bind_ok, cert.SECONDS_PER_HOUR, core.convert.num.FromU64U32.from_val_eq]
  have := c.expiration_hours.hBounds
  step*

/-- An expired certificate is refused with `Expired` before its signature is looked at; any other
goes to `ed25519::verify_strict` over the signed octets. -/
theorem verify_eq (c : cert.EdCert) (signer : Array Std.U8 32#usize) (now : Std.U64) :
    cert.EdCert.verify c signer now = if now.val > c.expiration_hours.val * 3600
      then ok (.Err .Expired)
      else ed25519.verify_strict signer c.signed c.signature >>= fun r =>
        core.result.Result.map_err
          cert.EdCert.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCertError r () := by
  have h := expires_s_spec c
  unfold cert.EdCert.verify
  cases hm : cert.EdCert.expires_s c <;> rw [hm] at h <;>
    simp only [WP.spec_ok, WP.spec_vis, WP.spec_div] at h
  simp only [bind_ok, gt_iff_lt, ← h]
  rfl

/-- A cross-certificate parse's result as the specification's. -/
def crossView : core.result.Result cert.RsaCrossCert cert.CrossCertError → Option Spec.Cert.CrossCert
  | .Ok c => some ⟨nats c.ed25519_key.val, c.expiration_hours.val, nats c.signed.val,
      nats c.signature.val⟩
  | .Err _ => none

/-- Section 2.3: `RsaCrossCert::parse` reads the octets as `Spec.Cert.parseCross` does, and its
only refusal is `Malformed`. -/
theorem cross_parse_spec (b : Slice Std.U8) :
    cert.RsaCrossCert.parse b ⦃ r =>
      crossView r = Spec.Cert.parseCross (nats b.val) ∧ ∀ e, r = .Err e → e = .Malformed ⦄ := by
  unfold cert.RsaCrossCert.parse
  simp only [wire.Reader.new, bind_ok, array_eq, u32_eq, u8_eq, take_eq,
    cert.CROSS_CERT_SIGNED_LEN, cert.ED25519_KEY_LEN, cert.EXPIRATION_LEN]
  have hadd : (32#usize + 4#usize : Result Std.Usize) = ok 36#usize := by
    apply eq_ok_of_spec; step*
  by_cases hl : 37 ≤ b.val.length
  · simp [show 32 ≤ b.val.length by omega, show 4 ≤ b.val.length - 32 by omega, hadd,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.length,
      show 36 ≤ b.val.length by omega, show 1 ≤ b.val.length - 36 by omega, lift,
      core.convert.num.FromUsizeU8.from_val_eq]
    have hg : b.val[36]? = some (b.val[36]'(by omega)) := List.getElem?_eq_getElem _
    by_cases hm : (b.val[36]'(by omega)).val ≤ b.val.length - 37
    · simp [hm, crossView, Spec.Cert.parseCross, show ¬ b.val.length < 37 by omega, hg,
        u32_from_be, nats, List.map_take, List.map_drop]
    · simp [hm, crossView, Spec.Cert.parseCross, show ¬ b.val.length < 37 by omega, hg,
        cert.CrossCertError.Insts.CoreConvertFromTruncated.from]
  · by_cases h32 : 32 ≤ b.val.length
    · by_cases h36 : 36 ≤ b.val.length
      · simp [h32, show 4 ≤ b.val.length - 32 by omega, hadd, core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.length,
          show ¬ 1 ≤ b.val.length - 36 by omega, crossView, Spec.Cert.parseCross,
          show b.val.length < 37 by omega, cert.CrossCertError.Insts.CoreConvertFromTruncated.from]
        split_ifs <;> simp [core.option.Option.ok_or, crossView, Spec.Cert.parseCross,
          show b.val.length < 37 by omega]
      · simp [h32, show ¬ 4 ≤ b.val.length - 32 by omega, crossView, Spec.Cert.parseCross,
          show b.val.length < 37 by omega, cert.CrossCertError.Insts.CoreConvertFromTruncated.from]
    · simp [h32, crossView, Spec.Cert.parseCross, show b.val.length < 37 by omega,
        cert.CrossCertError.Insts.CoreConvertFromTruncated.from]

/-- A certificate error as the specification's. -/
def errView : cert.CertError → Spec.Cert.Err
  | .UnknownCriticalExtension => .unknownCritical
  | .WrongVersion => .wrongVersion
  | _ => .malformed

/-- An extension read's result as the specification's. -/
def extView : core.result.Result (Option (Array Std.U8 32#usize)) cert.CertError → wire.Reader →
    Except Spec.Cert.Err (Option (List Nat) × List Nat)
  | .Ok k, r => .ok (k.map (nats ·.val), nats r.rest.val)
  | .Err e, _ => .error (errView e)

/-- Section 2.2: `read_extension` reads one extension as `Spec.Cert.readExt` does. -/
theorem read_extension_spec (r : wire.Reader) :
    cert.read_extension r ⦃ res r' => extView res r' = Spec.Cert.readExt (nats r.rest.val) ∧
      ∀ e, res = .Err e → e = .Malformed ∨ e = .UnknownCriticalExtension ⦄ := by
  unfold cert.read_extension
  simp only [u16_eq, u8_eq, bind_ok]
  by_cases h4 : 4 ≤ r.rest.val.length
  · obtain ⟨a, b, c, d, l, hl⟩ : ∃ a b c d l, r.rest.val = a :: b :: c :: d :: l := by
      match hr : r.rest.val, h4 with
      | a :: b :: c :: d :: l, _ => exact ⟨a, b, c, d, l, rfl⟩
    simp [hl, take_eq, lift, u16_make_be, core.convert.num.FromUsizeU16.from_val_eq]
    have hlen : (nats r.rest.val).length = l.length + 4 := by simp [hl]
    simp only [Spec.Cert.readExt, hl, nats, List.map_cons, List.length_cons]
    by_cases hn : be [a.val, b.val] ≤ l.length
    · have hc : (c = cert.EXT_SIGNED_WITH_ED25519_KEY) ↔ c.val = 4 := by
        simp only [cert.EXT_SIGNED_WITH_ED25519_KEY]
        exact ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simp [h])⟩
      by_cases hk : c.val = 4
      · simp [hn, hc.mpr hk, hk, core.array.TryFromArrayCopySlice.try_from, Slice.length,
          core.result.Result.map_err, List.take_take]
        have h4' : ¬ l.length + 1 + 1 + 1 + 1 < 4 := by omega
        have hn' : ¬ l.length < be [a.val, b.val] := by omega
        have he : (cert.EXT_SIGNED_WITH_ED25519_KEY).val = 4 := by
          simp [cert.EXT_SIGNED_WITH_ED25519_KEY]
        simp only [he, not_true_eq_false, false_implies, and_true]
        by_cases h32 : be [a.val, b.val] = 32
        · rw [h32] at hn'
          simp [h32, h4', hn', extView, nats, List.map_take, List.map_drop]
        · simp [h32, h4', hn', extView, errView,
            cert.read_extension.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorCertError.call_once]
      · simp [hn, (not_congr hc).mpr hk, hk, cert.EXT_FLAG_AFFECTS_VALIDATION]
        have h4' : ¬ l.length + 1 + 1 + 1 + 1 < 4 := by omega
        have hn' : ¬ l.length < be [a.val, b.val] := by omega
        by_cases hd : d.val % 2 = 0
        · simp [hd, h4', hn', extView, nats, List.map_drop]
        · have hd1 : d.val % 2 = 1 := by omega
          simp [hd, hd1, h4', hn', extView, errView]
    · simp [hn, extView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from]
  · have hs : r.rest.val.length = 0 ∨ r.rest.val.length = 1 ∨ r.rest.val.length = 2 ∨
        r.rest.val.length = 3 := by omega
    rcases hs with h | h | h | h <;>
      simp [h, extView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from,
        Spec.Cert.readExt, nats, List.length_drop, List.length_tail] <;> done

/-- The extension loop's result as the specification's. -/
def extsView : wire.Reader × Option (Array Std.U8 32#usize) × core.result.Result Unit cert.CertError →
    Except Spec.Cert.Err (Option (List Nat) × List Nat)
  | (r, sw, .Ok ()) => .ok (sw.map (nats ·.val), nats r.rest.val)
  | (_, _, .Err e) => .error (errView e)

/-- The refusals an extension read can give. -/
def ExtErr (e : cert.CertError) : Prop := e = .Malformed ∨ e = .UnknownCriticalExtension

theorem readExts_succ (n : Nat) (b : List Nat) (sw : Option (List Nat)) :
    Spec.Cert.readExts (n + 1) b sw = match Spec.Cert.readExt b with
      | .error e => .error e
      | .ok (k, rest) => Spec.Cert.readExts n rest (sw.or k) := rfl

/-- The loop reads the `end - start` extensions left as `Spec.Cert.readExts` does. -/
theorem read_extensions_loop_spec (it : core.ops.range.Range Std.U8) (r : wire.Reader)
    (sw : Option (Array Std.U8 32#usize)) (hle : it.start.val ≤ it.end.val) :
    cert.read_extensions_loop it r sw ⦃ y =>
      extsView y = Spec.Cert.readExts (it.end.val - it.start.val) (nats r.rest.val)
        (sw.map (nats ·.val)) ∧ (∀ e, y.2.2 = .Err e → ExtErr e) ⦄ := by
  unfold cert.read_extensions_loop
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.Range Std.U8 × wire.Reader × Option (Array Std.U8 32#usize)) =>
      it.end.val - s.1.start.val)
    (fun s => s.1.end = it.end ∧ s.1.start.val ≤ it.end.val ∧
      Spec.Cert.readExts (it.end.val - s.1.start.val) (nats s.2.1.rest.val)
          (s.2.2.map (nats ·.val)) =
        Spec.Cert.readExts (it.end.val - it.start.val) (nats r.rest.val) (sw.map (nats ·.val)))
  · rintro ⟨it1, r1, sw1⟩ ⟨hend, hs, hinv⟩
    simp only at hend hs hinv ⊢
    unfold cert.read_extensions_loop.body
    step as ⟨o, it2, ho, he2⟩
    by_cases hlt : it1.start.val < it1.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨rfl, hs2⟩ := ho
      have hsucc : it.end.val - it1.start.val = (it.end.val - it2.start.val) + 1 := by
        rw [hend] at hlt; omega
      simp only
      step with read_extension_spec r1 as ⟨res, r2, hres, herr⟩
      rw [hsucc, readExts_succ, ← hres] at hinv
      have hinv2 : it2.end = it.end ∧ it2.start.val ≤ it.end.val := ⟨by rw [he2, hend], by
        rw [hend] at hlt; omega⟩
      rcases res with o1 | e
      · rcases o1 with _ | v
        · simp only [WP.spec_ok]
          exact ⟨hinv2.1, hinv2.2, by simpa [extView] using hinv, by rw [hend] at hlt; omega⟩
        · simp only [core.option.Option.or]
          rcases sw1 with _ | w <;> simp only [bind_ok, WP.spec_ok] <;>
            exact ⟨hinv2.1, hinv2.2, by simpa [extView] using hinv, by rw [hend] at hlt; omega⟩
      · simp only [WP.spec_ok, extsView]
        refine ⟨?_, fun e' he' => ?_⟩
        · simpa [extView] using hinv
        · simp at he'; subst he'; exact herr _ rfl
    · rw [if_neg hlt] at ho
      obtain ⟨rfl, -⟩ := ho
      have h0 : it.end.val - it1.start.val = 0 := by rw [hend] at hlt; omega
      rw [h0] at hinv
      simp only [WP.spec_ok, extsView, ← hinv, Spec.Cert.readExts]
      simp
  · exact ⟨rfl, hle, rfl⟩

/-- `read_extensions` reads `N_EXTENSIONS` and that many extensions, as `Spec.Cert.parseEd`
does after the fixed fields. -/
theorem read_extensions_spec (r : wire.Reader) :
    cert.read_extensions r ⦃ res r' =>
      extView res r' = (match nats r.rest.val with
        | [] => .error .malformed
        | n :: rest => Spec.Cert.readExts n rest none) ∧ (∀ e, res = .Err e → ExtErr e) ⦄ := by
  unfold cert.read_extensions
  simp only [u8_eq, bind_ok]
  by_cases h1 : 1 ≤ r.rest.val.length
  · obtain ⟨x, l, hxl⟩ := List.exists_cons_of_length_pos (by omega : 0 < r.rest.val.length)
    simp only [h1, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp only [hxl, List.drop_one, List.tail_cons, List.getElem_cons_zero]
    step with read_extensions_loop_spec as ⟨r2, sw, whole, hv, herr⟩
    rcases whole with ⟨⟩ | e
    · simp only [bind_ok, WP.spec_ok]
      simp_all [extsView, extView, nats]
    · simp only [bind_ok, WP.spec_ok]
      simp_all [extsView, extView, nats, ExtErr]
  · have h0 : r.rest.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h0, extView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from, ExtErr]

theorem readExt_len {b : List Nat} {k : Option (List Nat)} {rest : List Nat}
    (h : Spec.Cert.readExt b = .ok (k, rest)) : rest.length ≤ b.length := by
  unfold Spec.Cert.readExt at h
  simp only at h
  split_ifs at h <;> first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp <;> omega)

theorem readExts_len (n : Nat) : ∀ {b : List Nat} {sw sw' : Option (List Nat)} {rest : List Nat},
    Spec.Cert.readExts n b sw = .ok (sw', rest) → rest.length ≤ b.length := by
  induction n with
  | zero => intro b sw sw' rest h; simp [Spec.Cert.readExts] at h; rw [h.2]
  | succ n ih =>
    intro b sw sw' rest h
    rw [readExts_succ] at h
    split at h
    · simp at h
    · rename_i k r hr
      exact le_trans (ih h) (readExt_len hr)

/-- `parseEd` once the version is 1, split where the code reads the extensions. -/
theorem parseEd_one (r : List Nat) : Spec.Cert.parseEd (1 :: r) =
    if r.length < 38 then .error .malformed else
      match (match r.drop 38 with
        | [] => .error .malformed
        | n :: rest => Spec.Cert.readExts n rest none :
          Except Spec.Cert.Err (Option (List Nat) × List Nat)) with
      | .error e => .error e
      | .ok (sw, tail) =>
        if tail.length ≠ 64 then .error .malformed
        else .ok {
          certType := r.getD 0 0
          expirationHours := be ((r.drop 1).take 4)
          keyType := r.getD 5 0
          certified := (r.drop 6).take 32
          signedWith := sw
          signed := (1 :: r).take ((1 :: r).length - 64)
          signature := tail } := by
  unfold Spec.Cert.parseEd
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases h38 : r.length < 38
  · simp [h38, show r.length < 39 by omega]
  · by_cases h39 : r.length < 39
    · have : r.drop 38 = [] := List.drop_eq_nil_of_le (by omega)
      simp [h38, h39, this]
    · obtain ⟨x, l, hx⟩ : ∃ x l, r.drop 38 = x :: l := by
        cases h : r.drop 38 with
        | nil => simp at h; omega
        | cons x l => exact ⟨x, l, rfl⟩
      have hg : r[38]?.getD 0 = x := by
        have h0 : (r.drop 38)[0]? = some x := by rw [hx]; rfl
        simp only [List.getElem?_drop, Nat.add_zero] at h0
        simp [h0]
      have hd : r.drop 39 = l := by
        have := congrArg (List.drop 1) hx
        simpa [List.drop_drop] using this
      simp [h38, h39, hx, hg, hd]
      cases Spec.Cert.readExts x l none with
      | error e => rfl
      | ok p => obtain ⟨sw, tail⟩ := p; simp; done

/-- An Ed25519 certificate parse's result as the specification's. -/
def edView : core.result.Result cert.EdCert cert.CertError → Except Spec.Cert.Err Spec.Cert.EdCert
  | .Ok c => .ok ⟨c.cert_type.val, c.expiration_hours.val, c.key_type.val, nats c.certified.val,
      c.signed_with.map (nats ·.val), nats c.signed.val, nats c.signature.val⟩
  | .Err e => .error (errView e)

/-- Section 2.1: `EdCert::parse` reads every octet string as `Spec.Cert.parseEd` does; its
refusals are `Malformed`, `WrongVersion` and `UnknownCriticalExtension`, and it never panics. -/
theorem ed_parse_spec (b : Slice Std.U8) :
    cert.EdCert.parse b ⦃ r => edView r = Spec.Cert.parseEd (nats b.val) ∧
      ∀ e, r = .Err e → e = .WrongVersion ∨ ExtErr e ⦄ := by
  generalize hP : Spec.Cert.parseEd (nats b.val) = P
  unfold cert.EdCert.parse
  simp only [wire.Reader.new, u8_eq, bind_ok]
  by_cases h0 : 1 ≤ b.val.length
  · obtain ⟨v, rr, hb⟩ := List.exists_cons_of_length_pos (by omega : 0 < b.val.length)
    simp only [hb]
    simp only [show 1 ≤ (v :: rr).length by simp, ↓reduceDIte, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, List.drop_one, List.tail_cons,
      List.getElem_cons_zero]
    have hver : ∀ v : Std.U8, (v != cert.ED_CERT_VERSION) = !decide (v.val = 1) := by
      intro v
      simp only [cert.ED_CERT_VERSION]
      by_cases h : v.val = 1
      · have : v = 1#u8 := UScalar.eq_of_val_eq (by simp [h])
        simp [this]
      · have : v ≠ 1#u8 := fun e => h (by simp [e])
        simp [this, h]
    simp only [hver]
    by_cases hv1 : v.val = 1
    · simp [hv1, u32_eq, array_eq]
      by_cases h38 : 38 ≤ rr.length
      · simp [show 1 ≤ rr.length by omega, show 4 ≤ rr.length - 1 by omega,
          show 1 ≤ rr.length - 1 - 4 by omega, show 1 ≤ rr.length - 5 by omega,
          show 32 ≤ rr.length - 1 - 4 - 1 by omega, show 32 ≤ rr.length - 6 by omega,
          List.drop_drop, List.drop_one, List.drop_tail]
        have hn : nats b.val = 1 :: nats rr := by simp [hb, nats, hv1]
        rw [hn, parseEd_one, if_neg (by simp; omega)] at hP
        step with read_extensions_spec as ⟨res, r6, hres, herr⟩
        simp only [Slice.from_val] at hres
        rw [show nats (List.drop 38 rr) = (nats rr).drop 38 by simp [nats, List.map_drop]] at hres
        rw [← hres] at hP
        rcases res with sw | e
        · have hlen : r6.rest.val.length + 39 ≤ rr.length := by
            revert hres
            cases hd : (nats rr).drop 38 with
            | nil => simp [extView]
            | cons n rest =>
              intro hres
              have h1 := readExts_len n hres.symm
              have h2 := congrArg List.length hd
              simp at h1 h2
              omega
          simp only [extView] at hP
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, wire.Reader.remaining,
            cert.ED25519_SIGNATURE_LEN, Slice.len_val]
          have hbl : b.val.length = rr.length + 1 := by simp [hb]
          by_cases h64 : r6.rest.val.length = 64
          · rw [if_pos (by simp [Slice.length, h64])]
            step*
            have hsl : signed_len.val = rr.length + 1 - 64 := by
              rw [signed_len_post]; simp [hbl]
            simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
              Slice.length, hsl, hbl, h64, core.option.Option.ok_or, wire.Reader.is_empty,
              core.slice.Slice.is_empty, show rr.length + 1 - 64 ≤ rr.length + 1 by omega,
              show rr.length ≤ rr.length + 1 + 63 by omega]
            step*
            rw [← hP]
            have g0 : (Option.map (fun x : Std.U8 => x.val) rr[0]?).getD 0 = (rr[0]'(by omega)).val :=
              by rw [List.getElem?_eq_getElem (by omega)]; rfl
            have g5 : (Option.map (fun x : Std.U8 => x.val) rr[5]?).getD 0 = (rr[5]'(by omega)).val :=
              by rw [List.getElem?_eq_getElem (by omega)]; rfl
            simp [edView, h64, u32_from_be, nats, List.map_take, List.map_drop, hb, hv1, g0, g5,
              List.drop_one]
          · simp [h64, Slice.length] at hP ⊢
            exact ⟨by rw [← hP]; rfl, Or.inl rfl⟩
        · have he := herr e rfl
          simp only [extView] at hP
          simp only [ExtErr] at he
          simp [edView, ← hP]
          tauto
      · have hn : nats b.val = 1 :: nats rr := by simp [hb, nats, hv1]
        rw [hn, parseEd_one, if_pos (by simp; omega)] at hP
        subst hP
        by_cases a1 : 1 ≤ rr.length
        · by_cases a5 : 4 ≤ rr.length - 1
          · by_cases a6 : 1 ≤ rr.length - 5
            · simp [a1, a5, a6, show ¬ 32 ≤ rr.length - 6 by omega, edView, errView,
                cert.CertError.Insts.CoreConvertFromTruncated.from, ExtErr]
            · simp [a1, a5, a6, edView, errView,
                cert.CertError.Insts.CoreConvertFromTruncated.from, ExtErr]
          · simp [a1, a5, edView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from,
              ExtErr]
        · simp [a1, edView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from, ExtErr]
    · subst hP
      simp [hv1, edView, errView, Spec.Cert.parseEd, nats, hb]
  · have h0' : b.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hP
    simp [h0', edView, errView, cert.CertError.Insts.CoreConvertFromTruncated.from,
      Spec.Cert.parseEd, nats, ExtErr]

/-! ## Accepted inputs -/

/-- An octet list as a slice: each `n` is the octet `n mod 256`. -/
def bytesOf (l : List Nat) (h : l.length ≤ 4294967295) : Slice Std.U8 :=
  Slice.from (l.map fun n => (⟨BitVec.ofNat 8 n⟩ : Std.U8)) (by
    rcases Usize.bounds_eq with hb | hb <;> rw [List.length_map, hb] <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits] <;> omega)

theorem nats_bytesOf (l : List Nat) (h : l.length ≤ 4294967295) (hl : ∀ x ∈ l, x < 256) :
    nats (bytesOf l h).val = l := by
  simp only [bytesOf, Slice.from_val, nats, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp, UScalar.val, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (hl x hx)

/-- `EdCert::parse` reaches `Ok` on the identity-signing certificate of channel.txt. -/
theorem ed_parse_vector :
    cert.EdCert.parse (bytesOf Spec.Cert.vIdSigning (by decide +kernel)) ⦃ r =>
      ∃ c, r = .Ok c ⦄ := by
  apply WP.spec_mono (ed_parse_spec _)
  rintro r ⟨hr, -⟩
  rw [nats_bytesOf _ _ (by decide +kernel)] at hr
  have hok := Spec.Cert.ed_vector_ok
  cases r with
  | Ok c => exact ⟨c, rfl⟩
  | Err e => simp [edView] at hr; rw [← hr] at hok; simp [Except.toBool] at hok

/-- `RsaCrossCert::parse` reaches `Ok` on the cross-certificate of channel.txt. -/
theorem cross_parse_vector :
    cert.RsaCrossCert.parse (bytesOf Spec.Cert.vCross (by decide +kernel)) ⦃ r =>
      ∃ c, r = .Ok c ⦄ := by
  apply WP.spec_mono (cross_parse_spec _)
  rintro r ⟨hr, -⟩
  rw [nats_bytesOf _ _ (by decide +kernel)] at hr
  have hok := Spec.Cert.cross_vector_ok
  cases r with
  | Ok c => exact ⟨c, rfl⟩
  | Err e => simp [crossView] at hr; rw [← hr] at hok; simp at hok

end AnonRpcTor.Proofs.Cert
