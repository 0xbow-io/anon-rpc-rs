import TlsClient.Proofs.Offered

/-!
# The server's certificate list (RFC 9846 section 4.5.1)

`decode_certificate` against `Tls.Spec.decodeCertificateBody`. The client keeps each certificate
as a span of the message body, and the theorem says that the spans read back the specification's
`cert_data` in order.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MessageP

open TlsClient.RecordP (errAlert)
open TlsClient.CodecP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue CertificateEntry)

/-- The refusal of a chain longer than the client's array. -/
def TooLong (e : error.Error) : Prop := e = .Bound .BadCertificate .Certificates

/-- The client's own refusals of a certificate list. -/
def ChainBound (e : error.Error) : Prop := TooMany e ∨ TooLong e

/-- What the specification reads when the client refuses a certificate list by a bound of its
own: an entry of more than 32 extensions, or more than 17 entries. -/
def BeyondChain (e : error.Error) (es : List CertificateEntry) : Prop :=
  (TooMany e ∧ ∃ x ∈ es, 32 < x.extensions.length) ∨ (TooLong e ∧ 17 < es.length)

/-- The spans `s` of `body` are the certificates of `es`. -/
structure SpansOk (body : Slice Std.U8) (s : messages.Spans) (es : List CertificateEntry) : Prop where
  len : s.len.val = es.length
  bound : s.len.val ≤ 17
  item : ∀ i (hi : i < es.length), ∃ a n, s.at.val[i]? = some (a, n) ∧
    a.val + n.val ≤ body.length ∧
    (bs body.val).extract a.val (a.val + n.val) = (es[i]).certData

/-- Whether an entry of `es` has an extension of a type outside `offered`. -/
def anyUnoffered (offered : List Nat) (es : List CertificateEntry) : Bool :=
  es.any fun e => !ChecksP.allOffered offered false e.extensions

/-- A `CertificateEntry` takes at least one octet. -/
theorem entry_left {c c' : Cursor} {x : CertificateEntry}
    (h : StateT.run Tls.Spec.decodeCertificateEntry c = .ok (x, c')) : left c' < left c := by
  unfold Tls.Spec.decodeCertificateEntry at h
  cases hv : StateT.run (Decoder.vector 1 (2 ^ 24 - 1)) c with
  | error e => rw [run_bind_err hv] at h; simp at h
  | ok p =>
    obtain ⟨b, c1⟩ := p
    obtain ⟨hb, hp, hle, _, _, _⟩ := vector_pos hv
    rw [run_bind_ok hv] at h
    cases hd : StateT.run (Tls.Spec.decodeExtensions .certificate 0 (2 ^ 16 - 1)) c1 with
    | error e => rw [run_bind_err hd] at h; simp at h
    | ok p =>
      obtain ⟨vs, c2⟩ := p
      obtain ⟨hb2, hp2, hle2⟩ := extensions_pos (by simp) hd
      rw [run_bind_ok hd, run_pure] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      have hlw : Tls.Spec.lengthWidth (2 ^ 24 - 1) = 3 := rfl
      rw [hlw] at hp
      rw [← h.2]; unfold left; rw [hb2, hb] at *; omega

/-- One `CertificateEntry` of the list `list`, which starts at `list_at` in `body`. -/
theorem decode_certificate_entry_spec (body : Slice Std.U8) (lr : codec.Reader)
    (list_at : Std.Usize) (s : messages.Spans) (offered : Slice Std.U16) (es : List CertificateEntry)
    (hw : Wf lr)
    (hat : list_at.val + lr.input.length ≤ body.length)
    (hlist : bs lr.input.val =
      (bs body.val).extract list_at.val (list_at.val + lr.input.length))
    (h : SpansOk body s es) :
    messages.decode_certificate_entry lr list_at s offered ⦃ p =>
      match p with
      | (.Ok b, lr', s') => ∃ x,
          StateT.run Tls.Spec.decodeCertificateEntry (cur lr) = .ok (x, cur lr') ∧
          lr'.input = lr.input ∧ Wf lr' ∧ lr.pos.val < lr'.pos.val ∧
          SpansOk body s' (es ++ [x]) ∧ b = !ChecksP.allOffered (ChecksP.nats offered) false x.extensions
      | (.Err e, _, _) =>
          (∃ de, StateT.run Tls.Spec.decodeCertificateEntry (cur lr) = .error de ∧
            errAlert e = some de.alert) ∨
          (ChainBound e ∧ ((∀ x c, StateT.run Tls.Spec.decodeCertificateEntry (cur lr) = .ok (x, c) →
              (TooMany e ∧ 32 < x.extensions.length) ∨ (TooLong e ∧ es.length = 17)))) ⦄ := by
  unfold messages.decode_certificate_entry Tls.Spec.decodeCertificateEntry
  have hmax : body.length ≤ Usize.max := body.property
  apply WP.spec_bind (vector_reads lr 3#usize _ _ 1 (2 ^ 24 - 1) hw rfl rfl rfl)
  rintro ⟨r1, lr1⟩ h1
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h1
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok val =>
    obtain ⟨b, hrun, hb, hin, hw1⟩ := h1
    subst hb
    obtain ⟨_, hp, hple, hbe, hfl, _⟩ := vector_pos hrun
    have hlw : Tls.Spec.lengthWidth (2 ^ 24 - 1) = 3 := rfl
    simp only [cur, bs_size, hlw] at hp hple hbe hfl
    question; rw [run_bind_ok hrun]
    simp only [codec.Reader.position, bind_ok]
    unfold Wf at hw1
    have hlr1 : lr1.pos.val ≤ lr.input.val.length := by rw [← hin]; exact hw1
    have hL : lr.input.length = lr.input.val.length := rfl
    step as ⟨i1, hi1⟩
    step as ⟨start, hstart⟩
    simp only [Slice.len_val, Slice.length] at hstart
    apply WP.spec_bind (decode_extensions_spec lr1 .Certificate _ _ 0 (2 ^ 16 - 1) (by simp)
      hw1 rfl rfl rfl)
    rintro ⟨r2, lr2⟩ h2
    cases r2 with
    | Err e =>
      question
      rcases h2 with ⟨de, hrun2, he⟩ | ⟨hT, hQ⟩
      · exact Or.inl ⟨de, by rw [run_bind_err (show StateT.run
          (Tls.Spec.decodeExtensions .certificate 0 (2 ^ 16 - 1)) (cur lr1) = _ from hrun2)], he⟩
      · refine Or.inr ⟨Or.inl hT, fun x c hx => Or.inl ⟨hT, ?_⟩⟩
        cases hd : StateT.run (Tls.Spec.decodeExtensions .certificate 0 (2 ^ 16 - 1)) (cur lr1) with
        | error de => rw [run_bind_err hd] at hx; simp at hx
        | ok p =>
          obtain ⟨vs, c'⟩ := p
          rw [run_bind_ok hd] at hx
          have hx : Except.ok (({ certData := bs val.val, extensions := vs } : CertificateEntry), c') =
            (Except.ok (x, c) : Except DecodeError _) := hx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hx
          rw [← hx.1]; exact hQ vs c' hd
    | Ok e =>
      obtain ⟨vs, hrun2, hH, hin2, hw2⟩ := h2
      have hrunE := run_bind_ok (k := fun extensions =>
        (pure { certData := bs val.val, extensions } : Decoder CertificateEntry))
        (show StateT.run (Tls.Spec.decodeExtensions .certificate 0 (2 ^ 16 - 1)) (cur lr1) = _
          from hrun2)
      rw [run_pure] at hrunE
      question
      simp only [show ∀ x : CertificateEntry, (StateT.pure x : Decoder CertificateEntry) = pure x
        from fun _ => rfl, hrunE]
      have hMAX : messages.MAX_CERTIFICATES.val = 17 := by simp [messages.MAX_CERTIFICATES]
      have hlen := h.len
      have hbound := h.bound
      split
      · rename_i hfull
        simp only [WP.spec_ok]
        exact Or.inr ⟨Or.inr rfl, fun _ _ _ => Or.inr ⟨rfl, by rw [← hlen, hfull, hMAX]⟩⟩
      · rename_i hnfull
        have hlt : s.len.val < 17 := by
          have : s.len.val ≠ 17 := fun he => hnfull (UScalar.val_eq_imp _ _ (by rw [he, hMAX]))
          omega
        step as ⟨a, ha⟩
        step as ⟨i4, hi4⟩
        step with ChecksP.all_offered_spec _ offered e vs hH false as ⟨ok, hok⟩
        have hadv : lr1.pos.val ≤ lr2.pos.val := (extensions_pos (by simp [kindOf]) hrun2).2.1
        refine ⟨_, rfl, hin2.trans hin, hw2, by omega, ?_, ?_⟩
        · constructor
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only; omega
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hi' : i < es.length
            · obtain ⟨a0, n0, hx, hxl, hxr⟩ := h.item i hi'
              refine ⟨a0, n0, ?_, hxl, ?_⟩
              · rw [ha, Array.set_val_eq, List.getElem?_set_ne (by omega)]; exact hx
              · rw [List.getElem_append_left hi']; exact hxr
            · have hie : i = es.length := by omega
              subst hie
              refine ⟨_, _, by rw [ha, Array.set_val_eq, ← hlen, List.getElem?_set_self (by simp; omega)], ?_, ?_⟩
              · simp only [Slice.len_val, Slice.length] at *; omega
              · have hg : (es ++ [({ certData := bs val.val, extensions := vs } : CertificateEntry)])[es.length]'(by simp)
                    = { certData := bs val.val, extensions := vs } := by simp
                rw [hg]
                simp only
                conv_rhs => rw [hbe, hlist]
                rw [ByteArray.extract_extract]
                simp only [Slice.len_val, Slice.length] at *
                congr 1 <;> omega
        · rw [hok]; simp

/-- The fields of a `Certificate`: the context, the chain as spans of `body`, and whether an entry
has an extension of a type outside `offered`. -/
structure CertificateOk (body : Slice Std.U8) (offered : Slice Std.U16) (a : messages.Certificate)
    (b : Tls.Spec.Certificate) : Prop where
  context : bs a.context.val = b.context
  within : a.chain.body = body
  spans : SpansOk body a.chain.spans b.entries
  extensions : a.unoffered_extension = anyUnoffered (ChecksP.nats offered) b.entries

/-- `decode_certificate`: section 4.5.1's `Certificate`. -/
theorem decode_certificate_spec (body : Slice Std.U8) (offered : Slice Std.U16) :
    messages.decode_certificate body offered ⦃ res =>
      SameX ChainBound (fun e b => BeyondChain e b.entries) (CertificateOk body offered)
        (Decoder.run Tls.Spec.decodeCertificateBody (bs body.val)) res ⦄ := by
  unfold messages.decode_certificate Tls.Spec.decodeCertificateBody Decoder.vectorOf
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (vector_reads _ _ _ _ 0 255 (start_wf body) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok context =>
    obtain ⟨cb, hrun, hcb, hin, hw⟩ := h
    question; rw [run_bind_ok hrun]
    apply WP.spec_bind (vector_reads r2 _ _ _ 0 (2 ^ 24 - 1) hw rfl rfl rfl)
    rintro ⟨r3, r4⟩ h
    cases r3 with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      question; rw [run_bind_err (run_bind_err hrun)]; exact Or.inl ⟨de, rfl, he⟩
    | Ok list =>
      obtain ⟨b, hrun, hb, hin2, hw2⟩ := h
      subst hb
      have hin' : r2.input = body := hin
      obtain ⟨_, hp, hple, hbe, _, _⟩ := vector_pos hrun
      simp only [cur, bs_size, hin'] at hp hple hbe
      have hlw : Tls.Spec.lengthWidth (2 ^ 24 - 1) = 3 := rfl
      rw [hlw] at hp
      question
      simp only [codec.Reader.position, bind_ok]
      step as ⟨list_at, hat⟩
      simp only [Slice.len_val, Slice.length] at hat
      rw [new_eq]
      simp only [bind_ok]
      have hfit : list_at.val + list.length ≤ body.length := by
        simp only [Slice.length]; omega
      have hlist : bs list.val = (bs body.val).extract list_at.val (list_at.val + list.length) := by
        simp only [Slice.length]; rw [hat]; exact hbe
      have hbind : StateT.run (Decoder.vector 0 (2 ^ 24 - 1) >>= fun x =>
          Decoder.within x (Decoder.many Tls.Spec.decodeCertificateEntry) >>= fun entries =>
            (pure { context := cb, entries } : Decoder Tls.Spec.Certificate)) (cur r2) =
          match Decoder.run (Decoder.many Tls.Spec.decodeCertificateEntry) (bs list.val) with
          | .ok es => .ok ({ context := cb, entries := es }, cur r4)
          | .error e => .error e := by
        rw [run_bind_ok hrun, run_bind, run_within]
        cases Decoder.run (Decoder.many Tls.Spec.decodeCertificateEntry) (bs list.val) <;> rfl
      simp only [show ∀ x : Tls.Spec.Certificate, (StateT.pure x : Decoder Tls.Spec.Certificate) =
        pure x from fun _ => rfl, hbind]
      unfold messages.decode_certificate_loop
      have hz : SpansOk body { «at» := Array.repeat 17#usize (0#usize, 0#usize), len := 0#usize } [] :=
        ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      apply WP.spec_bind (many_loop Tls.Spec.decodeCertificateEntry _ (fun s => s.1)
        (fun s => s.2.2.2) (fun s => (s.2.1, s.2.2.1, s.2.2.2))
        (fun s xs => SpansOk body s.2.1 xs ∧ s.2.2.1 = anyUnoffered (ChecksP.nats offered) xs)
        ChainBound BeyondChain (start list, _, false, none) ?_ ?_ rfl (start_wf _) ⟨hz, rfl⟩)
      · rintro ⟨s1, ext, failed⟩ ⟨⟨br, sp, ex, fl⟩, heq, h⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        simp only [uncurry_apply_pair]
        have hstart : cur (start list) = ⟨bs list.val, 0⟩ := rfl
        simp only [hstart] at h
        rw [decoder_run]
        cases failed with
        | some e =>
          simp only [WP.spec_ok] at h ⊢
          rcases h with ⟨de, hrunL, he⟩ | ⟨hT, hQ⟩
          · exact Or.inl ⟨de, by rw [hrunL], he⟩
          · refine Or.inr ⟨hT, fun v hv => ?_⟩
            cases hm : StateT.run (Decoder.many Tls.Spec.decodeCertificateEntry) ⟨bs list.val, 0⟩ with
            | error e => rw [hm] at hv; simp at hv
            | ok p =>
              obtain ⟨ys, c'⟩ := p
              rw [hm] at hv
              have hb := hQ ys c' hm
              by_cases hc : c'.pos = (bs list.val).size
              · simp only [hc, ite_true] at hv
                split at hv
                · simp only [Except.ok.injEq] at hv; rw [← hv]; exact hb
                · simp at hv
              · simp only [hc, ite_false] at hv; simp at hv
        | none =>
          simp only at h ⊢
          obtain ⟨xs, hrunL, hinL, hposL, hH, hex⟩ := h
          have hpos : (cur br).pos = (bs list.val).size := by
            have hin'' : br.input = list := hinL
            simp only [cur, bs_size]; rw [hposL, hin'']
          rw [hrunL]
          simp only [hpos, ite_true]
          apply WP.spec_bind (ends (data := body) (hin2.trans hin))
          intro f hf
          cases f with
          | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
          | Ok u =>
            question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]
            exact ⟨_, rfl, hcb, rfl, hH, hex⟩
      · rintro ⟨br, sp, ex, fl⟩ h
        simp only [uncurry_apply_pair]
        unfold messages.decode_certificate_loop.body
        cases fl with
        | some e => simp
        | none =>
          have hp : br.pos.val = br.input.length := by simpa using h
          have hb : br.pos = Slice.len br.input := UScalar.val_eq_imp _ _ (by rw [hp]; simp)
          simp [codec.Reader.is_empty, hb]
      · rintro ⟨br, sp, ex, fl⟩ xs hfl hwb hlt ⟨hH, hex⟩ hinb
        simp only at hfl hwb hlt hH hex hinb
        subst hfl
        simp only [uncurry_apply_pair]
        unfold messages.decode_certificate_loop.body
        have hb : br.pos ≠ Slice.len br.input := by
          intro hb; rw [hb] at hlt; simp at hlt
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true, codec.Reader.is_empty,
          hb, decide_false, bind_ok, Bool.false_eq_true, ite_false]
        have hinb' : br.input = list := hinb
        apply WP.spec_bind (decode_certificate_entry_spec body br list_at sp offered xs hwb
          (by rw [hinb']; exact hfit) (by rw [hinb']; exact hlist) hH)
        rintro ⟨r1, br1, sp1⟩ h
        simp only [uncurry_apply_pair]
        cases r1 with
        | Err e =>
          simp only [WP.spec_ok]
          refine ⟨_, rfl, ?_⟩
          simp only at h ⊢
          rcases h with h | ⟨hT, hQ⟩
          · exact Or.inl h
          · refine Or.inr ⟨hT, fun x c' hx => ⟨entry_left hx, fun ys => ?_⟩⟩
            rcases hQ x c' hx with ⟨hm, hl⟩ | ⟨hl, hn⟩
            · exact Or.inl ⟨hm, x, by simp, hl⟩
            · exact Or.inr ⟨hl, by simp [hn]⟩
        | Ok b =>
          obtain ⟨x, hrunE, hin1, hw1, hadv, hH1, hbx⟩ := h
          simp only [WP.spec_ok]
          refine ⟨_, rfl, x, hrunE, hin1, hw1, hadv, hH1, ?_⟩
          subst hex hbx
          simp [anyUnoffered, List.any_append]

end TlsClient.MessageP
