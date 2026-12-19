import TlsClient.Proofs.Extensions

/-!
# Extension bodies and blocks (RFC 9846 section 4.3)

The second half of `Extensions`: the body of one extension, the block's list of them, and the
lookups the checks make in it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MessageP

open TlsClient.RecordP (errAlert)
open TlsClient.CodecP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue)

/-- The codes of section 4.3's table, for `simp`. -/
macro "codes" : tactic => `(tactic| simp only [Tls.Spec.ExtensionType.serverName,
  Tls.Spec.ExtensionType.supportedGroups, Tls.Spec.ExtensionType.signatureAlgorithms,
  Tls.Spec.ExtensionType.alpn, Tls.Spec.ExtensionType.preSharedKey,
  Tls.Spec.ExtensionType.earlyData, Tls.Spec.ExtensionType.supportedVersions,
  Tls.Spec.ExtensionType.cookie, Tls.Spec.ExtensionType.pskKeyExchangeModes,
  Tls.Spec.ExtensionType.signatureAlgorithmsCert, Tls.Spec.ExtensionType.keyShare] at *)

theorem data_groups (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 10 =
    .supportedGroups <$> Decoder.u16Vector 2 65535 := by
  cases k <;> rfl

theorem data_schemes (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 13 =
    .signatureAlgorithms <$> Decoder.u16Vector 2 65534 := by
  cases k <;> rfl

theorem data_schemes_cert (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 50 =
    .signatureAlgorithmsCert <$> Decoder.u16Vector 2 65534 := by
  cases k <;> rfl

theorem data_alpn (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 16 = (do
    let ps ← Decoder.vectorOf 2 65535 (Decoder.vector 1 255)
    if k = .encryptedExtensions then Decoder.require (ps.length = 1) .illegal
    pure (.alpn ps)) := by
  cases k <;> rfl

theorem data_share_retry : Tls.Spec.decodeExtensionData .helloRetryRequest 51 =
    .keyShareRetry <$> Decoder.u16 := rfl

theorem data_share (k : Tls.Spec.MessageKind) (h : k ≠ .clientHello) (h' : k ≠ .helloRetryRequest) :
    Tls.Spec.decodeExtensionData k 51 = .keyShareServer <$> Tls.Spec.decodeKeyShareEntry := by
  cases k <;> first | rfl | contradiction

theorem data_versions (k : Tls.Spec.MessageKind) (h : k ≠ .clientHello) :
    Tls.Spec.decodeExtensionData k 43 = .supportedVersionsServer <$> Decoder.u16 := by
  cases k <;> first | rfl | contradiction

theorem data_psk (k : Tls.Spec.MessageKind) (h : k ≠ .clientHello) :
    Tls.Spec.decodeExtensionData k 41 = .preSharedKeyServer <$> Decoder.u16 := by
  cases k <;> first | rfl | contradiction

theorem data_cookie (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 44 =
    .cookie <$> Decoder.vector 1 65535 := by
  cases k <;> rfl

theorem data_early_ticket : Tls.Spec.decodeExtensionData .newSessionTicket 42 =
    .earlyDataMax <$> Decoder.u32 := rfl

theorem data_early (k : Tls.Spec.MessageKind) (h : k ≠ .newSessionTicket) :
    Tls.Spec.decodeExtensionData k 42 = pure .earlyData := by
  cases k <;> first | rfl | contradiction

theorem data_psk_modes (k : Tls.Spec.MessageKind) : Tls.Spec.decodeExtensionData k 45 = (do
    let b ← Decoder.vector 1 255
    pure (.pskKeyExchangeModes (b.toList.map (·.toNat)))) := by
  cases k <;> rfl

theorem data_server_name (k : Tls.Spec.MessageKind) (h : k ≠ .clientHello) :
    Tls.Spec.decodeExtensionData k 0 = pure .serverNameAck := by
  cases k <;> first | rfl | contradiction

theorem data_other (k : Tls.Spec.MessageKind) (t : Nat) (h : t ∉ [0, 10, 13, 50, 16, 51, 43, 44, 45, 42, 41]) :
    Tls.Spec.decodeExtensionData k t = (do
      let n ← Decoder.remaining
      .opaque t <$> Decoder.take n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold Tls.Spec.decodeExtensionData
  codes
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ite_false]

/-- A body that must be empty. -/
theorem empty_body {β : Type} (v : β) (data : Slice Std.U8) :
    codec.Reader.finish (start data) ⦃ res =>
      Same (fun _ _ => True) (Decoder.run (pure v : Decoder β) (bs data.val)) res ⦄ := by
  exact finish_any v (run_pure v _) rfl

/-- `check_extension_data`: the body of an extension the specification interprets, or any body of
another type, in a message the server sends. -/
theorem check_extension_data_spec (k : messages.MessageKind) (t : Std.U16) (data : Slice Std.U8)
    (hk : k ≠ .ClientHello) :
    messages.check_extension_data k t data ⦃ res => Same (fun _ _ => True)
      (Decoder.run (Tls.Spec.decodeExtensionData (kindOf k) t.val) (bs data.val)) res ⦄ := by
  have hk' : kindOf k ≠ .clientHello := by cases k <;> simp_all [kindOf]
  unfold messages.check_extension_data
  simp only [kind_eq, bind_ok, new_eq,
    show kindOf .ClientHello = .clientHello from rfl,
    show kindOf .HelloRetryRequest = .helloRetryRequest from rfl,
    show kindOf .EncryptedExtensions = .encryptedExtensions from rfl,
    show kindOf .NewSessionTicket = .newSessionTicket from rfl]
  generalize kindOf k = K at hk' ⊢
  simp only [hk', decide_false, Bool.false_eq_true, ite_false]
  have hw := start_wf data
  split
  · rw [show (10#16#uscalar : Std.U16).val = 10 from rfl, data_groups]
    exact one_read (u16_vector_spec _ _ _ 2 65535 hw rfl rfl rfl) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (13#16#uscalar : Std.U16).val = 13 from rfl, data_schemes]
    exact one_read (u16_vector_spec _ _ _ 2 65534 hw rfl rfl rfl) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (50#16#uscalar : Std.U16).val = 50 from rfl, data_schemes_cert]
    exact one_read (u16_vector_spec _ _ _ 2 65534 hw rfl rfl rfl) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (16#16#uscalar : Std.U16).val = 16 from rfl, data_alpn]
    apply WP.spec_bind (vector_reads (start data) _ _ _ 2 65535 hw rfl rfl rfl)
    rintro ⟨r1, r2⟩ h
    cases r1 with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      question
      have hrun' : StateT.run (Decoder.vector 2 65535) ⟨bs data.val, 0⟩ = .error de := hrun
      exact ⟨de, by rw [decoder_run, Decoder.vectorOf, run_bind_err (run_bind_err hrun')], he⟩
    | Ok v =>
      obtain ⟨b, hrun, hb, hin, _⟩ := h
      question
      have hrun' : StateT.run (Decoder.vector 2 65535) ⟨bs data.val, 0⟩ = .ok (b, cur r2) := hrun
      apply WP.spec_bind (protocol_count_spec v)
      intro r3 h3
      rw [hb] at h3
      cases r3 with
      | Err e =>
        obtain ⟨de, hrun3, he⟩ := h3
        question
        refine ⟨de, ?_, he⟩
        rw [decoder_run, run_bind_err]
        rw [Decoder.vectorOf, run_bind_ok hrun', run_within, hrun3]
      | Ok n =>
        obtain ⟨ps, hrun3, hn⟩ := h3
        question
        have hps : StateT.run (Decoder.vectorOf 2 65535 (Decoder.vector 1 255)) ⟨bs data.val, 0⟩ =
            .ok (ps, cur r2) := by
          rw [Decoder.vectorOf, run_bind_ok hrun', run_within, hrun3]
        by_cases hK : K = .encryptedExtensions
        · subst hK
          simp only [decide_true, ite_true]
          by_cases h1 : n = 1#usize
          · have hp1 : ps.length = 1 := by rw [← hn, h1]; rfl
            simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false]
            refine finish_any (.alpn ps) ?_ hin
            show StateT.run _ (⟨bs data.val, 0⟩ : Cursor) = _
            rw [run_bind_ok hps, run_bind, run_require]
            simp only [hp1, decide_true, ite_true, run_pure]
          · have hp1 : ¬ ps.length = 1 := by
              rw [← hn]; exact fun h => h1 (UScalar.val_eq_imp _ _ h)
            have hb1 : (n != 1#usize) = true := by simpa using h1
            simp only [hb1, ite_true, error.Error.illegal, bind_ok, WP.spec_ok]
            refine ⟨.illegal, ?_, rfl⟩
            rw [decoder_run, run_bind_ok hps, run_bind, run_require]
            simp only [hp1, decide_false, Bool.false_eq_true, ite_false]
        · simp only [hK, decide_false, Bool.false_eq_true, ite_false]
          refine finish_any (.alpn ps) ?_ hin
          show StateT.run _ (⟨bs data.val, 0⟩ : Cursor) = _
          rw [run_bind_ok hps]
          rfl
  · rw [show (51#16#uscalar : Std.U16).val = 51 from rfl]
    by_cases hK : K = .helloRetryRequest
    · subst hK
      simp only [decide_true, ite_true]
      rw [data_share_retry]
      exact one_read (u16_spec _ hw) (fun _ _ => by question)
        (fun _ _ => by question) (map_ok _ _) (map_err _ _)
    · simp only [hK, decide_false, Bool.false_eq_true, ite_false]
      rw [data_share K hk' hK]
      apply WP.spec_bind (u16_spec (start data) hw)
      rintro ⟨r1, r2⟩ h
      cases r1 with
      | Err e =>
        obtain ⟨de, hrun, he⟩ := h
        question
        have hrun' : StateT.run Decoder.u16 ⟨bs data.val, 0⟩ = .error de := hrun
        exact ⟨de, by rw [decoder_run, run_map, Tls.Spec.decodeKeyShareEntry, run_bind_err hrun'], he⟩
      | Ok g =>
        obtain ⟨g', hrun, hg, hin, hwf⟩ := h
        question
        have hrun' : StateT.run Decoder.u16 ⟨bs data.val, 0⟩ = .ok (g', cur r2) := hrun
        apply WP.spec_bind (vector_reads r2 _ _ _ 1 65535 hwf rfl rfl rfl)
        rintro ⟨r3, r4⟩ h3
        cases r3 with
        | Err e =>
          obtain ⟨de, hrun3, he⟩ := h3
          question
          have h3' : StateT.run (Decoder.vector 1 (2 ^ 16 - 1)) (cur r2) = .error de := hrun3
          exact ⟨de, by rw [decoder_run, run_map, Tls.Spec.decodeKeyShareEntry, run_bind_ok hrun',
            run_bind_err h3'], he⟩
        | Ok v =>
          obtain ⟨b, hrun3, hb, hin3, _⟩ := h3
          question
          have h3' : StateT.run (Decoder.vector 1 (2 ^ 16 - 1)) (cur r2) = .ok (b, cur r4) := hrun3
          refine finish_any (.keyShareServer ⟨g', b⟩) ?_ (hin3.trans hin)
          show StateT.run _ (⟨bs data.val, 0⟩ : Cursor) = _
          rw [run_map, Tls.Spec.decodeKeyShareEntry, run_bind_ok hrun', run_bind_ok h3']
          rfl
  · rw [show (43#16#uscalar : Std.U16).val = 43 from rfl, data_versions _ hk']
    exact one_read (u16_spec _ hw) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (41#16#uscalar : Std.U16).val = 41 from rfl, data_psk _ hk']
    exact one_read (u16_spec _ hw) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (44#16#uscalar : Std.U16).val = 44 from rfl, data_cookie]
    exact one_read (vector_reads _ _ _ _ 1 65535 hw rfl rfl rfl) (fun _ _ => by question)
      (fun _ _ => by question) (map_ok _ _) (map_err _ _)
  · rw [show (42#16#uscalar : Std.U16).val = 42 from rfl]
    by_cases hK : K = .newSessionTicket
    · subst hK
      simp only [decide_true, ite_true]
      rw [data_early_ticket]
      exact one_read (uint_spec _ 4#usize hw (by decide) (by decide)) (fun _ _ => by question)
        (fun _ _ => by question) (map_ok _ _) (map_err _ _)
    · simp only [hK, decide_false, Bool.false_eq_true, ite_false]
      rw [data_early K hK]
      exact empty_body _ data
  · rw [show (45#16#uscalar : Std.U16).val = 45 from rfl, data_psk_modes]
    refine one_read (vector_reads _ _ _ _ 1 255 hw rfl rfl rfl) (fun _ _ => by question)
      (fun _ _ => by question) ?_ ?_
    · intro c b c' h; exact ⟨_, by rw [run_bind_ok h]; rfl⟩
    · intro c e h; rw [run_bind_err h]
  · rw [show (0#16#uscalar : Std.U16).val = 0 from rfl, data_server_name K hk']
    exact empty_body _ data
  · rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [WP.spec_ok, data_other]
    · refine ⟨.opaque t.val (bs data.val), ?_, trivial⟩
      have hl : left ⟨bs data.val, 0⟩ = (bs data.val).size := rfl
      rw [decoder_run, run_bind, run_remaining]
      simp only [run_map, take_run, hl, Nat.zero_add, le_refl, ite_true]
      congr 2
      apply ByteArray.ext; simp
    · have n0 : t.val ≠ 10 := ne16 h0
      have n1 : t.val ≠ 13 := ne16 h1
      have n2 : t.val ≠ 50 := ne16 h2
      have n3 : t.val ≠ 16 := ne16 h3
      have n4 : t.val ≠ 51 := ne16 h4
      have n5 : t.val ≠ 43 := ne16 h5
      have n6 : t.val ≠ 41 := ne16 h6
      have n7 : t.val ≠ 44 := ne16 h7
      have n8 : t.val ≠ 42 := ne16 h8
      have n9 : t.val ≠ 45 := ne16 h9
      have n10 : t.val ≠ 0 := ne16 h10
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨n10, n0, n1, n2, n3, n4, n5, n7, n9, n8, n6⟩


theorem map_inv {β γ : Type} {f : β → γ} {d : Decoder β} {c c' : Cursor} {v : γ}
    (h : StateT.run (f <$> d) c = .ok (v, c')) : ∃ b, v = f b := by
  rw [run_map] at h
  cases hd : StateT.run d c with
  | error e => rw [hd] at h; simp at h
  | ok p =>
    rw [hd] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨p.1, h.1.symm⟩

theorem run_inv {β : Type} {d : Decoder β} {b : ByteArray} {v : β} (h : Decoder.run d b = .ok v) :
    StateT.run d ⟨b, 0⟩ = .ok (v, ⟨b, b.size⟩) ∨ ∃ c, StateT.run d ⟨b, 0⟩ = .ok (v, c) := by
  rw [decoder_run] at h
  cases hd : StateT.run d ⟨b, 0⟩ with
  | error e => rw [hd] at h; simp at h
  | ok p =>
    rw [hd] at h
    obtain ⟨a, c⟩ := p
    simp only at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; exact Or.inr ⟨c, rfl⟩
    · simp at h

/-- A decoded body has its extension's type. -/
theorem data_type {k : Tls.Spec.MessageKind} {t : Nat} {b : ByteArray} {v : ExtensionValue}
    (hk : k ≠ .clientHello) (h : Decoder.run (Tls.Spec.decodeExtensionData k t) b = .ok v) :
    v.type = t := by
  obtain ⟨c, hc⟩ : ∃ c, StateT.run (Tls.Spec.decodeExtensionData k t) ⟨b, 0⟩ = .ok (v, c) := by
    rcases run_inv h with h | h
    · exact ⟨_, h⟩
    · exact h
  by_cases h0 : t = 0
  · subst h0; rw [data_server_name k hk] at hc
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; rfl
  by_cases h1 : t = 10
  · subst h1; rw [data_groups] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h2 : t = 13
  · subst h2; rw [data_schemes] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h3 : t = 50
  · subst h3; rw [data_schemes_cert] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h4 : t = 16
  · subst h4; rw [data_alpn, run_bind] at hc
    cases hd : StateT.run (Decoder.vectorOf 2 65535 (Decoder.vector 1 255)) ⟨b, 0⟩ with
    | error e => rw [hd] at hc; simp at hc
    | ok p =>
      rw [hd] at hc
      simp only at hc
      split at hc
      · rw [run_bind, run_require] at hc
        split at hc
        · simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; rfl
        · simp at hc
      · simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; rfl
  by_cases h5 : t = 51
  · subst h5
    by_cases hr : k = .helloRetryRequest
    · subst hr; rw [data_share_retry] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
    · rw [data_share k hk hr] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h6 : t = 43
  · subst h6; rw [data_versions k hk] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h7 : t = 44
  · subst h7; rw [data_cookie] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  by_cases h8 : t = 45
  · subst h8; rw [data_psk_modes, run_bind] at hc
    cases hd : StateT.run (Decoder.vector 1 255) ⟨b, 0⟩ with
    | error e => rw [hd] at hc; simp at hc
    | ok p =>
      rw [hd] at hc
      simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; rfl
  by_cases h9 : t = 42
  · subst h9
    by_cases hn : k = .newSessionTicket
    · subst hn; rw [data_early_ticket] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
    · rw [data_early k hn] at hc
      simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; rfl
  by_cases h10 : t = 41
  · subst h10; rw [data_psk k hk] at hc; obtain ⟨b, rfl⟩ := map_inv hc; rfl
  rw [data_other k t (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]), run_bind,
    run_remaining] at hc
  obtain ⟨b, rfl⟩ := map_inv hc
  rfl

/-! ## The block's table and its lookups -/

/-- The `extension_data` an entry points to. -/
def bodyOf (block : Slice Std.U8) (x : messages.Extension) : ByteArray :=
  bs (block.val.slice x.start.val (x.start.val + x.len.val))

/-- A decoded block holds the specification's values: entry `i` has value `i`'s type, and its
octets decode to the value. -/
structure Holds (k : Tls.Spec.MessageKind) (e : messages.Extensions) (vs : List ExtensionValue) :
    Prop where
  len : e.len.val = vs.length
  bound : e.len.val ≤ 32
  item : ∀ i (h : i < vs.length), ∃ x, e.items.val[i]? = some x ∧ x.kind.val = vs[i].type ∧
    x.start.val + x.len.val ≤ e.block.length ∧
    Decoder.run (Tls.Spec.decodeExtensionData k vs[i].type) (bodyOf e.block x) = .ok vs[i]

theorem find_loop_spec (k : Tls.Spec.MessageKind) (e : messages.Extensions)
    (vs : List ExtensionValue) (h : Holds k e vs) (t : Std.U16) :
    messages.Extensions.find_loop e.items e.len t 0#usize ⦃ i =>
      i.val ≤ vs.length ∧ (∀ j (hj : j < vs.length), j < i.val → vs[j].type ≠ t.val) ∧
      (∀ hi : i.val < vs.length, vs[i.val].type = t.val) ⦄ := by
  unfold messages.Extensions.find_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => vs.length - i.val)
    (fun i => i.val ≤ vs.length ∧ ∀ j (hj : j < vs.length), j < i.val → vs[j].type ≠ t.val)
  · intro i ⟨hi, hj⟩
    have hl := h.len
    have hb := h.bound
    unfold messages.Extensions.find_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < vs.length := by scalar_tac
      obtain ⟨x, hx, hk, _⟩ := h.item i.val hlt'
      step with Array.index_usize_spec e.items i (by simp; omega) as ⟨y, hy⟩
      have hyx : y = x := by
        rw [List.getElem?_eq_getElem (by simp; omega)] at hx
        rw [hy]; simpa using hx
      split
      · rename_i hne
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hjl hji
        by_cases hji' : j = i.val
        · subst hji'
          rw [← hk, ← hyx]
          intro he
          simp at hne
          exact hne he
        · exact hj j hjl (by omega)
      · rename_i heq
        simp only [WP.spec_ok]
        refine ⟨hi, hj, fun _ => ?_⟩
        rw [← hk, ← hyx]
        simp at heq
        rw [heq]
    · rename_i hge
      simp only [WP.spec_ok]
      exact ⟨hi, hj, fun hi' => by exfalso; apply hge; scalar_tac⟩
  · exact ⟨Nat.zero_le _, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- `Extensions::find`: the specification's `findExtension`, as the octets it decoded. -/
theorem find_spec (k : Tls.Spec.MessageKind) (e : messages.Extensions) (vs : List ExtensionValue)
    (h : Holds k e vs) (t : Std.U16) :
    messages.Extensions.find e t ⦃ o =>
      match Tls.Spec.findExtension t.val vs with
      | none => o = none
      | some v => ∃ s, o = some s ∧ v.type = t.val ∧
          Decoder.run (Tls.Spec.decodeExtensionData k t.val) (bs s.val) = .ok v ⦄ := by
  unfold messages.Extensions.find
  step with find_loop_spec k e vs h t as ⟨i, hi, hj, ht⟩
  have hl := h.len
  have hb := h.bound
  split
  · rename_i hlt
    have hlt' : i.val < vs.length := by scalar_tac
    obtain ⟨x, hx, hk, hle, hrun⟩ := h.item i.val hlt'
    have hf : Tls.Spec.findExtension t.val vs = some vs[i.val] := by
      unfold Tls.Spec.findExtension
      rw [List.find?_eq_some_iff_getElem]
      exact ⟨by simp [ht hlt'], i.val, hlt', rfl, fun j hji => by simp [hj j (by omega) hji]⟩
    rw [hf]
    step with Array.index_usize_spec e.items i (by simp; omega) as ⟨y, hy⟩
    have hyx : y = x := by
      rw [List.getElem?_eq_getElem (by simp; omega)] at hx
      rw [hy]; simpa using hx
    subst hyx
    have hmax : e.block.length ≤ Usize.max := e.block.property
    step as ⟨i1, hi1⟩
    step as ⟨s, hs, _⟩
    refine ⟨s, rfl, ht hlt', ?_⟩
    rw [← ht hlt', hs, hi1]
    exact hrun
  · rename_i hge
    have hge' : i.val = vs.length := by scalar_tac
    have hf : Tls.Spec.findExtension t.val vs = none := by
      unfold Tls.Spec.findExtension
      rw [List.find?_eq_none]
      intro v hv
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hv
      simp [hj j hjl (by omega)]
    rw [hf]
    simp

end TlsClient.MessageP
