import TlsClient.Proofs.Many
import Tls.Spec.Extensions

/-!
# Extension blocks (RFC 9846 section 4.3)

`messages::decode_extensions` against `Tls.Spec.decodeExtensions`: the same blocks accepted, each
with the same types and bodies, and every refusal with the specification's alert. One refusal is
the client's: a block of more than `MAX_EXTENSIONS` extensions.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MessageP

open TlsClient.RecordP (errAlert)
open TlsClient.CodecP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue)

/-- What a reader call returns against the specification's run `x`, whose input is `inp`: the
value and the position on success, or the alert on a refusal. `L` picks the refusals that are the
client's alone, such as a full array, and `Q` says what the specification would accept there. -/
def Out {α β : Type} (L : error.Error → Prop) (Q : error.Error → β → Prop) (rel : α → β → Prop)
    (x : Except DecodeError (β × Cursor)) (inp : Slice Std.U8) :
    core.result.Result α error.Error × codec.Reader → Prop
  | (.Ok a, r') => ∃ b, x = .ok (b, cur r') ∧ rel a b ∧ r'.input = inp ∧ Wf r'
  | (.Err e, _) => (∃ de, x = .error de ∧ errAlert e = some de.alert) ∨
      (L e ∧ ∀ b c, x = .ok (b, c) → Q e b)

/-- What a decoder of a whole body returns against the specification's result `x`, with `L` and
`Q` as in `Out`. -/
def SameX {α β : Type} (L : error.Error → Prop) (Q : error.Error → β → Prop) (rel : α → β → Prop)
    (x : Except DecodeError β) : core.result.Result α error.Error → Prop
  | .Ok a => ∃ b, x = .ok b ∧ rel a b
  | .Err e => (∃ de, x = .error de ∧ errAlert e = some de.alert) ∨ (L e ∧ ∀ b, x = .ok b → Q e b)

/-- `SameX` with no refusal of the client's alone. -/
def Same {α β : Type} (rel : α → β → Prop) (x : Except DecodeError β) :
    core.result.Result α error.Error → Prop
  | .Ok a => ∃ b, x = .ok b ∧ rel a b
  | .Err e => ∃ de, x = .error de ∧ errAlert e = some de.alert

theorem branch_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch
    (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl

theorem branch_err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch
    (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl

theorem residual_err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

/-- Reduces a `?` whose result is known. -/
macro "question" : tactic =>
  `(tactic| (try simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok, bind_ok, WP.spec_ok]))

theorem vector_reads (r : codec.Reader) (width min max : Std.Usize) (floor ceiling : Nat)
    (hw : Wf r) (hf : min.val = floor) (hc : max.val = ceiling)
    (hwidth : width.val = Tls.Spec.lengthWidth ceiling) :
    codec.Reader.vector r width min max ⦃ p =>
      Reads (fun s b => bs s.val = b) (Decoder.vector floor ceiling) r p ⦄ := by
  subst hf hc; exact vector_spec r width min max hw hwidth

theorem take_pos {n : Nat} {c c' : Cursor} {b : ByteArray}
    (h : StateT.run (Decoder.take n) c = .ok (b, c')) :
    c'.buf = c.buf ∧ c'.pos = c.pos + n ∧ c'.pos ≤ c.buf.size ∧ b.size = n ∧
      b = c.buf.extract c.pos (c.pos + n) := by
  rw [take_run] at h
  split at h
  · rename_i hle
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hle, by simp; omega, rfl⟩
  · simp at h

theorem uint_pos {w v : Nat} {c c' : Cursor} (h : StateT.run (Decoder.uint w) c = .ok (v, c')) :
    c'.buf = c.buf ∧ c'.pos = c.pos + w ∧ c'.pos ≤ c.buf.size := by
  rw [uint_run] at h
  cases ht : StateT.run (Decoder.take w) c with
  | error e => rw [ht] at h; simp at h
  | ok p =>
    obtain ⟨b, c1⟩ := p
    rw [ht] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have := take_pos ht
    exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem vector_pos {floor ceiling : Nat} {c c' : Cursor} {b : ByteArray}
    (h : StateT.run (Decoder.vector floor ceiling) c = .ok (b, c')) :
    c'.buf = c.buf ∧ c'.pos = c.pos + Tls.Spec.lengthWidth ceiling + b.size ∧
      c'.pos ≤ c.buf.size ∧ b = c.buf.extract (c'.pos - b.size) (c'.pos - b.size + b.size) ∧
      floor ≤ b.size ∧ b.size ≤ ceiling := by
  rw [vector_run] at h
  cases hu : StateT.run (Decoder.uint (Tls.Spec.lengthWidth ceiling)) c with
  | error e => rw [hu] at h; simp at h
  | ok p =>
    obtain ⟨n, c1⟩ := p
    rw [hu] at h
    simp only at h
    obtain ⟨hb1, hp1, _⟩ := uint_pos hu
    split at h
    · split at h
      · obtain ⟨hb2, hp2, hle, hs, he⟩ := take_pos h
        subst hs
        refine ⟨hb2.trans hb1, by omega, by rw [← hb1]; exact hle, ?_, by omega, by omega⟩
        rw [← hb1, hp2, Nat.add_sub_cancel]; exact he
      · simp at h
    · simp at h

/-! ## Lists of `uint16` -/

theorem many_u16 : ∀ (n : Nat) (c : Cursor), left c = 2 * n → c.pos ≤ c.buf.size →
    ∃ xs, StateT.run (Decoder.many Decoder.u16) c = .ok (xs, { c with pos := c.buf.size })
  | 0, c, h, hp => by
    refine ⟨[], ?_⟩
    rw [many_nil _ _ (by omega)]
    have : c.pos = c.buf.size := by unfold left at h; omega
    rw [← this]
  | n + 1, c, h, hp => by
    have hle : c.pos + 2 ≤ c.buf.size := by unfold left at h; omega
    have hx : StateT.run Decoder.u16 c =
        .ok (Tls.Spec.bytesToNat (c.buf.extract c.pos (c.pos + 2)), { c with pos := c.pos + 2 }) := by
      show StateT.run (Decoder.uint 2) c = _
      rw [uint_run, take_run, ite_of_pos hle]
    obtain ⟨xs, hxs⟩ := many_u16 n { c with pos := c.pos + 2 } (by unfold left at h ⊢; simp; omega)
      (by simpa using hle)
    exact ⟨_, by rw [many_cons _ _ _ _ hx (by unfold left at h ⊢; simp; omega), hxs]⟩

/-- `u16_vector`: section 3.4's `uint16 T<floor..ceiling>`, its values unread. -/
theorem u16_vector_spec (r : codec.Reader) (min max : Std.Usize) (floor ceiling : Nat)
    (hw : Wf r) (hf : min.val = floor) (hc : max.val = ceiling)
    (hwidth : 2 = Tls.Spec.lengthWidth ceiling) :
    messages.u16_vector r min max ⦃ p =>
      Reads (fun _ _ => True) (Decoder.u16Vector floor ceiling) r p ⦄ := by
  unfold messages.u16_vector
  apply WP.spec_bind (vector_reads r 2#usize min max floor ceiling hw hf hc (by simpa using hwidth))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question
    exact ⟨de, by rw [Decoder.u16Vector, run_bind_err hrun], he⟩
  | Ok v =>
    obtain ⟨b, hrun, hv, hin, hwf⟩ := h
    question
    step as ⟨i, hi⟩
    simp only [Slice.len_val, Slice.length] at hi
    have hbs : b.size = v.val.length := by rw [← hv]; simp
    split
    · rename_i hne
      simp only [error.Error.decode, bind_tc_ok, bind_ok, WP.spec_ok]
      refine ⟨.notMultiple, ?_, rfl⟩
      rw [Decoder.u16Vector, run_bind_ok hrun, run_bind, run_require]
      have : ¬ b.size % 2 = 0 := by
        rw [hbs, ← hi]; intro h0; apply absurd hne; simp [h0]
      simp [this]
    · rename_i heq
      simp only [WP.spec_ok]
      have h0 : b.size % 2 = 0 := by
        rw [hbs, ← hi]; simp at heq; rw [heq]
      obtain ⟨xs, hxs⟩ := many_u16 (b.size / 2) ⟨b, 0⟩ (show b.size - 0 = _ by omega) (Nat.zero_le _)
      refine ⟨xs, ?_, trivial, hin, hwf⟩
      rw [Decoder.u16Vector, run_bind_ok hrun, run_bind, run_require]
      simp only [h0, decide_true, ite_true, run_within, decoder_run, hxs]

/-! ## Section 4.3's table -/

def kindOf : messages.MessageKind → Tls.Spec.MessageKind
  | .ClientHello => .clientHello
  | .ServerHello => .serverHello
  | .HelloRetryRequest => .helloRetryRequest
  | .EncryptedExtensions => .encryptedExtensions
  | .CertificateRequest => .certificateRequest
  | .Certificate => .certificate
  | .NewSessionTicket => .newSessionTicket

theorem kind_eq (a b : messages.MessageKind) :
    messages.MessageKind.Insts.CoreCmpPartialEqMessageKind.eq a b =
      ok (decide (kindOf a = kindOf b)) := by
  unfold messages.MessageKind.Insts.CoreCmpPartialEqMessageKind.eq
  cases a <;> cases b <;>
    simp [kindOf, read_discriminant, messages.MessageKind.read_discriminant]

@[step]
theorem kind_eq_spec (a b : messages.MessageKind) :
    messages.MessageKind.Insts.CoreCmpPartialEqMessageKind.eq a b ⦃ r =>
      r = decide (kindOf a = kindOf b) ⦄ := by
  rw [kind_eq, WP.spec_ok]

/-- `<[T]>::contains` through an element `eq` that can't fail. -/
theorem contains_eq {T : Type} (inst : core.cmp.PartialEq T T) (f : T → T → Bool)
    (h : ∀ a b, inst.eq a b = ok (f a b)) (s : Slice T) (x : T) :
    core.slice.Slice.contains inst s x = ok (s.val.any (f x)) := by
  unfold core.slice.Slice.contains
  generalize s.val = l
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.anyM_cons, h]
    simp only [bind_tc_ok, List.any_cons]
    cases f x y <;> simp [ih, pure]

theorem any_map {T U : Type} [DecidableEq U] (f : T → U) (x : U) :
    ∀ ks : List T, (ks.any fun b => decide (x = f b)) = (ks.map f).contains x
  | [] => rfl
  | y :: ys => by
    rw [List.any_cons, any_map f x ys, List.map_cons, List.contains_cons]
    congr 1

theorem kind_contains (ks : List messages.MessageKind) (n : Std.Usize) (hl : ks.length = n.val)
    (k : messages.MessageKind) :
    core.slice.Slice.contains messages.MessageKind.Insts.CoreCmpPartialEqMessageKind
      (Array.to_slice (Array.make n ks hl)) k = ok ((ks.map kindOf).contains (kindOf k)) := by
  rw [contains_eq _ (fun a b => decide (kindOf a = kindOf b)) kind_eq]
  congr 1
  simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val]
  exact any_map kindOf (kindOf k) ks

/-- The numbers of a `uint16` match whose arms all failed. -/
theorem ne16 {t c : Std.U16} (h : t = c → False) : t.val ≠ c.val :=
  fun e => h (UScalar.val_eq_imp _ _ e)

/-- `allowed_in`: section 4.3's table. -/
theorem allowed_in_spec (t : Std.U16) (k : messages.MessageKind) :
    messages.allowed_in t k ⦃ o =>
      o = (Tls.Spec.allowedIn t.val).map (fun ks => ks.contains (kindOf k)) ⦄ := by
  unfold messages.allowed_in
  split
  case h_23 =>
    simp only [WP.spec_ok]
    rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
    have n0 : t.val ≠ 0 := ne16 h0
    have n1 : t.val ≠ 1 := ne16 h1
    have n2 : t.val ≠ 10 := ne16 h2
    have n3 : t.val ≠ 14 := ne16 h3
    have n4 : t.val ≠ 15 := ne16 h4
    have n5 : t.val ≠ 16 := ne16 h5
    have n6 : t.val ≠ 19 := ne16 h6
    have n7 : t.val ≠ 20 := ne16 h7
    have n8 : t.val ≠ 5 := ne16 h8
    have n9 : t.val ≠ 18 := ne16 h9
    have n10 : t.val ≠ 13 := ne16 h10
    have n11 : t.val ≠ 47 := ne16 h11
    have n12 : t.val ≠ 50 := ne16 h12
    have n13 : t.val ≠ 21 := ne16 h13
    have n14 : t.val ≠ 45 := ne16 h14
    have n15 : t.val ≠ 49 := ne16 h15
    have n16 : t.val ≠ 51 := ne16 h16
    have n17 : t.val ≠ 43 := ne16 h17
    have n18 : t.val ≠ 41 := ne16 h18
    have n19 : t.val ≠ 42 := ne16 h19
    have n20 : t.val ≠ 44 := ne16 h20
    have n21 : t.val ≠ 48 := ne16 h21
    simp only [Tls.Spec.allowedIn, Tls.Spec.ExtensionType.serverName,
      Tls.Spec.ExtensionType.maxFragmentLength, Tls.Spec.ExtensionType.statusRequest,
      Tls.Spec.ExtensionType.supportedGroups, Tls.Spec.ExtensionType.signatureAlgorithms,
      Tls.Spec.ExtensionType.useSrtp, Tls.Spec.ExtensionType.heartbeat,
      Tls.Spec.ExtensionType.alpn, Tls.Spec.ExtensionType.signedCertificateTimestamp,
      Tls.Spec.ExtensionType.clientCertificateType, Tls.Spec.ExtensionType.serverCertificateType,
      Tls.Spec.ExtensionType.padding, Tls.Spec.ExtensionType.preSharedKey,
      Tls.Spec.ExtensionType.earlyData, Tls.Spec.ExtensionType.supportedVersions,
      Tls.Spec.ExtensionType.cookie, Tls.Spec.ExtensionType.pskKeyExchangeModes,
      Tls.Spec.ExtensionType.certificateAuthorities, Tls.Spec.ExtensionType.oidFilters,
      Tls.Spec.ExtensionType.postHandshakeAuth, Tls.Spec.ExtensionType.signatureAlgorithmsCert,
      Tls.Spec.ExtensionType.keyShare, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
      n14, n15, n16, n17, n18, n19, n20, n21, ite_false, Option.map_none]
  all_goals
    simp only [lift, bind_tc_ok, bind_ok, kind_contains, WP.spec_ok]
    rfl

/-! ## The body of one extension -/

/-- The reader every decoder starts from. -/
def start (data : Slice Std.U8) : codec.Reader := { input := data, pos := 0#usize }

theorem start_wf (data : Slice Std.U8) : Wf (start data) := by
  show (0#usize).val ≤ _; simp

theorem new_eq (data : Slice Std.U8) : codec.Reader.new data = ok (start data) := rfl

/-- `finish` after the last field, against `Decoder.run`. -/
theorem finish_same {β : Type} {D : Decoder β} {v : β} {data : Slice Std.U8} {r : codec.Reader}
    (h : StateT.run D (cur (start data)) = .ok (v, cur r)) (hin : r.input = data) :
    codec.Reader.finish r ⦃ res =>
      Same (fun _ b => b = v) (Decoder.run D (bs data.val)) res ⦄ := by
  have hrun : Decoder.run D (bs data.val) =
      if (cur r).pos = (cur r).buf.size then .ok v else .error .trailingBytes := by
    have h' : StateT.run D ⟨bs data.val, 0⟩ = .ok (v, cur r) := h
    rw [decoder_run, h']; simp only [cur, hin]
  apply WP.spec_mono (finish_spec r)
  intro res hres
  cases res with
  | Ok u => exact ⟨v, by rw [hrun, ite_of_pos hres], rfl⟩
  | Err e => exact ⟨_, by rw [hrun, ite_of_neg hres.1], hres.2⟩

theorem finish_any {β : Type} {D : Decoder β} (v : β) {data : Slice Std.U8} {r : codec.Reader}
    (h : StateT.run D (cur (start data)) = .ok (v, cur r)) (hin : r.input = data) :
    codec.Reader.finish r ⦃ res =>
      Same (fun _ _ => True) (Decoder.run D (bs data.val)) res ⦄ := by
  apply WP.spec_mono (finish_same h hin)
  intro res hres
  cases res with
  | Ok u => obtain ⟨b, hb, _⟩ := hres; exact ⟨b, hb, trivial⟩
  | Err e => exact hres

/-- A body of one field, read and then finished. -/
theorem one_read {α β γ : Type} {rel : α → β → Prop} {d : Decoder β} {D : Decoder γ}
    {data : Slice Std.U8} {m : Result (core.result.Result α error.Error × codec.Reader)}
    {K : core.result.Result α error.Error → codec.Reader → Result (core.result.Result Unit error.Error)}
    (hm : m ⦃ p => Reads rel d (start data) p ⦄)
    (hok : ∀ a r, K (.Ok a) r = codec.Reader.finish r)
    (herr : ∀ e r, K (.Err e) r = ok (.Err e))
    (hD : ∀ c b c', StateT.run d c = .ok (b, c') → ∃ v, StateT.run D c = .ok (v, c'))
    (hE : ∀ c e, StateT.run d c = .error e → StateT.run D c = .error e) :
    Std.bind m (uncurry K) ⦃ res =>
      Same (fun _ _ => True) (Decoder.run D (bs data.val)) res ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    simp only [uncurry_apply_pair, herr, WP.spec_ok]
    have hE' : StateT.run D ⟨bs data.val, 0⟩ = .error de := hE _ _ hrun
    exact ⟨de, by rw [decoder_run, hE'], he⟩
  | Ok a =>
    obtain ⟨b, hrun, _, hin, _⟩ := h
    simp only [uncurry_apply_pair, hok]
    obtain ⟨v, hv⟩ := hD _ _ _ hrun
    exact finish_any v hv hin

theorem map_ok {β γ : Type} (f : β → γ) (d : Decoder β) (c : Cursor) (b : β)
    (c' : Cursor) (h : StateT.run d c = .ok (b, c')) : ∃ v, StateT.run (f <$> d) c = .ok (v, c') :=
  ⟨f b, by rw [run_map, h]⟩

theorem map_err {β γ : Type} (f : β → γ) (d : Decoder β) (c : Cursor) (e : DecodeError)
    (h : StateT.run d c = .error e) : StateT.run (f <$> d) c = .error e := by rw [run_map, h]

/-- `protocol_count`: the number of names in RFC 7301's `ProtocolName protocol_name_list`. -/
theorem protocol_count_spec (list : Slice Std.U8) :
    messages.protocol_count list ⦃ res =>
      Same (fun (n : Std.Usize) ps => n.val = ps.length)
        (Decoder.run (Decoder.many (Decoder.vector 1 255)) (bs list.val)) res ⦄ := by
  unfold messages.protocol_count messages.protocol_count_loop
  rw [new_eq]
  simp only [bind_tc_ok, bind_ok]
  apply WP.spec_bind (many_loop (Decoder.vector 1 255) _ (fun s => s.1) (fun s => s.2.2)
    (fun s => (s.2.1, s.2.2)) (fun s xs => s.2.1.val = xs.length ∧ s.2.1.val ≤ s.1.pos.val)
    (fun _ => False) (fun _ _ => False) (start list, 0#usize, none) ?_ ?_ rfl (start_wf _) ⟨rfl, le_refl _⟩)
  · rintro ⟨n, failed⟩ ⟨⟨lr, n', failed'⟩, heq, h⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [uncurry_apply_pair]
    have hstart : cur (start list) = ⟨bs list.val, 0⟩ := rfl
    cases failed with
    | none =>
      simp only [WP.spec_ok] at h ⊢
      obtain ⟨xs, hrun, hin, hpos, hn, _⟩ := h
      rw [hstart] at hrun
      refine ⟨xs, ?_, hn⟩
      rw [decoder_run, hrun]
      have : (cur lr).pos = (bs list.val).size := by
        have hin' : lr.input = list := hin
        simp only [cur, bs_size]; rw [hpos, hin']
      simp only [this, ite_true]
    | some e =>
      simp only [WP.spec_ok] at h ⊢
      rcases h with ⟨de, hrun, he⟩ | ⟨hno, _⟩
      · rw [hstart] at hrun
        exact ⟨de, by rw [decoder_run, hrun], he⟩
      · exact hno.elim
  · rintro ⟨lr, n, failed⟩ h
    simp only [uncurry_apply_pair]
    unfold messages.protocol_count_loop.body
    cases failed with
    | some e => simp
    | none =>
      have hp : lr.pos.val = lr.input.length := by simpa using h
      have hb : lr.pos = Slice.len lr.input := UScalar.val_eq_imp _ _ (by rw [hp]; simp)
      simp [codec.Reader.is_empty, hb]
  · rintro ⟨lr, n, failed⟩ xs hf hwf hlt ⟨hn, hnp⟩ hin
    simp only at hf hwf hlt hn hnp hin
    subst hf
    simp only [uncurry_apply_pair]
    unfold messages.protocol_count_loop.body
    have hb : lr.pos ≠ Slice.len lr.input := by
      intro hb; rw [hb] at hlt; simp at hlt
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true, codec.Reader.is_empty, hb, decide_false, bind_tc_ok,
      bind_ok, Bool.false_eq_true, ite_false]
    apply WP.spec_bind (vector_reads lr 1#usize 1#usize 255#usize 1 255 hwf rfl rfl rfl)
    rintro ⟨r, lr1⟩ h
    simp only [uncurry_apply_pair]
    cases r with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      simp only [WP.spec_ok]
      exact ⟨_, rfl, Or.inl ⟨de, hrun, he⟩⟩
    | Ok v =>
      obtain ⟨b, hrun, _, hin1, hwf1⟩ := h
      obtain ⟨_, hp, _, _, hfl, _⟩ := vector_pos hrun
      have hp' : lr1.pos.val = lr.pos.val + 1 + b.size := hp
      have hmax : lr.input.length ≤ Usize.max := lr.input.property
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, b, hrun, hin1, hwf1, ?_, ?_, ?_⟩
      · simp only; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only; omega

end TlsClient.MessageP
