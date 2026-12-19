import TlsClient.Proofs.Certificates
import Tls.Spec.ClientChecks

/-!
# The client's checks on the server's first flight (RFC 9846 sections 4.2.3 to 4.4.1)

`checks` against `Tls.Spec.ClientChecks`: for every offer and every decoded message, the same
verdict, the same selection, and the specification's alert on a refusal.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.ChecksP

open TlsClient.RecordP (errAlert specAlert Agrees)
open TlsClient.CodecP
open TlsClient.MessageP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue)

/-- The numbers of a list of `uint16` codes. -/
def nats (s : Slice Std.U16) : List Nat := s.val.map (·.val)

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ a, m = ok a ∧ P a := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- The specification's reading of an `Offer`. -/
def offerOf (o : checks.Offer) : Tls.Spec.Offer where
  legacySessionId := bs o.session_id.val
  cipherSuites := nats o.cipher_suites
  versions := nats o.versions
  supportedGroups := nats o.groups
  keyShareGroups := nats o.key_share_groups
  pskCount := o.psk_count.val
  pskModes := o.psk_modes.val.map (·.val)
  extensionTypes := nats o.extensions

theorem ensure_ok (c : Bool) (a : error.AlertDescription) (r : error.Reason) :
    checks.ensure c a r = ok (if c then .Ok () else .Err (.Local a r)) := by
  cases c <;> rfl

theorem contains16 (s : Slice Std.U16) (x : Std.U16) :
    core.slice.Slice.contains core.cmp.PartialEqU16 s x = ok ((nats s).contains x.val) := by
  rw [contains_eq _ (fun a b => decide (a = b)) (by
    intro a b; simp [core.cmp.impls.PartialEqU16.eq])]
  congr 1
  unfold nats
  rw [← any_map]
  congr 1
  funext y
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

theorem contains8 (s : Slice Std.U8) (x : Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s x =
      ok ((s.val.map (·.val)).contains x.val) := by
  rw [contains_eq _ (fun a b => decide (a = b)) (by
    intro a b; simp [core.cmp.impls.PartialEqU8.eq])]
  congr 1
  rw [← any_map]
  congr 1
  funext y
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

theorem bytesEq_bs (a b : List Std.U8) : Tls.Spec.bytesEq (bs a) (bs b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp only [Tls.Spec.bytesEq, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => bs_inj _ _ (ByteArray.ext h), fun h => by rw [h]⟩

/-- A two-octet extension body, read as its `uint16`. -/
theorem u16_of_spec {f : Nat → ExtensionValue} {s : Slice Std.U8} {v : ExtensionValue}
    (h : Decoder.run (f <$> Decoder.u16) (bs s.val) = .ok v) :
    checks.u16_of s ⦃ n => v = f n.val ⦄ := by
  rw [decoder_run, run_map] at h
  cases hu : StateT.run Decoder.u16 ⟨bs s.val, 0⟩ with
  | error e => rw [hu] at h; simp at h
  | ok p =>
    obtain ⟨n, c⟩ := p
    obtain ⟨_, hp, hle⟩ := uint_pos (w := 2) hu
    rw [hu] at h
    simp only at h hp hle
    split at h
    · rename_i hsize
      simp only [Except.ok.injEq] at h
      rw [← h]
      have hl : s.val.length = 2 := by rw [bs_size] at hsize; omega
      have hu' := u16_spec (start s) (start_wf s)
      unfold checks.u16_of
      step as ⟨_⟩
      obtain ⟨x, z, hx⟩ := List.length_eq_two.mp hl
      step with Slice.index_usize_spec s 0#usize (by scalar_tac) as ⟨y0, hy0⟩
      step with Slice.index_usize_spec s 1#usize (by scalar_tac) as ⟨y1, hy1⟩
      congr 1
      rw [from_be2, hy0, hy1]
      have hu2 : StateT.run (Decoder.uint 2) ⟨bs s.val, 0⟩ = .ok (n, c) := hu
      rw [uint_run, take_run] at hu2
      simp only [bs_size, hl, Nat.zero_add, Nat.le_refl, ite_true, Except.ok.injEq,
        Prod.mk.injEq] at hu2
      rw [← hu2.1]
      have : (bs s.val).extract 0 2 = bs s.val := by
        have := bs_slice s.val 0 2
        rw [Nat.zero_add] at this
        rw [← this]; congr 1; simp [List.slice, hl, List.take_of_length_le]
      rw [this, bytesToNat_bs _ (by omega)]
      simp [hx, beNat]
    · simp at h

/-- A `<1..2^16-1>` vector that is a whole extension body. -/
theorem body_vector {f : ByteArray → ExtensionValue} {s : Slice Std.U8} {v : ExtensionValue}
    (h : Decoder.run (f <$> Decoder.vector 1 65535) (bs s.val) = .ok v) :
    codec.Reader.vector (start s) 2#usize 1#usize 65535#usize ⦃ p =>
      ∃ b r, p = (.Ok b, r) ∧ v = f (bs b.val) ⦄ := by
  rw [decoder_run, run_map] at h
  apply WP.spec_mono (vector_reads (start s) 2#usize _ _ 1 65535 (start_wf s) rfl rfl rfl)
  rintro ⟨r1, r2⟩ hr
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, _⟩ := hr
    rw [show (⟨bs s.val, 0⟩ : Cursor) = cur (start s) from rfl, hrun] at h; simp at h
  | Ok b =>
    obtain ⟨b', hrun, hb, _⟩ := hr
    rw [show (⟨bs s.val, 0⟩ : Cursor) = cur (start s) from rfl, hrun] at h
    simp only at h
    split at h
    · simp only [Except.ok.injEq] at h; exact ⟨b, r2, rfl, by rw [← h, hb]⟩
    · simp at h

/-! ## The offered extensions -/

theorem is_offered_eq (s : Slice Std.U16) (t : Std.U16) (retry : Bool) :
    checks.is_offered s t retry =
      ok ((nats s).contains t.val || (retry && decide (t.val = Tls.Spec.ExtensionType.cookie))) := by
  unfold checks.is_offered
  rw [contains16]
  simp only [bind_ok]
  have hc : decide (t = messages.extension_type.COOKIE) =
      decide (t.val = Tls.Spec.ExtensionType.cookie) := by
    rw [decide_eq_decide]
    have hv : messages.extension_type.COOKIE.val = Tls.Spec.ExtensionType.cookie := by
      simp [messages.extension_type.COOKIE, Tls.Spec.ExtensionType.cookie]
    exact ⟨fun h => by rw [h, hv], fun h => UScalar.val_eq_imp _ _ (by rw [h, hv])⟩
  cases (nats s).contains t.val <;> cases retry <;> simp [hc]

/-- Section 4.3: every extension of a message was offered, a HelloRetryRequest's cookie aside. -/
def allOffered (offered : List Nat) (retry : Bool) (vs : List ExtensionValue) : Bool :=
  vs.all fun e => offered.contains e.type || (retry && decide (e.type = Tls.Spec.ExtensionType.cookie))

theorem all_offered_spec (k : Tls.Spec.MessageKind) (s : Slice Std.U16) (e : messages.Extensions)
    (vs : List ExtensionValue) (h : Holds k e vs) (retry : Bool) :
    checks.all_offered s e retry ⦃ b => b = allOffered (nats s) retry vs ⦄ := by
  unfold checks.all_offered checks.all_offered_loop
  have hl := h.len
  have hb := h.bound
  let P := fun t : Nat => (nats s).contains t ||
    (retry && decide (t = Tls.Spec.ExtensionType.cookie))
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ vs.length ∧
      (∀ j (hj : j < vs.length), j < i.val → P vs[j].type = true) ∧
      (∀ hi : i.val < vs.length, P vs[i.val].type = false))
  · apply loop.spec_decr_nat (fun i : Std.Usize => vs.length - i.val)
      (fun i => i.val ≤ vs.length ∧ ∀ j (hj : j < vs.length), j < i.val → P vs[j].type = true)
    · intro i ⟨hi, hj⟩
      unfold checks.all_offered_loop.body
      simp only [messages.Extensions.impl.len, messages.Extensions.kind, bind_ok]
      split
      · rename_i hlt
        have hlt' : i.val < vs.length := by scalar_tac
        obtain ⟨x, hx, hk, _⟩ := h.item i.val hlt'
        step with Array.index_usize_spec e.items i (by simp; omega) as ⟨y, hy⟩
        have hyx : y = x := by
          rw [List.getElem?_eq_getElem (by simp; omega)] at hx
          rw [hy]; simpa using hx
        rw [is_offered_eq]
        simp only [bind_ok, hyx, hk]
        cases hP : P vs[i.val].type with
        | true =>
          have hP' := hP
          simp only [P] at hP'
          rw [hP']
          simp only [ite_true]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hjl hji
          by_cases hji' : j = i.val
          · subst hji'; exact hP
          · exact hj j hjl (by omega)
        | false =>
          have hP' := hP
          simp only [P] at hP'
          rw [hP']
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨hi, hj, fun _ => hP⟩
      · rename_i hge
        simp only [WP.spec_ok]
        exact ⟨hi, hj, fun hi' => by exfalso; apply hge; scalar_tac⟩
    · exact ⟨Nat.zero_le _, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro i ⟨hi, hj, hn⟩
    simp only [messages.Extensions.impl.len, bind_ok, WP.spec_ok]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold allOffered
    rw [List.all_eq_true]
    constructor
    · intro he v hv
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hv
      exact hj j hjl (by rw [he]; omega)
    · intro hall
      apply UScalar.val_eq_imp
      rw [hl]
      by_contra hne
      have hlt : i.val < vs.length := by omega
      have := hall _ (List.getElem_mem hlt)
      have h2 := hn hlt
      simp only [P] at h2
      rw [this] at h2; simp at h2

theorem except_pure {α : Type} (x : α) :
    (Except.pure x : Except Tls.Spec.AlertDescription α) = pure x := rfl

/-- The specification's loop of checks over a list. -/
theorem for_ensure {α : Type} (p : α → Bool) (a : Tls.Spec.AlertDescription) : ∀ l : List α,
    (forIn l PUnit.unit fun e _ => do
      Tls.Spec.ensure (p e) a
      pure (ForInStep.yield PUnit.unit) : Except Tls.Spec.AlertDescription PUnit) =
      if l.all p then .ok PUnit.unit else .error a
  | [] => rfl
  | x :: xs => by
    rw [List.forIn_cons]
    cases hp : p x with
    | false => simp [Tls.Spec.ensure, hp]; rfl
    | true =>
      have ih := for_ensure p a xs
      simp only [Tls.Spec.ensure, hp, ite_true, List.all_cons, Bool.true_and] at ih ⊢
      exact ih

/-! ## The fixed fields, the version and the offered extensions -/

theorem slice_eq8 (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
      ok (Tls.Spec.bytesEq (bs a.val) (bs b.val)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y; simp [core.cmp.impls.PartialEqU8.ne])
  obtain ⟨r, hr, hb⟩ := ok_of_spec h
  rw [hr, bytesEq_bs]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact hb.trans ⟨fun h => by rw [h], fun h => Slice.ext _ _ h⟩

/-- The value of a "supported_versions" extension the server sends. -/
def versionOf (vs : List ExtensionValue) : Option Nat :=
  match Tls.Spec.findExtension Tls.Spec.ExtensionType.supportedVersions vs with
  | some (.supportedVersionsServer v) => some v
  | _ => none

/-- A found extension of type `t`, when `t`'s bodies decode by `f <$> d`. -/
theorem find_value {k : Tls.Spec.MessageKind} {e : messages.Extensions} {vs : List ExtensionValue}
    (h : Holds k e vs) (t : Std.U16) :
    messages.Extensions.find e t ⦃ o =>
      (o = none ∧ Tls.Spec.findExtension t.val vs = none) ∨
      ∃ s v, o = some s ∧ Tls.Spec.findExtension t.val vs = some v ∧
        Decoder.run (Tls.Spec.decodeExtensionData k t.val) (bs s.val) = .ok v ⦄ := by
  apply WP.spec_mono (find_spec k e vs h t)
  intro o ho
  cases hf : Tls.Spec.findExtension t.val vs with
  | none => rw [hf] at ho; exact Or.inl ⟨ho, rfl⟩
  | some v => rw [hf] at ho; obtain ⟨s, hs, _, hr⟩ := ho; exact Or.inr ⟨s, v, hs, rfl, hr⟩

theorem sentinel_eq (tail : Slice Std.U8) (a : Std.Array Std.U8 8#usize) (s : ByteArray)
    (hs : bs a.val = s) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 tail a =
      ok (Tls.Spec.bytesEq (bs tail.val) s) := by
  simp only [Shared0Slice.Insts.CoreCmpPartialEqArray.eq]
  rw [MachineP.pairwiseEq_u8, ← hs, bytesEq_bs]

/-- `ensure` and its `?` on both sides. -/
theorem ensure_step {α β : Type} {rel : α → β → Prop} {c c' : Bool} (hc : c = c')
    {a : error.AlertDescription} {r : error.Reason} {a' : Tls.Spec.AlertDescription}
    (ha : specAlert a = some a')
    {K : core.result.Result Unit error.Error → Result (core.result.Result α error.Error)}
    {S : Unit → Except Tls.Spec.AlertDescription β}
    (herr : ∀ e, K (.Err e) = ok (.Err e))
    (hok : c' = true → K (.Ok ()) ⦃ res => Agrees rel res (S ()) ⦄) :
    Std.bind (checks.ensure c a r) K ⦃ res => Agrees rel res (Tls.Spec.ensure c' a' >>= S) ⦄ := by
  subst hc
  rw [ensure_ok]
  cases c with
  | true => simp only [ite_true, bind_ok]; exact hok rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    rw [herr, WP.spec_ok]
    exact ha

/-- The last `ensure` of a check. -/
theorem ensure_last {c c' : Bool} (hc : c = c') {a : error.AlertDescription} {r : error.Reason}
    {a' : Tls.Spec.AlertDescription} (ha : specAlert a = some a') :
    checks.ensure c a r ⦃ res => Agrees (fun _ _ => True) res (Tls.Spec.ensure c' a') ⦄ := by
  subst hc
  rw [ensure_ok, WP.spec_ok]
  cases c with
  | true => trivial
  | false => exact ha

/-- `check_server_hello_common`: the fixed fields, the version and the offered extensions of a
ServerHello or HelloRetryRequest. -/
theorem check_server_hello_common_spec (o : checks.Offer) (sh : messages.ServerHello)
    (b : Tls.Spec.ServerHello) (retry : Bool) (h : HelloOk sh b) (hr : b.random.size = 32) :
    checks.check_server_hello_common o sh retry ⦃ res =>
      Agrees (fun a v => a.val = v) res
        (Tls.Spec.checkServerHelloCommon (offerOf o) b retry) ⦄ := by
  have hkind : helloKind b.random ≠ .clientHello := by unfold helloKind; split <;> simp
  have hrs : sh.random.val.length = 32 := by rw [← bs_size, h.random, hr]
  unfold checks.check_server_hello_common Tls.Spec.checkServerHelloCommon
  rw [slice_eq8, contains16, h.session, h.suite]
  simp only [bind_ok]
  refine ensure_step rfl rfl (fun e => by question) fun _ => ?_
  question
  refine ensure_step rfl rfl (fun e => by question) fun _ => ?_
  question
  refine ensure_step (by
    rw [decide_eq_decide, ← h.compression]
    exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.val_eq_imp _ _ h⟩) rfl (fun e => by question) fun _ => ?_
  question
  apply WP.spec_bind (find_value h.extensions messages.extension_type.SUPPORTED_VERSIONS)
  have hv43 : messages.extension_type.SUPPORTED_VERSIONS.val = 43 := by
    simp [messages.extension_type.SUPPORTED_VERSIONS]
  rw [hv43]
  rintro o1 (⟨rfl, hf⟩ | ⟨s, v, rfl, hf, hrun⟩)
  · rw [show Tls.Spec.ExtensionType.supportedVersions = 43 from rfl, hf]
    simp only
    step as ⟨tail, htail, _⟩
    have ht : bs tail.val = b.random.extract 24 32 := by
      rw [htail, show (32 : Nat) = 24 + 8 from rfl, bs_slice, h.random]
    step as ⟨a0, ha0⟩
    have h0 : bs a0.val = ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩ := by
      rw [ha0]; apply ByteArray.ext; simp [bs, checks.DOWNGRADE_SENTINELS, Array.make, w8_ofNat]
    rw [sentinel_eq tail a0 _ h0, ht]
    simp only [bind_ok]
    have hany : Tls.Spec.downgradeSentinels.any (Tls.Spec.bytesEq (b.random.extract 24 32)) =
      (Tls.Spec.bytesEq (b.random.extract 24 32)
          ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩ ||
        Tls.Spec.bytesEq (b.random.extract 24 32)
          ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩) := by
      simp [Tls.Spec.downgradeSentinels]
    rw [hany]
    cases hb0 : Tls.Spec.bytesEq (b.random.extract 24 32)
        ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩ with
    | true =>
      simp only [ite_true, Bool.true_or]
      refine ensure_step (by simp) rfl (fun e => by question) fun hf => absurd hf (by simp)
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_or]
      step as ⟨a1, ha1⟩
      have h1 : bs a1.val = ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩ := by
        rw [ha1]; apply ByteArray.ext; simp [bs, checks.DOWNGRADE_SENTINELS, Array.make, w8_ofNat]
      rw [sentinel_eq tail a1 _ h1, ht]
      simp only [bind_ok]
      refine ensure_step (by simp) rfl (fun e => by question) fun _ => ?_
      question
      rfl
  · rw [data_versions _ hkind] at hrun
    simp only
    apply WP.spec_bind (u16_of_spec hrun)
    rintro n rfl
    rw [show Tls.Spec.ExtensionType.supportedVersions = 43 from rfl, hf]
    rw [contains16]
    simp only [bind_ok]
    have hloop : ∀ {K : core.result.Result Unit error.Error →
          Result (core.result.Result Std.U16 error.Error)},
        (∀ e, K (.Err e) = ok (.Err e)) → K (.Ok ()) = ok (.Ok n) →
        (do let b3 ← checks.all_offered o.extensions sh.extensions retry
            let r4 ← checks.ensure b3 error.AlertDescription.UnsupportedExtension
              error.Reason.UnofferedExtension
            K r4) ⦃ res => Agrees (fun a v => a.val = v) res (do
              for e in b.extensions do
                Tls.Spec.ensure ((offerOf o).extensionTypes.contains e.type ||
                  (retry && e.type = Tls.Spec.ExtensionType.cookie)) .unsupportedExtension
              pure n.val) ⦄ := by
      intro K herr hok
      step with all_offered_spec _ o.extensions sh.extensions b.extensions h.extensions retry as ⟨b3, hb3⟩
      simp only [except_pure]
      rw [for_ensure, ensure_ok]
      simp only [bind_ok]
      have hb' : (b.extensions.all fun e => (offerOf o).extensionTypes.contains e.type ||
          (retry && decide (e.type = Tls.Spec.ExtensionType.cookie))) = b3 := hb3.symm
      rw [hb']
      cases b3 with
      | true => simp only [ite_true, hok, WP.spec_ok]; rfl
      | false => simp only [Bool.false_eq_true, ite_false, herr, WP.spec_ok]; rfl
    rw [show (offerOf o).versions = nats o.versions from rfl]
    cases hc : (nats o.versions).contains n.val with
    | true =>
      simp only [ite_true]
      refine ensure_step ?_ rfl (fun e => by question) fun _ => ?_
      · rw [Bool.true_and, decide_eq_decide]
        have : messages.TLS13.val = Tls.Spec.tls13 := by simp [messages.TLS13, Tls.Spec.tls13]
        rw [← this]; exact Iff.rfl
      · question
        exact hloop (fun e => by question) (by question)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ensure_step (by simp) rfl (fun e => by question) fun hf => absurd hf (by simp)

/-! ## The HelloRetryRequest -/

/-- `find_u16`: an extension whose body is one `uint16`. -/
theorem find_u16_spec {k : Tls.Spec.MessageKind} {e : messages.Extensions}
    {vs : List ExtensionValue} (h : Holds k e vs) (t : Std.U16) (f : Nat → ExtensionValue)
    (hd : Tls.Spec.decodeExtensionData k t.val = f <$> Decoder.u16) :
    checks.find_u16 e t ⦃ o =>
      Tls.Spec.findExtension t.val vs = o.map fun n => f n.val ⦄ := by
  unfold checks.find_u16
  apply WP.spec_bind (find_value h t)
  rintro o1 (⟨rfl, hf⟩ | ⟨s, v, rfl, hf, hrun⟩)
  · simpa using hf
  · rw [hd] at hrun
    simp only
    apply WP.spec_bind (u16_of_spec hrun)
    rintro n rfl
    simpa using hf

/-- `cookie_to_echo`: the cookie of a HelloRetryRequest. -/
theorem cookie_to_echo_spec {k : Tls.Spec.MessageKind} {e : messages.Extensions}
    {vs : List ExtensionValue} (h : Holds k e vs) :
    checks.cookie_to_echo e ⦃ r => ∃ o, r = .Ok o ∧
      Tls.Spec.findExtension 44 vs = o.map fun c => .cookie (bs c.val) ⦄ := by
  unfold checks.cookie_to_echo
  have hv : messages.extension_type.COOKIE.val = 44 := by simp [messages.extension_type.COOKIE]
  apply WP.spec_bind (find_value h messages.extension_type.COOKIE)
  rw [hv]
  rintro o1 (⟨rfl, hf⟩ | ⟨s, v, rfl, hf, hrun⟩)
  · simp only [WP.spec_ok]; exact ⟨none, rfl, hf⟩
  · rw [data_cookie] at hrun
    simp only [new_eq, bind_ok]
    apply WP.spec_bind (body_vector hrun)
    rintro _ ⟨b, r, rfl, rfl⟩
    question
    exact ⟨some b, rfl, hf⟩

/-- What a HelloRetryRequest asks for. -/
structure RetryOk (a : checks.RetryRequest) (b : Tls.Spec.RetryRequest) : Prop where
  suite : a.cipher_suite.val = b.cipherSuite
  version : a.version.val = b.version
  group : a.group.map (·.val) = b.selectedGroup
  cookie : a.cookie.map (fun c => bs c.val) = b.cookie

theorem is_new_share_eq (g s : Slice Std.U16) (asked : Option Std.U16) :
    checks.is_new_share g s asked = ok (match asked with
      | none => true
      | some a => (nats g).contains a.val && !(nats s).contains a.val) := by
  unfold checks.is_new_share
  cases asked with
  | none => rfl
  | some a =>
    simp only
    rw [contains16, contains16]
    simp only [bind_ok]
    cases (nats g).contains a.val <;> cases (nats s).contains a.val <;> simp

/-- A check that agrees, then its `?`. -/
theorem agrees_step {α β γ δ : Type} {rel : α → β → Prop} {rel' : γ → δ → Prop}
    {m : Result (core.result.Result α error.Error)} {x : Except Tls.Spec.AlertDescription β}
    {K : core.result.Result α error.Error → Result (core.result.Result γ error.Error)}
    {S : β → Except Tls.Spec.AlertDescription δ}
    (hm : m ⦃ res => Agrees rel res x ⦄)
    (herr : ∀ e, K (.Err e) = ok (.Err e))
    (hok : ∀ a b, rel a b → K (.Ok a) ⦃ res => Agrees rel' res (S b) ⦄) :
    Std.bind m K ⦃ res => Agrees rel' res (x >>= S) ⦄ := by
  apply WP.spec_bind hm
  intro res hres
  cases res with
  | Ok a =>
    cases x with
    | ok b => exact hok a b hres
    | error e => exact absurd hres id
  | Err e =>
    cases x with
    | ok b => exact absurd hres id
    | error e' => rw [herr, WP.spec_ok]; exact hres

/-- `check_hello_retry_request`: sections 4.2.4 and 4.3.8. -/
theorem check_hello_retry_request_spec (o : checks.Offer) (sh : messages.ServerHello)
    (b : Tls.Spec.ServerHello) (h : HelloOk sh b) (hr : b.random.size = 32)
    (hk : helloKind b.random = .helloRetryRequest) :
    checks.check_hello_retry_request o sh ⦃ res =>
      Agrees RetryOk res (Tls.Spec.checkHelloRetryRequest (offerOf o) b) ⦄ := by
  unfold checks.check_hello_retry_request Tls.Spec.checkHelloRetryRequest
  have hx := h.extensions
  rw [hk] at hx
  refine agrees_step (check_server_hello_common_spec o sh b true h hr) (fun e => by question) ?_
  rintro val v hv
  question
  have h51 : messages.extension_type.KEY_SHARE.val = 51 := by
    simp [messages.extension_type.KEY_SHARE]
  apply WP.spec_bind (find_u16_spec hx messages.extension_type.KEY_SHARE .keyShareRetry
    (by rw [h51]; exact data_share_retry))
  rw [h51]
  intro asked hasked
  rw [is_new_share_eq]
  simp only [bind_ok]
  rw [show Tls.Spec.ExtensionType.keyShare = 51 from rfl, hasked]
  have hcookie := cookie_to_echo_spec hx
  obtain ⟨_, hc, c, rfl, hcf⟩ := ok_of_spec hcookie
  rw [hc, show Tls.Spec.ExtensionType.cookie = 44 from rfl, hcf]
  cases asked with
  | none =>
    cases c with
    | none =>
      simp only [ensure_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ite_false, ite_true, bind_ok, branch_ok, branch_err, residual_err, WP.spec_ok]
      rfl
    | some c =>
      simp only [ensure_ok, core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ite_false, ite_true, bind_ok, branch_ok, WP.spec_ok]
      exact ⟨h.suite, hv, rfl, rfl⟩
  | some a =>
    simp only [ensure_ok, core.option.Option.is_some, Option.isSome_some, ite_true, bind_ok,
      branch_ok]
    rw [show (offerOf o).supportedGroups = nats o.groups from rfl,
      show (offerOf o).keyShareGroups = nats o.key_share_groups from rfl]
    simp only [Option.map_some]
    cases hg : ((nats o.groups).contains a.val && !(nats o.key_share_groups).contains a.val) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, branch_err, residual_err, bind_ok, WP.spec_ok,
        Tls.Spec.ensure]
      rfl
    | true =>
      simp only [ite_true, branch_ok, bind_ok, WP.spec_ok, Tls.Spec.ensure]
      cases c <;> exact ⟨h.suite, hv, rfl, rfl⟩

/-! ## The ServerHello -/

/-- A `KeyShareEntry`. -/
def entryOf (p : Std.U16 × Slice Std.U8) : Tls.Spec.KeyShareEntry := ⟨p.1.val, bs p.2.val⟩

/-- `selected_key_share`: the ServerHello's `KeyShareEntry`. -/
theorem selected_key_share_spec {e : messages.Extensions} {vs : List ExtensionValue}
    (h : Holds .serverHello e vs) :
    checks.selected_key_share e ⦃ r => ∃ o, r = .Ok o ∧
      Tls.Spec.findExtension 51 vs = o.map fun p => .keyShareServer (entryOf p) ⦄ := by
  unfold checks.selected_key_share
  have hv : messages.extension_type.KEY_SHARE.val = 51 := by
    simp [messages.extension_type.KEY_SHARE]
  apply WP.spec_bind (find_value h messages.extension_type.KEY_SHARE)
  rw [hv]
  rintro o1 (⟨rfl, hf⟩ | ⟨s, v, rfl, hf, hrun⟩)
  · simp only [WP.spec_ok]; exact ⟨none, rfl, hf⟩
  · rw [data_share _ (by simp) (by simp), decoder_run, run_map] at hrun
    unfold Tls.Spec.decodeKeyShareEntry at hrun
    rw [show (⟨bs s.val, 0⟩ : Cursor) = cur (start s) from rfl] at hrun
    simp only [new_eq, bind_ok]
    apply WP.spec_bind (u16_spec (start s) (start_wf s))
    rintro ⟨r1, r2⟩ h1
    cases r1 with
    | Err e => obtain ⟨de, hr1, _⟩ := h1; rw [run_bind_err hr1] at hrun; simp at hrun
    | Ok g =>
      obtain ⟨n, hr1, hn, hin, hw⟩ := h1
      rw [run_bind_ok hr1] at hrun
      question
      apply WP.spec_bind (vector_reads r2 _ _ _ 1 (2 ^ 16 - 1) hw rfl rfl rfl)
      rintro ⟨r3, r4⟩ h2
      cases r3 with
      | Err e => obtain ⟨de, hr2, _⟩ := h2; rw [run_bind_err hr2] at hrun; simp at hrun
      | Ok kx =>
        obtain ⟨b, hr2, hb, _⟩ := h2
        rw [run_bind_ok hr2, run_pure] at hrun
        question
        simp only at hrun
        split at hrun
        · simp only [Except.ok.injEq] at hrun
          refine ⟨some (g, kx), rfl, ?_⟩
          rw [hf, ← hrun]; simp [entryOf, hn, hb]
        · simp at hrun

/-- What a ServerHello selects. -/
structure SelectionOk (a : checks.Selection) (b : Tls.Spec.ServerSelection) : Prop where
  suite : a.cipher_suite.val = b.cipherSuite
  share : a.key_share.map entryOf = b.keyShare
  psk : a.psk.map (·.val) = b.selectedPsk

/-- Section 4.3.8's and 4.3.11's checks of the selected share and PSK. -/
def checkKeys (o : Tls.Spec.Offer) (ks : Option Tls.Spec.KeyShareEntry) (psk : Option Nat) :
    Except Tls.Spec.AlertDescription Unit := do
  match ks with
  | some e => Tls.Spec.ensure (o.keyShareGroups.contains e.group) .illegalParameter
  | none => pure ()
  match psk with
  | some i =>
    Tls.Spec.ensure (i < o.pskCount) .illegalParameter
    Tls.Spec.ensure (ks.isSome || o.pskModes.contains 0) .illegalParameter
  | none => Tls.Spec.ensure ks.isSome .missingExtension

theorem check_keys_spec (o : checks.Offer) (ks : Option (Std.U16 × Slice Std.U8))
    (psk : Option Std.U16) :
    checks.check_keys o ks psk ⦃ res => Agrees (fun _ _ => True) res
      (checkKeys (offerOf o) (ks.map entryOf) (psk.map (·.val))) ⦄ := by
  have hlt : ∀ i : Std.U16, decide ((core.convert.num.FromUsizeU16.from i) < o.psk_count) =
      decide (i.val < o.psk_count.val) := by
    intro i
    rw [decide_eq_decide]
    have : (core.convert.num.FromUsizeU16.from i).val = i.val :=
      core.convert.num.FromUsizeU16.from_val_eq i
    rw [← this]; exact Iff.rfl
  have hm : (offerOf o).pskModes = o.psk_modes.val.map (·.val) := rfl
  have h0 : (0#u8).val = 0 := rfl
  unfold checks.check_keys checkKeys
  cases ks with
  | none =>
    cases psk with
    | none => exact ensure_last rfl rfl
    | some i =>
      simp only [lift, bind_ok]
      refine ensure_step (hlt i) rfl (fun e => by question) fun _ => ?_
      question
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [contains8]
      simp only [bind_ok]
      exact ensure_last rfl rfl
  | some p =>
    obtain ⟨g, kx⟩ := p
    simp only [contains16, bind_ok]
    refine ensure_step rfl rfl (fun e => by question) fun _ => ?_
    question
    cases psk with
    | none => exact ensure_last rfl rfl
    | some i =>
      simp only [lift, bind_ok]
      refine ensure_step (hlt i) rfl (fun e => by question) fun _ => ?_
      question
      simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
      exact ensure_last rfl rfl

/-- `checkServerHello` from its parts. -/
theorem checkServerHello_eq (o : Tls.Spec.Offer) (retry : Option Tls.Spec.RetryRequest)
    (sh : Tls.Spec.ServerHello) (ks : Option Tls.Spec.KeyShareEntry) (psk : Option Nat)
    (hks : Tls.Spec.findExtension 51 sh.extensions = ks.map .keyShareServer)
    (hpsk : Tls.Spec.findExtension 41 sh.extensions = psk.map .preSharedKeyServer) :
    Tls.Spec.checkServerHello o retry sh = (do
      let v ← Tls.Spec.checkServerHelloCommon o sh false
      match retry with
      | some r =>
        Tls.Spec.ensure (decide (sh.cipherSuite = r.cipherSuite) && decide (v = r.version))
          .illegalParameter
        match r.selectedGroup, ks with
        | some g, some e => Tls.Spec.ensure (decide (e.group = g)) .illegalParameter
        | _, _ => pure ()
      | none => pure ()
      checkKeys o ks psk
      pure { cipherSuite := sh.cipherSuite, keyShare := ks, selectedPsk := psk }) := by
  unfold Tls.Spec.checkServerHello checkKeys
  rw [show Tls.Spec.ExtensionType.keyShare = 51 from rfl,
    show Tls.Spec.ExtensionType.preSharedKey = 41 from rfl, hks, hpsk]
  cases Tls.Spec.checkServerHelloCommon o sh false with
  | error e => rfl
  | ok v =>
    cases ks <;> cases psk <;> cases retry <;> simp <;> rfl

theorem spec_congr {α β : Type} {rel : α → β → Prop}
    {m : Result (core.result.Result α error.Error)} {X Y : Except Tls.Spec.AlertDescription β}
    (h : X = Y) (hY : m ⦃ res => Agrees rel res Y ⦄) : m ⦃ res => Agrees rel res X ⦄ := h ▸ hY

theorem keeps_group_eq (g : Option Std.U16) (ks : Option (Std.U16 × Slice Std.U8)) :
    checks.keeps_group g ks = ok (match g.map (·.val), ks.map entryOf with
      | some g, some e => decide (e.group = g)
      | _, _ => true) := by
  unfold checks.keeps_group
  cases g with
  | none => rfl
  | some g =>
    cases ks with
    | none => rfl
    | some p =>
      obtain ⟨c, kx⟩ := p
      show ok (decide (c = g)) = ok (decide (c.val = g.val))
      congr 1
      rw [decide_eq_decide]
      exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

theorem eq16 (a b : Std.U16) : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

/-- `check_server_hello`: sections 4.2.3, 4.3.8 and 4.3.11. -/
theorem check_server_hello_spec (o : checks.Offer) (retry : Option checks.RetryRequest)
    (retry' : Option Tls.Spec.RetryRequest) (sh : messages.ServerHello)
    (b : Tls.Spec.ServerHello) (h : HelloOk sh b) (hr : b.random.size = 32)
    (hk : helloKind b.random = .serverHello)
    (hretry : match retry, retry' with
      | some a, some b => RetryOk a b
      | none, none => True
      | _, _ => False) :
    checks.check_server_hello o retry sh ⦃ res =>
      Agrees SelectionOk res (Tls.Spec.checkServerHello (offerOf o) retry' b) ⦄ := by
  have hx := h.extensions
  rw [hk] at hx
  have h41 : messages.extension_type.PRE_SHARED_KEY.val = 41 := by
    simp [messages.extension_type.PRE_SHARED_KEY]
  obtain ⟨_, hksE, ks, rfl, hks⟩ := ok_of_spec (selected_key_share_spec hx)
  obtain ⟨psk, hpskE, hpsk⟩ := ok_of_spec (find_u16_spec hx messages.extension_type.PRE_SHARED_KEY
    .preSharedKeyServer (by rw [h41]; exact data_psk _ (by simp)))
  rw [h41] at hpsk
  rw [checkServerHello_eq (offerOf o) retry' b (ks.map entryOf) (psk.map (·.val))
    (by rw [hks]; cases ks <;> rfl) (by rw [hpsk]; cases psk <;> rfl)]
  unfold checks.check_server_hello
  refine agrees_step (check_server_hello_common_spec o sh b false h hr) (fun e => by question) ?_
  rintro val v hv
  question
  rw [hksE]
  question
  rw [hpskE]
  simp only [bind_ok]
  cases retry with
  | none =>
    cases retry' with
    | some r => exact hretry.elim
    | none =>
      simp only
      refine agrees_step (check_keys_spec o ks psk) (fun e => by question) fun _ _ _ => ?_
      question
      exact ⟨h.suite, rfl, rfl⟩
  | some r =>
    cases retry' with
    | none => exact hretry.elim
    | some r' =>
      simp only at hretry ⊢
      have es : sh.cipher_suite = r.cipher_suite ↔ b.cipherSuite = r'.cipherSuite := by
        rw [eq16, h.suite, hretry.suite]
      have ev : val = r.version ↔ v = r'.version := by rw [eq16, hv, hretry.version]
      by_cases hs : b.cipherSuite = r'.cipherSuite
      · by_cases hver : v = r'.version
        · rw [ite_of_pos (es.mpr hs), ite_of_pos (ev.mpr hver), keeps_group_eq, hretry.group]
          simp only [hs, hver, bind_ok, decide_true, Bool.and_true]
          refine spec_congr (Y := do
            Tls.Spec.ensure (match r'.selectedGroup, ks.map entryOf with
              | some g, some e => decide (e.group = g)
              | _, _ => true) .illegalParameter
            checkKeys (offerOf o) (ks.map entryOf) (psk.map (·.val))
            pure { cipherSuite := r'.cipherSuite, keyShare := ks.map entryOf,
                   selectedPsk := psk.map (·.val) })
            (by cases r'.selectedGroup <;> cases ks.map entryOf <;> rfl) ?_
          refine ensure_step rfl rfl (fun e => by question) fun _ => ?_
          question
          refine agrees_step (check_keys_spec o ks psk) (fun e => by question) fun _ _ _ => ?_
          question
          exact ⟨h.suite.trans hs, rfl, rfl⟩
        · rw [ite_of_pos (es.mpr hs), ite_of_neg (fun e => hver (ev.mp e))]
          simp only [hs, hver, ensure_ok, Bool.false_eq_true, ite_false, decide_false,
            Bool.and_false]
          question
          rfl
      · rw [ite_of_neg (fun e => hs (es.mp e))]
        simp only [hs, ite_false, ensure_ok, Bool.false_eq_true, decide_false, Bool.false_and]
        question
        rfl

/-! ## EncryptedExtensions -/

/-- The protocol an "application_layer_protocol_negotiation" extension selects. -/
def alpnOf (vs : List ExtensionValue) : Option ByteArray :=
  match Tls.Spec.findExtension 16 vs with
  | some (.alpn ps) => ps.head?
  | _ => none

/-- The one name of EncryptedExtensions' protocol list, as the client reads it. -/
theorem alpn_body {s : Slice Std.U8} {v : ExtensionValue}
    (h : Decoder.run (Tls.Spec.decodeExtensionData .encryptedExtensions 16) (bs s.val) = .ok v) :
    codec.Reader.vector (start s) 2#usize 2#usize 65535#usize ⦃ p => ∃ l r, p = (.Ok l, r) ∧
      codec.Reader.vector (start l) 1#usize 1#usize 255#usize ⦃ q => ∃ n r', q = (.Ok n, r') ∧
        v = .alpn [bs n.val] ⦄ ⦄ := by
  rw [data_alpn, decoder_run, show (⟨bs s.val, 0⟩ : Cursor) = cur (start s) from rfl] at h
  unfold Decoder.vectorOf at h
  apply WP.spec_mono (vector_reads (start s) 2#usize _ _ 2 65535 (start_wf s) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h1
  cases r1 with
  | Err e =>
    obtain ⟨de, hr1, _⟩ := h1
    rw [run_bind_err (run_bind_err hr1)] at h; simp at h
  | Ok l =>
    obtain ⟨b, hr1, hb, _⟩ := h1
    refine ⟨l, r2, rfl, ?_⟩
    rw [run_bind, run_bind_ok hr1, run_within, ← hb] at h
    cases hm : Decoder.run (Decoder.many (Decoder.vector 1 255)) (bs l.val) with
    | error e => rw [hm] at h; simp at h
    | ok ps =>
      rw [hm] at h
      simp only [ite_true] at h
      rw [run_bind, run_require] at h
      cases hp : decide (ps.length = 1) with
      | false => rw [hp] at h; simp at h
      | true =>
        rw [hp] at h
        simp only [ite_true, run_pure] at h
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          have hlen : ps.length = 1 := by simpa using hp
          rw [decoder_run, show (⟨bs l.val, 0⟩ : Cursor) = cur (start l) from rfl] at hm
          have hne : left (cur (start l)) ≠ 0 := by
            intro h0
            rw [many_nil _ _ h0] at hm
            simp only at hm
            split at hm
            · simp only [Except.ok.injEq] at hm; rw [← hm] at hlen; simp at hlen
            · simp at hm
          apply WP.spec_mono (vector_reads (start l) 1#usize _ _ 1 255 (start_wf l) rfl rfl rfl)
          rintro ⟨q1, q2⟩ h2
          cases q1 with
          | Err e =>
            obtain ⟨de, hr2, _⟩ := h2
            rw [many_err _ _ de hne hr2] at hm; simp at hm
          | Ok n =>
            obtain ⟨b2, hr2, hb2, hin2, hw2⟩ := h2
            obtain ⟨hbuf, hpos, hle, _, hfl, _⟩ := vector_pos hr2
            refine ⟨n, q2, rfl, ?_⟩
            rw [many_cons _ _ _ _ hr2 (by unfold left at hne ⊢; rw [hbuf]; omega)] at hm
            cases hm2 : StateT.run (Decoder.many (Decoder.vector 1 255)) (cur q2) with
            | error e => rw [hm2] at hm; simp at hm
            | ok p =>
              rw [hm2] at hm
              simp only at hm
              split at hm
              · simp only [Except.ok.injEq] at hm
                rw [← hm] at hlen ⊢
                have : p.1 = [] := by
                  cases hp1 : p.1 with
                  | nil => rfl
                  | cons y ys => rw [hp1] at hlen; simp at hlen
                rw [this, hb2]
              · simp at hm
        · simp at h

/-- The rest of `check_encrypted_extensions`: the protocol the server selected. -/
theorem alpn_tail {e : messages.Extensions} {vs : List ExtensionValue}
    (h : Holds .encryptedExtensions e vs)
    {K : Option (Slice Std.U8) →
      Result (core.result.Result (Option (Slice Std.U8)) error.Error)}
    (hnone : K none = ok (.Ok none))
    (hsome : ∀ s l r n r', codec.Reader.vector (start s) 2#usize 2#usize 65535#usize = ok (.Ok l, r) →
      codec.Reader.vector (start l) 1#usize 1#usize 255#usize = ok (.Ok n, r') →
      K (some s) = ok (.Ok (some n))) :
    Std.bind (messages.Extensions.find e messages.extension_type.ALPN) K ⦃ res =>
      Agrees (fun a _ => a.map (fun n => bs n.val) = alpnOf vs) res (.ok ()) ⦄ := by
  have hv : messages.extension_type.ALPN.val = 16 := by simp [messages.extension_type.ALPN]
  apply WP.spec_bind (find_value h messages.extension_type.ALPN)
  rw [hv]
  unfold alpnOf
  rintro o1 (⟨rfl, hf⟩ | ⟨s, v, rfl, hf, hrun⟩)
  · rw [hnone, hf, WP.spec_ok]; rfl
  · obtain ⟨_, h1, l, r, rfl, h2⟩ := ok_of_spec (alpn_body hrun)
    obtain ⟨_, h3, n, r', rfl, rfl⟩ := ok_of_spec h2
    rw [hsome s l r n r' h1 h3, hf, WP.spec_ok]; rfl

/-- `check_encrypted_extensions`: sections 4.3 and 4.3.10, and RFC 7301's selected protocol. -/
theorem check_encrypted_extensions_spec (o : checks.Offer) (psk : Option Std.U16)
    (e : messages.Extensions) (vs : List ExtensionValue) (h : Holds .encryptedExtensions e vs) :
    checks.check_encrypted_extensions o psk e ⦃ res =>
      Agrees (fun a _ => a.map (fun n => bs n.val) = alpnOf vs) res
        (Tls.Spec.checkEncryptedExtensions (offerOf o) (psk.map (·.val)) vs) ⦄ := by
  unfold checks.check_encrypted_extensions Tls.Spec.checkEncryptedExtensions
  rw [for_ensure]
  apply WP.spec_bind (all_offered_spec _ o.extensions e vs h false)
  rintro b rfl
  have hall : (vs.all fun e => (offerOf o).extensionTypes.contains e.type) =
      allOffered (nats o.extensions) false vs := by
    unfold allOffered; congr 1; funext e; simp [offerOf]
  rw [hall]
  cases allOffered (nats o.extensions) false vs with
  | false => simp only [ensure_ok, Bool.false_eq_true, ite_false]; question; rfl
  | true =>
    simp only [ensure_ok, ite_true]
    question
    have h42 : messages.extension_type.EARLY_DATA.val = 42 := by
      simp [messages.extension_type.EARLY_DATA]
    apply WP.spec_bind (find_value h messages.extension_type.EARLY_DATA)
    rw [h42]
    intro o1 ho1
    have hsome : core.option.Option.is_some o1 =
        vs.any (fun e => decide (e.type = Tls.Spec.ExtensionType.earlyData)) := by
      have hc : vs.any (fun e => decide (e.type = Tls.Spec.ExtensionType.earlyData)) =
          (Tls.Spec.findExtension 42 vs).isSome := by
        rw [Bool.eq_iff_iff]; unfold Tls.Spec.findExtension; simp [List.find?_isSome]; rfl
      rw [hc]
      rcases ho1 with ⟨rfl, hf⟩ | ⟨s, v, rfl, hf, _⟩ <;> rw [hf] <;> rfl
    simp only [hsome]
    cases vs.any (fun e => decide (e.type = Tls.Spec.ExtensionType.earlyData)) with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine spec_congr rfl (alpn_tail h rfl ?_)
      intro s l r n r' h1 h2
      simp only [new_eq, bind_ok, h1]; question; rw [h2]; question
    | true =>
      simp only [ite_true]
      have hp : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU16 psk
          (some 0#u16) = ok (decide (psk.map (·.val) = some 0)) := by
        cases psk with
        | none => rfl
        | some x =>
          simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Option.map_some,
            Option.some.injEq]
          show ok (decide (x = 0#u16)) = _
          congr 1
          rw [decide_eq_decide, eq16]; rfl
      rw [hp]
      simp only [bind_ok]
      cases decide (psk.map (·.val) = some 0) with
      | false => simp only [Bool.false_eq_true, ite_false]; question; rfl
      | true =>
        simp only [ite_true]
        question
        refine spec_congr rfl (alpn_tail h rfl ?_)
        intro s l r n r' h1 h2
        simp only [new_eq, bind_ok, h1]; question; rw [h2]; question

end TlsClient.ChecksP
