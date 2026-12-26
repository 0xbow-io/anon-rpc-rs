import TlsClient.Proofs.Agree
import TlsClient.Proofs.Messages
import TlsClient.Proofs.Certificates
import TlsClient.Proofs.Checks
import TlsClient.Proofs.Encode
import Tls.Spec.Client

/-!
# What the client's states hold

The Rust handshake states against `Tls.Spec.Session`, and the pieces every transition uses: a
whole message's decoding, the transcript, and the refusals.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.SuiteP TlsClient.ScheduleP
  TlsClient.ProtectP TlsClient.AgreeP

/-! ## A whole handshake message -/

/-- `msg` is one handshake message: its four-octet header and the body whose length that says
(section 4). The connection passes nothing else on. -/
structure Whole (msg : List Std.U8) : Prop where
  header : 4 ≤ msg.length
  length : msg[1]!.val * 65536 + msg[2]!.val * 256 + msg[3]!.val = msg.length - 4

/-- The 24-bit length field bounds a message. -/
theorem Whole.short {msg : List Std.U8} (h : Whole msg) : msg.length ≤ 2 ^ 32 := by
  have := h.length
  have byte : ∀ b : Std.U8, b.val < 256 := fun b => by scalar_tac
  have h1 := byte msg[1]!
  have h2 := byte msg[2]!
  have h3 := byte msg[3]!
  omega

theorem take_at (p m q : List Std.U8) :
    StateT.run (Tls.Spec.Decoder.take m.length) ⟨bs (p ++ m ++ q), p.length⟩ =
      .ok (bs m, ⟨bs (p ++ m ++ q), p.length + m.length⟩) := by
  rw [take_run]
  simp only [bs_size, List.length_append]
  rw [ite_of_pos (by omega), ← bs_slice, slice_mid p m q _ _ rfl rfl]

theorem uint_at (p m q : List Std.U8) (h : m.length ≤ 4) :
    StateT.run (Tls.Spec.Decoder.uint m.length) ⟨bs (p ++ m ++ q), p.length⟩ =
      .ok (beNat m, ⟨bs (p ++ m ++ q), p.length + m.length⟩) := by
  rw [uint_run, take_at]
  simp only [bytesToNat_bs m h]

/-- A whole message decodes as its body, when its type is the expected one. -/
theorem decode_whole {α : Type} (t : Nat) (d : Tls.Spec.Decoder α) (msg : List Std.U8)
    (h : Whole msg) (ht : (bs msg)[0]!.toNat = t) :
    Tls.Spec.decodeMessage t d (bs msg) = Tls.Spec.Decoder.run d (bs (msg.drop 4)) := by
  obtain ⟨h4, hl⟩ := h
  obtain ⟨a, b, c, e, rest, rfl⟩ : ∃ a b c e rest, msg = a :: b :: c :: e :: rest := by
    cases msg with
    | nil => simp at h4
    | cons a m => cases m with
      | nil => simp at h4
      | cons b m => cases m with
        | nil => simp at h4
        | cons c m => cases m with
          | nil => simp at h4
          | cons e m => exact ⟨a, b, c, e, m, rfl⟩
  have hl : b.val * 65536 + c.val * 256 + e.val = rest.length := by simpa using hl
  have ht : a.val = t := by rw [← ht]; exact (w8_toNat a).symm
  have h1 := uint_at [] [a] (b :: c :: e :: rest) (by simp)
  have h2 := uint_at [a] [b, c, e] rest (by simp)
  have h3 := take_at [a, b, c, e] rest []
  simp only [List.nil_append, List.append_nil, List.cons_append, List.length_cons, List.length_nil,
    Nat.zero_add] at h1 h2 h3
  have hb : beNat [b, c, e] = rest.length := by
    rw [← hl]; simp only [beNat, List.foldl_cons, List.foldl_nil]; omega
  have ha : beNat [a] = t := by rw [← ht]; simp [beNat]
  rw [hb] at h2
  rw [ha] at h1
  have hh : StateT.run Tls.Spec.decodeHandshake ⟨bs (a :: b :: c :: e :: rest), 0⟩ =
      .ok (⟨t, bs rest⟩, ⟨bs (a :: b :: c :: e :: rest), 4 + rest.length⟩) := by
    unfold Tls.Spec.decodeHandshake
    rw [run_bind_ok (show StateT.run Tls.Spec.Decoder.u8 _ = _ from h1),
      run_bind_ok (show StateT.run Tls.Spec.Decoder.u24 _ = _ from h2), run_bind_ok h3]
    rfl
  unfold Tls.Spec.decodeMessage
  rw [decoder_run, run_bind_ok hh]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [run_bind_ok (a := ()) (c' := ⟨bs (a :: b :: c :: e :: rest), 4 + rest.length⟩)
    (by simp [Tls.Spec.Decoder.require]; rfl)]
  unfold Tls.Spec.Decoder.within
  cases Tls.Spec.Decoder.run d (bs rest) with
  | ok x =>
    show (if 4 + rest.length = (bs (a :: b :: c :: e :: rest)).size then _ else _) = _
    rw [ite_of_pos (by simp; omega)]
  | error e => rfl

/-! ## Refusals -/

/-- `e` is the specification's refusal, with its alert. -/
def Refused {α : Type} (x : Except Tls.Spec.AlertDescription α) (e : error.Error) : Prop :=
  ∃ a, x = .error a ∧ errAlert e = some a

/-- The client's own refusals, which the specification does not have: more than 32 extensions in
a message or 17 certificates, a provider failure, no room left in the output buffer, a
configuration whose ClientHello does not encode, a closed write side, and a write key due for an
update after the client's last KeyUpdate (sections 4.7.3 and 5.5). -/
def LocalErr (e : error.Error) : Prop :=
  ChainBound e ∨ e = .Provider ∨ e = .BufferFull ∨ e = .Config ∨ e = .Closed ∨
    e = .Bound .InternalError .KeyUpdates

/-- A transition's result: the next state, related to the specification's, or a refusal. -/
def StepsW {α β : Type} (W : error.Error → Prop) (rel : α → β → Prop)
    (x : Except Tls.Spec.AlertDescription β) : core.result.Result α error.Error → Prop
  | .Ok a => ∃ b, x = .ok b ∧ rel a b
  | .Err e => Refused x e ∨ W e

/-- `StepsW` whose own refusals are `LocalErr`. -/
abbrev Steps {α β : Type} (rel : α → β → Prop) (x : Except Tls.Spec.AlertDescription β) :
    core.result.Result α error.Error → Prop :=
  StepsW LocalErr rel x

/-- A transition of the connection: `Steps`, where the specification's refusals leave the
connection `io` as it was, so the alert goes out under the keys of the state that refused. The
client's own leave one that satisfies `J`. -/
def StepsIoW {α β ι : Type} (W : error.Error → ι → Prop) (rel : α → β → Prop)
    (x : Except Tls.Spec.AlertDescription β) (io : ι)
    (r : core.result.Result α error.Error × ι) : Prop :=
  match r.1 with
  | .Ok a => ∃ b, x = .ok b ∧ rel a b
  | .Err e => (Refused x e ∧ r.2 = io) ∨ W e r.2

/-- `StepsIoW` whose own refusals are `LocalErr` and leave a connection that satisfies `J`. -/
abbrev StepsIo {α β ι : Type} (rel : α → β → Prop) (x : Except Tls.Spec.AlertDescription β) (io : ι)
    (J : ι → Prop) (r : core.result.Result α error.Error × ι) : Prop :=
  StepsIoW (fun e i => LocalErr e ∧ J i) rel x io r

theorem StepsW.same {α β ι : Type} {W : error.Error → Prop} {rel : α → β → Prop}
    {x : Except Tls.Spec.AlertDescription β}
    {r : core.result.Result α error.Error} (h : StepsW W rel x r) (io : ι)
    {J : ι → Prop} (hJ : J io) : StepsIoW (fun e i => W e ∧ J i) rel x io (r, io) := by
  cases r with
  | Ok a => exact h
  | Err e => exact Or.imp (⟨·, rfl⟩) (⟨·, hJ⟩) h

theorem Steps.same {α β ι : Type} {rel : α → β → Prop} {x : Except Tls.Spec.AlertDescription β}
    {r : core.result.Result α error.Error} (h : Steps rel x r) (io : ι)
    {J : ι → Prop} (hJ : J io) : StepsIo rel x io J (r, io) := by
  cases r with
  | Ok a => exact h
  | Err e => exact h.imp (⟨·, rfl⟩) (⟨·, hJ⟩)

theorem StepsW.imp {α β : Type} {W W' : error.Error → Prop} {rel : α → β → Prop}
    {x : Except Tls.Spec.AlertDescription β} {r : core.result.Result α error.Error}
    (h : StepsW W rel x r) (hw : ∀ e, W e → W' e) : StepsW W' rel x r := by
  cases r with
  | Ok a => exact h
  | Err e => exact Or.imp id (hw e) h

theorem StepsIoW.imp {α β ι : Type} {W W' : error.Error → ι → Prop} {rel : α → β → Prop}
    {x : Except Tls.Spec.AlertDescription β} {io : ι}
    {r : core.result.Result α error.Error × ι}
    (h : StepsIoW W rel x io r) (hw : ∀ e i, W e i → W' e i) : StepsIoW W' rel x io r := by
  obtain ⟨r, i⟩ := r
  cases r with
  | Ok a => exact h
  | Err e => exact Or.imp id (hw e i) h

/-- A decoder's refusal is the composed step's. -/
theorem steps_decode {α β : Type} {L : error.Error → Prop} {Q : error.Error → β → Prop}
    {rel : α → β → Prop} {x : Except Tls.Spec.DecodeError β} {e : error.Error}
    {δ ε : Type} {r : δ → ε → Prop} (f : β → Except Tls.Spec.AlertDescription ε)
    (h : SameX L Q rel x (.Err e)) (hL : ∀ e, L e → LocalErr e) :
    Steps r ((Tls.Spec.decoded x).bind f) (.Err e) := by
  rcases h with ⟨de, hx, ha⟩ | ⟨hl, _⟩
  · left; refine ⟨de.alert, ?_, ha⟩; rw [hx]; rfl
  · right; exact hL e hl

/-- A decoder's refusal is the composed step's, the client's own with the condition of its
decoder. -/
theorem steps_decodeW {α β : Type} {L : error.Error → Prop} {Q : error.Error → β → Prop}
    {W : error.Error → Prop}
    {rel : α → β → Prop} {x : Except Tls.Spec.DecodeError β} {e : error.Error}
    {δ ε : Type} {r : δ → ε → Prop} (f : β → Except Tls.Spec.AlertDescription ε)
    (h : SameX L Q rel x (.Err e)) (hL : L e → (∀ b, x = .ok b → Q e b) → W e) :
    StepsW W r ((Tls.Spec.decoded x).bind f) (.Err e) := by
  rcases h with ⟨de, hx, ha⟩ | ⟨hl, hq⟩
  · left; refine ⟨de.alert, ?_, ha⟩; rw [hx]; rfl
  · right; exact hL hl hq

theorem ok_bind' {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a).bind f = f a := rfl

theorem decoded_ok {α β : Type} (v : α) (f : α → Except Tls.Spec.AlertDescription β) :
    (Tls.Spec.decoded (.ok v)).bind f = f v := rfl

theorem ensure_true {β : Type} {b : Bool} (h : b = true) (a : Tls.Spec.AlertDescription)
    (f : Unit → Except Tls.Spec.AlertDescription β) : (Tls.Spec.ensure b a).bind f = f () := by
  subst h; rfl

/-- A failed requirement refuses with its alert. -/
theorem steps_ensure {α β : Type} {W : error.Error → Prop} {r : α → β → Prop} {b : Bool}
    (h : b = false) {a : Tls.Spec.AlertDescription} {e : error.Error} (he : errAlert e = some a)
    (f : Unit → Except Tls.Spec.AlertDescription β) :
    StepsW W r ((Tls.Spec.ensure b a).bind f) (.Err e) := by
  subst h; exact Or.inl ⟨a, rfl, he⟩

/-! ## The transcript -/

theorem concatAll_append (a b : List ByteArray) :
    Tls.Spec.concatAll (a ++ b) = Tls.Spec.concatAll a ++ Tls.Spec.concatAll b := by
  induction a with
  | nil => simp [Tls.Spec.concatAll]
  | cons x a ih =>
    rw [List.cons_append, EncodeP.concatAll_cons, EncodeP.concatAll_cons, ih,
      ByteArray.append_assoc]

/-- Section 4.1's substitution looks at the first two messages only. -/
theorem transcript_snoc (H : Sha2.Spec.HashFunction) (ms : List ByteArray) (m : ByteArray)
    (h : 2 ≤ ms.length ∨ (ms.length = 1 ∧ Tls.Spec.isHelloRetryRequest m = false)) :
    Tls.Spec.transcriptMessages H (ms ++ [m]) = Tls.Spec.transcriptMessages H ms ++ [m] := by
  match ms, h with
  | [], h => simp at h
  | [a], h =>
    have hm : Tls.Spec.isHelloRetryRequest m = false := by simpa using h
    simp [Tls.Spec.transcriptMessages, hm]
  | a :: b :: r, _ =>
    simp only [List.cons_append, Tls.Spec.transcriptMessages]
    split <;> rfl

/-- The running transcript has absorbed section 4.1's messages, none longer than a 24-bit length
field allows. -/
structure TransRep {H : Type} (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (t : transcript.Transcript H) (Hs : Sha2.Spec.HashFunction) (ms : List ByteArray) : Prop where
  alg : specHash t.alg = Hs
  abs : ∃ m, Abs t.alg m t.hash ∧ m.length ≤ 2 ^ 32 * ms.length ∧ bs m = Tls.Spec.concatAll (Tls.Spec.transcriptMessages Hs ms)

theorem update_spec {P H K E D : Type} {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HashLaw inst p Abs)
    {t : transcript.Transcript H} {Hs : Sha2.Spec.HashFunction} {ms : List ByteArray}
    (h : TransRep Abs t Hs ms) (msg : Slice Std.U8)
    (hm : 2 ≤ ms.length ∨ (ms.length = 1 ∧ Tls.Spec.isHelloRetryRequest (bs msg.val) = false))
    (hs : msg.val.length ≤ 2 ^ 32) (hf : ms.length ≤ 16) :
    transcript.Transcript.update inst.TranscriptHashInst t msg ⦃ t' =>
      t'.alg = t.alg ∧ TransRep Abs t' Hs (ms ++ [bs msg.val]) ⦄ := by
  obtain ⟨ha, m, hab, hml, hmb⟩ := h
  unfold transcript.Transcript.update
  step with law.update t.alg m t.hash msg hab (by simp only [Slice.length]; omega) as ⟨h', hh⟩
  refine ⟨ha, m ++ msg.val, hh, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  rw [bs_append, hmb, transcript_snoc _ _ _ hm, concatAll_append]
  simp [Tls.Spec.concatAll]

/-- `Transcript::current` is section 4.1's `Transcript-Hash`. -/
theorem current_spec {P H K E D : Type} {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HashLaw inst p Abs)
    {t : transcript.Transcript H} {Hs : Sha2.Spec.HashFunction} {ms : List ByteArray}
    (h : TransRep Abs t Hs ms) :
    transcript.Transcript.current inst.TranscriptHashInst t ⦃ d => d.len.val = Hs.L ∧
      d.len.val ≤ 48 ∧ bs (d.bytes.val.take d.len.val) = Tls.Spec.transcriptHash Hs ms ⦄ := by
  obtain ⟨ha, m, hab, hml, hmb⟩ := h
  unfold transcript.Transcript.current
  step with law.current t.alg m t.hash _ hab as ⟨n, b, hn, hb⟩
  step with len_spec as ⟨i, hi⟩
  rw [(massert_ok _).mpr (show n = i from by apply UScalar.val_eq_imp; rw [hi, hn])]
  simp only [bind_ok, WP.spec_ok]
  rw [ha] at hn hb
  refine ⟨hn, ?_, ?_⟩
  · rw [hn, ← ha]; exact (specHash_L t.alg).1
  · rw [hn, hb, hmb]; rfl

theorem digest_bytes {d : transcript.Digest} (h : d.len.val ≤ 48) :
    transcript.Digest.as_bytes d ⦃ s => s.length = d.len.val ∧
      s.val = d.bytes.val.take d.len.val ⦄ := by
  unfold transcript.Digest.as_bytes
  step as ⟨s, hs, hl⟩
  refine ⟨hl, ?_⟩
  rw [hs]; simp [List.slice, Array.to_slice]

end TlsClient.SessionP
