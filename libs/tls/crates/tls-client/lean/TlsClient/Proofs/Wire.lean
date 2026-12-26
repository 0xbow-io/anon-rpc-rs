import TlsClient.Proofs.Start
import TlsClient.Proofs.Handle
import Tls.Spec.Connection

/-!
# Records and messages in the connection's buffers (RFC 9846 sections 5.1 and 6)

How the driver cuts records from the server's octets and messages from the handshake stream, and
the alert it queues.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D : Type}

/-! ## Octets -/

theorem bs_get (l : List Std.U8) (i : Nat) (h : i < l.length) :
    (bs l)[i]!.toNat = l[i]!.val := by
  have hs : i < (bs l).size := by simpa using h
  rw [getElem!_pos (bs l) i hs, getElem!_pos l i h, ← w8_toNat]
  simp [bs, ByteArray.getElem_eq_getElem_data]

theorem is_message {l : List Std.U8} (h : Whole l) : Tls.Spec.IsMessage (bs l) := by
  have h4 := h.header
  refine ⟨by simpa using h4, ?_⟩
  rw [bs_get _ _ (by omega), bs_get _ _ (by omega), bs_get _ _ (by omega), bs_size]
  exact h.length

theorem record_octets (l : List Std.U8) (h : 5 ≤ l.length)
    (hl : (l[3]!).val * 256 + (l[4]!).val = l.length - 5) :
    Tls.Spec.encodeRecord (recordOf l).type (recordOf l).version (recordOf l).fragment = bs l := by
  unfold Tls.Spec.encodeRecord
  rw [header_octets l h hl, show (recordOf l).fragment = bs (l.drop 5) from rfl, ← bs_append,
    List.take_append_drop]

/-! ## Records -/

/-- The length of the record that starts with `rx`, once its header is there. -/
def recordLen (rx : List Std.U8) : Nat := 5 + (rx[3]!.val * 256 + rx[4]!.val)

/-- `rx` starts a record that isn't all there. -/
def Started (rx : List Std.U8) : Prop :=
  rx.length < 5 ∨ rx.length < recordLen rx ∧ recordLen rx ≤ 5 + (2 ^ 14 + 256)

theorem header_len : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]

theorem wanted_spec (rx : Slice Std.U8) (h : Started rx.val) :
    connection.wanted rx ⦃ n => 0 < n.val ∧ n.val ≤ 5 + (2 ^ 14 + 256) ∧
      (rx.val.length < 5 ∧ rx.val.length + n.val = 5 ∨
        5 ≤ rx.val.length ∧ rx.val.length + n.val = recordLen rx.val) ⦄ := by
  unfold connection.wanted
  have hlv : (Slice.len rx).val = rx.val.length := by rw [Slice.len_val]
  dsimp only
  by_cases hlt : Slice.len rx < record.HEADER_LEN
  · rw [ite_of_pos hlt]
    have hlt : (Slice.len rx).val < record.HEADER_LEN.val := hlt
    rw [header_len] at hlt
    step as ⟨n, hn⟩
    rw [header_len] at hn
    omega
  · rw [ite_of_neg hlt]
    have hlt : ¬ (Slice.len rx).val < record.HEADER_LEN.val := hlt
    rw [header_len] at hlt
    have h5 : 5 ≤ rx.length := by show 5 ≤ rx.val.length; omega
    rcases h with h | ⟨h1, h2⟩
    · omega
    step with header_read_spec rx h5 as ⟨hd, _, _, hl⟩
    simp only [lift, bind_ok]
    have hlv' : (core.convert.num.FromUsizeU16.from hd.len).val = hd.len.val := by simp
    step as ⟨i, hi⟩
    have hi : i.val = recordLen rx.val := by rw [hi, hlv', header_len, hl]; rfl
    step as ⟨n, hn⟩
    omega

theorem shorter_spec (a b : Std.Usize) :
    connection.shorter a b ⦃ n => n.val = min a.val b.val ⦄ := by
  unfold connection.shorter
  split
  · rename_i h; have h : a.val < b.val := h; simp; omega
  · rename_i h; have h : ¬ a.val < b.val := h; simp; omega

/-- `is_whole`: whether the record is all there, or `record_overflow` (section 5.2) once its
header is and the length is over `2^14 + 256`. -/
theorem is_whole_spec (rx : Slice Std.U8) :
    connection.is_whole rx ⦃ r => match r with
      | .Ok b => (b = true ↔ 5 ≤ rx.val.length ∧ rx.val.length = recordLen rx.val) ∧
          (5 ≤ rx.val.length → recordLen rx.val ≤ 5 + (2 ^ 14 + 256))
      | .Err e => 5 ≤ rx.val.length ∧ 5 + (2 ^ 14 + 256) < recordLen rx.val ∧
          errAlert e = some .recordOverflow ⦄ := by
  unfold connection.is_whole
  have hlv : (Slice.len rx).val = rx.val.length := by rw [Slice.len_val]
  dsimp only
  by_cases hlt : Slice.len rx < record.HEADER_LEN
  · rw [ite_of_pos hlt]
    have hlt : (Slice.len rx).val < record.HEADER_LEN.val := hlt
    rw [header_len] at hlt
    rw [WP.spec_ok]
    constructor
    · constructor
      · intro h; cases h
      · rintro ⟨hh, -⟩; omega
    · intro h; omega
  · rw [ite_of_neg hlt]
    have hlt : ¬ (Slice.len rx).val < record.HEADER_LEN.val := hlt
    rw [header_len] at hlt
    have h5 : 5 ≤ rx.length := by show 5 ≤ rx.val.length; omega
    step with header_read_spec rx h5 as ⟨hd, _, _, hl⟩
    simp only [lift, bind_ok]
    have hlv' : (core.convert.num.FromUsizeU16.from hd.len).val = hd.len.val := by simp
    step with max_ciphertext_spec as ⟨m, hm⟩
    by_cases hbig : core.convert.num.FromUsizeU16.from hd.len > m
    · rw [ite_of_pos hbig, WP.spec_ok]
      have hbig : m.val < (core.convert.num.FromUsizeU16.from hd.len).val := hbig
      refine ⟨h5, ?_, rfl⟩
      unfold recordLen; omega
    · rw [ite_of_neg hbig]
      have hbig : ¬ m.val < (core.convert.num.FromUsizeU16.from hd.len).val := hbig
      step as ⟨i, hi⟩
      · rw [header_len]; scalar_tac
      rw [header_len, hlv', hl] at hi
      constructor
      · rw [decide_eq_true_iff]
        constructor
        · intro h
          have := congrArg UScalar.val h
          exact ⟨h5, by unfold recordLen; omega⟩
        · rintro ⟨-, h⟩
          apply UScalar.val_eq_imp
          unfold recordLen at h; omega
      · intro _; unfold recordLen; omega

/-! ## Handshake messages -/

theorem max_message : messages.MAX_HANDSHAKE_MESSAGE.val = 65535 := by
  simp [messages.MAX_HANDSHAKE_MESSAGE]

theorem be24_val (a b c : Std.U8) (x y : Std.Usize) (hx : x.val = a.val <<< 16 % Usize.size)
    (hy : y.val = b.val <<< 8 % Usize.size) :
    ((x ||| y) ||| core.convert.num.FromUsizeU8.from c).val =
      a.val * 65536 + b.val * 256 + c.val := by
  have ha : a.val < 256 := a.hBounds
  have hb : b.val < 256 := b.hBounds
  have hc : c.val < 2 ^ 8 := c.hBounds
  have hm : 2 ^ 32 ≤ Usize.size := by simp [Usize.size, Usize.numBits]; scalar_tac
  have h1 : b.val <<< 8 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : a.val <<< 16 + b.val <<< 8 = (a.val * 256 + b.val) <<< 8 := by
    simp only [Nat.shiftLeft_eq]; omega
  rw [UScalar.val_or, UScalar.val_or, hx, hy, core.convert.num.FromUsizeU8.from_val_eq,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt h1, h2,
    ← Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_eq]
  omega

/-- Section 4: the 24-bit length at the front of `p` says more than the 65535 octets the client
takes in a handshake message. -/
def LongHeader (p : ByteArray) : Prop :=
  4 ≤ p.size ∧ 65535 < p[1]!.toNat * 65536 + p[2]!.toNat * 256 + p[3]!.toNat

/-- `message_len` finds section 4's message at the front of `hs`, or that it isn't all there. The
client's bound on a message is 64 KiB. -/
theorem message_len_spec (hs : Slice Std.U8) :
    connection.message_len hs ⦃ r => match r with
      | .Ok none => Tls.Spec.IsPartial (bs hs.val) ∧
          (4 ≤ hs.val.length → hs.val.length < 4 + 65535)
      | .Ok (some n) => 4 ≤ n.val ∧ n.val ≤ hs.val.length ∧ n.val ≤ 4 + 65535 ∧
          Whole (hs.val.take n.val)
      | .Err e => e = .Bound .UnexpectedMessage .HandshakeMessage ∧ LongHeader (bs hs.val) ⦄ := by
  unfold connection.message_len
  have hlv : (Slice.len hs).val = hs.val.length := by rw [Slice.len_val]
  have h4' : (4#usize : Std.Usize).val = 4 := by simp
  dsimp only
  by_cases hlt : Slice.len hs < 4#usize
  · rw [ite_of_pos hlt, WP.spec_ok]
    have hlt : (Slice.len hs).val < (4#usize : Std.Usize).val := hlt
    rw [hlv, h4'] at hlt
    exact ⟨Or.inl (by rw [bs_size]; exact hlt), fun h => by omega⟩
  rw [ite_of_neg hlt]
  have hlt : ¬ (Slice.len hs).val < (4#usize : Std.Usize).val := hlt
  rw [hlv, h4'] at hlt
  have h4 : 4 ≤ hs.val.length := by omega
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  step as ⟨i3, hi3⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨i8, hi8⟩
  have hb := be24_val i1 i4 i8 i3 i6 (by rw [hi3]; simp) (by rw [hi6]; simp)
  generalize ((i3 ||| i6) ||| core.convert.num.FromUsizeU8.from i8) = body at hb ⊢
  have hb : body.val = hs.val[1]!.val * 65536 + hs.val[2]!.val * 256 + hs.val[3]!.val := by
    rw [hb, getElem!_pos hs.val 1 (by omega), getElem!_pos hs.val 2 (by omega),
      getElem!_pos hs.val 3 (by omega), ← hi1, ← hi4, ← hi8]
  by_cases hbig : body > messages.MAX_HANDSHAKE_MESSAGE
  · rw [ite_of_pos hbig, WP.spec_ok]
    have hbig : messages.MAX_HANDSHAKE_MESSAGE.val < body.val := hbig
    rw [max_message] at hbig
    refine ⟨rfl, by rw [bs_size]; exact h4, ?_⟩
    rw [bs_get _ _ (by omega), bs_get _ _ (by omega), bs_get _ _ (by omega)]
    omega
  rw [ite_of_neg hbig]
  have hbig : ¬ messages.MAX_HANDSHAKE_MESSAGE.val < body.val := hbig
  rw [max_message] at hbig
  step as ⟨n, hn⟩
  by_cases hshort : Slice.len hs < n
  · rw [ite_of_pos hshort, WP.spec_ok]
    have hshort : (Slice.len hs).val < n.val := hshort
    rw [hlv] at hshort
    refine ⟨Or.inr ?_, fun _ => by omega⟩
    rw [bs_get _ _ (by omega), bs_get _ _ (by omega), bs_get _ _ (by omega), bs_size]
    omega
  · rw [ite_of_neg hshort, WP.spec_ok]
    have hshort : ¬ (Slice.len hs).val < n.val := hshort
    rw [hlv] at hshort
    refine ⟨by omega, by omega, by omega, ⟨by simp; omega, ?_⟩⟩
    have g : ∀ i, i < 4 → (hs.val.take n.val)[i]! = hs.val[i]! := fun i hi => by
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_take]
    rw [g 1 (by omega), g 2 (by omega), g 3 (by omega), List.length_take]
    omega

/-! ## Alerts -/

/-- The connection writes under the keys of the client in session `s`, and `ws` is the sequence
number of its next record. -/
def WriteRep (inst : provider.Provider P H K E D) (s : Tls.Spec.Session) (ws : Nat)
    (io : connection.Io P H K E D) : Prop :=
  match s.clientSecret with
  | none => io.write = none
  | some (suite, secret) => ∃ p, io.write = some p ∧ DirRep inst suite secret ws p

/-- The output gained the alert `a` under the keys of session `s`, whole or not at all: not when
the buffer has no room for it or the AEAD gives no ciphertext. -/
def Alerted (s : Tls.Spec.Session) (ws : Nat) (a : Tls.Spec.AlertDescription)
    (before after : ByteArray) : Prop :=
  (∃ r, Tls.Spec.alertRecord s ws a = some r ∧ after = before ++ r) ∨
    (after = before ∧ (outCap < before.size + 24 ∨ Tls.Spec.alertRecord s ws a = none))

def alertLevel : error.AlertDescription → Std.U8
  | .CloseNotify | .UserCanceled => 1#u8
  | _ => 2#u8

theorem alert_code (a : error.AlertDescription) (d : Tls.Spec.AlertDescription)
    (h : specAlert a = some d) : ∃ c, error.AlertDescription.code a = ok c ∧
      bs [alertLevel a, c] = Tls.Spec.encodeAlert d := by
  cases a <;> simp only [specAlert, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    (simp only [error.AlertDescription.code, Result.ok.injEq, exists_eq_left'] ; decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `send_alert` queues section 6's two octets: the level and the description. -/
theorem send_alert_eq (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (a : error.AlertDescription) (d : Tls.Spec.AlertDescription) (h : specAlert a = some d) :
    ∃ o : Slice Std.U8, connection.Io.send_alert inst io a =
      (if core.option.Option.is_some io.write = true then do
        let (_, io1) ← connection.Io.seal inst io .Alert o
        ok io1
      else do
        let (_, io1) ← connection.Io.plaintext_record inst io .Alert messages.TLS12 o
        ok io1) ∧ o.val.length = 2 ∧ bs o.val = Tls.Spec.encodeAlert d := by
  obtain ⟨c, hc, hb⟩ := alert_code a d h
  refine ⟨Array.to_slice (Array.make 2#usize [alertLevel a, c]), ?_,
    by simp [Array.to_slice, Array.make], by simpa [Array.to_slice, Array.make] using hb⟩
  have hl : connection.Io.send_alert inst io a = (do
      let i ← error.AlertDescription.code a
      if core.option.Option.is_some io.write = true then do
        let (_, io1) ← connection.Io.seal inst io .Alert
          (Array.to_slice (Array.make 2#usize [alertLevel a, i]))
        ok io1
      else do
        let (_, io1) ← connection.Io.plaintext_record inst io .Alert messages.TLS12
          (Array.to_slice (Array.make 2#usize [alertLevel a, i]))
        ok io1) := by
    unfold connection.Io.send_alert
    cases a <;> simp only [bind_ok, lift, alertLevel]
  rw [hl, hc, bind_ok]

theorem send_alert_spec {inst : provider.Provider P H K E D} {s : Tls.Spec.Session} {ws : Nat}
    {io : connection.Io P H K E D} (hw : WriteRep inst s ws io)
    (hcap : io.out.val.length ≤ outCap) (hseq : ws ≤ Tls.Spec.maxSequenceNumber)
    (a : error.AlertDescription) (d : Tls.Spec.AlertDescription) (ha : specAlert a = some d) :
    connection.Io.send_alert inst io a ⦃ io' => io'.out.val.length ≤ outCap ∧
      Alerted s ws d (bs io.out.val) (bs io'.out.val) ⦄ := by
  obtain ⟨o, he, hl, h3⟩ := send_alert_eq inst io a d ha
  rw [he]
  unfold WriteRep at hw
  unfold Alerted Tls.Spec.alertRecord
  cases hc : s.clientSecret with
  | none =>
    rw [hc] at hw
    have hw : io.write = none := hw
    rw [hw]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    step with plaintext_record_spec inst io hcap .Alert messages.TLS12 o (by omega)
      as ⟨r, io', q1, q2, q3, q4, q5⟩
    refine ⟨q1, ?_⟩
    cases r with
    | Ok u =>
      have q5 : bs io'.out.val = _ := q5
      rw [h3] at q5
      refine Or.inl ⟨_, rfl, ?_⟩
      rw [q5]
      simp [specCT, Tls.Spec.legacyRecordVersion, messages.TLS12]
    | Err e =>
      obtain ⟨-, rfl, hfull⟩ := q5
      refine Or.inr ⟨rfl, Or.inl ?_⟩
      rw [bs_size]; omega
  | some sc =>
    obtain ⟨suite, secret⟩ := sc
    rw [hc] at hw
    obtain ⟨w, hwr, k, hk, hiv, hp⟩ := hw
    rw [hwr]
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
    step with seal_io_spec io hcap hwr hp hiv hseq .Alert
      o (by omega) as ⟨r, io', q1, q2, q3, q4⟩
    refine ⟨q1, ?_⟩
    simp only [hk, Option.bind_eq_bind, Option.bind_some]
    cases r with
    | Ok u =>
      obtain ⟨r, hr, hout, -⟩ := q4
      rw [h3] at hr
      exact Or.inl ⟨r, hr, hout⟩
    | Err e =>
      obtain ⟨hout, -, hq⟩ := q4
      rw [h3] at hq
      refine Or.inr ⟨by rw [show io'.out = io.out from hout], ?_⟩
      rcases hq with ⟨-, -, hq⟩ | ⟨-, hq⟩
      · exact Or.inl (by rw [bs_size]; omega)
      · exact Or.inr hq

/-- `send_alert` after one of the client's own errors, whatever the write key. -/
theorem send_alert_any {inst : provider.Provider P H K E D} {io : connection.Io P H K E D}
    (hk : Keyed inst io) (hcap : io.out.val.length ≤ outCap) (a : error.AlertDescription)
    (d : Tls.Spec.AlertDescription) (ha : specAlert a = some d) :
    connection.Io.send_alert inst io a ⦃ io' => io'.out.val.length ≤ outCap ∧
      io.out.val.length ≤ io'.out.val.length ⦄ := by
  obtain ⟨o, he, hl, h3⟩ := send_alert_eq inst io a d ha
  rw [he]
  cases hw : io.write with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    step with plaintext_record_spec inst io hcap .Alert messages.TLS12 o (by omega)
      as ⟨r, io', q1, q2, q3, q4, q5⟩
    refine ⟨q1, ?_⟩
    cases r with
    | Ok u =>
      have q5 := congrArg ByteArray.size (show bs io'.out.val = _ from q5)
      rw [ByteArray.size_append, bs_size, bs_size] at q5; omega
    | Err e =>
      obtain ⟨-, rfl, -⟩ := q5; exact Nat.le_refl _
  | some w =>
    obtain ⟨s, key, iv, seq, hiv, hp⟩ := hk w hw
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
    step with seal_io_any io hcap hw hp hiv .Alert o (by omega) as ⟨r, io', q1, q2, q3, q4⟩
    refine ⟨q1, ?_⟩
    cases r with
    | Ok u =>
      obtain ⟨r, -, hout, -⟩ := q4
      have q5 := congrArg ByteArray.size hout
      rw [ByteArray.size_append, bs_size, bs_size] at q5; omega
    | Err e =>
      obtain ⟨hout, -⟩ := q4
      rw [show io'.out = io.out from hout]

end TlsClient.SessionP
