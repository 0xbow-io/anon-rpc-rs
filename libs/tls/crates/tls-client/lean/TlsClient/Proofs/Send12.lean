import TlsClient.Proofs.Ccs12
import TlsClient.Proofs.Flight12
import TlsClient.Proofs.Io

/-!
# What the TLS 1.2 client queues (RFC 5246 sections 6.2 and 7.1)

`Connection12::plaintext_record` appends section 6.2.1's `TLSPlaintext`, and `Connection12::seal`
section 6.2.3.3's `GenericAEADCipher` record under the write key; a refusal queues nothing.
`send_flight` queues the client's flight, its ChangeCipherSpec and its Finished under the
client's keys, then holds the server's keys for the server's ChangeCipherSpec.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Send12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP
open Tls.Spec.Tls12 (RecordAead)

variable {P H K E D : Type}

theorem out_capacity12_spec : tls12.connection.OUT_CAPACITY ⦃ n => n.val = outCap ⦄ := by
  unfold tls12.connection.OUT_CAPACITY record.MAX_RECORD
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  step with max_ciphertext_spec as ⟨m, hm⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, hm, h5]; rfl

theorem room12_spec (inst : provider.Provider P H K E D)
    (c : tls12.connection.Connection12 P H K E D) (h : c.out.val.length ≤ outCap) :
    tls12.connection.Connection12.room inst c ⦃ n => n.val = outCap - c.out.val.length ⦄ := by
  unfold tls12.connection.Connection12.room
  step with out_capacity12_spec as ⟨m, hm⟩
  have := m.hBounds
  rw [← hm, show c.out.val.length = (alloc.vec.Vec.len c.out).val by simp]
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat] at this ⊢
  exact Nat.mod_eq_of_lt (by omega)

/-- A plaintext record: section 6.2.1's `TLSPlaintext` with version 3,3, appended whole, or
nothing. -/
theorem plaintext_record12_spec (inst : provider.Provider P H K E D)
    (c : tls12.connection.Connection12 P H K E D) (h : c.out.val.length ≤ outCap)
    (t : record.ContentType) (frag : Slice Std.U8) (hf : frag.val.length ≤ 2 ^ 14) :
    tls12.connection.Connection12.plaintext_record inst c t frag ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2 = { c with out := x.2.out } ∧ match x.1 with
      | .Ok _ => bs x.2.out.val = bs c.out.val ++
          Tls.Spec.encodeRecord (specCT t).code 0x0303 (bs frag.val)
      | .Err e => e = .BufferFull ∧ x.2 = c ∧ outCap < c.out.val.length + frag.val.length + 5 ⦄ := by
  unfold tls12.connection.Connection12.plaintext_record
  step with max_plaintext_spec as ⟨m, hm⟩
  rw [(massert_ok _).mpr (show Slice.len frag ≤ m from by
    show (Slice.len frag).val ≤ m.val
    rw [Slice.len_val, hm]; exact hf)]
  simp only [bind_ok]
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  step with room12_spec inst c h as ⟨room, hroom⟩
  step as ⟨i5, hi5⟩
  have hi5 : i5.val = 5 + frag.val.length := by rw [hi5, h5, Slice.len_val]
  by_cases hlt : room < i5
  · rw [ite_of_pos hlt]
    simp only [WP.spec_ok]
    have hlt' : room.val < i5.val := hlt
    exact ⟨h, trivial, trivial, trivial, by omega⟩
  · rw [ite_of_neg hlt]
    have hlt : ¬ room.val < i5.val := hlt
    step with try_from_u16_spec (Slice.len frag) as ⟨r, hr⟩
    obtain ⟨len, rfl, hlen, _⟩ | ⟨e, rfl, he⟩ := hr
    swap
    · exfalso; rw [Slice.len_val] at he; simp only [Slice.length] at he; omega
    rw [Slice.len_val] at hlen
    have hlen : len.val = frag.val.length := hlen
    simp only
    step with RecordP.code_spec as ⟨i6, hi6⟩
    step with header_bytes_spec { content_type := i6, version := messages.TLS12, len }
      (bs frag.val) (by simp [hlen]) as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step with extend_u8 c.out (Array.to_slice a)
      (by simp [Array.to_slice]; omega) as ⟨v, hv⟩
    step with extend_u8 v frag (by rw [hv]; simp [Array.to_slice]; omega) as ⟨v1, hv1⟩
    refine ⟨by rw [hv1, hv]; simp [Array.to_slice]; omega, ?_⟩
    rw [hv1, hv, bs_append, bs_append, ByteArray.append_assoc]
    congr 1
    rw [← hi6]
    have hv : (messages.TLS12).val = 771 := by simp [messages.TLS12]
    simpa [Array.to_slice, hv] using ha

theorem overhead12_spec {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) :
    tls12.record.Protection12.overhead I p ⦃ n => n.val = a.recordIvLength + 16 ⦄ := by
  unfold tls12.record.Protection12.overhead
  have hex8 : a.recordIvLength ≤ 8 := by rcases record_iv a with e | e <;> omega
  have hT : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  step with explicit_len_spec h as ⟨e, he⟩
  step as ⟨n, hn⟩
  rw [hn, he, hT]

/-- `seal12_spec`, with the error of an exhausted sequence number: `Bound InternalError Sequence`
(RFC 5246 section 6.1). -/
theorem seal12_seq_spec {inst : provider.Provider P H K E D} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D) {w : tls12.record.Protection12 K}
    (h : c.out.val.length ≤ outCap) (hwr : c.write = some w)
    (hp : ProtRep12 inst.RecordKeyInst a key iv base seq w)
    (t : record.ContentType) (content : Slice Std.U8) (hc : content.val.length ≤ 2 ^ 14) :
    tls12.connection.Connection12.seal inst c t content ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2 = { c with out := x.2.out, write := x.2.write } ∧
      match x.1 with
      | .Ok _ => ∃ r, Tls.Spec.Tls12.protectRecord12 a key iv seq
            (Tls.Spec.Tls12.explicitNonce base seq) (specCT t) (bs content.val) = some r ∧
          bs x.2.out.val = bs c.out.val ++ r ∧
          ∃ w', x.2.write = some w' ∧ ProtRep12 inst.RecordKeyInst a key iv base (seq + 1) w'
      | .Err e => x.2.out = c.out ∧
          (∃ w' seq', x.2.write = some w' ∧ ProtRep12 inst.RecordKeyInst a key iv base seq' w') ∧
          ((e = .BufferFull ∧ x.2 = c ∧
              outCap < c.out.val.length + 5 + a.recordIvLength + content.val.length + 16) ∨
            (Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq)
                (specCT t) (bs content.val) = none ∧
              ((Tls.Spec.Tls12.maxSequenceNumber12 < seq ∧ e = .Bound .InternalError .Sequence) ∨
                e = .Provider))) ⦄ := by
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have hex8 : a.recordIvLength ≤ 8 := by rcases record_iv a with e | e <;> omega
  have hu : outCap ≤ Usize.max := by unfold outCap; scalar_tac
  unfold tls12.connection.Connection12.seal
  rw [hdit, bind_ok]
  simp only [massert, if_true, bind_ok]
  rw [hwr]
  simp only
  step with overhead12_spec hp as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨total, htotal⟩
  have htotal : total.val = 5 + a.recordIvLength + 16 + content.val.length := by
    rw [htotal, hi1, hi, h5, Slice.len_val]; simp only [Slice.length]; omega
  step with out_capacity12_spec as ⟨m, hm⟩
  simp only [lift, bind_ok]
  have hsat : (core.num.Usize.saturating_sub m (alloc.vec.Vec.len c.out)).val =
      outCap - c.out.val.length := by
    have := m.hBounds
    rw [← hm, show c.out.val.length = (alloc.vec.Vec.len c.out).val by simp]
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat] at this ⊢
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : core.num.Usize.saturating_sub m (alloc.vec.Vec.len c.out) < total
  · rw [ite_of_pos hlt]
    simp only [WP.spec_ok]
    have hlt' : (core.num.Usize.saturating_sub m (alloc.vec.Vec.len c.out)).val < total.val := hlt
    refine ⟨h, trivial, trivial, ⟨w, seq, hwr, hp⟩, Or.inl ⟨trivial, trivial, by omega⟩⟩
  rw [ite_of_neg hlt]
  have hlt : ¬ (core.num.Usize.saturating_sub m (alloc.vec.Vec.len c.out)).val < total.val := hlt
  have hat : (alloc.vec.Vec.len c.out).val = c.out.val.length := by simp
  step with explicit_len_spec hp as ⟨ex, hex⟩
  simp only [alloc.vec.Vec.reserve_exact, bind_ok]
  step as ⟨i6, hi6⟩
  have hi6' : i6.val = c.out.val.length + 5 := by
    have := hi6; simp only [h5] at this; rw [this]; simp
  step as ⟨i7, hi7⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 c.out i7 0#u8
    (by simp [core.clone.CloneU8]) as ⟨v1, hv1⟩
  have hv1 : v1.val = c.out.val ++ List.replicate (5 + a.recordIvLength) 0#u8 := by
    rw [hv1]
    simp only [List.resize, ge_iff_le, Nat.zero_le, ite_true]
    rw [List.take_of_length_le (by omega),
      show i7.val - c.out.val.length = 5 + a.recordIvLength by omega]
  step with extend_u8 v1 content (by rw [hv1]; simp; omega) as ⟨v2, hv2⟩
  step as ⟨i8, hi8⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 v2 i8 0#u8
    (by simp [core.clone.CloneU8]) as ⟨v3, hv3⟩
  have hv3 : v3.val = c.out.val ++ (List.replicate (5 + a.recordIvLength) 0#u8 ++ content.val ++
      List.replicate 16 0#u8) := by
    rw [hv3]
    simp only [List.resize, ge_iff_le, Nat.zero_le, ite_true]
    rw [hv2, hv1, List.take_of_length_le (by simp; omega)]
    rw [show i8.val - (c.out.val ++ List.replicate (5 + a.recordIvLength) 0#u8 ++
      content.val).length = 16 by simp; omega]
    simp
  simp only [alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair]
  step with core.slice.Slice.split_at_mut.spec v3.slice (alloc.vec.Vec.len c.out)
    (by show _ ≤ v3.val.length; rw [hv3, hat]; simp) as ⟨s1, rec, bk, g1, g2, g3, g4, g5⟩
  have hrec : rec.val = List.replicate (5 + a.recordIvLength) 0#u8 ++ content.val ++
      List.replicate 16 0#u8 := by
    rw [g4]; show List.drop _ v3.val = _; rw [hv3, hat, List.drop_left]
  have hs1 : s1.val = c.out.val := by
    rw [g3]; show List.take _ v3.val = _; rw [hv3, hat, List.take_left]
  have hrl : rec.length = total.val := by
    show rec.val.length = _; rw [hrec, htotal]; simp; omega
  have hcn : (rec.val.drop (5 + a.recordIvLength)).take (Slice.len content).val = content.val := by
    rw [hrec, List.append_assoc, List.drop_left' (by simp), Slice.len_val,
      List.take_left' rfl]
  step with seal_seq_spec12 hp t rec (Slice.len content)
    (by rw [hrl, htotal, Slice.len_val]; simp only [Slice.length]; omega) as
    ⟨r, w1, rec1, q1, q2⟩
  rw [hcn] at q2
  obtain ⟨b1, b2⟩ := g5 s1 rec1 g1 (by rw [q1, g2])
  have hout : (bk (s1, rec1)).val = c.out.val ++ rec1.val := by rw [b1, hs1]
  have hl1 : rec1.val.length = total.val := by rw [← hrl]; exact q1
  cases r with
  | Err e =>
    obtain ⟨hnone, ⟨seq', hp'⟩, hm⟩ := q2
    simp only [alloc.vec.Vec.truncate, bind_ok, WP.spec_ok]
    have hv : ∀ hq, (alloc.vec.Vec.from (List.take (alloc.vec.Vec.len c.out).val
        ({ slice := bk (s1, rec1) } : alloc.vec.Vec Std.U8).val) hq : alloc.vec.Vec Std.U8) =
        c.out := by
      intro hq
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.from_val]
      show List.take _ (bk (s1, rec1)).val = _
      rw [hout, hat, List.take_left]
    refine ⟨by rw [hv]; exact h, trivial, hv _, ⟨w1, seq', rfl, hp'⟩, Or.inr ⟨hnone, ?_⟩⟩
    rw [Slice.len_val] at hm
    simp only [Slice.length] at hm
    rcases hm with hm | hm | hm
    · omega
    · exact Or.inl hm
    · exact Or.inr hm
  | Ok n =>
    obtain ⟨hn, hp', hrec1, -⟩ := q2
    have hn : n = total := UScalar.val_eq_imp _ _ (by
      rw [hn, htotal, Slice.len_val]; simp only [Slice.length]; omega)
    subst hn
    simp only [massert, if_true, bind_ok, WP.spec_ok]
    refine ⟨?_, trivial, _, hrec1, ?_, _, rfl, hp'⟩
    · show (bk (s1, rec1)).val.length ≤ _
      rw [hout, List.length_append, hl1]; omega
    · show bs (bk (s1, rec1)).val = _
      rw [hout, bs_append, List.take_of_length_le (by omega)]

/-- `Connection12::seal` under the write key: section 6.2.3.3's record appended whole, or
nothing. -/
theorem seal12_spec {inst : provider.Provider P H K E D} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D) {w : tls12.record.Protection12 K}
    (h : c.out.val.length ≤ outCap) (hwr : c.write = some w)
    (hp : ProtRep12 inst.RecordKeyInst a key iv base seq w)
    (t : record.ContentType) (content : Slice Std.U8) (hc : content.val.length ≤ 2 ^ 14) :
    tls12.connection.Connection12.seal inst c t content ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2 = { c with out := x.2.out, write := x.2.write } ∧
      match x.1 with
      | .Ok _ => ∃ r, Tls.Spec.Tls12.protectRecord12 a key iv seq
            (Tls.Spec.Tls12.explicitNonce base seq) (specCT t) (bs content.val) = some r ∧
          bs x.2.out.val = bs c.out.val ++ r ∧
          ∃ w', x.2.write = some w' ∧ ProtRep12 inst.RecordKeyInst a key iv base (seq + 1) w'
      | .Err e => x.2.out = c.out ∧
          (∃ w' seq', x.2.write = some w' ∧ ProtRep12 inst.RecordKeyInst a key iv base seq' w') ∧
          ((e = .BufferFull ∧ x.2 = c ∧
              outCap < c.out.val.length + 5 + a.recordIvLength + content.val.length + 16) ∨
            (Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq)
                (specCT t) (bs content.val) = none ∧
              (Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ e = .Provider))) ⦄ := by
  refine WP.spec_mono (seal12_seq_spec hdit c h hwr hp t content hc) fun x hx => ?_
  rcases x with ⟨r, c'⟩
  cases r with
  | Ok u => exact hx
  | Err e =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with h5 | ⟨h6, ⟨h7, -⟩ | h7⟩
    · exact Or.inl h5
    · exact Or.inr ⟨h6, Or.inl h7⟩
    · exact Or.inr ⟨h6, Or.inr h7⟩

/-- The write state protects under some suite's keys, if it is installed. -/
def WriteRep (I : provider.RecordKey K) (c : tls12.connection.Connection12 P H K E D) : Prop :=
  ∀ w, c.write = some w → ∃ a key iv base seq, ProtRep12 I a key iv base seq w

/-- `r` is the alert record of `[level, code]` under the write state of `c`: section 6.2.1's
`TLSPlaintext` before the client's keys, section 6.2.3.3's protected record after. -/
def AlertRecord (I : provider.RecordKey K) (c : tls12.connection.Connection12 P H K E D)
    (level code : Std.U8) (r : ByteArray) : Prop :=
  match c.write with
  | none => r = Tls.Spec.encodeRecord 21 0x0303 (bs [level, code])
  | some w => ∃ a key iv base seq, ProtRep12 I a key iv base seq w ∧
      Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq) .alert
        (bs [level, code]) = some r

/-- The write state of `c'` protects under every key that the write state of `c` protects under,
at a later sequence number, and is absent where it was. -/
def KeysKept (I : provider.RecordKey K) (c c' : tls12.connection.Connection12 P H K E D) : Prop :=
  (∀ a key iv base seq p, c.write = some p → ProtRep12 I a key iv base seq p →
    ∃ p' seq', c'.write = some p' ∧ ProtRep12 I a key iv base seq' p') ∧
  (c.write = none → c'.write = none)

/-- `seal` keeps every key that the write state protects under, at some sequence number. -/
theorem seal12_keeps {inst : provider.Provider P H K E D} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D) {w : tls12.record.Protection12 K}
    (h : c.out.val.length ≤ outCap) (hwr : c.write = some w)
    (hp : ProtRep12 inst.RecordKeyInst a key iv base seq w)
    (t : record.ContentType) (content : Slice Std.U8) (hc : content.val.length ≤ 2 ^ 14) :
    tls12.connection.Connection12.seal inst c t content ⦃ x => ∀ a' key' iv' base' seq',
      ProtRep12 inst.RecordKeyInst a' key' iv' base' seq' w →
      ∃ w' s', x.2.write = some w' ∧ ProtRep12 inst.RecordKeyInst a' key' iv' base' s' w' ⦄ := by
  obtain ⟨y, hy, -⟩ := ChecksP.ok_of_spec (seal12_spec hdit c h hwr hp t content hc)
  rw [hy, WP.spec_ok]
  intro a' key' iv' base' seq' hb
  have h2 := seal12_spec hdit c h hwr hb t content hc
  rw [hy, WP.spec_ok] at h2
  obtain ⟨-, -, k3⟩ := h2
  rcases y with ⟨r, c1⟩
  cases r with
  | Ok u =>
    obtain ⟨-, -, -, w', hw', hp'⟩ := k3
    exact ⟨w', _, hw', hp'⟩
  | Err e =>
    obtain ⟨-, ⟨w', s', hw', hp'⟩, -⟩ := k3
    exact ⟨w', s', hw', hp'⟩

/-- What `send_alert` leaves: the alert record queued, or nothing when it doesn't fit or the
provider fails; nothing else changes. A caller that doesn't take the output can see the drop:
about 546 HelloRequests in one `input`, each answered with a 31-octet `no_renegotiation` warning
under GCM, fill the 16901-octet output, and RFC 5246 section 7.4.1.1 lets the client ignore them. -/
def AlertQueued (I : provider.RecordKey K) (c c' : tls12.connection.Connection12 P H K E D)
    (level code : Std.U8) : Prop :=
  c'.out.val.length ≤ outCap ∧ c' = { c with out := c'.out, write := c'.write } ∧ WriteRep I c' ∧
    (c'.out = c.out ∨ ∃ r, AlertRecord I c level code r ∧ bs c'.out.val = bs c.out.val ++ r) ∧
    KeysKept I c c'

/-- `send_alert`: section 7.2's alert `[level, code]` in a record of type 21. -/
theorem send_alert12_spec {inst : provider.Provider P H K E D} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D) (h : c.out.val.length ≤ outCap)
    (hw : WriteRep inst.RecordKeyInst c) (level : Std.U8) (d : error.AlertDescription) :
    tls12.connection.Connection12.send_alert inst c level d ⦃ c' => ∃ code,
      error.AlertDescription.code d = ok code ∧ AlertQueued inst.RecordKeyInst c c' level code ⦄ := by
  obtain ⟨code, hcode⟩ : ∃ code, error.AlertDescription.code d = ok code := by
    cases d <;> exact ⟨_, rfl⟩
  unfold tls12.connection.Connection12.send_alert
  rw [hcode, bind_ok]
  have hsl : (Array.to_slice (Array.make 2#usize [level, code])).val = [level, code] := by
    simp [Array.to_slice]
  cases hwr : c.write with
  | none =>
    simp only [core.option.Option.is_some, hwr, Option.isSome_none, Bool.false_eq_true, ite_false,
      lift, bind_ok]
    apply WP.spec_bind (plaintext_record12_spec inst c h .Alert
      (Array.to_slice (Array.make 2#usize [level, code])) (by rw [hsl]; simp))
    rintro ⟨r, c1⟩ ⟨q1, q2, q3⟩
    simp only at q1 q2 q3
    simp only [uncurry_apply_pair, WP.spec_ok]
    have hw1 : c1.write = none := by rw [q2]; exact hwr
    have hkk : KeysKept inst.RecordKeyInst c c1 :=
      ⟨fun _ _ _ _ _ _ hp _ => (by rw [hwr] at hp; cases hp), fun _ => hw1⟩
    refine ⟨code, rfl, q1, by rw [q2], (fun w hw' => by rw [hw1] at hw'; cases hw'), ?_, hkk⟩
    cases r with
    | Ok u =>
      refine Or.inr ⟨_, ?_, q3⟩
      simp only [AlertRecord, hwr, hsl]
      rfl
    | Err e => exact Or.inl (by rw [q3.2.1])
  | some w =>
    obtain ⟨a, key, iv, base, seq, hp⟩ := hw w hwr
    simp only [core.option.Option.is_some, hwr, Option.isSome_some, ite_true, lift, bind_ok]
    have hs := seal12_spec hdit c h hwr hp .Alert
      (Array.to_slice (Array.make 2#usize [level, code])) (by rw [hsl]; simp)
    have hk := seal12_keeps hdit c h hwr hp .Alert
      (Array.to_slice (Array.make 2#usize [level, code])) (by rw [hsl]; simp)
    apply WP.spec_bind (EncodeP.spec_and hs hk)
    rintro ⟨r, c1⟩ ⟨⟨q1, q2, q3⟩, qk⟩
    simp only at q1 q2 q3 qk
    simp only [uncurry_apply_pair, WP.spec_ok]
    have hkk : KeysKept inst.RecordKeyInst c c1 := by
      refine ⟨fun a' key' iv' base' seq' p hp1 hp2 => ?_, fun h0 => by rw [hwr] at h0; cases h0⟩
      rw [hwr] at hp1; cases hp1
      exact qk a' key' iv' base' seq' hp2
    refine ⟨code, rfl, q1, q2, ?_, ?_, hkk⟩
    · intro w1 hw1
      cases r with
      | Ok u =>
        obtain ⟨-, -, -, w', hw', hp'⟩ := q3
        rw [hw1] at hw'; cases hw'; exact ⟨_, _, _, _, _, hp'⟩
      | Err e =>
        obtain ⟨-, ⟨w', seq', hw', hp'⟩, -⟩ := q3
        rw [hw1] at hw'; cases hw'; exact ⟨_, _, _, _, _, hp'⟩
    · cases r with
      | Ok u =>
        obtain ⟨rr, hrr, hout, -⟩ := q3
        refine Or.inr ⟨rr, ?_, hout⟩
        simp only [AlertRecord, hwr]
        rw [hsl] at hrr
        exact ⟨a, key, iv, base, seq, hp, hrr⟩
      | Err e => exact Or.inl q3.1

open TlsClient.Flight12P in
/-- The specification's record keys of a key block. -/
def blockKeys (kb : tls12.handshake.KeyBlock) : Tls.Spec.Tls12.Keys12 :=
  Tls.Spec.Tls12.splitKeyBlock (bs (kb.bytes.val.take (keyLength12 kb.suite))) (keyLen12 kb.suite)
    (ivLen12 kb.suite) (nonceLen12 kb.suite)

open TlsClient.Flight12P in
theorem lens12 (cs : tls12.CipherSuite12) : keyLen12 cs = (aead12 cs).aead.kLen ∧
    ivLen12 cs = (aead12 cs).fixedIvLength ∧ nonceLen12 cs = (aead12 cs).recordIvLength := by
  cases cs <;> exact ⟨rfl, rfl, rfl⟩

theorem part_len {t : Slice Std.U8} {kb : tls12.handshake.KeyBlock} {a b : Nat}
    (h : bs t.val = (bs kb.bytes.val).extract a b) (hb : b ≤ 88) : t.length = b - a := by
  have := congrArg ByteArray.size h
  simp only [bs_size, ByteArray.size_extract] at this
  show t.val.length = _
  rw [this]; simp; omega

theorem base_full (a : RecordAead) (nb : List Std.U8) (h : nb.length = a.recordIvLength) :
    baseOf a nb = bs nb := by
  unfold baseOf; rw [h]; simp

/-- The octets of the client's flight `f` in the output: its plaintext record, the ChangeCipherSpec
record and the protected Finished. -/
def flightLen12 (f : tls12.handshake.Flight) : Nat :=
  (5 + f.before_ccs.val.length) + 6 +
    (5 + (aead12 f.keys.suite).recordIvLength + f.finished.val.length + 16)

theorem encode_record_size (t v : Nat) (f : ByteArray) :
    (Tls.Spec.encodeRecord t v f).size = 5 + f.size := by
  simp [Tls.Spec.encodeRecord, Tls.Spec.u8, Tls.Spec.u16, Tls.Spec.Tls12.uintBytes_size]; try omega

open TlsClient.Flight12P in
/-- What `send_flight` leaves of the connection `c` and the flight `f`: on success, the flight, its
ChangeCipherSpec and its protected Finished queued, the client's keys installed at sequence
number 1 and the server's held at 0; on a refusal, the client's own. -/
def SentFlight (I : provider.RecordKey K) (F : error.Error → Prop)
    (c : tls12.connection.Connection12 P H K E D) (f : tls12.handshake.Flight) :
    core.result.Result Unit error.Error × tls12.connection.Connection12 P H K E D → Prop
  | x =>
      x.2.out.val.length ≤ outCap ∧
      x.2 = { c with out := x.2.out, write := x.2.write, pending_read := x.2.pending_read } ∧
      match x.1 with
      | .Ok _ =>
        let a := aead12 f.keys.suite
        let k := blockKeys f.keys
        ∃ r, Tls.Spec.Tls12.protectRecord12 a k.clientKey k.clientIv 0
            (Tls.Spec.Tls12.explicitNonce k.nonceBase 0) .handshake (bs f.finished.val) = some r ∧
          bs x.2.out.val = bs c.out.val ++
            Tls.Spec.encodeRecord 22 0x0303 (bs f.before_ccs.val) ++
            Tls.Spec.encodeRecord 20 0x0303 (Tls.Spec.u8 1) ++ r ∧
          (∃ w, x.2.write = some w ∧
            ProtRep12 I a k.clientKey k.clientIv k.nonceBase 1 w) ∧
          (∃ pr, x.2.pending_read = some pr ∧
            ProtRep12 I a k.serverKey k.serverIv
              (bs (List.replicate a.recordIvLength 0#u8)) 0 pr)
      | .Err e => ((e = .BufferFull ∧ outCap < c.out.val.length + flightLen12 f) ∨ F e ∨
          (e = .Provider ∧ Tls.Spec.Tls12.protectRecord12 (aead12 f.keys.suite)
            (blockKeys f.keys).clientKey (blockKeys f.keys).clientIv 0
            (Tls.Spec.Tls12.explicitNonce (blockKeys f.keys).nonceBase 0) .handshake
            (bs f.finished.val) = none)) ∧
          (WriteRep I c → WriteRep I x.2)

theorem SentFlight.mono {I : provider.RecordKey K} {F G : error.Error → Prop}
    (hFG : ∀ e, F e → G e) {c : tls12.connection.Connection12 P H K E D}
    {f : tls12.handshake.Flight}
    {x : core.result.Result Unit error.Error × tls12.connection.Connection12 P H K E D}
    (h : SentFlight I F c f x) : SentFlight I G c f x := by
  obtain ⟨r, c'⟩ := x
  cases r with
  | Ok _ => exact h
  | Err e =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, ?_, h4⟩
    rcases h3 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hFG e h))
    · exact Or.inr (Or.inr h)

open TlsClient.Flight12P in
/-- `send_flight`: the client's flight in a plaintext record, its ChangeCipherSpec, and its
Finished protected under the client's keys at sequence number 0 (RFC 5246 sections 6.1 and 7.1);
then the server's keys held for the server's ChangeCipherSpec. A refusal is the client's own: the
output buffer is full or the provider fails. -/
theorem send_flight_spec12 {inst : prf.PrfProvider P H K E D} {p : P} (hdit : DitHolds)
    (klaw : KeyLaw12 inst.providerProviderInst p)
    (c : tls12.connection.Connection12 P H K E D) (f : tls12.handshake.Flight)
    (h : c.out.val.length ≤ outCap) (hb : f.before_ccs.val.length ≤ 2 ^ 14) :
    tls12.connection.Connection12.send_flight inst c p f ⦃ x =>
      SentFlight inst.providerProviderInst.RecordKeyInst
        (fun e => e = .Provider ∧ ProviderFails inst.providerProviderInst p) c f x ⦄ := by
  simp only [SentFlight]
  obtain ⟨hk1, hk2, hk3⟩ := lens12 f.keys.suite
  have hsplit := key_length_split f.keys.suite
  obtain ⟨sk1, sk2, sk3, sk4, sk5⟩ := record_keys_spec f.keys _ rfl
  unfold tls12.connection.Connection12.send_flight
  have hd : (alloc.vec.Vec.deref f.before_ccs).val = f.before_ccs.val :=
    TlsClient.SessionP.deref_val _
  step with plaintext_record12_spec inst.providerProviderInst c h .Handshake
    (alloc.vec.Vec.deref f.before_ccs) (by rw [hd]; exact hb) as ⟨r1, c1, a1, a2, a3⟩
  cases r1 with
  | Err e =>
    question
    try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      WP.spec_ok]
    refine ⟨a1, by rw [a2], Or.inl ⟨a3.1, ?_⟩, fun hw => by rw [a3.2.1]; exact hw⟩
    have := a3.2.2
    rw [hd] at this
    unfold flightLen12; omega
  | Ok u =>
  question
  have hc1 : c1.out.val.length = c.out.val.length + (5 + f.before_ccs.val.length) := by
    have := congrArg ByteArray.size a3
    simp only [bs_size, ByteArray.size_append, encode_record_size, hd] at this; omega
  try simp only [lift, bind_ok]
  step with plaintext_record12_spec inst.providerProviderInst c1 a1 .ChangeCipherSpec
    (Array.to_slice (Array.make 1#usize [1#u8])) (by simp [Array.to_slice]) as ⟨r2, c2, b1, b2, b3⟩
  cases r2 with
  | Err e =>
    question
    try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      WP.spec_ok]
    refine ⟨b1, by rw [b2, a2], Or.inl ⟨b3.1, ?_⟩, fun hw w hw' => hw w ?_⟩
    · have := b3.2.2
      simp [Array.to_slice] at this
      unfold flightLen12; omega
    rw [b3.2.1] at hw'; rw [a2] at hw'; exact hw'
  | Ok u =>
  question
  have hc2 : c2.out.val.length = c.out.val.length + (5 + f.before_ccs.val.length) + 6 := by
    have := congrArg ByteArray.size b3
    simp only [bs_size, ByteArray.size_append, encode_record_size] at this
    simp [Array.to_slice] at this; omega
  step with sk1 as ⟨ck, hck⟩
  step with sk3 as ⟨civ, hciv⟩
  step with sk5 as ⟨nb, hnb⟩
  have l88 : keyLength12 f.keys.suite ≤ 88 := by cases f.keys.suite <;> decide
  have hckl : ck.length = keyLen12 f.keys.suite := by
    have := congrArg ByteArray.size hck
    simp [blockKeys, Tls.Spec.Tls12.splitKeyBlock] at this ⊢; show ck.val.length = _; omega
  have hcivl : civ.length = ivLen12 f.keys.suite := by
    have := congrArg ByteArray.size hciv
    simp [blockKeys, Tls.Spec.Tls12.splitKeyBlock] at this ⊢; show civ.val.length = _; omega
  have hnbl : nb.length = nonceLen12 f.keys.suite := by
    have := congrArg ByteArray.size hnb
    simp [blockKeys, Tls.Spec.Tls12.splitKeyBlock] at this ⊢; show nb.val.length = _; omega
  step with new_spec12 klaw f.keys.suite ck civ nb (by rw [hckl, hk1]) (by rw [hcivl, hk2])
    (Or.inr (by rw [hnbl, hk3])) as ⟨r3, h3⟩
  cases r3 with
  | Err e =>
    question
    try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      WP.spec_ok]
    refine ⟨b1, by rw [b2, a2], Or.inr (Or.inl h3), fun hw w hw' => hw w ?_⟩
    rw [b2] at hw'; rw [a2] at hw'; exact hw'
  | Ok w =>
  question
  try simp only [lift, bind_ok]
  rw [hck, hciv, base_full _ _ (by rw [← hk3]; exact hnbl), hnb] at h3
  step with seal12_spec hdit { c2 with write := some w } b1 rfl h3 .Handshake
    (Array.to_slice f.finished) (by simp [Array.to_slice]) as ⟨r4, c3, d1, d2, d3⟩
  cases r4 with
  | Err e =>
    question
    try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      WP.spec_ok]
    refine ⟨d1, by rw [d2, b2, a2], ?_, ?_⟩
    rotate_left
    · intro _ w1 hw1
      obtain ⟨-, ⟨w', seq', hw', hp'⟩, -⟩ := d3
      rw [hw1] at hw'; cases hw'; exact ⟨_, _, _, _, _, hp'⟩
    rcases d3 with ⟨-, -, hm⟩
    rcases hm with ⟨he, -, hfull⟩ | ⟨hnone, hm⟩
    · refine Or.inl ⟨he, ?_⟩
      simp [Array.to_slice] at hfull
      unfold flightLen12
      have : f.finished.val.length = 16 := by simp
      omega
    · rcases hm with hm | hm
      · exact absurd hm (by simp [Tls.Spec.Tls12.maxSequenceNumber12])
      · refine Or.inr (Or.inr ⟨hm, ?_⟩)
        simpa [Array.to_slice, blockKeys, specCT] using hnone
  | Ok u =>
  question
  obtain ⟨rr, hrr, hout, w', hw', hp'⟩ := d3
  step with sk2 as ⟨sk, hsk⟩
  step with sk4 as ⟨siv, hsiv⟩
  try simp only [lift, bind_ok]
  have hskl : sk.length = keyLen12 f.keys.suite := by
    have := congrArg ByteArray.size hsk
    simp [blockKeys, Tls.Spec.Tls12.splitKeyBlock] at this ⊢; show sk.val.length = _; omega
  have hsivl : siv.length = ivLen12 f.keys.suite := by
    have := congrArg ByteArray.size hsiv
    simp [blockKeys, Tls.Spec.Tls12.splitKeyBlock] at this ⊢; show siv.val.length = _; omega
  step with new_spec12 klaw f.keys.suite sk siv (Array.to_slice (Std.Array.empty Std.U8))
    (by rw [hskl, hk1]) (by rw [hsivl, hk2]) (Or.inl (by simp [Array.to_slice])) as ⟨r5, h5⟩
  cases r5 with
  | Err e =>
    question
    try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      WP.spec_ok]
    refine ⟨d1, by rw [d2, b2, a2], Or.inr (Or.inl h5), fun _ w1 hw1 => ?_⟩
    rw [hw1] at hw'; cases hw'; exact ⟨_, _, _, _, _, hp'⟩
  | Ok pr =>
  question
  rw [hsk, hsiv] at h5
  refine ⟨d1, by rw [d2, b2, a2], rr, by simpa [Array.to_slice, blockKeys, specCT] using hrr, ?_,
    ⟨w', hw', hp'⟩, ⟨pr, rfl, ?_⟩⟩
  · rw [hout]
    simp only at b3 a3
    rw [b3, a3, hd, Tls.Spec.Tls12.u8_one]
    rfl
  · simpa [baseOf, Array.to_slice, blockKeys, Std.Array.empty] using h5

end TlsClient.Send12P
