import TlsClient.Proofs.Session

/-!
# The output buffer

What `connection::Io` queues: a plaintext record is section 5.1's `TLSPlaintext`, and a sealed
fragment is section 5.2's protected record under the installed write key. A refusal queues nothing.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.SuiteP TlsClient.ScheduleP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ChecksP

/-- The output buffer's bound: one full record and 256 octets. -/
def outCap : Nat := 16901

theorem out_capacity_spec : connection.OUT_CAPACITY ⦃ n => n.val = outCap ⦄ := by
  unfold connection.OUT_CAPACITY record.MAX_RECORD
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  step with max_ciphertext_spec as ⟨m, hm⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, hm, h5]; rfl

variable {P H K E D : Type}

theorem room_spec (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (h : io.out.val.length ≤ outCap) :
    connection.Io.room inst io ⦃ n => n.val = outCap - io.out.val.length ⦄ := by
  unfold connection.Io.room
  step with out_capacity_spec as ⟨c, hc⟩
  step as ⟨n, hn⟩
  rw [hn, hc]; simp

theorem extend_max (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos (by simp only [Slice.length, alloc.vec.Vec.length]; omega)]
  step with List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val)
    (by simp [core.clone.CloneU8]) as ⟨s', hs'⟩
  simp [← hs']

theorem extend_u8 (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ outCap) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ :=
  extend_max v s (h.trans (by unfold outCap; scalar_tac))

/-- A plaintext record: section 5.1's encoding, appended whole, or nothing. -/
theorem plaintext_record_spec (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (h : io.out.val.length ≤ outCap) (t : record.ContentType) (version : Std.U16)
    (frag : Slice Std.U8) (hf : frag.val.length ≤ 2 ^ 14) :
    connection.Io.plaintext_record inst io t version frag ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧
      x.2.ccs_sent = io.ccs_sent ∧ match x.1 with
      | .Ok _ => bs x.2.out.val = bs io.out.val ++
          Tls.Spec.encodeRecord (specCT t).code version.val (bs frag.val)
      | .Err e => e = .BufferFull ∧ x.2 = io ∧ outCap < io.out.val.length + frag.val.length + 5 ⦄ := by
  unfold connection.Io.plaintext_record
  dsimp only
  step with max_plaintext_spec as ⟨m, hm⟩
  rw [(massert_ok _).mpr (show Slice.len frag ≤ m from by
    show (Slice.len frag).val ≤ m.val
    rw [Slice.len_val, hm]; exact hf)]
  simp only [bind_ok]
  step with try_from_u16_spec (Slice.len frag) as ⟨r, hr⟩
  obtain ⟨len, rfl, hlen, _⟩ | ⟨e, rfl, he⟩ := hr
  swap
  · exfalso; rw [Slice.len_val] at he; simp only [Slice.length] at he; omega
  rw [Slice.len_val] at hlen
  have hlen : len.val = frag.val.length := hlen
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  simp only
  step with room_spec inst io h as ⟨room, hroom⟩
  step as ⟨i5, hi5⟩
  have hi5 : i5.val = 5 + frag.val.length := by rw [hi5, h5, Slice.len_val]
  by_cases hlt : room < i5
  · rw [ite_of_pos hlt]
    simp only [WP.spec_ok]
    have hlt' : room.val < i5.val := hlt
    exact ⟨h, trivial, trivial, trivial, trivial, trivial, by omega⟩
  · rw [ite_of_neg hlt]
    have hlt : ¬ room.val < i5.val := hlt
    step with RecordP.code_spec as ⟨i6, hi6⟩
    step with header_bytes_spec { content_type := i6, version, len } (bs frag.val)
      (by simp [hlen]) as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step with extend_u8 io.out (Array.to_slice a)
      (by simp [Array.to_slice]; omega) as ⟨v, hv⟩
    step with extend_u8 v frag (by rw [hv]; simp [Array.to_slice]; omega) as ⟨v1, hv1⟩
    refine ⟨by rw [hv1, hv]; simp [Array.to_slice]; omega, ?_⟩
    rw [hv1, hv, bs_append, bs_append, ByteArray.append_assoc]
    congr 1
    rw [← hi6]
    simpa [Array.to_slice] using ha

/-- The write key, if one is installed, protects under the key of some suite. -/
def Keyed (inst : provider.Provider P H K E D) (io : connection.Io P H K E D) : Prop :=
  ∀ w, io.write = some w → ∃ s key iv seq, iv.size = s.ivLength ∧
    ProtRep inst.RecordKeyInst s key iv seq w

theorem Keyed.of_write {inst : provider.Provider P H K E D} {io io' : connection.Io P H K E D}
    (h : Keyed inst io) (he : io'.write = io.write) : Keyed inst io' := by
  unfold Keyed; rw [he]; exact h

theorem keyed_some {inst : provider.Provider P H K E D} {io : connection.Io P H K E D}
    {w : record.Protection K} {s : Tls.Spec.CipherSuite} {key iv : ByteArray} {seq : Nat}
    (h : io.write = some w) (hiv : iv.size = s.ivLength)
    (hp : ProtRep inst.RecordKeyInst s key iv seq w) : Keyed inst io := by
  intro w' hw; rw [h] at hw; cases hw; exact ⟨s, key, iv, seq, hiv, hp⟩

/-- `seal`: one protected record of `content` under the write key, appended whole, or nothing. It
fails without room, which changes nothing, or when the key doesn't seal. -/
theorem seal_io_any {inst : provider.Provider P H K E D} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} (io : connection.Io P H K E D) {w : record.Protection K}
    (h : io.out.val.length ≤ outCap) (hwr : io.write = some w)
    (hp : ProtRep inst.RecordKeyInst s key iv seq w) (hiv : iv.size = s.ivLength)
    (t : record.ContentType) (content : Slice Std.U8) (hc : content.val.length ≤ 2 ^ 14) :
    connection.Io.seal inst io t content ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.ccs_sent = io.ccs_sent ∧
      match x.1 with
      | .Ok _ => ∃ r, Tls.Spec.protectRecord s key iv seq (specCT t) (bs content.val) 0 = some r ∧
          bs x.2.out.val = bs io.out.val ++ r ∧
          ∃ w', x.2.write = some w' ∧ ProtRep inst.RecordKeyInst s key iv (seq + 1) w'
      | .Err e => x.2.out = io.out ∧ Keyed inst x.2 ∧
          ((e = .BufferFull ∧ x.2 = io ∧ outCap < io.out.val.length + content.val.length + 22) ∨
            ((seq ≤ Tls.Spec.maxSequenceNumber → e = .Provider) ∧
              Tls.Spec.protectRecord s key iv seq (specCT t) (bs content.val) 0 = none)) ⦄ := by
  unfold connection.Io.seal
  dsimp only
  have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have h16 : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨total, htotal⟩
  have htotal : total.val = 22 + content.val.length := by
    rw [htotal, hi2, hi1, h5, h16, Slice.len_val]; simp only [Slice.length]; omega
  step with room_spec inst io h as ⟨room, hroom⟩
  by_cases hlt : room < total
  · rw [ite_of_pos hlt]
    simp only [WP.spec_ok]
    have hlt' : room.val < total.val := hlt
    exact ⟨h, trivial, trivial, trivial, keyed_some hwr hiv hp, Or.inl ⟨trivial, trivial, by omega⟩⟩
  rw [ite_of_neg hlt, hwr]
  have hlt : ¬ room.val < total.val := hlt
  dsimp only
  have hat : (alloc.vec.Vec.len io.out).val = io.out.val.length := by simp
  have hu : outCap ≤ Usize.max := by unfold outCap; scalar_tac
  have hb : (alloc.vec.Vec.len io.out).val + total.val ≤ Usize.max := by omega
  step as ⟨i4, hi4⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 io.out i4 0#u8 (by simp [core.clone.CloneU8]) as ⟨v, hv⟩
  have hv : v.val = io.out.val ++ List.replicate total.val 0#u8 := by
    rw [hv, hi4, hat]
    simp only [List.resize, ge_iff_le, Nat.zero_le, ite_true]
    rw [List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  step as ⟨i5, hi5⟩
  step as ⟨i7, hi7⟩
  step as ⟨s0, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 content
    (by rw [hsl, hi7, Slice.len_val]; simp) as ⟨s1, hs1⟩
  have v1 : (back s1).val = io.out.val ++ (List.replicate 5 0#u8 ++ content.val ++
      List.replicate 17 0#u8) := by
    rw [hback, hs1]
    rw [show (alloc.vec.Vec.setSlice! v i5.val content.val).val = v.val.setSlice! i5.val content.val
      from by simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]]
    rw [hv, htotal, show 22 + content.val.length = 5 + content.val.length + 17 from by omega,
      List.replicate_add, List.replicate_add, ← List.append_assoc, ← List.append_assoc,
      setSlice_mid (io.out.val ++ List.replicate 5 0#u8) _ _ content.val i5.val
        (by simp [hi5, h5]) (by simp)]
    simp
  step as ⟨s2, back1, hs2, hs2l, hback1⟩
  have hs2 : s2.val = List.replicate 5 0#u8 ++ content.val ++ List.replicate 17 0#u8 := by
    rw [hs2, v1, hat, List.drop_left]
  have hc' : (s2.val.drop 5).take (Slice.len content).val = content.val := by
    rw [hs2, List.append_assoc, List.drop_left' (by simp), Slice.len_val, List.take_left' rfl]
  have hl2 : s2.length = total.val := by
    show s2.val.length = _
    rw [hs2, htotal]; simp; omega
  step with seal_spec hp hiv t s2 (Slice.len content) 0#usize
    (by rw [hl2, htotal, Slice.len_val]; simp [Slice.length]; omega) as ⟨r, w1, s3, hl3, hm⟩
  have v2 : (back1 s3).val = io.out.val ++ s3.val := by
    rw [hback1, v1, hat]
    have := setSlice_mid io.out.val s2.val [] s3.val io.out.val.length rfl hl3.symm
    rw [← hs2]
    simpa using this
  rw [hc'] at hm
  rw [Slice.len_val] at hm
  have hcl : content.length = content.val.length := rfl
  have hl3' : s3.val.length = total.val := by rw [← hl2, ← hl3]
  cases r with
  | Err e =>
    obtain ⟨hnone, ⟨seq', hp'⟩, hm⟩ := hm
    dsimp only
    simp only [alloc.vec.Vec.truncate, bind_ok, WP.spec_ok]
    have hout : (alloc.vec.Vec.from ((back1 s3).val.take (alloc.vec.Vec.len io.out).val)
        (by have := (back1 s3).property; simp only [List.length_take]; omega)) = io.out := by
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.from_val, v2, hat, List.take_left]
    refine ⟨by rw [hout]; exact h, trivial, trivial, hout, keyed_some rfl hiv hp', ?_⟩
    rcases hm with hm | hm | hm
    · omega
    · exact Or.inr ⟨fun h => by omega, hnone⟩
    · exact Or.inr ⟨fun _ => hm, hnone⟩
  | Ok n =>
    obtain ⟨hn, hp', hrec, -⟩ := hm
    have hn : n = total := UScalar.val_eq_imp _ _ (by rw [hn, htotal, hcl]; omega)
    subst hn
    dsimp only
    rw [(massert_ok _).mpr rfl]
    simp only [bind_ok, WP.spec_ok]
    refine ⟨by rw [v2, List.length_append, hl3']; omega, trivial, trivial, _, hrec, ?_, _, rfl, hp'⟩
    rw [v2, bs_append, List.take_of_length_le (by omega)]

/-- `seal` while sequence numbers are left. -/
theorem seal_io_spec {inst : provider.Provider P H K E D} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} (io : connection.Io P H K E D) {w : record.Protection K}
    (h : io.out.val.length ≤ outCap) (hwr : io.write = some w)
    (hp : ProtRep inst.RecordKeyInst s key iv seq w) (hiv : iv.size = s.ivLength)
    (hseq : seq ≤ Tls.Spec.maxSequenceNumber) (t : record.ContentType) (content : Slice Std.U8)
    (hc : content.val.length ≤ 2 ^ 14) :
    connection.Io.seal inst io t content ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.ccs_sent = io.ccs_sent ∧
      match x.1 with
      | .Ok _ => ∃ r, Tls.Spec.protectRecord s key iv seq (specCT t) (bs content.val) 0 = some r ∧
          bs x.2.out.val = bs io.out.val ++ r ∧
          ∃ w', x.2.write = some w' ∧ ProtRep inst.RecordKeyInst s key iv (seq + 1) w'
      | .Err e => x.2.out = io.out ∧ Keyed inst x.2 ∧
          ((e = .BufferFull ∧ x.2 = io ∧ outCap < io.out.val.length + content.val.length + 22) ∨
            (e = .Provider ∧
              Tls.Spec.protectRecord s key iv seq (specCT t) (bs content.val) 0 = none)) ⦄ := by
  apply WP.spec_mono (seal_io_any io h hwr hp hiv t content hc)
  rintro ⟨r, io'⟩ ⟨q1, q2, q3, q4⟩
  refine ⟨q1, q2, q3, ?_⟩
  cases r with
  | Ok u => exact q4
  | Err e => exact ⟨q4.1, q4.2.1, q4.2.2.imp id fun h => ⟨h.1 hseq, h.2⟩⟩

theorem fragment_end_spec (msg : Slice Std.U8) (hc : msg.val.length ≤ 2 ^ 14) :
    connection.fragment_end 0#usize (Slice.len msg) ⦃ e => e = Slice.len msg ⦄ := by
  unfold connection.fragment_end
  step as ⟨i, hi⟩
  step with max_plaintext_spec as ⟨m, hm⟩
  rw [ite_of_neg (show ¬ i > m from by
    show ¬ m.val < i.val
    rw [hm, hi, Slice.len_val]; simp only [Slice.length]; simp; omega)]
  simp only [WP.spec_ok]

/-- `send_handshake`: a message of at most one fragment is one protected handshake record. -/
theorem send_handshake_spec {inst : provider.Provider P H K E D} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} (io : connection.Io P H K E D) {w : record.Protection K}
    (h : io.out.val.length ≤ outCap) (hwr : io.write = some w)
    (hp : ProtRep inst.RecordKeyInst s key iv seq w) (hiv : iv.size = s.ivLength)
    (hseq : seq ≤ Tls.Spec.maxSequenceNumber) (msg : Slice Std.U8)
    (h0 : 0 < msg.val.length) (hc : msg.val.length ≤ 2 ^ 14) :
    connection.Io.send_handshake inst io msg ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.ccs_sent = io.ccs_sent ∧
      match x.1 with
      | .Ok _ => ∃ r, Tls.Spec.protectRecord s key iv seq .handshake (bs msg.val) 0 = some r ∧
          bs x.2.out.val = bs io.out.val ++ r ∧
          ∃ w', x.2.write = some w' ∧ ProtRep inst.RecordKeyInst s key iv (seq + 1) w'
      | .Err e => x.2.out = io.out ∧ Keyed inst x.2 ∧
          ((e = .BufferFull ∧ outCap < io.out.val.length + msg.val.length + 22) ∨
            (e = .Provider ∧ Tls.Spec.protectRecord s key iv seq .handshake (bs msg.val) 0 = none)) ⦄ := by
  have hl : (Slice.len msg).val = msg.val.length := by rw [Slice.len_val]
  unfold connection.Io.send_handshake connection.Io.send_handshake_loop
  rw [loop]
  simp only [connection.Io.send_handshake_loop.body, core.result.Result.is_ok, bind_ok, ite_true]
  rw [ite_of_pos (show (0#usize : Std.Usize) < Slice.len msg from by
    show (0#usize : Std.Usize).val < (Slice.len msg).val; rw [hl]; exact h0)]
  simp only [Std.bind_assoc, bind_ok]
  step with fragment_end_spec msg hc as ⟨e, he⟩
  subst he
  step as ⟨s0, hs0, hs0l⟩
  have hs0 : s0.val = msg.val := by
    rw [hs0]; simp [List.slice, hl]
  step with seal_io_spec io h hwr hp hiv hseq .Handshake s0 (by rw [hs0]; exact hc) as ⟨x, q1, q2, q3, q4⟩
  rw [hs0] at q4
  obtain ⟨r, io'⟩ := x
  simp only [uncurry_apply_pair, bind_ok]
  rw [loop]
  cases r with
  | Err e =>
    have hl : io'.out = io.out ∧ Keyed inst io' ∧
        ((e = .BufferFull ∧ outCap < io.out.val.length + msg.val.length + 22) ∨
          (e = .Provider ∧ Tls.Spec.protectRecord s key iv seq .handshake (bs msg.val) 0 = none)) := by
      obtain ⟨q4, qk, ⟨rfl, -, qf⟩ | ⟨rfl, qn⟩⟩ := q4
      · exact ⟨q4, qk, Or.inl ⟨rfl, qf⟩⟩
      · exact ⟨q4, qk, Or.inr ⟨rfl, by simpa [specCT] using qn⟩⟩
    simpa using ⟨q1, q2, q3, hl⟩
  | Ok u =>
    simp only [bind_ok, ite_true]
    rw [ite_of_neg (by simp)]
    simpa [specCT] using ⟨q1, q2, q3, q4⟩

end TlsClient.SessionP
