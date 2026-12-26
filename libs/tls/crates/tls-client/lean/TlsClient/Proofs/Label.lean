import TlsClient.Proofs.Suite
import Tls.Spec.KeySchedule

/-!
# HkdfLabel

`schedule::hkdf_label` against `Tls.Spec.hkdfLabel` (RFC 9846 section 7.1): the encoding it writes
is the specification's, and it refuses exactly the lengths, labels and contexts the
specification has no encoding for.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LabelP

theorem u16_be (x : Std.U16) :
    x.bv.toBEBytes = [BitVec.ofNat 8 (x.val / 256), BitVec.ofNat 8 x.val] := by
  rw [BitVec.toBEBytes, BitVec.toLEBytes, ite_eq_left (by omega), BitVec.toLEBytes, ite_eq_left (by omega),
    BitVec.toLEBytes, ite_eq_right (by omega)]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true]
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_ushiftRight]
  omega

theorem prefix_val : schedule.LABEL_PREFIX.val = [116#u8, 108#u8, 115#u8, 49#u8, 51#u8, 32#u8] := by
  simp [schedule.LABEL_PREFIX, Array.to_slice, Array.make]

theorem prefix_bs : bs schedule.LABEL_PREFIX.val = Tls.Spec.ascii "tls13 " := by
  rw [prefix_val]; decide

theorem ascii_prefix_size : (Tls.Spec.ascii "tls13 ").size = 6 := by decide

/-- The specification's HkdfLabel of fields in bounds. -/
theorem hkdfLabel_ok (length : Nat) (label ctx : ByteArray) (h1 : length < 65536)
    (h2 : 7 ≤ 6 + label.size) (h3 : 6 + label.size ≤ 255) (h4 : ctx.size ≤ 255) :
    Tls.Spec.hkdfLabel length label ctx =
      .ok (Tls.Spec.uintBytes 2 length ++
        (Tls.Spec.uintBytes 1 (6 + label.size) ++ (Tls.Spec.ascii "tls13 " ++ label)) ++
        (Tls.Spec.uintBytes 1 ctx.size ++ ctx)) := by
  have hs : (Tls.Spec.ascii "tls13 " ++ label).size = 6 + label.size := by
    rw [ByteArray.size_append, ascii_prefix_size]
  simp only [Tls.Spec.hkdfLabel, Tls.Spec.Encoder.uint, Tls.Spec.Encoder.vector,
    Tls.Spec.lengthWidth, hs]
  simp [h1, show ¬ 6 + label.size < 7 by omega, show ¬ 255 < 6 + label.size by omega,
    show ¬ 255 < ctx.size by omega]
  rfl

theorem uintBytes_two (x : Nat) :
    (Tls.Spec.uintBytes 2 x).data.toList = [UInt8.ofNat (x / 256), UInt8.ofNat x] := by
  simp [Tls.Spec.uintBytes, Array.range_succ]

theorem uintBytes_one (x : Nat) : (Tls.Spec.uintBytes 1 x).data.toList = [UInt8.ofNat x] := by
  simp [Tls.Spec.uintBytes, Array.range_succ]

/-- The refusals of section 7.1's encoding. -/
theorem hkdfLabel_error (length : Nat) (label ctx : ByteArray)
    (h : 65536 ≤ length ∨ label.size = 0 ∨ 255 < 6 + label.size ∨ 255 < ctx.size) :
    ∃ e, Tls.Spec.hkdfLabel length label ctx = .error e := by
  have hs : (Tls.Spec.ascii "tls13 " ++ label).size = 6 + label.size := by
    rw [ByteArray.size_append, ascii_prefix_size]
  by_cases h1 : length < 65536
  · by_cases h2 : 6 + label.size < 7
    · refine ⟨.belowFloor, ?_⟩
      simp [Tls.Spec.hkdfLabel, Tls.Spec.Encoder.uint, Tls.Spec.Encoder.vector, hs, h1, h2]; rfl
    · by_cases h3 : 255 < 6 + label.size
      · refine ⟨.aboveCeiling, ?_⟩
        simp [Tls.Spec.hkdfLabel, Tls.Spec.Encoder.uint, Tls.Spec.Encoder.vector, hs, h1, h2, h3]
        rfl
      · refine ⟨.aboveCeiling, ?_⟩
        have h4 : 255 < ctx.size := by omega
        simp [Tls.Spec.hkdfLabel, Tls.Spec.Encoder.uint, Tls.Spec.Encoder.vector, hs, h1, h2, h3,
          h4]
        rfl
  · refine ⟨.tooLarge, ?_⟩
    simp [Tls.Spec.hkdfLabel, Tls.Spec.Encoder.uint, h1]; rfl

theorem hkdf_label_spec (length : Std.Usize) (label context : Slice Std.U8)
    (out : Array Std.U8 514#usize) (hl : label.length + 6 ≤ Usize.max) :
    schedule.hkdf_label length label context out ⦃ r out' =>
      match r with
      | .Ok n => n.val ≤ 514 ∧
        Tls.Spec.hkdfLabel length.val (bs label.val) (bs context.val) =
          .ok (bs (out'.val.take n.val))
      | .Err _ => ∃ e, Tls.Spec.hkdfLabel length.val (bs label.val) (bs context.val) = .error e ⦄ := by
  unfold schedule.hkdf_label
  have hp : schedule.LABEL_PREFIX.val.length = 6 := by simp [prefix_val]
  simp only [Slice.length] at hl
  step as ⟨b, hb⟩
  simp only [Slice.length] at hb
  split
  · rename_i h0
    rw [WP.spec_ok]
    exact hkdfLabel_error _ _ _ (by rw [hb] at h0; simp [h0])
  rename_i hne
  have h0 : label.val.length ≠ 0 := by rw [hb] at hne; exact hne
  step as ⟨r, hr⟩
  rcases hr with ⟨length1, rfl, hlv, hlen⟩ | ⟨e, rfl, hlen⟩
  swap
  · simp only [WP.spec_ok]
    exact hkdfLabel_error _ _ _ (Or.inl hlen)
  simp only
  step as ⟨i2, hi2⟩
  simp only [Slice.len_val, Slice.length, hp] at hi2
  step as ⟨r1, hr1⟩
  rcases hr1 with ⟨label_len, rfl, hll, hl1⟩ | ⟨e, rfl, hl1⟩
  swap
  · simp only [WP.spec_ok]
    exact hkdfLabel_error _ _ _ (by simp; omega)
  simp only
  step as ⟨r2, hr2⟩
  simp only [Slice.len_val, Slice.length] at hr2
  rcases hr2 with ⟨context_len, rfl, hcl, hc1⟩ | ⟨e, rfl, hc1⟩
  swap
  · simp only [WP.spec_ok]
    exact hkdfLabel_error _ _ _ (by simp; omega)
  simp only
  have hlab : 7 ≤ 6 + label.val.length ∧ 6 + label.val.length ≤ 255 := by omega
  have hctx : context.val.length ≤ 255 := by omega
  have hol : out.val.length = 514 := by simp
  step as ⟨l2, hl2⟩
  step as ⟨hi, hhi⟩
  step as ⟨o1, ho1⟩
  step as ⟨lo, hlo⟩
  step as ⟨o2, ho2⟩
  step as ⟨o3, ho3⟩
  step as ⟨i7, hi7⟩
  simp only [Slice.len_val, Slice.length, hp] at hi7
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step o3 { start := 3#usize, «end» := i7 }
    (by simp only [UScalar.le_equiv]; simp; omega) (by simp only [UScalar.le_equiv]; simp; omega) as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s schedule.LABEL_PREFIX
    (by rw [hsl]; simp [Slice.length, hp]; omega) as ⟨s1, hs1⟩
  step as ⟨pos, hpos⟩
  simp only [Slice.len_val, Slice.length, hp] at hpos
  step as ⟨i10, hi10⟩
  simp only [Slice.len_val, Slice.length] at hi10
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back s1) { start := pos, «end» := i10 }
    (by simp only [UScalar.le_equiv]; omega) (by simp only [UScalar.le_equiv]; simp; omega) as ⟨s2, back1, hs2, hs2l, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 label
    (by rw [hs2l]; simp [Slice.length]; omega) as ⟨s3, hs3⟩
  step as ⟨at1, hat1⟩
  simp only [Slice.len_val, Slice.length] at hat1
  step as ⟨o6, ho6⟩
  step as ⟨at2, hat2⟩
  step as ⟨i13, hi13⟩
  simp only [Slice.len_val, Slice.length] at hi13
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step o6 { start := at2, «end» := i13 }
    (by simp only [UScalar.le_equiv]; omega) (by simp only [UScalar.le_equiv]; simp; omega) as ⟨s4, back2, hs4, hs4l, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s4 context
    (by rw [hs4l]; simp [Slice.length]; omega) as ⟨s5, hs5⟩
  step as ⟨n, hn⟩
  simp only [Slice.len_val, Slice.length] at hn
  refine ⟨by omega, ?_⟩
  rw [hkdfLabel_ok _ _ _ hlen (by simp; omega) (by simp; omega) (by simp; omega)]
  have k1 : o1.val.take 1 = [hi] := by
    rw [ho1, Array.set_val_eq]; exact take_set _ 0 hi [] (by simp) (by omega)
  have k2 : o2.val.take 2 = [hi, lo] := by
    rw [ho2, Array.set_val_eq]; exact take_set _ 1 lo [hi] k1 (by simp)
  have k3 : o3.val.take 3 = [hi, lo, label_len] := by
    rw [ho3, Array.set_val_eq]; exact take_set _ 2 label_len [hi, lo] k2 (by simp)
  have k4 : (back s1).val.take 9 = [hi, lo, label_len] ++ schedule.LABEL_PREFIX.val := by
    rw [hback, hs1]
    have := take_setSlice o3.val schedule.LABEL_PREFIX.val 3 _ k3 (by simp [prefix_val])
    simpa [prefix_val] using this
  have k5 : (back1 s3).val.take (9 + label.val.length) =
      [hi, lo, label_len] ++ schedule.LABEL_PREFIX.val ++ label.val := by
    rw [hback1, hs3]
    simp only [show pos.val = 9 by omega]
    exact take_setSlice _ label.val 9 _ k4 (by simp; omega)
  have k6 : o6.val.take (10 + label.val.length) =
      [hi, lo, label_len] ++ schedule.LABEL_PREFIX.val ++ label.val ++ [context_len] := by
    rw [ho6, Array.set_val_eq, show at1.val = 9 + label.val.length by omega,
      show 10 + label.val.length = 9 + label.val.length + 1 by omega]
    exact take_set _ _ context_len _ k5 (by simp; omega)
  have k7 : (back2 s5).val.take n.val =
      [hi, lo, label_len] ++ schedule.LABEL_PREFIX.val ++ label.val ++ [context_len] ++
        context.val := by
    rw [hback2, hs5]
    simp only [show at2.val = 10 + label.val.length by omega,
      show n.val = 10 + label.val.length + context.val.length by omega]
    exact take_setSlice _ context.val _ _ k6 (by simp; omega)
  rw [k7]
  have ha : l2.val = [(⟨BitVec.ofNat 8 (length.val / 256)⟩ : Std.U8), ⟨BitVec.ofNat 8 length.val⟩] := by
    rw [hl2, ← hlv]; simp only [core.num.U16.to_be_bytes, u16_be]; rfl
  have e1 : bs [hi, lo] = Tls.Spec.uintBytes 2 length.val := by
    apply ByteArray.ext; rw [← Array.toList_inj, bs_data, uintBytes_two, hhi, hlo]
    simp only [ha]; rfl
  have e2 : bs [label_len] = Tls.Spec.uintBytes 1 (6 + (bs label.val).size) := by
    apply ByteArray.ext; rw [← Array.toList_inj, bs_data, uintBytes_one, bs_size]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [w8_ofNat, hll, hi2]
  have e3 : bs [context_len] = Tls.Spec.uintBytes 1 (bs context.val).size := by
    apply ByteArray.ext; rw [← Array.toList_inj, bs_data, uintBytes_one, bs_size]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [w8_ofNat, hcl]
  rw [show [hi, lo, label_len] = [hi, lo] ++ [label_len] from rfl]
  simp only [bs_append, e1, e2, e3, prefix_bs, ByteArray.append_assoc]

end TlsClient.LabelP
