/-
The byte conversions of `src/be_bytes.rs`, `src/le_bytes.rs` and `src/element.rs` against the
specification's octet strings (`Ecc.Spec.Bytes`, SEC 1 v2.0 §2.3.5 to §2.3.8): `limbs_from_be_bytes`
and `from_be_bytes` read SEC 1's integer of `8 N` octets, and `limbs_to_be_bytes` and
`write_be_bytes` write SEC 1's `8 N` octets of the limbs' value and of the element's.
`limbs_from_le_bytes` and `limbs_to_le_bytes` do the same with the octets in reverse order.
-/
import EccField.Proofs.Element
import EccField.Proofs.Octets

open Aeneas Aeneas.Std Result
open Ecc.Spec

namespace ecc_field

/-- A byte slice as the specification's octet string. -/
def toBytes (s : Slice Std.U8) : Bytes := s.val.map fun b => UInt8.ofNat b.val

theorem toBytes_length (s : Slice Std.U8) : (toBytes s).length = s.val.length := by simp [toBytes]

theorem octets_append (a b : Bytes) :
    octetsToInteger (a ++ b) = octetsToInteger a * 256 ^ b.length + octetsToInteger b := by
  induction b using List.reverseRecOn with
  | nil => simp [octetsToInteger]
  | append_singleton b x ih =>
    rw [← List.append_assoc, octetsToInteger_append_one, octetsToInteger_append_one, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

theorem octets_lt (l : Bytes) : octetsToInteger l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [octetsToInteger]
  | append_singleton l x ih =>
    rw [octetsToInteger_append_one, List.length_append, List.length_singleton, pow_succ]
    have := x.toNat_lt
    omega

theorem octets_take_succ (l : Bytes) (i : Nat) (hi : i < l.length) :
    octetsToInteger (l.take (i + 1)) = 256 * octetsToInteger (l.take i) + l[i].toNat := by
  unfold octetsToInteger
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem from_u8_spec (b : Std.U8) :
    lift (core.convert.num.FromU64U8.from b) ⦃ y => y.val = b.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU64U8.from_val_eq]

theorem limbSum_set_any (l : List Std.U64) (k n : Nat) (x : Std.U64) (hk : k < n)
    (hl : k < l.length) :
    limbSum (l.set k x) n + (l.getD k 0#u64).val * 2^(64*k) = limbSum l n + x.val * 2^(64*k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge k n with h | h
    · rw [limbSum_succ, limbSum_succ]
      have : (l.set k x).getD n 0#u64 = l.getD n 0#u64 := by
        simp [List.getD_eq_getElem?_getD, show k ≠ n by omega]
      rw [this]
      have := ih h
      omega
    · have hkn : k = n := by omega
      subst hkn
      rw [limbSum_set _ _ _ hl, limbSum_succ]
      ring

theorem val_set {N : Std.Usize} (a : Array Std.U64 N) (k : Nat) (x : Std.U64) (hk : k < N.val) :
    limbSum (a.val.set k x) N.val + (a.val.getD k 0#u64).val * 2^(64*k)
      = val a + x.val * 2^(64*k) :=
  limbSum_set_any _ _ _ _ hk (by simp; exact hk)

/-- Bytes least significant first as an integer: SEC 1's integer of the reversed octets. -/
theorem fromLEBytes_octets (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat
      = octetsToInteger (l.reverse.map fun b => UInt8.ofNat b.val) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.bv.toNat < 2^8 := b.bv.isLt
    have hL : octetsToInteger (l.reverse.map fun b => UInt8.ofNat b.val) < 2^(8 * l.length) := by
      have := octets_lt (l.reverse.map fun b => UInt8.ofNat b.val)
      rwa [List.length_map, List.length_reverse, show (256 : Nat) = 2^8 by norm_num, ← pow_mul]
        at this
    have hlen : 8 * (b.bv :: l.map U8.bv).length = 8 * l.length + 8 := by simp; ring
    have hw : 2^8 ≤ 2^(8 * (b.bv :: l.map U8.bv).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hw2 : 2^(8 * l.length) ≤ 2^(8 * (b.bv :: l.map U8.bv).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hw3 : octetsToInteger (l.reverse.map fun b => UInt8.ofNat b.val) <<< 8
        < 2^(8 * (b.bv :: l.map U8.bv).length) := by
      rw [Nat.shiftLeft_eq, hlen, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hL (by norm_num)
    rw [List.map_cons, BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih, Nat.mod_eq_of_lt (lt_of_lt_of_le hb hw),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hL hw2), Nat.mod_eq_of_lt hw3, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, List.reverse_cons, List.map_append,
      List.map_singleton, octetsToInteger_append_one, U8.bv_toNat]
    have : (UInt8.ofNat b.val).toNat = b.val := Nat.mod_eq_of_lt (by scalar_tac)
    rw [this]
    ring

/-- `u64::from_be_bytes`: SEC 1's integer of the eight octets. -/
theorem from_be_bytes_octets (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val
      = octetsToInteger (a.val.map fun b => UInt8.ofNat b.val) := by
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.from_be_bytes, BitVec.toNat_cast, BitVec.fromBEBytes]
  rw [← List.map_reverse]
  exact (fromLEBytes_octets _).trans (by rw [List.reverse_reverse])

/-- `be_word`: SEC 1's integer of the eight octets from `at`. -/
theorem be_word_spec (bytes : Slice Std.U8) (at' : Std.Usize) (k : Nat) (hk : at'.val = k)
    (h : k + 8 ≤ bytes.val.length) :
    be_bytes.be_word bytes at' ⦃ w =>
      w.val = octetsToInteger (((toBytes bytes).drop k).take 8) ⦄ := by
  subst hk
  unfold be_bytes.be_word
  have hl : bytes.length = bytes.val.length := rfl
  step as ⟨b0, h0⟩
  step as ⟨i1, hi1⟩
  step as ⟨b1, h1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b2, h2⟩
  step as ⟨i3, hi3⟩
  step as ⟨b3, h3⟩
  step as ⟨i4, hi4⟩
  step as ⟨b4, h4⟩
  step as ⟨i5, hi5⟩
  step as ⟨b5, h5⟩
  step as ⟨i6, hi6⟩
  step as ⟨b6, h6⟩
  step as ⟨i7, hi7⟩
  step as ⟨b7, h7⟩
  rw [from_be_bytes_octets, Array.make_val]
  congr 1
  simp only [hi1, hi2, hi3, hi4, hi5, hi6, hi7] at h1 h2 h3 h4 h5 h6 h7
  apply List.ext_getElem
  · simp [toBytes]; omega
  · intro j h1' h2'
    have hj : j < 8 := by simpa using h1'
    simp only [List.getElem_take, List.getElem_drop, toBytes, List.getElem_map]
    interval_cases j <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The `limbs_from_be_bytes` loop: after `i` words, the `i` high limbs hold the first `8 i`
octets and the others are zero. -/
theorem limbs_from_be_bytes_loop_spec {N : Std.Usize} (bytes : Slice Std.U8)
    (hlen : bytes.val.length = 8 * N.val) (value : Array Std.U64 N) (i : Std.Usize)
    (hi : i.val ≤ N.val)
    (hinv : val value
      = octetsToInteger ((toBytes bytes).take (8 * i.val)) * 2^(64*(N.val - i.val))) :
    be_bytes.limbs_from_be_bytes_loop bytes value i ⦃ r =>
      val r = octetsToInteger (toBytes bytes) ⦄ := by
  unfold be_bytes.limbs_from_be_bytes_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 N × Std.Usize) => N.val - y.2.val)
    (fun y => y.2.val ≤ N.val ∧ val y.1
      = octetsToInteger ((toBytes bytes).take (8 * y.2.val)) * 2^(64*(N.val - y.2.val)))
  · rintro ⟨value, i⟩ ⟨hi, hval⟩
    simp only at hi hval ⊢
    unfold be_bytes.limbs_from_be_bytes_loop.body
    have hmax : bytes.val.length ≤ Usize.max := bytes.property
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      obtain ⟨k, hk⟩ : ∃ k, N.val = k + 1 + i.val := ⟨N.val - 1 - i.val, by omega⟩
      step as ⟨i1, hi1⟩
      step with be_word_spec bytes i1 (8 * i.val) (by omega) (by omega) as ⟨w, hw⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨a, ha⟩
      step as ⟨i5, hi5⟩
      have hk4 : i4.val = k := by omega
      rw [show N.val - i.val = k + 1 by omega] at hval
      have hzero : (value.val.getD k 0#u64).val = 0 := by
        rw [← limbSum_limb _ _ N.val (by omega), limbSum_eq_val, hval,
          show 64 * (k + 1) = 64 * k + 64 by ring, pow_add, mul_left_comm,
          Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_left]
      have hnew : val a = val value + w.val * 2^(64*k) := by
        have := val_set value k w (by omega)
        rw [hzero, zero_mul, add_zero] at this
        rw [ha, ← this, ← hk4]
        unfold val
        rw [Array.set_val_eq]
      have htake : (toBytes bytes).take (8 * (i.val + 1))
          = (toBytes bytes).take (8 * i.val) ++ ((toBytes bytes).drop (8 * i.val)).take 8 := by
        rw [show 8 * (i.val + 1) = 8 * i.val + 8 by ring, List.take_add]
      have h8 : (((toBytes bytes).drop (8 * i.val)).take 8).length = 8 := by
        simp [toBytes]; omega
      refine ⟨?_, ?_, ?_⟩
      · show i5.val ≤ N.val
        omega
      swap
      · show N.val - i5.val < N.val - i.val
        omega
      show val a = octetsToInteger ((toBytes bytes).take (8 * i5.val)) * 2^(64*(N.val - i5.val))
      rw [hi5, hnew, hval, htake, octets_append, h8, hw,
        show N.val - (i.val + 1) = k by omega, show 64 * (k + 1) = 64 * k + 64 by ring, pow_add,
        show (256 : Nat)^8 = 2^64 by norm_num]
      ring
    · have hN : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      show val value = _
      rw [hval, hN, Nat.sub_self, mul_zero, pow_zero, mul_one,
        List.take_of_length_le (by rw [toBytes_length]; omega)]
  · exact ⟨hi, hinv⟩

/-- **`limbs_from_be_bytes`**: SEC 1's integer of `8 N` big-endian octets. -/
theorem limbs_from_be_bytes_spec {N : Std.Usize} (bytes : Slice Std.U8)
    (hlen : bytes.val.length = 8 * N.val) :
    be_bytes.limbs_from_be_bytes N bytes ⦃ r => val r = octetsToInteger (toBytes bytes) ⦄ := by
  unfold be_bytes.limbs_from_be_bytes
  have hmax : bytes.val.length ≤ Usize.max := bytes.property
  step as ⟨n, hn⟩
  have hlenn : Slice.len bytes = n := UScalar.eq_of_val_eq (by rw [Slice.len_val, hn]; exact hlen)
  step
  exact limbs_from_be_bytes_loop_spec bytes hlen _ 0#usize (by simp)
    (by simp [val_repeat_zero, octetsToInteger])

/-- `u64::from_le_bytes`: SEC 1's integer of the eight octets in reverse order. -/
theorem from_le_bytes_octets (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val
      = octetsToInteger ((a.val.map fun b => UInt8.ofNat b.val).reverse) := by
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.from_le_bytes, BitVec.toNat_cast]
  rw [fromLEBytes_octets, List.map_reverse]

/-- `le_word`: SEC 1's integer of the eight octets from `at`, in reverse order. -/
theorem le_word_spec (bytes : Slice Std.U8) (at' : Std.Usize) (k : Nat) (hk : at'.val = k)
    (h : k + 8 ≤ bytes.val.length) :
    le_bytes.le_word bytes at' ⦃ w =>
      w.val = octetsToInteger (((toBytes bytes).drop k).take 8).reverse ⦄ := by
  subst hk
  unfold le_bytes.le_word
  have hl : bytes.length = bytes.val.length := rfl
  step as ⟨b0, h0⟩
  step as ⟨i1, hi1⟩
  step as ⟨b1, h1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b2, h2⟩
  step as ⟨i3, hi3⟩
  step as ⟨b3, h3⟩
  step as ⟨i4, hi4⟩
  step as ⟨b4, h4⟩
  step as ⟨i5, hi5⟩
  step as ⟨b5, h5⟩
  step as ⟨i6, hi6⟩
  step as ⟨b6, h6⟩
  step as ⟨i7, hi7⟩
  step as ⟨b7, h7⟩
  rw [from_le_bytes_octets, Array.make_val]
  congr 2
  simp only [hi1, hi2, hi3, hi4, hi5, hi6, hi7] at h1 h2 h3 h4 h5 h6 h7
  apply List.ext_getElem
  · simp [toBytes]; omega
  · intro j h1' h2'
    have hj : j < 8 := by simpa using h1'
    simp only [List.getElem_take, List.getElem_drop, toBytes, List.getElem_map]
    interval_cases j <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The `limbs_from_le_bytes` loop: after `i` words, the `i` low limbs hold the first `8 i`
octets, least significant first, and the others are zero. -/
theorem limbs_from_le_bytes_loop_spec {N : Std.Usize} (bytes : Slice Std.U8)
    (hlen : bytes.val.length = 8 * N.val) (value : Array Std.U64 N) (i : Std.Usize)
    (hi : i.val ≤ N.val)
    (hinv : val value = octetsToInteger ((toBytes bytes).take (8 * i.val)).reverse) :
    le_bytes.limbs_from_le_bytes_loop bytes value i ⦃ r =>
      val r = octetsToInteger (toBytes bytes).reverse ⦄ := by
  unfold le_bytes.limbs_from_le_bytes_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 N × Std.Usize) => N.val - y.2.val)
    (fun y => y.2.val ≤ N.val ∧ val y.1
      = octetsToInteger ((toBytes bytes).take (8 * y.2.val)).reverse)
  · rintro ⟨value, i⟩ ⟨hi, hval⟩
    simp only at hi hval ⊢
    unfold le_bytes.limbs_from_le_bytes_loop.body
    have hmax : bytes.val.length ≤ Usize.max := bytes.property
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with le_word_spec bytes i1 (8 * i.val) (by omega) (by omega) as ⟨w, hw⟩
      step as ⟨a, ha⟩
      step as ⟨i5, hi5⟩
      have htl : ((toBytes bytes).take (8 * i.val)).reverse.length = 8 * i.val := by
        simp [toBytes]; omega
      have hlow : val value < 2^(64 * i.val) := by
        have := octets_lt ((toBytes bytes).take (8 * i.val)).reverse
        rw [htl, show (256 : Nat)^(8 * i.val) = 2^(64 * i.val) by rw [pow_mul, pow_mul]; norm_num]
          at this
        rw [hval]; exact this
      have hzero : (value.val.getD i.val 0#u64).val = 0 := by
        rw [← limbSum_limb _ _ N.val hlt', limbSum_eq_val, Nat.div_eq_of_lt hlow, Nat.zero_mod]
      have hnew : val a = val value + w.val * 2^(64 * i.val) := by
        have := val_set value i.val w hlt'
        rw [hzero, zero_mul, add_zero] at this
        rw [ha, ← this]
        unfold val
        rw [Array.set_val_eq]
      have htake : (toBytes bytes).take (8 * (i.val + 1))
          = (toBytes bytes).take (8 * i.val) ++ ((toBytes bytes).drop (8 * i.val)).take 8 := by
        rw [show 8 * (i.val + 1) = 8 * i.val + 8 by ring, List.take_add]
      refine ⟨?_, ?_, ?_⟩
      · show i5.val ≤ N.val
        omega
      swap
      · show N.val - i5.val < N.val - i.val
        omega
      show val a = octetsToInteger ((toBytes bytes).take (8 * i5.val)).reverse
      rw [hi5, hnew, hval, htake, List.reverse_append, octets_append, htl, hw,
        show (256 : Nat)^(8 * i.val) = 2^(64 * i.val) by rw [pow_mul, pow_mul]; norm_num]
      ring
    · have hN : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      show val value = _
      rw [hval, hN, List.take_of_length_le (by rw [toBytes_length]; omega)]
  · exact ⟨hi, hinv⟩

/-- **`limbs_from_le_bytes`**: SEC 1's integer of `8 N` octets in reverse order, the integer of
`8 N` little-endian octets. -/
theorem limbs_from_le_bytes_spec {N : Std.Usize} (bytes : Slice Std.U8)
    (hlen : bytes.val.length = 8 * N.val) :
    le_bytes.limbs_from_le_bytes N bytes ⦃ r =>
      val r = octetsToInteger (toBytes bytes).reverse ⦄ := by
  unfold le_bytes.limbs_from_le_bytes
  have hmax : bytes.val.length ≤ Usize.max := bytes.property
  step as ⟨n, hn⟩
  have hlenn : Slice.len bytes = n := UScalar.eq_of_val_eq (by rw [Slice.len_val, hn]; exact hlen)
  step
  exact limbs_from_le_bytes_loop_spec bytes hlen _ 0#usize (by simp)
    (by simp [val_repeat_zero, octetsToInteger])

/-- Octet `j` of a word's bytes, least significant first. -/
theorem toLEBytes_getElem (j : Nat) : ∀ (w : Nat) (b : BitVec w) (h : j < b.toLEBytes.length),
    (b.toLEBytes[j]).toNat = b.toNat / 2^(8*j) % 256 := by
  induction j with
  | zero =>
    intro w b h
    have hw : 0 < w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      simp [BitVec.toLEBytes] at h
    have hcons : b.toLEBytes = b.setWidth 8 :: ((b >>> 8).setWidth (w - 8)).toLEBytes := by
      conv_lhs => unfold BitVec.toLEBytes
      simp [hw]
    simp only [hcons, List.getElem_cons_zero, BitVec.toNat_setWidth, mul_zero, pow_zero,
      Nat.div_one]
  | succ j ih =>
    intro w b h
    have hw : 0 < w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      simp [BitVec.toLEBytes] at h
    have hcons : b.toLEBytes = b.setWidth 8 :: ((b >>> 8).setWidth (w - 8)).toLEBytes := by
      conv_lhs => unfold BitVec.toLEBytes
      simp [hw]
    simp only [hcons, List.length_cons] at h
    simp only [hcons, List.getElem_cons_succ]
    rw [ih _ _ (by omega), BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hd : b.toNat / 2^8 < 2^(w - 8) := by
      have hb := b.isLt
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 8), ← Nat.pow_add]
      exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.mod_eq_of_lt hd, Nat.div_div_eq_div_mul, ← pow_add, show 8 + 8 * j = 8 * (j + 1) by ring]

/-- Octet `j` of `u64::to_be_bytes`. -/
theorem to_be_bytes_getD (x : Std.U64) (a : Array Std.U8 8#usize)
    (ha : a.val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) (j : Nat) (hj : j < 8) :
    (a.val.getD j 0#u8).val = x.val / 2^(8*(7 - j)) % 256 := by
  have hlen : x.bv.toLEBytes.length = 8 := by simp
  have h := toLEBytes_getElem (7 - j) _ x.bv (by omega)
  rw [ha, List.getD_eq_getElem?_getD, List.getElem?_map, BitVec.toBEBytes,
    List.getElem?_reverse (by omega), hlen, show 8 - 1 - j = 7 - j by omega,
    List.getElem?_eq_getElem (by omega)]
  exact h

/-- Bits `[a + b, a + b + s)` of `E`, read from its base-`2^64` digit at `a`. -/
theorem limb_bits (E a b s : Nat) (hb : b + s ≤ 64) :
    (E / 2^a % 2^64) / 2^b % 2^s = E / 2^(a + b) % 2^s := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

theorem le_byte0 (x : Std.U64) (h : 0 < (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).length) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[0]'h).val = x.val % 256 := by
  simp only [List.getElem_map]
  have hcons : ∃ l, x.bv.toLEBytes = x.bv.setWidth 8 :: l := by
    unfold BitVec.toLEBytes
    exact ⟨_, ite_eq_left (by norm_num)⟩
  obtain ⟨l, hl⟩ := hcons
  simp only [hl, List.getElem_cons_zero]
  show (x.bv.setWidth 8).toNat = x.val % 256
  rw [BitVec.toNat_setWidth]
  rfl

/-- Eight bytes written in order from `k`: those bytes there, and the rest as they were. -/
theorem set8_getD (l : List Std.U8) (k : Nat) (b : Nat → Std.U8) (h : k + 8 ≤ l.length) (t : Nat) :
    ((((((((l.set k (b 0)).set (k+1) (b 1)).set (k+2) (b 2)).set (k+3) (b 3)).set (k+4) (b 4)).set
      (k+5) (b 5)).set (k+6) (b 6)).set (k+7) (b 7)).getD t 0#u8
      = if k ≤ t ∧ t < k + 8 then b (t - k) else l.getD t 0#u8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases ht : k ≤ t ∧ t < k + 8
  · obtain ⟨j, hj⟩ : ∃ j, t = k + j := ⟨t - k, by omega⟩
    subst hj
    have hj8 : j < 8 := by omega
    rw [ite_eq_left ht]
    have a0 : k < l.length := by omega
    have a1 : k + 1 < l.length := by omega
    have a2 : k + 2 < l.length := by omega
    have a3 : k + 3 < l.length := by omega
    have a4 : k + 4 < l.length := by omega
    have a5 : k + 5 < l.length := by omega
    have a6 : k + 6 < l.length := by omega
    have a7 : k + 7 < l.length := by omega
    interval_cases j <;> simp [a0, a1, a2, a3, a4, a5, a6, a7]
  · rw [ite_eq_right ht]
    have h0 : k ≠ t := by omega
    have h1 : k + 1 ≠ t := by omega
    have h2 : k + 2 ≠ t := by omega
    have h3 : k + 3 ≠ t := by omega
    have h4 : k + 4 ≠ t := by omega
    have h5 : k + 5 ≠ t := by omega
    have h6 : k + 6 ≠ t := by omega
    have h7 : k + 7 ≠ t := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The `limbs_to_be_bytes` loop: octet `t` of the output is SEC 1's octet `t` of the value. -/
theorem limbs_to_be_bytes_loop_spec {N : Std.Usize} (value : Array Std.U64 N) (out : Slice Std.U8)
    (hout : out.val.length = 8 * N.val) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hinv : ∀ t < 8 * i.val,
      (out.val.getD t 0#u8).val = val value / 2^(8 * (8 * N.val - 1 - t)) % 256) :
    be_bytes.limbs_to_be_bytes_loop value out i ⦃ s => s.val.length = 8 * N.val ∧
      ∀ t < 8 * N.val,
        (s.val.getD t 0#u8).val = val value / 2^(8 * (8 * N.val - 1 - t)) % 256 ⦄ := by
  unfold be_bytes.limbs_to_be_bytes_loop
  apply loop.spec_decr_nat (fun (y : Slice Std.U8 × Std.Usize) => N.val - y.2.val)
    (fun y => y.1.val.length = 8 * N.val ∧ y.2.val ≤ N.val ∧ ∀ t < 8 * y.2.val,
      (y.1.val.getD t 0#u8).val = val value / 2^(8 * (8 * N.val - 1 - t)) % 256)
  · rintro ⟨out, i⟩ ⟨hout, hi, hinv⟩
    simp only at hout hi hinv ⊢
    unfold be_bytes.limbs_to_be_bytes_loop.body
    have hmax : out.val.length ≤ Usize.max := out.property
    have hol : out.length = out.val.length := rfl
    split
    · have hlt : i.val < N.val := by scalar_tac
      step as ⟨j1, hj1⟩
      step as ⟨j2, hj2⟩
      have hk : j2.val = N.val - 1 - i.val := by omega
      step as ⟨x, hx⟩
      have hxv : x.val = val value / 2^(64 * (N.val - 1 - i.val)) % 2^64 := by
        rw [hx, getElem_eq_getD _ _ (by simp; omega), hk]
        exact (limbSum_limb _ _ _ (by omega)).symm
      step as ⟨a, ha⟩
      step as ⟨k, hkv⟩
      step as ⟨b0, hb0⟩
      step as ⟨o1, ho1⟩
      have l1 : o1.val.length = 8 * N.val := by rw [ho1]; simpa using hout
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      step as ⟨o2, ho2⟩
      have l2 : o2.val.length = 8 * N.val := by rw [ho2]; simpa using l1
      step as ⟨b2, hb2⟩
      step as ⟨k2, hk2⟩
      step as ⟨o3, ho3⟩
      have l3 : o3.val.length = 8 * N.val := by rw [ho3]; simpa using l2
      step as ⟨b3, hb3⟩
      step as ⟨k3, hk3⟩
      step as ⟨o4, ho4⟩
      have l4 : o4.val.length = 8 * N.val := by rw [ho4]; simpa using l3
      step as ⟨b4, hb4⟩
      step as ⟨k4, hk4⟩
      step as ⟨o5, ho5⟩
      have l5 : o5.val.length = 8 * N.val := by rw [ho5]; simpa using l4
      step as ⟨b5, hb5⟩
      step as ⟨k5, hk5⟩
      step as ⟨o6, ho6⟩
      have l6 : o6.val.length = 8 * N.val := by rw [ho6]; simpa using l5
      step as ⟨b6, hb6⟩
      step as ⟨k6, hk6⟩
      step as ⟨o7, ho7⟩
      have l7 : o7.val.length = 8 * N.val := by rw [ho7]; simpa using l6
      step as ⟨b7, hb7⟩
      step as ⟨k7, hk7⟩
      step as ⟨o8, ho8⟩
      have l8 : o8.val.length = 8 * N.val := by rw [ho8]; simpa using l7
      step as ⟨i', hi'⟩
      have hall : o8.val = (((((((out.val.set (8 * i.val) (a.val.getD 0 0#u8)).set (8 * i.val + 1)
          (a.val.getD 1 0#u8)).set (8 * i.val + 2) (a.val.getD 2 0#u8)).set (8 * i.val + 3)
          (a.val.getD 3 0#u8)).set (8 * i.val + 4) (a.val.getD 4 0#u8)).set (8 * i.val + 5)
          (a.val.getD 5 0#u8)).set (8 * i.val + 6) (a.val.getD 6 0#u8)).set (8 * i.val + 7)
          (a.val.getD 7 0#u8) := by
        have hget : ∀ (j : Nat) (h : j < a.val.length), a.val[j] = a.val.getD j 0#u8 :=
          fun j h => (List.getD_eq_getElem _ _ h).symm
        simp only [ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, Slice.set_val_eq, hk7, hk6, hk5, hk4,
          hk3, hk2, hk1, hkv, hb0.trans (hget 0 _), hb1.trans (hget 1 _), hb2.trans (hget 2 _),
          hb3.trans (hget 3 _), hb4.trans (hget 4 _), hb5.trans (hget 5 _), hb6.trans (hget 6 _),
          hb7.trans (hget 7 _)]
      refine ⟨by rw [hall]; simpa using hout, by scalar_tac, ?_, by scalar_tac⟩
      intro t ht
      rw [hi'] at ht
      rw [hall, set8_getD out.val (8 * i.val) (fun j => a.val.getD j 0#u8) (by omega) t]
      split
      · rename_i hr
        rw [to_be_bytes_getD x a (by rw [ha]) _ (by omega), hxv,
          show (256 : Nat) = 2^8 by norm_num, limb_bits _ _ _ _ (by omega)]
        congr 3
        omega
      · exact hinv t (by omega)
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hout, fun t ht => hinv t (by omega)⟩
  · exact ⟨hout, hi, hinv⟩

/-- **`limbs_to_be_bytes`**: SEC 1's `8 N` octets of the value. -/
theorem limbs_to_be_bytes_spec {N : Std.Usize} (value : Array Std.U64 N) (out : Slice Std.U8)
    (hlen : out.val.length = 8 * N.val) :
    be_bytes.limbs_to_be_bytes value out ⦃ s =>
      toBytes s = integerToOctets (val value) (8 * N.val) ⦄ := by
  unfold be_bytes.limbs_to_be_bytes
  have hmax : out.val.length ≤ Usize.max := out.property
  step as ⟨n, hn⟩
  have hlenn : Slice.len out = n := UScalar.eq_of_val_eq (by rw [Slice.len_val, hn]; exact hlen)
  step
  step with limbs_to_be_bytes_loop_spec value out hlen 0#usize (by simp)
    (by intro t ht; simp at ht) as ⟨s, hs1, hs2⟩
  apply List.ext_getElem
  · simp [toBytes, integerToOctets, hs1]
  · intro t h1 h2
    have ht : t < 8 * N.val := by simp [toBytes, hs1] at h1; exact h1
    simp only [toBytes, integerToOctets, List.getElem_map, List.getElem_range]
    have := hs2 t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, show (256 : Nat) ^ (8 * N.val - 1 - t) = 2^(8 * (8 * N.val - 1 - t)) by
      rw [pow_mul]; norm_num]

/-- Octet `j` of `u64::to_le_bytes`. -/
theorem to_le_bytes_getD (x : Std.U64) (a : Array Std.U8 8#usize)
    (ha : a.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) (j : Nat) (hj : j < 8) :
    (a.val.getD j 0#u8).val = x.val / 2^(8*j) % 256 := by
  have hlen : x.bv.toLEBytes.length = 8 := by simp
  have h := toLEBytes_getElem j _ x.bv (by omega)
  rw [ha, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  exact h

/-- The `limbs_to_le_bytes` loop: octet `t` of the output is the value's base-256 digit `t`. -/
theorem limbs_to_le_bytes_loop_spec {N : Std.Usize} (value : Array Std.U64 N) (out : Slice Std.U8)
    (hout : out.val.length = 8 * N.val) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hinv : ∀ t < 8 * i.val, (out.val.getD t 0#u8).val = val value / 2^(8 * t) % 256) :
    le_bytes.limbs_to_le_bytes_loop value out i ⦃ s => s.val.length = 8 * N.val ∧
      ∀ t < 8 * N.val, (s.val.getD t 0#u8).val = val value / 2^(8 * t) % 256 ⦄ := by
  unfold le_bytes.limbs_to_le_bytes_loop
  apply loop.spec_decr_nat (fun (y : Slice Std.U8 × Std.Usize) => N.val - y.2.val)
    (fun y => y.1.val.length = 8 * N.val ∧ y.2.val ≤ N.val ∧ ∀ t < 8 * y.2.val,
      (y.1.val.getD t 0#u8).val = val value / 2^(8 * t) % 256)
  · rintro ⟨out, i⟩ ⟨hout, hi, hinv⟩
    simp only at hout hi hinv ⊢
    unfold le_bytes.limbs_to_le_bytes_loop.body
    have hmax : out.val.length ≤ Usize.max := out.property
    have hol : out.length = out.val.length := rfl
    split
    · have hlt : i.val < N.val := by scalar_tac
      step as ⟨x, hx⟩
      have hxv : x.val = val value / 2^(64 * i.val) % 2^64 := by
        rw [hx, getElem_eq_getD _ _ (by simp; omega)]
        exact (limbSum_limb _ _ _ (by omega)).symm
      step as ⟨a, ha⟩
      step as ⟨k, hkv⟩
      step as ⟨b0, hb0⟩
      step as ⟨o1, ho1⟩
      have l1 : o1.val.length = 8 * N.val := by rw [ho1]; simpa using hout
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      step as ⟨o2, ho2⟩
      have l2 : o2.val.length = 8 * N.val := by rw [ho2]; simpa using l1
      step as ⟨b2, hb2⟩
      step as ⟨k2, hk2⟩
      step as ⟨o3, ho3⟩
      have l3 : o3.val.length = 8 * N.val := by rw [ho3]; simpa using l2
      step as ⟨b3, hb3⟩
      step as ⟨k3, hk3⟩
      step as ⟨o4, ho4⟩
      have l4 : o4.val.length = 8 * N.val := by rw [ho4]; simpa using l3
      step as ⟨b4, hb4⟩
      step as ⟨k4, hk4⟩
      step as ⟨o5, ho5⟩
      have l5 : o5.val.length = 8 * N.val := by rw [ho5]; simpa using l4
      step as ⟨b5, hb5⟩
      step as ⟨k5, hk5⟩
      step as ⟨o6, ho6⟩
      have l6 : o6.val.length = 8 * N.val := by rw [ho6]; simpa using l5
      step as ⟨b6, hb6⟩
      step as ⟨k6, hk6⟩
      step as ⟨o7, ho7⟩
      have l7 : o7.val.length = 8 * N.val := by rw [ho7]; simpa using l6
      step as ⟨b7, hb7⟩
      step as ⟨k7, hk7⟩
      step as ⟨o8, ho8⟩
      have l8 : o8.val.length = 8 * N.val := by rw [ho8]; simpa using l7
      step as ⟨i', hi'⟩
      have hall : o8.val = (((((((out.val.set (8 * i.val) (a.val.getD 0 0#u8)).set (8 * i.val + 1)
          (a.val.getD 1 0#u8)).set (8 * i.val + 2) (a.val.getD 2 0#u8)).set (8 * i.val + 3)
          (a.val.getD 3 0#u8)).set (8 * i.val + 4) (a.val.getD 4 0#u8)).set (8 * i.val + 5)
          (a.val.getD 5 0#u8)).set (8 * i.val + 6) (a.val.getD 6 0#u8)).set (8 * i.val + 7)
          (a.val.getD 7 0#u8) := by
        have hget : ∀ (j : Nat) (h : j < a.val.length), a.val[j] = a.val.getD j 0#u8 :=
          fun j h => (List.getD_eq_getElem _ _ h).symm
        simp only [ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, Slice.set_val_eq, hk7, hk6, hk5, hk4,
          hk3, hk2, hk1, hkv, hb0.trans (hget 0 _), hb1.trans (hget 1 _), hb2.trans (hget 2 _),
          hb3.trans (hget 3 _), hb4.trans (hget 4 _), hb5.trans (hget 5 _), hb6.trans (hget 6 _),
          hb7.trans (hget 7 _)]
      refine ⟨by rw [hall]; simpa using hout, by scalar_tac, ?_, by scalar_tac⟩
      intro t ht
      rw [hi'] at ht
      rw [hall, set8_getD out.val (8 * i.val) (fun j => a.val.getD j 0#u8) (by omega) t]
      split
      · rename_i hr
        rw [to_le_bytes_getD x a (by rw [ha]) _ (by omega), hxv,
          show (256 : Nat) = 2^8 by norm_num, limb_bits _ _ _ _ (by omega)]
        congr 3
        omega
      · exact hinv t (by omega)
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hout, fun t ht => hinv t (by omega)⟩
  · exact ⟨hout, hi, hinv⟩

/-- **`limbs_to_le_bytes`**: SEC 1's `8 N` octets of the value in reverse order, the value's
`8 N` little-endian octets. -/
theorem limbs_to_le_bytes_spec {N : Std.Usize} (value : Array Std.U64 N) (out : Slice Std.U8)
    (hlen : out.val.length = 8 * N.val) :
    le_bytes.limbs_to_le_bytes value out ⦃ s =>
      toBytes s = (integerToOctets (val value) (8 * N.val)).reverse ⦄ := by
  unfold le_bytes.limbs_to_le_bytes
  have hmax : out.val.length ≤ Usize.max := out.property
  step as ⟨n, hn⟩
  have hlenn : Slice.len out = n := UScalar.eq_of_val_eq (by rw [Slice.len_val, hn]; exact hlen)
  step
  step with limbs_to_le_bytes_loop_spec value out hlen 0#usize (by simp)
    (by intro t ht; simp at ht) as ⟨s, hs1, hs2⟩
  apply List.ext_getElem
  · simp [toBytes, integerToOctets, hs1]
  · intro t h1 h2
    have ht : t < 8 * N.val := by simp [toBytes, hs1] at h1; exact h1
    simp only [toBytes, integerToOctets, List.getElem_map, List.getElem_reverse,
      List.getElem_range, List.length_map, List.length_range]
    have := hs2 t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, show 8 * N.val - 1 - (8 * N.val - 1 - t) = t by omega,
      show (256 : Nat) ^ t = 2^(8 * t) by rw [pow_mul]; norm_num]

section
variable {F : Type} {N : Std.Usize} (inst : element.FieldParams F N) (m : modulus.Modulus N)
  (hm : inst.MODULUS = ok m) (hv : Valid m) [NeZero (val m.p)]

include hm hv in
/-- `Fe::from_be_bytes`: the element of SEC 1's integer of `8 N` big-endian octets, with a mask
that says whether it is below `p`, as SEC 1 v2.0 §2.3.6 asks. -/
theorem fe_from_be_bytes_spec (bytes : Slice Std.U8) (hlen : bytes.val.length = 8 * N.val) :
    element.Fe.from_be_bytes inst bytes ⦃ r => IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ octetsToInteger (toBytes bytes) < val m.p) ∧
      Repr m r.1 (if octetsToInteger (toBytes bytes) < val m.p
        then Fp.ofNat (octetsToInteger (toBytes bytes)) else 0) ⦄ := by
  unfold element.Fe.from_be_bytes
  step with limbs_from_be_bytes_spec bytes hlen as ⟨v, hv1⟩
  rw [← hv1]
  exact fe_from_canonical_spec inst m hm hv v

include hm hv in
/-- The same in the specification's terms: valid octets give the element of `Fp.ofOctets?` and a
nonzero mask, and invalid ones a zero mask. -/
theorem fe_from_be_bytes_ofOctets (bytes : Slice Std.U8) (hlen : bytes.val.length = 8 * N.val) :
    element.Fe.from_be_bytes inst bytes ⦃ r => IsMask r.2 ∧
      match Fp.ofOctets? (p := val m.p) (toBytes bytes) with
      | some e => r.2.val ≠ 0 ∧ Repr m r.1 e
      | none => r.2.val = 0 ⦄ := by
  apply WP.spec_mono (fe_from_be_bytes_spec inst m hm hv bytes hlen)
  rintro ⟨x, c⟩ ⟨hc, hiff, hx⟩
  refine ⟨hc, ?_⟩
  by_cases h : octetsToInteger (toBytes bytes) < val m.p
  · have hsome : Fp.ofOctets? (p := val m.p) (toBytes bytes)
        = some ⟨octetsToInteger (toBytes bytes), h⟩ := by simp [Fp.ofOctets?, h]
    rw [hsome]
    rw [ite_eq_left h] at hx
    refine ⟨hiff.mpr h, ?_⟩
    have : (Fp.ofNat (octetsToInteger (toBytes bytes)) : Fp (val m.p))
        = ⟨octetsToInteger (toBytes bytes), h⟩ := fp_ext (Nat.mod_eq_of_lt h)
    rw [← this]; exact hx
  · have hnone : Fp.ofOctets? (p := val m.p) (toBytes bytes) = none := by
      simp [Fp.ofOctets?, h]
    rw [hnone]
    by_contra hne
    exact h (hiff.mp hne)

include hm hv in
/-- `Fe::write_be_bytes`: SEC 1's `8 N` octets of the element's value (SEC 1 v2.0 §2.3.5 at
`mlen = 8 N`). -/
theorem fe_write_be_bytes_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a)
    (out : Slice Std.U8) (hlen : out.val.length = 8 * N.val) :
    element.Fe.write_be_bytes inst x out ⦃ s => toBytes s = integerToOctets a.val (8 * N.val) ⦄ := by
  unfold element.Fe.write_be_bytes
  step with fe_to_canonical_spec inst m hm hv x a hx as ⟨v, hv1⟩
  rw [← hv1]
  exact limbs_to_be_bytes_spec v out hlen

end

end ecc_field
