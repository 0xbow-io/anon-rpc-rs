/-
RFC 7748 §5's octet encodings against the extracted code's arrays: `decodeLittleEndian`,
`decodeScalar25519` against `x25519::clamp`, `decodeUCoordinate` against the 255-bit value
`from_bytes` reads, and `encodeUCoordinate` against an array whose little-endian value is the
canonical element.
-/
import X25519.Proofs.LadderCode

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery

theorem field_bytes_eq : ecc_25519.field.FIELD_BYTES = 32#usize := by
  unfold ecc_25519.field.FIELD_BYTES; rfl

theorem decode_foldl (l : Bytes) :
    ∀ a n, (l.zipIdx n).foldl (fun acc (x : UInt8 × Nat) => acc + x.1.toNat * 2 ^ (8 * x.2)) a =
      a + 2 ^ (8 * n) * leU l := by
  induction l with
  | nil => intro a n; simp [leU]
  | cons x l ih =>
    intro a n
    rw [List.zipIdx_cons, List.foldl_cons, ih]
    show _ = a + 2 ^ (8 * n) * (x.toNat + 256 * leU l)
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, pow_add]
    ring

theorem decodeLittleEndian_eq (l : Bytes) (h : l.length = 32) :
    decodeLittleEndian 255 l = leU l := by
  unfold decodeLittleEndian
  rw [show (255 + 7) / 8 = 32 from rfl, List.take_of_length_le (by omega), decode_foldl]
  simp

theorem leU_append (a b : Bytes) : leU (a ++ b) = leU a + 256 ^ a.length * leU b := by
  induction a with
  | nil => simp [leU]
  | cons x a ih =>
    show x.toNat + 256 * leU (a ++ b) = (x.toNat + 256 * leU a) + 256 ^ (a.length + 1) * leU b
    rw [ih, pow_succ]; ring

theorem leU_lt (l : Bytes) : leU l < 256 ^ l.length := by
  induction l with
  | nil => simp [leU]
  | cons x l ih =>
    show x.toNat + 256 * leU l < 256 ^ (l.length + 1)
    have := x.toNat_lt
    rw [pow_succ]; omega

/-- `leU` of a 32-octet string: the low 31 octets and the top one. -/
theorem leU_split (l : Bytes) (h : l.length = 32) :
    leU l = leU (l.take 31) + 2 ^ 248 * (l.getD 31 0).toNat := by
  conv_lhs => rw [← List.take_append_drop 31 l]
  rw [leU_append, List.length_take, show min 31 l.length = 31 by omega,
    show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num]
  have hd : l.drop 31 = [l.getD 31 0] := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp at h2
      simp [List.getD_eq_getElem?_getD, h, show i = 0 by omega]
  rw [hd]
  simp [leU]

theorem mod_split (A x : Nat) (hA : A < 2 ^ 248) :
    (A + 2 ^ 248 * x) % 2 ^ 255 = A + 2 ^ 248 * (x % 128) := by
  have hx := Nat.mod_add_div x 128
  have h255 : (2 : Nat) ^ 255 = 2 ^ 248 * 128 := by norm_num
  have h1 : A + 2 ^ 248 * x = (A + 2 ^ 248 * (x % 128)) + 2 ^ 255 * (x / 128) := by
    conv_lhs => rw [← hx]
    rw [h255]; ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hm : x % 128 ≤ 127 := by omega
  have := Nat.mul_le_mul_left (2 ^ 248) hm
  rw [h255]; omega

/-- RFC 7748 §5's `decodeUCoordinate(u, 255)`: the octets' value with bit 255 masked. -/
theorem decodeUCoordinate_eq (u : Array Std.U8 32#usize) :
    decodeUCoordinate 255 (octets u) = leNat u % 2 ^ 255 := by
  have hlen : (octets u).length = 32 := by simp [octets]
  show decodeLittleEndian 255 ((octets u).set 31 ((octets u).getD 31 0 &&& UInt8.ofNat 127)) = _
  rw [decodeLittleEndian_eq _ (by simp [hlen]), leU_split _ (by simp [hlen]),
    leNat_eq, ← leU_map, show u.val.map w8 = octets u from rfl,
    leU_split _ hlen, List.take_set_of_le (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_set_self (by simp [hlen])]
  simp only [Option.getD_some]
  have hA := leU_lt ((octets u).take 31)
  rw [List.length_take, hlen, show min 31 32 = 31 from rfl,
    show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num] at hA
  rw [mod_split _ _ hA, UInt8.toNat_and, show (UInt8.ofNat 127).toNat = 127 from rfl,
    show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- RFC 7748 §5's `encodeUCoordinate(u, 255)`: the 32 octets whose little-endian value is
`u`. -/
theorem encodeUCoordinate_eq {q : Nat} [NeZero q] (out : Array Std.U8 32#usize) (y : Fp q)
    (h : leNat out = y.val) : octets out = encodeUCoordinate 255 y := by
  unfold encodeUCoordinate
  apply List.ext_getElem
  · simp [octets]
  · intro i h1 h2
    simp only [octets, List.getElem_map, List.getElem_range]
    have hi : i < out.val.length := by simpa [octets] using h1
    rw [w8_eq_ofNat, ← h, leNat_eq, leL_byte _ _ hi, getElem!_pos out.val i hi]

theorem w8_and (x y : Std.U8) : w8 (x &&& y) = w8 x &&& w8 y := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_and, w8_toNat, w8_toNat, w8_toNat, UScalar.val_and]

theorem w8_or (x y : Std.U8) : w8 (x ||| y) = w8 x ||| w8 y := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_or, w8_toNat, w8_toNat, w8_toNat, UScalar.val_or]

theorem clamp_top_bit (v : Nat) : ((v &&& 127) ||| 64) / 2 ^ 6 % 2 = 1 := by
  have h : ((v &&& 127) ||| 64).testBit 6 = true := by
    rw [Nat.testBit_or, show (64 : Nat).testBit 6 = true by decide, Bool.or_true]
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  simpa using h

theorem clamp_low_bit (v j : Nat) (hj : j < 3) : (v &&& 248) / 2 ^ j % 2 = 0 := by
  have h : (v &&& 248).testBit j = false := by
    rw [Nat.testBit_and]
    interval_cases j <;> simp [show (248 : Nat).testBit 0 = false by decide,
      show (248 : Nat).testBit 1 = false by decide, show (248 : Nat).testBit 2 = false by decide]
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have := Nat.mod_lt ((v &&& 248) / 2 ^ j) (show 0 < 2 by norm_num)
  simp at h; omega

/-- `x25519::clamp` is RFC 7748 §5's `decodeScalar25519`, and the clamped scalar has bit 254
set and bits 2 to 0 clear. -/
theorem clamp_spec (k : Array Std.U8 32#usize) :
    x25519.clamp k ⦃ kc => Ecc.Spec.X25519.decodeScalar25519 (octets k) = leNat kc ∧
      bit (leNat kc) 254 = 1 ∧ bit (leNat kc) 0 = 0 ∧ bit (leNat kc) 1 = 0 ∧
      bit (leNat kc) 2 = 0 ⦄ := by
  unfold x25519.clamp
  rw [field_bytes_eq]
  simp only [lift, bind_ok]
  step as ⟨k0, hk0⟩
  step as ⟨s1, hs1⟩
  step as ⟨i2, hi2⟩
  step as ⟨k31, hk31⟩
  step as ⟨s2, hs2⟩
  step as ⟨k31', hk31'⟩
  step as ⟨s3, hs3⟩
  have hi31 : i2.val = 31 := by scalar_tac
  have hlen : k.val.length = 32 := by simp
  have hk0' : k0 = k.val[0]! := by rw [hk0, getElem!_pos]
  have hk31v : k31 = k.val[31]! := by
    rw [hk31, getElem!_pos k.val 31 (by simp)]
    simp [hs1, hi31, List.getElem_set]
  have hk31'v : k31' = k31 &&& 127#u8 := by
    rw [hk31']
    simp [hs2, hi31, List.getElem_set]
  have hval : s3.val =
      ((k.val.set 0 (k0 &&& 248#u8)).set 31 (k31 &&& 127#u8)).set 31 (k31' ||| 64#u8) := by
    simp [hs3, hs2, hs1, hi31]
  have hb31 : (s3.val[31]!).val = ((k.val[31]!).val &&& 127) ||| 64 := by
    rw [hval, x25519.getElem!_set_eq _ _ _ _ (by simp), if_pos rfl, UScalar.val_or, hk31'v,
      UScalar.val_and, hk31v]; rfl
  have hb0 : (s3.val[0]!).val = (k.val[0]!).val &&& 248 := by
    rw [hval, x25519.getElem!_set_eq _ _ _ _ (by simp), if_neg (by omega),
      x25519.getElem!_set_eq _ _ _ _ (by simp), if_neg (by omega),
      x25519.getElem!_set_eq _ _ _ _ (by simp), if_pos rfl, UScalar.val_and, hk0']; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Ecc.Spec.X25519.decodeScalar25519
    dsimp only
    rw [show Ecc.Spec.X25519.bits = 255 from rfl, decodeLittleEndian_eq _ (by simp [octets]), leNat_eq, ← leU_map]
    congr 1
    rw [hval]
    simp only [octets, List.map_set, List.set_set, w8_and, w8_or, hk31'v, hk0', hk31v]
    have e1 : w8 248#u8 = 248 := rfl
    have e2 : w8 127#u8 = 127 := rfl
    have e3 : w8 64#u8 = 64 := rfl
    congr 1
    · simp [List.getD_eq_getElem?_getD, hlen, e1]
    · simp [List.getD_eq_getElem?_getD, hlen, e2, e3]
  · have := x25519.kbit_eq s3 254 (by omega)
    unfold x25519.kbit at this
    rw [this, show 254 / 8 = 31 from rfl, show 254 % 8 = 6 from rfl, hb31]
    exact clamp_top_bit _
  · have := x25519.kbit_eq s3 0 (by omega)
    unfold x25519.kbit at this
    rw [this, show 0 / 8 = 0 from rfl, show 0 % 8 = 0 from rfl, hb0]
    exact clamp_low_bit _ 0 (by omega)
  · have := x25519.kbit_eq s3 1 (by omega)
    unfold x25519.kbit at this
    rw [this, show 1 / 8 = 0 from rfl, show 1 % 8 = 1 from rfl, hb0]
    exact clamp_low_bit _ 1 (by omega)
  · have := x25519.kbit_eq s3 2 (by omega)
    unfold x25519.kbit at this
    rw [this, show 2 / 8 = 0 from rfl, show 2 % 8 = 2 from rfl, hb0]
    exact clamp_low_bit _ 2 (by omega)

end x25519
