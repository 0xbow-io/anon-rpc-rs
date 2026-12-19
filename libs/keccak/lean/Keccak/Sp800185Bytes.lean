import Keccak.Spec.Sp800185

/-!
# SP 800-185's encodings and functions on byte strings

SP 800-185 section 2 specifies its encodings on bit strings, and every one of them is a whole
number of bytes. Implementations, keccak-kmac's among them, compute them as byte strings, so the
encodings here are byte lists in the shape keccak-kmac's `left_encode`, `right_encode`,
`encode_string` and `bytepad` build, and each is proved to have the bits of the specification's
encoding. cSHAKE, KMAC and KMACXOF on bytes are then KECCAK[c] of one byte string followed by the
two suffix bits `00` (SP 800-185 sections 3.3, 4.3 and 4.3.1), the form a byte-oriented sponge
absorbs.

The encodings take every natural number, not only those below `2^2040` (SP 800-185 section 2.3.1)
or the `u128` values keccak-kmac encodes: the count byte holds `n mod 256` on both sides, so the
equalities need no range hypothesis. `byteLen_le_sixteen` is the bound keccak-kmac's 16-byte
buffer relies on.
-/

namespace Keccak.Sp800185Bytes

open Keccak.Spec Keccak.Spec.Bytes

/-- The byte string of a list of bytes. -/
def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `n` of SP 800-185 section 2.3.1, step 1: the least `n ≥ 1` with `2^(8n) > x`. -/
def byteLen (x : Nat) : Nat := if x < 256 then 1 else byteLen (x / 256) + 1
termination_by x
decreasing_by omega

/-- `x` in `n` bytes, most significant first (SP 800-185 section 2.3.1, steps 2 and 3): byte `i`
is `x >>> 8(n-1-i)` truncated to a byte, as keccak-kmac reads it from `x.to_be_bytes()`. -/
def beBytes (x : Nat) : (n : Nat) → List UInt8
  | 0 => []
  | n + 1 => beBytes (x >>> 8) n ++ [UInt8.ofNat x]

/-- `left_encode(x)` on bytes (SP 800-185 section 2.3.1): the count byte `n`, then `x` in `n`
bytes. -/
def leftEncodeBytes (x : Nat) : List UInt8 :=
  UInt8.ofNat (byteLen x) :: beBytes x (byteLen x)

/-- `right_encode(x)` on bytes (SP 800-185 section 2.3.1): `x` in `n` bytes, then the count byte
`n`. -/
def rightEncodeBytes (x : Nat) : List UInt8 :=
  beBytes x (byteLen x) ++ [UInt8.ofNat (byteLen x)]

/-- `encode_string(S)` on bytes (SP 800-185 section 2.3.2): `left_encode` of the bit length
`8·|S|`, then `S`. -/
def encodeStringBytes (S : List UInt8) : List UInt8 :=
  leftEncodeBytes (8 * S.length) ++ S

/-- `bytepad(X, w)` on bytes (SP 800-185 section 2.3.3): `left_encode(w) || X` is already a whole
number of bytes, so step 2 appends nothing, and step 3's zero bytes reach the next multiple of
`w`, as keccak-kmac's `zero_pad_block` does from a block boundary with `w` its rate. -/
def bytepadBytes (X : List UInt8) (w : Nat) : List UInt8 :=
  let z := leftEncodeBytes w ++ X
  z ++ List.replicate ((w - z.length % w) % w) 0

/-- The ASCII bytes of "KMAC", the function name KMAC passes to cSHAKE (SP 800-185 section 4.3). -/
def kmacName : List UInt8 := [0x4b, 0x4d, 0x41, 0x43]

/-! ## The byte count and the big-endian bytes

keccak-kmac's `byte_len` raises `n` from 1 while `x >> 8n ≠ 0`, stopping at 16, and reads byte
`i` of `x` in `n` bytes as `x.to_be_bytes()[16 - n + i]`. These state the facts that loop and that
read need: `byteLen x` is the least `n ≥ 1` with `x < 2^(8n)`, it is at most 16 for a `u128`, and
byte `i` of `beBytes x n` is `x >>> 8(n-1-i)` truncated to a byte. -/

theorem byteLen_pos (x : Nat) : 1 ≤ byteLen x := by
  unfold byteLen; split <;> omega

theorem pow_succ_eight (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem lt_pow_byteLen (x : Nat) : x < 2 ^ (8 * byteLen x) := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [byteLen]
    split
    · simpa
    · have := ih (x / 256) (by omega)
      rw [pow_succ_eight]
      omega

theorem pow_le_of_lt_byteLen (x m : Nat) (h1 : 1 ≤ m) (h2 : m < byteLen x) :
    2 ^ (8 * m) ≤ x := by
  induction x using Nat.strongRecOn generalizing m with
  | _ x ih =>
    rw [byteLen] at h2
    split at h2
    · omega
    · rcases Nat.lt_or_ge m 2 with hm | hm
      · rw [show m = 1 by omega]; simp; omega
      · have := ih (x / 256) (by omega) (m - 1) (by omega) (by omega)
        rw [show m = (m - 1) + 1 by omega, pow_succ_eight]
        omega

/-- keccak-kmac encodes `u128` values in at most 16 bytes, so its `byte_len` never stops at its
bound before the least `n`. -/
theorem byteLen_le_sixteen (x : Nat) (h : x < 2 ^ 128) : byteLen x ≤ 16 := by
  rcases Nat.lt_or_ge 16 (byteLen x) with h1 | h1
  · have := pow_le_of_lt_byteLen x 16 (by omega) h1
    omega
  · exact h1

theorem length_beBytes (x n : Nat) : (beBytes x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem getElem_beBytes (x n i : Nat) (h : i < (beBytes x n).length) :
    (beBytes x n)[i] = UInt8.ofNat (x >>> (8 * (n - 1 - i))) := by
  induction n generalizing x with
  | zero => simp [beBytes] at h
  | succ n ih =>
    simp only [beBytes]
    rw [List.getElem_append]
    split
    · rename_i hi
      have := length_beBytes (x >>> 8) n
      rw [ih, ← Nat.shiftRight_add]
      congr 2
      omega
    · rename_i hi
      have hi' : i = n := by
        have := length_beBytes x (n + 1)
        have := length_beBytes (x >>> 8) n
        omega
      subst hi'
      simp

/-! ## Bits of byte strings -/

theorem toBits_size (M : ByteArray) : (toBits M).size = 8 * M.size := by
  simp [toBits, h2b, Bits.trunc]

theorem ofList_size (l : List UInt8) : (ofList l).size = l.length := by
  simp [ofList, ByteArray.size]

theorem ofList_data (M : ByteArray) : ofList M.data.toList = M := by
  simp [ofList]

theorem ofList_append (a b : List UInt8) : ofList (a ++ b) = ofList a ++ ofList b := by
  apply ByteArray.ext
  simp [ofList, ByteArray.data_append]

theorem getElem_toBits (M : ByteArray) (k : Nat) (h : k < (toBits M).size) :
    (toBits M)[k] = (M[k / 8]'(by rw [toBits_size] at h; omega)).toNat.testBit (k % 8) := by
  simp [toBits, h2b, Bits.trunc]

theorem toBits_append (A B : ByteArray) : toBits (A ++ B) = toBits A ++ toBits B := by
  apply Array.ext
  · simp [toBits_size, ByteArray.size_append]; omega
  · intro k h1 h2
    have hs : (A ++ B).size = A.size + B.size := ByteArray.size_append
    rw [toBits_size, hs] at h1
    rw [getElem_toBits, Array.getElem_append]
    split
    · rename_i h
      rw [toBits_size] at h
      rw [getElem_toBits, ByteArray.getElem_append_left (by omega)]
    · rename_i h
      rw [toBits_size] at h
      rw [getElem_toBits, ByteArray.getElem_append_right (by omega)]
      have e1 : (k - (toBits A).size) / 8 = k / 8 - A.size := by rw [toBits_size]; omega
      have e2 : (k - (toBits A).size) % 8 = k % 8 := by rw [toBits_size]; omega
      simp only [e1, e2]

theorem getElem_ofList (l : List UInt8) (i : Nat) (h : i < (ofList l).size) :
    (ofList l)[i] = l[i]'(by rw [ofList_size] at h; exact h) := rfl

theorem toBits_nil : toBits (ofList []) = #[] := by
  apply Array.ext
  · simp [toBits_size, ofList_size]
  · intro k h1 _
    simp [toBits_size, ofList_size] at h1

theorem enc8_toNat_ofNat (n : Nat) : enc8 (UInt8.ofNat n).toNat = enc8 n := by
  unfold enc8
  apply Array.ext
  · simp
  · intro j h1 _
    have hj : j < 8 := by simpa using h1
    simp only [Array.getElem_ofFn, UInt8.toNat_ofNat']
    rw [Nat.testBit_mod_two_pow]
    simp [hj]

theorem toBits_singleton (u : UInt8) : toBits (ofList [u]) = enc8 u.toNat := by
  apply Array.ext
  · simp [toBits_size, ofList_size, enc8]
  · intro k h1 h2
    have hk : k < 8 := by simpa [enc8] using h2
    rw [getElem_toBits, getElem_ofList]
    have e1 : k / 8 = 0 := Nat.div_eq_of_lt hk
    have e2 : k % 8 = k := Nat.mod_eq_of_lt hk
    simp only [e1, e2]
    simp [enc8]

theorem toBits_cons (u : UInt8) (l : List UInt8) :
    toBits (ofList (u :: l)) = enc8 u.toNat ++ toBits (ofList l) := by
  rw [show u :: l = [u] ++ l from rfl, ofList_append, toBits_append, toBits_singleton]

theorem toBits_zeros (k : Nat) : toBits (ofList (List.replicate k 0)) = Bits.zeros (8 * k) := by
  apply Array.ext
  · simp [toBits_size, ofList_size, Bits.zeros]
  · intro i h1 _
    rw [getElem_toBits, getElem_ofList]
    simp [Bits.zeros]

theorem foldl_append (L : List Bits) (acc : Bits) :
    L.foldl (· ++ ·) acc = acc ++ L.foldl (· ++ ·) #[] := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (#[] ++ a)]
    simp [Array.append_assoc]

/-- The bytes of a list of base-256 digits are the concatenated `enc8` of SP 800-185 section
2.3.1, step 3. -/
theorem toBits_digits (ds : List Nat) :
    toBits (ofList (ds.map UInt8.ofNat)) = (ds.map enc8).foldl (· ++ ·) #[] := by
  induction ds with
  | nil => simp [toBits_nil]
  | cons d ds ih =>
    rw [List.map_cons, toBits_cons, ih, enc8_toNat_ofNat, List.map_cons, List.foldl_cons,
      foldl_append (acc := #[] ++ enc8 d), Array.empty_append]

theorem ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.1
  simp [UInt8.toNat_ofNat']

theorem base256_bytes (x : Nat) :
    (base256 x).map UInt8.ofNat = beBytes x (byteLen x) ∧ (base256 x).length = byteLen x := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [base256, byteLen]
    split
    · simp [beBytes]
    · obtain ⟨h1, h2⟩ := ih (x / 256) (by omega)
      have e : x >>> 8 = x / 256 := Nat.shiftRight_eq_div_pow x 8
      refine ⟨?_, ?_⟩
      · rw [beBytes, e, List.map_append, h1]
        simp [ofNat_mod]
      · simp [h2]

/-! ## The encodings (SP 800-185 section 2.3) -/

theorem leftEncode_bytes (x : Nat) : toBits (ofList (leftEncodeBytes x)) = leftEncode x := by
  obtain ⟨h1, h2⟩ := base256_bytes x
  rw [leftEncodeBytes, toBits_cons, enc8_toNat_ofNat, ← h1, toBits_digits, ← h2]
  rfl

theorem rightEncode_bytes (x : Nat) : toBits (ofList (rightEncodeBytes x)) = rightEncode x := by
  obtain ⟨h1, h2⟩ := base256_bytes x
  rw [rightEncodeBytes, ofList_append, toBits_append, toBits_singleton, enc8_toNat_ofNat, ← h1,
    toBits_digits, ← h2]
  rfl

theorem encodeString_bytes (S : List UInt8) :
    toBits (ofList (encodeStringBytes S)) = encodeString (toBits (ofList S)) := by
  rw [encodeStringBytes, ofList_append, toBits_append, leftEncode_bytes, encodeString, toBits_size,
    ofList_size]

/-- SP 800-185 section 2.3.3, step 3 appends `-len mod w` zero bytes, which `bytepadBytes` writes
in natural numbers. -/
theorem neg_emod_toNat (m w : Nat) : ((-(m : Int)) % (w : Int)).toNat = (w - m % w) % w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have hr : m % w < w := Nat.mod_lt _ hw
    have hm : m = w * (m / w) + m % w := (Nat.div_add_mod m w).symm
    have key : (-(m : Int)) % w = (((w - m % w) % w : Nat) : Int) := by
      rw [Int.natCast_emod, ← Int.add_mul_emod_self_left (-(m : Int)) w ((m / w : Nat) + 1)]
      congr 1
      rw [Int.mul_add, Int.mul_one]
      omega
    rw [key, Int.toNat_natCast]

theorem bytepad_bytes (X : List UInt8) (w : Nat) :
    toBits (ofList (bytepadBytes X w)) = bytepad (toBits (ofList X)) w := by
  have hl : (leftEncode w).size = 8 * (leftEncodeBytes w).length := by
    rw [← leftEncode_bytes, toBits_size, ofList_size]
  simp only [bytepadBytes, bytepad, ofList_append, toBits_append, toBits_zeros, leftEncode_bytes,
    Array.size_append, toBits_size, ofList_size, List.length_append, hl]
  have h0 : ((-((8 * (leftEncodeBytes w).length + 8 * X.length : Nat) : Int)) % 8).toNat = 0 := by
    omega
  have h1 : (8 * (leftEncodeBytes w).length + 8 * X.length + 0) / 8 =
      (leftEncodeBytes w).length + X.length := by
    omega
  have hz : Bits.zeros 0 = #[] := rfl
  have hs : (Bits.zeros 0).size = 0 := rfl
  rw [h0, hs, h1, neg_emod_toNat, hz, Array.append_empty]

/-- bytepad ends on a multiple of `w` (SP 800-185 section 2.3.3), so after KMAC's first bytepad
the sponge is at a block boundary again and the key's bytepad pads from there. -/
theorem bytepadBytes_length_mod (X : List UInt8) (w : Nat) (hw : 0 < w) :
    (bytepadBytes X w).length % w = 0 := by
  unfold bytepadBytes
  generalize leftEncodeBytes w ++ X = z
  simp only [List.length_append, List.length_replicate]
  generalize z.length = a
  have hm := Nat.div_add_mod a w
  have hr : a % w < w := Nat.mod_lt _ hw
  rcases Nat.eq_zero_or_pos (a % w) with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero, h]
  · rw [Nat.mod_eq_of_lt (by omega : w - a % w < w)]
    have e : a + (w - a % w) = w * (a / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_mod_right]

/-! ## cSHAKE, KMAC and KMACXOF (SP 800-185 sections 3.3, 4.3 and 4.3.1) -/

theorem isEmpty_toBits (M : ByteArray) : (toBits M).isEmpty = decide (M.size = 0) := by
  rw [Bool.eq_iff_iff, Array.isEmpty_iff_size_eq_zero, toBits_size, decide_eq_true_iff]
  omega

theorem ascii_kmac_bytes : ascii "KMAC" = toBits (ofList kmacName) := by
  decide +kernel

/-- cSHAKE128 with an empty function name and customization string is SHAKE128
(SP 800-185 section 3.3, step 1). -/
theorem cshake128_bytes_empty (X N S : ByteArray) (outLen : Nat) (hN : N.size = 0)
    (hS : S.size = 0) : Spec.Bytes.cshake128 X outLen N S = Spec.Bytes.shake128 X outLen := by
  simp [Spec.Bytes.cshake128, Spec.cshake128, Spec.Bytes.shake128, ofBits, isEmpty_toBits, hN, hS]

/-- cSHAKE256 with an empty function name and customization string is SHAKE256
(SP 800-185 section 3.3, step 1). -/
theorem cshake256_bytes_empty (X N S : ByteArray) (outLen : Nat) (hN : N.size = 0)
    (hS : S.size = 0) : Spec.Bytes.cshake256 X outLen N S = Spec.Bytes.shake256 X outLen := by
  simp [Spec.Bytes.cshake256, Spec.cshake256, Spec.Bytes.shake256, ofBits, isEmpty_toBits, hN, hS]

/-- cSHAKE128 on bytes, otherwise (SP 800-185 section 3.3, step 2):
`KECCAK[256](bytepad(encode_string(N) || encode_string(S), 168) || X || 00, 8·outLen)`. -/
theorem cshake128_bytes (X N S : ByteArray) (outLen : Nat) (h : N.size ≠ 0 ∨ S.size ≠ 0) :
    Spec.Bytes.cshake128 X outLen N S =
      ofBits (keccakC 256
        (toBits (ofList (bytepadBytes
            (encodeStringBytes N.data.toList ++ encodeStringBytes S.data.toList) 168) ++ X) ++
          #[false, false])
        (8 * outLen)) := by
  have hne : ((toBits N).isEmpty && (toBits S).isEmpty) = false := by
    simp only [isEmpty_toBits]; cases h <;> simp [*]
  simp only [Spec.Bytes.cshake128, Spec.cshake128, hne, Bool.false_eq_true, ↓reduceIte]
  rw [toBits_append, bytepad_bytes, ofList_append, toBits_append, encodeString_bytes,
    encodeString_bytes, ofList_data, ofList_data]
  rfl

/-- cSHAKE256 on bytes, otherwise (SP 800-185 section 3.3, step 2):
`KECCAK[512](bytepad(encode_string(N) || encode_string(S), 136) || X || 00, 8·outLen)`. -/
theorem cshake256_bytes (X N S : ByteArray) (outLen : Nat) (h : N.size ≠ 0 ∨ S.size ≠ 0) :
    Spec.Bytes.cshake256 X outLen N S =
      ofBits (keccakC 512
        (toBits (ofList (bytepadBytes
            (encodeStringBytes N.data.toList ++ encodeStringBytes S.data.toList) 136) ++ X) ++
          #[false, false])
        (8 * outLen)) := by
  have hne : ((toBits N).isEmpty && (toBits S).isEmpty) = false := by
    simp only [isEmpty_toBits]; cases h <;> simp [*]
  simp only [Spec.Bytes.cshake256, Spec.cshake256, hne, Bool.false_eq_true, ↓reduceIte]
  rw [toBits_append, bytepad_bytes, ofList_append, toBits_append, encodeString_bytes,
    encodeString_bytes, ofList_data, ofList_data]
  rfl

/-- KMAC128 on bytes (SP 800-185 section 4.3): cSHAKE128's prefix for the name "KMAC", then
`bytepad(encode_string(K), 168) || X || right_encode(8·outLen)`, then `00`. -/
theorem kmac128_bytes (K X S : ByteArray) (outLen : Nat) :
    Spec.Bytes.kmac128 K X outLen S =
      ofBits (keccakC 256
        (toBits (ofList (bytepadBytes (encodeStringBytes kmacName ++
              encodeStringBytes S.data.toList) 168 ++
            bytepadBytes (encodeStringBytes K.data.toList) 168) ++
          X ++ ofList (rightEncodeBytes (8 * outLen))) ++ #[false, false])
        (8 * outLen)) := by
  have hne : ((ascii "KMAC").isEmpty && (toBits S).isEmpty) = false := by
    rw [ascii_kmac_bytes, isEmpty_toBits]; simp [ofList_size, kmacName]
  simp only [Spec.Bytes.kmac128, Spec.kmac128, Spec.cshake128, hne, Bool.false_eq_true,
    ↓reduceIte]
  rw [ascii_kmac_bytes]
  simp only [toBits_append, ofList_append, bytepad_bytes, encodeString_bytes, ofList_data,
    rightEncode_bytes, Array.append_assoc]
  rfl

/-- KMAC256 on bytes (SP 800-185 section 4.3): cSHAKE256's prefix for the name "KMAC", then
`bytepad(encode_string(K), 136) || X || right_encode(8·outLen)`, then `00`. -/
theorem kmac256_bytes (K X S : ByteArray) (outLen : Nat) :
    Spec.Bytes.kmac256 K X outLen S =
      ofBits (keccakC 512
        (toBits (ofList (bytepadBytes (encodeStringBytes kmacName ++
              encodeStringBytes S.data.toList) 136 ++
            bytepadBytes (encodeStringBytes K.data.toList) 136) ++
          X ++ ofList (rightEncodeBytes (8 * outLen))) ++ #[false, false])
        (8 * outLen)) := by
  have hne : ((ascii "KMAC").isEmpty && (toBits S).isEmpty) = false := by
    rw [ascii_kmac_bytes, isEmpty_toBits]; simp [ofList_size, kmacName]
  simp only [Spec.Bytes.kmac256, Spec.kmac256, Spec.cshake256, hne, Bool.false_eq_true,
    ↓reduceIte]
  rw [ascii_kmac_bytes]
  simp only [toBits_append, ofList_append, bytepad_bytes, encodeString_bytes, ofList_data,
    rightEncode_bytes, Array.append_assoc]
  rfl

/-- KMACXOF128 on bytes (SP 800-185 section 4.3.1): as KMAC128, with `right_encode(0)`. -/
theorem kmacxof128_bytes (K X S : ByteArray) (outLen : Nat) :
    Spec.Bytes.kmacxof128 K X outLen S =
      ofBits (keccakC 256
        (toBits (ofList (bytepadBytes (encodeStringBytes kmacName ++
              encodeStringBytes S.data.toList) 168 ++
            bytepadBytes (encodeStringBytes K.data.toList) 168) ++
          X ++ ofList (rightEncodeBytes 0)) ++ #[false, false])
        (8 * outLen)) := by
  have hne : ((ascii "KMAC").isEmpty && (toBits S).isEmpty) = false := by
    rw [ascii_kmac_bytes, isEmpty_toBits]; simp [ofList_size, kmacName]
  simp only [Spec.Bytes.kmacxof128, Spec.kmacxof128, Spec.cshake128, hne, Bool.false_eq_true,
    ↓reduceIte]
  rw [ascii_kmac_bytes]
  simp only [toBits_append, ofList_append, bytepad_bytes, encodeString_bytes, ofList_data,
    rightEncode_bytes, Array.append_assoc]
  rfl

/-- KMACXOF256 on bytes (SP 800-185 section 4.3.1): as KMAC256, with `right_encode(0)`. -/
theorem kmacxof256_bytes (K X S : ByteArray) (outLen : Nat) :
    Spec.Bytes.kmacxof256 K X outLen S =
      ofBits (keccakC 512
        (toBits (ofList (bytepadBytes (encodeStringBytes kmacName ++
              encodeStringBytes S.data.toList) 136 ++
            bytepadBytes (encodeStringBytes K.data.toList) 136) ++
          X ++ ofList (rightEncodeBytes 0)) ++ #[false, false])
        (8 * outLen)) := by
  have hne : ((ascii "KMAC").isEmpty && (toBits S).isEmpty) = false := by
    rw [ascii_kmac_bytes, isEmpty_toBits]; simp [ofList_size, kmacName]
  simp only [Spec.Bytes.kmacxof256, Spec.kmacxof256, Spec.cshake256, hne, Bool.false_eq_true,
    ↓reduceIte]
  rw [ascii_kmac_bytes]
  simp only [toBits_append, ofList_append, bytepad_bytes, encodeString_bytes, ofList_data,
    rightEncode_bytes, Array.append_assoc]
  rfl

end Keccak.Sp800185Bytes
