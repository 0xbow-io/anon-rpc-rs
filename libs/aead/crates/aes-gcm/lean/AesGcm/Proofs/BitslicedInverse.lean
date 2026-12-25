import AesGcm.Proofs.BitslicedEncrypt

/-!
# The bitsliced inverse cipher's transformations, bit by bit

`src/aes/inverse.rs` runs FIPS 197 section 5.3's `INVCIPHER()` on the sliced states of
`src/aes/bitsliced.rs`. Its functions are extracted once per target, so this module holds what
does not depend on the extraction: the effect of each transformation on one bit of the slices,
and that this effect is section 5.3's transformation on the four states that `Holds` describes.
Each target's module proves that its extracted code computes these bits.

- `inv_affine` is the inverse of section 5.1.1's affine map (equation 5.3) on every octet, and
  `inv_sub_bytes` wraps the forward S-box circuit in it: `INVSBOX(y)` is
  `A⁻¹(SBOX(A⁻¹(y)))`, since `SBOX = A ∘ inverse` and the inverse is an involution.
- `inv_shift_rows` rotates row `r`'s 16-bit field left by `4r` bits (equation 5.12).
- `inv_mix_columns` is equation 5.13 with each product by `{0e}`, `{0b}`, `{0d}` or `{09}`
  written as a sum of bits of the factor.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.BitslicedInverse

open Aead.Spec AesGcm.Bitsliced

/-! ## `INVSUBBYTES()` -/

/-- Bit `b` of the inverse affine map, on the bits `g j` of an octet, gate for gate as
`inv_affine` computes it. -/
def iaF (g : Nat → Bool) : Nat → Bool
  | 0 => (g 2 ^^ !g 5) ^^ g 7
  | 1 => (g 3 ^^ !g 6) ^^ !g 0
  | 2 => (g 4 ^^ g 7) ^^ !g 1
  | 3 => (!g 5 ^^ !g 0) ^^ g 2
  | 4 => (!g 6 ^^ !g 1) ^^ g 3
  | 5 => (g 7 ^^ g 2) ^^ g 4
  | 6 => (!g 0 ^^ g 3) ^^ !g 5
  | _ => (!g 1 ^^ g 4) ^^ !g 6

/-- The inverse of section 5.1.1's affine map (equation 5.3): `b'_i = b_{i+2} ⊕ b_{i+5} ⊕
b_{i+7} ⊕ d_i` with `d = {05}`. -/
def invAffByte (u : UInt8) : UInt8 :=
  ((u >>> 2) ||| (u <<< 6)) ^^^ ((u >>> 5) ||| (u <<< 3)) ^^^ ((u >>> 7) ||| (u <<< 1)) ^^^ 5

theorem ia_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (invAffByte (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      iaF (fun j => (BitVec.ofFin (w := 8) n).getLsbD j) b := by
  decide +kernel

theorem ia_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (invAffByte u).toBitVec.getLsbD b = iaF (fun j => u.toBitVec.getLsbD j) b :=
  ia_fin u.toBitVec.toFin ⟨b, hb⟩

theorem invSub_fin : ∀ n : Fin 256,
    invAffByte (Tables.sboxTable[(invAffByte (UInt8.ofBitVec (BitVec.ofFin n))).toFin]) =
      Tables.invSboxTable[n] := by
  decide +kernel

/-- Section 5.3.2: `INVSBOX(y) = A⁻¹(SBOX(A⁻¹(y)))`, checked against Table 6 for every octet. -/
theorem invSub_eq (u : UInt8) :
    invAffByte (Aes.sboxValues[(invAffByte u).toFin]) = Aes.invSboxValues[u.toFin] := by
  rw [Tables.sbox_eq_table, Tables.invSbox_eq_table]
  exact invSub_fin u.toBitVec.toFin

theorem iaF_congr (g g' : Nat → Bool) (b : Nat) (h : ∀ j < 8, g j = g' j) :
    iaF g b = iaF g' b := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [iaF, h]
  | n + 7 => simp [iaF, h]

theorem pos_lt (k i : Nat) (hk : k < 4) (hi : i < 16) : pos k i < 64 := by
  simp only [pos]; omega

/-- Slices whose bits are `iaF` of the bits of `q` hold the inverse affine map of each octet. -/
theorem holds_invAffine (q r : Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B)
    (hr : ∀ b < 8, ∀ p < 64, (word r b).getLsbD p = iaF (fun j => (word q j).getLsbD p) b) :
    Holds r (fun k => (B k).map invAffByte) := by
  intro k hk i hi b hb
  rw [hr b hb _ (pos_lt k i hk hi),
    iaF_congr _ (fun j => ((B k)[i]!).toBitVec.getLsbD j) b (fun j hj => hq k hk i hi j hj)]
  show _ = (((B k).map invAffByte)[i]!).toBitVec.getLsbD b
  rw [getElem!_pos ((B k).map invAffByte) i hi, Vector.getElem_map, ia_bit _ b hb,
    getElem!_pos (B k) i hi]

theorem invSubBytes_eq (s : Aes.State) :
    ((Aes.subBytes (s.map invAffByte)).map invAffByte) = Aes.invSubBytes s := by
  apply Vector.ext
  intro i hi
  simp only [Aes.subBytes, Aes.invSubBytes, Vector.getElem_map, invSub_eq]

/-! ## `INVSHIFTROWS()` -/

/-- `INVSHIFTROWS()` on one word: row `r`'s 16-bit field rotated left by `4r` bits. -/
def isrW (x : BitVec 64) : BitVec 64 :=
  (x &&& 65535#64) ||| (x &&& 268369920#64) <<< 4 ||| (x &&& 4026531840#64) >>> 12 |||
    (x &&& 1095216660480#64) <<< 8 ||| (x &&& 280375465082880#64) >>> 8 |||
    (x &&& 4222124650659840#64) <<< 12 ||| (x &&& 18442240474082181120#64) >>> 4

theorem isrW_bit (x : BitVec 64) (p : Nat) (hp : p < 64) :
    (isrW x).getLsbD p = x.getLsbD (16 * (p / 16) + (p % 16 + 16 - 4 * (p / 16)) % 16) := by
  unfold isrW
  interval_cases p <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, decide_true, decide_false, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or, Bool.not_true,
      Bool.not_false, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]

theorem holds_invShiftRows (q r : Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B)
    (hr : ∀ b < 8, word r b = isrW (word q b)) :
    Holds r (fun k => Aes.invShiftRows (B k)) := by
  intro k hk i hi b hb
  rw [hr b hb, isrW_bit _ _ (pos_lt k i hk hi)]
  have e : 16 * (pos k i / 16) + (pos k i % 16 + 16 - 4 * (pos k i / 16)) % 16 =
      pos k (i % 4 + 4 * ((i / 4 + 4 - i % 4) % 4)) := by
    simp only [pos]; interval_cases k <;> interval_cases i <;> omega
  rw [e, hq k hk _ (by omega) b hb]
  show _ = ((Aes.invShiftRows (B k))[i]!).toBitVec.getLsbD b
  rw [getElem!_pos (Aes.invShiftRows (B k)) i hi, getElem!_pos (B k) _ (by omega)]
  simp [Aes.invShiftRows]

/-! ## `INVMIXCOLUMNS()` -/

/-- The exclusive-or of the bits `u j` for `j` in a list. -/
def xorL (u : Nat → Bool) : List Nat → Bool
  | [] => false
  | j :: js => u j ^^ xorL u js

/-- For each output bit `b`, the bits `j` of `u` whose sum is bit `b` of `{09} • u`. -/
def c9 : List (List Nat) :=
  [[0, 5], [1, 5, 6], [2, 6, 7], [0, 3, 5, 7], [1, 4, 5, 6], [2, 5, 6, 7], [3, 6, 7], [4, 7]]
/-- The same for `{0b}`. -/
def c11 : List (List Nat) :=
  [[0, 5, 7], [0, 1, 5, 6, 7], [1, 2, 6, 7], [0, 2, 3, 5], [1, 3, 4, 5, 6, 7], [2, 4, 5, 6, 7],
    [3, 5, 6, 7], [4, 6, 7]]
/-- The same for `{0d}`. -/
def c13 : List (List Nat) :=
  [[0, 5, 6], [1, 5, 7], [0, 2, 6], [0, 1, 3, 5, 6, 7], [1, 2, 4, 5, 7], [2, 3, 5, 6],
    [3, 4, 6, 7], [4, 5, 7]]
/-- The same for `{0e}`. -/
def c14 : List (List Nat) :=
  [[5, 6, 7], [0, 5], [0, 1, 6], [0, 1, 2, 5, 6], [1, 2, 3, 5], [2, 3, 4, 6], [3, 4, 5, 7],
    [4, 5, 6]]

/-- Bit `b` of a product by a constant, from the constant's table and the factor's bits. -/
def mulF (L : List (List Nat)) (u : Nat → Bool) (b : Nat) : Bool := xorL u (L[b]!)

theorem mul9_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (Gf256.mul 0x09 (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      mulF c9 (fun j => (BitVec.ofFin (w := 8) n).getLsbD j) b := by
  decide +kernel

theorem mul11_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (Gf256.mul 0x0b (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      mulF c11 (fun j => (BitVec.ofFin (w := 8) n).getLsbD j) b := by
  decide +kernel

theorem mul13_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (Gf256.mul 0x0d (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      mulF c13 (fun j => (BitVec.ofFin (w := 8) n).getLsbD j) b := by
  decide +kernel

theorem mul14_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (Gf256.mul 0x0e (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      mulF c14 (fun j => (BitVec.ofFin (w := 8) n).getLsbD j) b := by
  decide +kernel

theorem mul9_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (Gf256.mul 0x09 u).toBitVec.getLsbD b = mulF c9 (fun j => u.toBitVec.getLsbD j) b :=
  mul9_fin u.toBitVec.toFin ⟨b, hb⟩
theorem mul11_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (Gf256.mul 0x0b u).toBitVec.getLsbD b = mulF c11 (fun j => u.toBitVec.getLsbD j) b :=
  mul11_fin u.toBitVec.toFin ⟨b, hb⟩
theorem mul13_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (Gf256.mul 0x0d u).toBitVec.getLsbD b = mulF c13 (fun j => u.toBitVec.getLsbD j) b :=
  mul13_fin u.toBitVec.toFin ⟨b, hb⟩
theorem mul14_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (Gf256.mul 0x0e u).toBitVec.getLsbD b = mulF c14 (fun j => u.toBitVec.getLsbD j) b :=
  mul14_fin u.toBitVec.toFin ⟨b, hb⟩

/-- Bit `b` of row `r` of a column after `INVMIXCOLUMNS()`, from bit `j` of row `r + d` before,
`g d j`: `{0e} • a_r + {0b} • a_{r+1} + {0d} • a_{r+2} + {09} • a_{r+3}` (equation 5.13). -/
def imF (g : Nat → Nat → Bool) (b : Nat) : Bool :=
  mulF c14 (g 0) b ^^ mulF c11 (g 1) b ^^ (mulF c13 (g 2) b ^^ mulF c9 (g 3) b)

/-- `INVMIXCOLUMNS()` written out for octet `i`: row `i % 4` of column `i / 4`. -/
theorem invMixColumns_get (s : Aes.State) (i : Nat) (hi : i < 16) :
    (Aes.invMixColumns s)[i] =
      (((0 ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 0) % 4]
          s[0 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 1) % 4] s[1 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 2) % 4] s[2 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 3) % 4] s[3 + 4 * (i / 4)] := by
  have hf : List.finRange 4 = [0, 1, 2, 3] := rfl
  simp only [Aes.invMixColumns, Aes.ofColumns, Aes.matMul, Aes.column, Vector.getElem_ofFn, hf,
    List.foldl_cons, List.foldl_nil, Gf256.add]
  rfl

local instance : Std.Associative (α := Bool) (· ^^ ·) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (α := Bool) (· ^^ ·) := ⟨Bool.xor_comm⟩

theorem invMixColumns_bit (s : Aes.State) (i : Nat) (hi : i < 16) (b : Nat) (hb : b < 8) :
    ((Aes.invMixColumns s)[i]!).toBitVec.getLsbD b =
      imF (fun d j => (s[rowshift i d]!).toBitVec.getLsbD j) b := by
  rw [getElem!_pos _ i hi, invMixColumns_get s i hi]
  obtain ⟨r, c, rfl, hr, hc⟩ : ∃ r c, i = r + 4 * c ∧ r < 4 ∧ c < 4 :=
    ⟨i % 4, i / 4, by omega, by omega, by omega⟩
  have e1 : (r + 4 * c) % 4 = r := by omega
  have e2 : (r + 4 * c) / 4 = c := by omega
  simp only [rowshift, e1, e2, imF]
  interval_cases r <;>
    simp (config := {decide := true}) only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
      Nat.zero_add, Nat.add_zero, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero, UInt8.toBitVec_xor, BitVec.getLsbD_xor,
      mul9_bit _ _ hb, mul11_bit _ _ hb, mul13_bit _ _ hb, mul14_bit _ _ hb,
      UInt8.toBitVec_zero, BitVec.getLsbD_zero, Bool.false_xor] <;>
    simp (disch := omega) only [vget!] <;> ac_rfl

theorem xorL_congr (u v : Nat → Bool) (l : List Nat) (h : ∀ j ∈ l, u j = v j) :
    xorL u l = xorL v l := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [xorL]
    rw [h j (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem cols_lt : ∀ b : Fin 8, (∀ j ∈ c9[b.val]!, j < 8) ∧ (∀ j ∈ c11[b.val]!, j < 8) ∧
    (∀ j ∈ c13[b.val]!, j < 8) ∧ (∀ j ∈ c14[b.val]!, j < 8) := by
  decide

theorem imF_congr (g g' : Nat → Nat → Bool) (b : Nat) (hb : b < 8)
    (h : ∀ d < 4, ∀ j < 8, g d j = g' d j) : imF g b = imF g' b := by
  obtain ⟨h9, h11, h13, h14⟩ := cols_lt ⟨b, hb⟩
  simp only [imF, mulF]
  rw [xorL_congr _ _ _ (fun j hj => h 0 (by omega) j (h14 j hj)),
    xorL_congr _ _ _ (fun j hj => h 1 (by omega) j (h11 j hj)),
    xorL_congr _ _ _ (fun j hj => h 2 (by omega) j (h13 j hj)),
    xorL_congr _ _ _ (fun j hj => h 3 (by omega) j (h9 j hj))]

theorem holds_invMixColumns (q r : Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B)
    (hr : ∀ b < 8, ∀ p < 64, (word r b).getLsbD p =
      imF (fun d j => (word q j).getLsbD ((p + 16 * d) % 64)) b) :
    Holds r (fun k => Aes.invMixColumns (B k)) := by
  intro k hk i hi b hb
  rw [hr b hb _ (pos_lt k i hk hi), invMixColumns_bit _ i hi b hb]
  apply imF_congr _ _ b hb
  intro d hd j hj
  have e : (pos k i + 16 * d) % 64 = pos k (rowshift i d) := by
    simp only [pos, rowshift]; interval_cases i <;> interval_cases d <;> omega
  rw [e, hq k hk _ (by simp only [rowshift]; omega) j hj]

/-! ## `INVCIPHER()` -/

/-- One middle round of Algorithm 3. -/
def invRound (w : Array Aes.Word) (s : Aes.State) (round : Nat) : Aes.State :=
  Aes.invMixColumns (Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows s)) w round)

/-- Algorithm 3's state before round `j`: the last round key, then rounds `Nr - 1` down to
`j + 1`. -/
def invAfter (w : Array Aes.Word) (s : Aes.State) (Nr j : Nat) : Aes.State :=
  (List.range' (j + 1) (Nr - 1 - j)).reverse.foldl (invRound w) (Aes.addRoundKey s w Nr)

theorem invAfter_top (w : Array Aes.Word) (s : Aes.State) (Nr : Nat) :
    invAfter w s Nr (Nr - 1) = Aes.addRoundKey s w Nr := by
  simp [invAfter]

theorem invAfter_pred (w : Array Aes.Word) (s : Aes.State) (Nr j : Nat) (hj1 : 1 ≤ j)
    (hj : j ≤ Nr - 1) :
    invAfter w s Nr (j - 1) = invRound w (invAfter w s Nr j) j := by
  simp only [invAfter]
  rw [show j - 1 + 1 = j by omega, show Nr - 1 - (j - 1) = (Nr - 1 - j) + 1 by omega,
    List.range'_succ, List.reverse_cons, List.foldl_append]
  simp

theorem invCipher_eq (w : Array Aes.Word) (s : Aes.State) (Nr : Nat) :
    Aes.invCipher s Nr w =
      Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows (invAfter w s Nr 0))) w 0 := by
  simp [Aes.invCipher, invAfter, invRound]

end AesGcm.BitslicedInverse
