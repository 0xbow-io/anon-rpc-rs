/-
The specification side of FIPS 203's byte encodings (§4.2.1, Algorithms 3 to 6), restated bit by
bit. The specification builds `BitsToBytes`, `BytesToBits` and `ByteEncode` as imperative loops
over arrays; the lemmas here turn each into the statement "bit `j` of byte `k` is bit
`(8k + j) mod d` of value `(8k + j) / d`", which is how the Rust code packs words, so every proof
about the code reduces to comparing single bits. `specBytes_eq_byteEncode` and
`byteDecodeMod_get` are the two bridges the code proofs use.
-/
import MlKemCrate.Proofs.Common

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Encode

/-- `Σ_{j<n} g j · 2^j`, the sum FIPS 203 Algorithms 3 and 6 accumulate. -/
def bitsVal (g : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + (g j).toNat * 2 ^ j) 0

theorem bitsVal_zero (g : Nat → Bool) : bitsVal g 0 = 0 := rfl

theorem bitsVal_succ (g : Nat → Bool) (n : Nat) :
    bitsVal g (n + 1) = bitsVal g n + (g n).toNat * 2 ^ n := by
  simp [bitsVal, List.range_succ, List.foldl_append]

theorem bitsVal_lt (g : Nat → Bool) (n : Nat) : bitsVal g n < 2 ^ n := by
  induction n with
  | zero => simp [bitsVal_zero]
  | succ n ih =>
    rw [bitsVal_succ, Nat.pow_succ]
    have : (g n).toNat ≤ 1 := Bool.toNat_le _
    have : (g n).toNat * 2 ^ n ≤ 2 ^ n := by
      calc (g n).toNat * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ this
        _ = 2 ^ n := Nat.one_mul _
    omega

theorem bitsVal_testBit (g : Nat → Bool) (n t : Nat) :
    (bitsVal g n).testBit t = (decide (t < n) && g t) := by
  induction n with
  | zero => simp [bitsVal_zero]
  | succ n ih =>
    rw [bitsVal_succ, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (bitsVal_lt g n)]
    split
    · rw [ih]; simp [show t < n + 1 by omega, *]
    · rename_i h
      rcases Nat.lt_or_ge t (n + 1) with h1 | h1
      · have : t = n := by omega
        subst this; cases g t <;> simp
      · have hlt : (g n).toNat < 2 ^ (t - n) := by
          have := Bool.toNat_le (g n)
          have : 2 ≤ 2 ^ (t - n) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (t - n) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow hlt]; simp [show ¬ t < n + 1 by omega]

theorem bitsVal_congr (g g' : Nat → Bool) (n : Nat) (h : ∀ j < n, g j = g' j) :
    bitsVal g n = bitsVal g' n := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [bitsVal_testBit, bitsVal_testBit]
  by_cases ht : t < n <;> simp [ht, h]

theorem eq_bitsVal (x n : Nat) (g : Nat → Bool) (hx : x < 2 ^ n)
    (h : ∀ t < n, x.testBit t = g t) : x = bitsVal g n := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [bitsVal_testBit]
  by_cases ht : t < n
  · simp [ht, h t ht]
  · simp only [ht, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem bitsToBytes_eq (b : _root_.Array Bool) : BitsToBytes b =
    List.map byte (List.foldl (fun B a => B.modify (a / 8) fun x => x + b[a]!.toNat * 2 ^ (a % 8))
      (_root_.Array.replicate (b.size / 8) 0) (List.range' 0 (8 * (b.size / 8)))).toList := by
  simp [BitsToBytes]


theorem foldl_range'_inv {β : Type _} (P : Nat → β → Prop) (f : β → Nat → β) (n : Nat)
    (init : β) (h0 : P 0 init) (hs : ∀ i < n, ∀ b, P i b → P (i + 1) (f b i)) :
    P n ((List.range' 0 n).foldl f init) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    exact hs n (by omega) _ (ih (fun i hi => hs i (by omega)))

theorem foldl_list_inv {α β : Type _} (P : Nat → β → Prop) (f : β → α → β) (l : List α)
    (init : β) (h0 : P 0 init) (hs : ∀ i (hi : i < l.length) b, P i b → P (i + 1) (f b l[i])) :
    P l.length (l.foldl f init) := by
  induction l using List.reverseRecOn with
  | nil => simpa using h0
  | append_singleton l a ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    have := hs l.length (by simp) _ (ih (fun i hi b hb => by
      have := hs i (by simp; omega) b hb
      rwa [List.getElem_append_left hi] at this))
    rwa [List.getElem_append_right (by omega), List.getElem_singleton] at this

theorem modify_get! (A : _root_.Array Nat) (i k : Nat) (f : Nat → Nat) (hk : k < A.size) :
    (A.modify i f)[k]! = if i = k then f A[k]! else A[k]! := by
  rw [getElem!_pos (A.modify i f) k (by simpa using hk), getElem!_pos A k hk,
    _root_.Array.getElem_modify]

theorem set_get! {α : Type _} [Inhabited α] (A : _root_.Array α) (i k : Nat) (a : α)
    (hk : k < A.size) : (A.setIfInBounds i a)[k]! = if i = k then a else A[k]! := by
  rw [getElem!_pos (A.setIfInBounds i a) k (by simpa using hk), getElem!_pos A k hk,
    _root_.Array.getElem_setIfInBounds hk]

theorem bitsToBytes_spec (b : _root_.Array Bool) (ℓ : Nat) (hb : b.size = 8 * ℓ) :
    BitsToBytes b = List.ofFn (n := ℓ) fun k => byte (bitsVal (fun j => b[8 * k.val + j]!) 8) := by
  rw [bitsToBytes_eq]
  have hl : b.size / 8 = ℓ := by omega
  rw [hl]
  have key := foldl_range'_inv
    (fun n (A : _root_.Array Nat) => A.size = ℓ ∧
      ∀ k < ℓ, A[k]! = bitsVal (fun j => b[8 * k + j]!) (min 8 (n - 8 * k)))
    (fun B a => B.modify (a / 8) fun x => x + b[a]!.toNat * 2 ^ (a % 8)) (8 * ℓ)
    (_root_.Array.replicate ℓ 0)
    ⟨by simp, by
      intro k hk
      rw [getElem!_pos _ k (by simpa using hk)]
      simp [show 0 - 8 * k = 0 by omega, bitsVal_zero]⟩
    (by
      rintro n hn A ⟨hs, hA⟩
      refine ⟨by simp [hs], ?_⟩
      intro k hk
      rw [modify_get! A (n / 8) k _ (by omega), hA k hk]
      split
      · rename_i e
        have h1 : min 8 (n - 8 * k) = n % 8 := by omega
        have h2 : min 8 (n + 1 - 8 * k) = n % 8 + 1 := by omega
        rw [h1, h2, bitsVal_succ, show 8 * k + n % 8 = n by omega]
      · rename_i e
        congr 1
        omega)
  obtain ⟨hs, hA⟩ := key
  apply List.ext_getElem
  · simp [hs]
  · intro k h1 h2
    simp only [List.getElem_map, _root_.Array.getElem_toList, List.getElem_ofFn]
    simp only [List.length_map, _root_.Array.length_toList, hs] at h1
    rw [← getElem!_pos _ k (by omega), hA k h1]
    congr 2
    omega


theorem beq_eq_dec (x y : Nat) : (x == y) = decide (x = y) := by
  by_cases h : x = y <;> simp [h]

theorem bytesToBits_eq (B : Bytes) : BytesToBits B =
    (List.foldl (fun b a => List.foldl (fun b a_1 => (b.1.setIfInBounds a (b.1[a]! / 2),
      b.2.setIfInBounds (8 * a + a_1) (b.1[a]! % 2 == 1))) b (List.range' 0 8))
      ((List.map UInt8.toNat B).toArray, _root_.Array.replicate (8 * B.length) false)
      (List.range' 0 B.length)).2 := by
  simp [BytesToBits]

theorem bytesToBits_spec (B : Bytes) :
    (BytesToBits B).size = 8 * B.length ∧
      ∀ n < 8 * B.length, (BytesToBits B)[n]! = (B[n / 8]!).toNat.testBit (n % 8) := by
  rw [bytesToBits_eq]
  have key := foldl_range'_inv
    (fun n (Cb : _root_.Array Nat × _root_.Array Bool) => Cb.1.size = B.length ∧
      Cb.2.size = 8 * B.length ∧ (∀ i, n ≤ i → i < B.length → Cb.1[i]! = (B[i]!).toNat) ∧
      ∀ m < 8 * n, Cb.2[m]! = (B[m / 8]!).toNat.testBit (m % 8))
    (fun b a => List.foldl (fun b a_1 => (b.1.setIfInBounds a (b.1[a]! / 2),
      b.2.setIfInBounds (8 * a + a_1) (b.1[a]! % 2 == 1))) b (List.range' 0 8)) B.length
    ((List.map UInt8.toNat B).toArray, _root_.Array.replicate (8 * B.length) false)
    ⟨by simp, by simp, by
      intro i _ hi
      rw [getElem!_pos _ i (by simpa using hi)]
      simp [getElem!_pos B i hi], by intro m hm; omega⟩
    (by
      rintro n hn ⟨C, b⟩ ⟨hC, hb, hCi, hbi⟩
      simp only at hC hb hCi hbi ⊢
      have inner := foldl_range'_inv
        (fun j (Cb : _root_.Array Nat × _root_.Array Bool) => Cb.1.size = B.length ∧
          Cb.2.size = 8 * B.length ∧ (∀ i, n < i → i < B.length → Cb.1[i]! = (B[i]!).toNat) ∧
          Cb.1[n]! = (B[n]!).toNat / 2 ^ j ∧
          ∀ m < 8 * n + j, Cb.2[m]! = (B[m / 8]!).toNat.testBit (m % 8))
        (fun b a_1 => (b.1.setIfInBounds n (b.1[n]! / 2),
          b.2.setIfInBounds (8 * n + a_1) (b.1[n]! % 2 == 1))) 8 (C, b)
        ⟨hC, hb, fun i h1 h2 => hCi i (by omega) h2, by simp [hCi n (by omega) hn], hbi⟩
        (by
          rintro j hj ⟨C', b'⟩ ⟨hC', hb', hCi', hCn, hbi'⟩
          simp only at hC' hb' hCi' hCn hbi' ⊢
          refine ⟨by simp [hC'], by simp [hb'], ?_, ?_, ?_⟩
          · intro i h1 h2
            rw [set_get! _ _ _ _ (by omega), ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hCi' i h1 h2]
          · rw [set_get! _ _ _ _ (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h), hCn, Nat.div_div_eq_div_mul,
              Nat.pow_succ]
          · intro m hm
            rw [set_get! _ _ _ _ (by omega)]
            split
            · rename_i e
              rw [hCn, Nat.testBit_eq_decide_div_mod_eq, show m / 8 = n by omega,
                show m % 8 = j by omega]
              exact beq_eq_dec _ _
            · exact hbi' m (by omega))
      obtain ⟨h1, h2, h3, _, h5⟩ := inner
      exact ⟨h1, h2, fun i hi1 hi2 => h3 i (by omega) hi2, fun m hm => h5 m (by omega)⟩)
  obtain ⟨_, h2, _, h4⟩ := key
  exact ⟨h2, h4⟩

/-- Coefficient `i` of `F` as a natural number, zero past the end. -/
def vf {m : Nat} (F : Vector (Fin m) 256) (i : Nat) : Nat := if h : i < 256 then F[i].val else 0

theorem byteEncode_eq (d : Nat) {m : Nat} (F : Vector (Fin m) 256) : ByteEncode d F =
    BitsToBytes (List.foldl (fun b x => (List.foldl (fun b a => (b.1.setIfInBounds (x.val * d + a)
      (b.2 % 2 == 1), (b.2 - b.2 % 2) / 2)) (b, (F[x.val]'(by
        have := x.2; simp only [List.mem_range'_1] at this; omega)).val)
      (List.range' 0 d)).1) (_root_.Array.replicate (256 * d) false) (List.range' 0 256).attach) := by
  simp [ByteEncode]

theorem byteEncode_bits (d : Nat) (hd : 0 < d) {m : Nat} (F : Vector (Fin m) 256) :
    ∃ b : _root_.Array Bool, ByteEncode d F = BitsToBytes b ∧ b.size = 256 * d ∧
      ∀ n < 256 * d, b[n]! = (vf F (n / d)).testBit (n % d) := by
  rw [byteEncode_eq]
  refine ⟨_, rfl, ?_⟩
  have key := foldl_list_inv
    (fun n (b : _root_.Array Bool) => b.size = 256 * d ∧
      ∀ q < d * n, b[q]! = (vf F (q / d)).testBit (q % d))
    (fun b x => (List.foldl (fun b a => (b.1.setIfInBounds (x.val * d + a)
      (b.2 % 2 == 1), (b.2 - b.2 % 2) / 2)) (b, (F[x.val]'(by
        have := x.2; simp only [List.mem_range'_1] at this; omega)).val)
      (List.range' 0 d)).1) (List.range' 0 256).attach (_root_.Array.replicate (256 * d) false)
    ⟨by simp, by intro q hq; simp at hq⟩
    (by
      rintro n hn b ⟨hs, hb⟩
      simp only [List.length_attach, List.length_range'] at hn
      simp only [List.getElem_attach, List.getElem_range', Nat.zero_add, Nat.one_mul]
      have inner := foldl_range'_inv
        (fun j (ba : _root_.Array Bool × Nat) => ba.1.size = 256 * d ∧
          ba.2 = (F[n]'hn).val / 2 ^ j ∧
          ∀ q < d * n + j, ba.1[q]! = (vf F (q / d)).testBit (q % d))
        (fun b a => (b.1.setIfInBounds (n * d + a) (b.2 % 2 == 1), (b.2 - b.2 % 2) / 2))
        d (b, (F[n]'hn).val)
        ⟨hs, by simp, by simpa using hb⟩
        (by
          rintro j hj ⟨b', a⟩ ⟨hs', ha, hb'⟩
          simp only at hs' ha hb' ⊢
          have hlt : n * d + j < 256 * d := by
            have : (n + 1) * d ≤ 256 * d := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at this; omega
          refine ⟨by simp [hs'], ?_, ?_⟩
          · rw [ha, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
          · intro q hq
            rw [set_get! _ _ _ _ (by rw [hs']; nlinarith)]
            split
            · rename_i e
              have e1 : q / d = n := by
                rw [← e, Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
              have e2 : q % d = j := by
                rw [← e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              rw [e1, e2, ha, Nat.testBit_eq_decide_div_mod_eq]
              simp only [vf, hn, ↓reduceDIte]
              exact beq_eq_dec _ _
            · rename_i e
              exact hb' q (by rw [Nat.mul_comm] at e; omega))
      obtain ⟨h1, _, h3⟩ := inner
      refine ⟨h1, fun q hq => h3 q (by rw [Nat.mul_succ] at hq; omega)⟩)
  obtain ⟨h1, h2⟩ := key
  simp only [List.length_attach, List.length_range'] at h1 h2
  exact ⟨h1, fun q hq => h2 q (by rw [Nat.mul_comm]; exact hq)⟩

theorem byteEncode_spec (d : Nat) (hd : 0 < d) {m : Nat} (F : Vector (Fin m) 256) :
    ByteEncode d F = List.ofFn (n := 32 * d) fun k =>
      byte (bitsVal (fun j => (vf F ((8 * k.val + j) / d)).testBit ((8 * k.val + j) % d)) 8) := by
  obtain ⟨b, hE, hs, hb⟩ := byteEncode_bits d hd F
  rw [hE, bitsToBytes_spec b (32 * d) (by rw [hs]; omega)]
  congr 1; funext k
  congr 1
  apply bitsVal_congr
  intro j hj
  exact hb _ (by have := k.2; omega)


theorem byteDecodeMod_get (d m : Nat) [NeZero m] (B : Bytes) (hB : B.length = 32 * d) (i : Nat)
    (hi : i < 256) : ((ByteDecodeMod d m B)[i]).val =
      bitsVal (fun j => (B[(i * d + j) / 8]!).toNat.testBit ((i * d + j) % 8)) d % m := by
  simp only [ByteDecodeMod, Vector.getElem_ofFn]
  congr 1
  apply bitsVal_congr
  intro j hj
  apply (bytesToBits_spec B).2
  have : (i + 1) * d ≤ 256 * d := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  omega

theorem specByte_toNat (x : Std.U8) : (specByte x).toNat = x.val := rfl

theorem specByte_eq_byte (x : Std.U8) : specByte x = byte x.val := by
  apply UInt8.toNat_inj.mp
  rw [specByte_toNat, byte]
  have := x.hBounds
  simp only [UScalarTy.U8_numBits_eq] at this
  simp only [UInt8.toNat_ofNat']
  omega

theorem specBytes_length (l : List Std.U8) : (specBytes l).length = l.length := by
  simp [specBytes]

theorem specBytes_get! (l : List Std.U8) (n : Nat) : ((specBytes l)[n]!).toNat = (l[n]!).val := by
  by_cases h : n < l.length
  · rw [getElem!_pos (specBytes l) n (by simpa [specBytes] using h), getElem!_pos l n h]
    simp [specBytes, specByte_toNat]
  · rw [getElem!_neg (specBytes l) n (by simpa [specBytes] using h), getElem!_neg l n h]
    rfl

theorem u8_lt (x : Std.U8) : x.val < 2 ^ 8 := by
  have := x.hBounds; simpa using this

/-- Bytes whose bit `j` of byte `k` is bit `(8k + j) mod d` of coefficient `(8k + j) / d` are
`ByteEncode_d` of those coefficients. -/
theorem specBytes_eq_byteEncode (d : Nat) (hd : 0 < d) {m : Nat} (F : Vector (Fin m) 256)
    (out : List Std.U8) (hlen : out.length = 32 * d)
    (h : ∀ k < 32 * d, ∀ j < 8,
      (out[k]!).val.testBit j = (vf F ((8 * k + j) / d)).testBit ((8 * k + j) % d)) :
    specBytes out = ByteEncode d F := by
  rw [byteEncode_spec d hd F]
  apply List.ext_getElem
  · simp [specBytes_length, hlen]
  · intro k h1 h2
    simp only [List.length_ofFn] at h2
    simp only [specBytes, List.getElem_map, List.getElem_ofFn, specByte_eq_byte]
    congr 1
    rw [← getElem!_pos out k (by omega)]
    exact eq_bitsVal _ 8 _ (u8_lt _) (fun t ht => h k (by omega) t ht)


theorem itePos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteNeg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem byte_ext (x y : Nat) (hx : x < 2 ^ 8) (hy : y < 2 ^ 8)
    (h : ∀ t < 8, x.testBit t = y.testBit t) : x = y := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8
  · exact h t ht
  · have h8 : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem le_byte_val {ty : UScalarTy} (x : UScalar ty) (j : Nat) (hj : 8 * j < ty.numBits) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[j]!).val = x.val / 2 ^ (8 * j) % 256 := by
  have hl : j < x.bv.toLEBytes.length := by rw [BitVec.toLEBytes_length]; omega
  rw [getElem!_pos _ j (by simpa using hl), List.getElem_map]
  apply byte_ext _ _ (by have := (x.bv.toLEBytes[j]).isLt; simpa [UScalar.val] using this)
    (by have := Nat.mod_lt (x.val / 2 ^ (8 * j)) (show 256 > 0 by omega); simpa using this)
  intro t ht
  have := BitVec.toLEBytes_getElem!_testBit x.bv j t ht
  rw [getElem!_pos _ j hl] at this
  simp only [UScalar.val, Byte.testBit] at this ⊢
  rw [this, BitVec.getElem!_eq_testBit_toNat, show (256 : Nat) = 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [ht, Nat.add_comm]

theorem list_set_get! {α : Type _} [Inhabited α] (l : List α) (i k : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[k]! = if i = k then x else l[k]! := by
  by_cases hk : k < l.length
  · rw [getElem!_pos (l.set i x) k (by simpa using hk), getElem!_pos l k hk, List.getElem_set]
  · rw [getElem!_neg (l.set i x) k (by simpa using hk), getElem!_neg l k hk]
    have : i ≠ k := by omega
    simp [this]

end MlKemCrate.Encode
