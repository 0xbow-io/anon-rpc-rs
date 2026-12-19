import Sha2Hmac.Proofs.Model
import Sha2.Spec.Scrypt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# scrypt's octet strings as lists of words

The specification works on octet strings and reads each 64-octet block as sixteen little-endian
words. Here a block is its sixteen words, and a string of blocks the octets of their words in
order: `ub` is one word's four octets and `uw` a list's. Each lemma moves one step of the
specification (`words`, `unwords`, `xorBytes`, `blk`, `Salsa`, `scryptBlockMix`, `Integerify`) to
the words, where the proofs about the Rust state their results.
-/

open Sha2.Spec Sha2Hmac Sha2Hmac.Model

namespace Scrypt.ScryptP

/-- The four octets of a word, least significant first. -/
def ub (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- The octets of a list of words. -/
def uw (x : List UInt32) : List UInt8 := x.flatMap ub

theorem ub_length (w : UInt32) : (ub w).length = 4 := rfl

theorem uw_length (x : List UInt32) : (uw x).length = 4 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [uw, ub] at ih ⊢; omega

theorem unwords_eq (x : Array UInt32) : Scrypt.unwords x = bytes (uw x.toList) := by
  unfold Scrypt.unwords bytes uw ub
  congr 1
  apply Array.toList_inj.mp
  simp [Array.toList_flatten, List.flatMap]
  rfl

theorem bytes_getElem! (l : List UInt8) (i : Nat) : (bytes l)[i]! = l[i]! := by
  by_cases h : i < l.length
  · rw [getElem!_pos (bytes l) i (by simp [bytes, ByteArray.size, h]), getElem!_pos l i h]
    rfl
  · rw [getElem!_neg (bytes l) i (by simp [bytes, ByteArray.size, h]), getElem!_neg l i h]

theorem uw_get (x : List UInt32) (i k : Nat) (hi : i < x.length) (hk : k < 4) :
    (uw x)[4 * i + k]! = (ub x[i])[k]! := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [uw, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by simp [ub_length]; omega)]
    | succ i =>
      simp only [uw, List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [ub_length]; omega)]
      have := ih i (by simp at hi; omega)
      rw [List.getElem!_eq_getElem?_getD] at this
      rw [← this]
      simp only [ub_length, uw]
      congr 2
      omega

theorem bv8 (v : UInt32) : (UInt8.toUInt32 (UInt32.toUInt8 v)).toBitVec = (v.toBitVec.setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp; omega

theorem le32_ub (w : UInt32) :
    w.toUInt8.toUInt32 ||| ((w >>> 8).toUInt8.toUInt32 <<< 8) ||| ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
      ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, bv8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp

theorem le32_uw (x : List UInt32) (i : Nat) (hi : i < x.length) :
    Scrypt.le32 (bytes (uw x)) i = x[i] := by
  unfold Scrypt.le32
  simp only [bytes_getElem!]
  rw [show 4 * i = 4 * i + 0 from rfl, uw_get x i 0 hi (by omega), uw_get x i 1 hi (by omega),
    uw_get x i 2 hi (by omega), uw_get x i 3 hi (by omega)]
  exact le32_ub x[i]

/-- The words of the octets of sixteen words are those words. -/
theorem words_uw (x : Array UInt32) (hx : x.size = 16) : Scrypt.words (bytes (uw x.toList)) = x := by
  apply Array.ext
  · simp [Scrypt.words, hx]
  · intro i h1 h2
    simp only [Scrypt.words, Array.getElem_map, Array.getElem_range]
    rw [le32_uw x.toList i (by simpa using h2)]
    simp

theorem bytes_size (l : List UInt8) : (bytes l).size = l.length := by
  simp [bytes, ByteArray.size]

theorem ub_xor (a b : UInt32) : ub (a ^^^ b) = List.zipWith (· ^^^ ·) (ub a) (ub b) := by
  simp only [ub, List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]

theorem uw_xor (x y : List UInt32) (h : x.length = y.length) :
    uw (List.zipWith (· ^^^ ·) x y) = List.zipWith (· ^^^ ·) (uw x) (uw y) := by
  induction x generalizing y with
  | nil => simp [uw]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.zipWith_cons_cons, uw, List.flatMap_cons] at ih ⊢
      rw [ih y (by simpa using h), ub_xor, List.zipWith_append (by simp [ub_length])]

theorem step_size (x : Array UInt32) (t u v : Nat) (k : UInt32) :
    (Scrypt.step x t u v k).size = x.size := by
  simp [Scrypt.step]

theorem doubleRound_size (x : Array UInt32) : (Scrypt.doubleRound x).size = x.size := by
  simp [Scrypt.doubleRound, Scrypt.rowRound, Scrypt.colRound, step_size]

theorem salsa_size (x : Array UInt32) : (Scrypt.salsa20_8Words x).size = x.size := by
  simp [Scrypt.salsa20_8Words, doubleRound_size]

/-- The Salsa20/8 Core of a block's octets is the octets of the Core of its words. -/
theorem salsa_uw (x : Array UInt32) (hx : x.size = 16) :
    Scrypt.salsa (bytes (uw x.toList)) = bytes (uw (Scrypt.salsa20_8Words x).toList) := by
  rw [Scrypt.salsa, words_uw x hx, unwords_eq]

/-- The octets of a list of blocks. -/
def cw (X : List (Array UInt32)) : List UInt8 := X.flatMap fun x => uw x.toList

theorem cw_append (X Y : List (Array UInt32)) : cw (X ++ Y) = cw X ++ cw Y := by
  simp [cw]

theorem cw_length (X : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16) :
    (cw X).length = 64 * X.length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [cw, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih (fun x hx => hs x (List.mem_cons_of_mem a hx)), uw_length]
    simp [hs a (List.mem_cons_self ..)]
    omega

theorem extract_bytes (l : List UInt8) (a b : Nat) :
    (bytes l).extract a b = bytes ((l.drop a).take (b - a)) := by
  apply ByteArray.ext
  simp [bytes, ByteArray.data_extract, List.take_drop]

theorem cw_chunk (X : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16) (i : Nat)
    (hi : i < X.length) : ((cw X).drop (64 * i)).take 64 = uw X[i].toList := by
  induction X generalizing i with
  | nil => simp at hi
  | cons a X ih =>
    have ha : (uw a.toList).length = 64 := by
      rw [uw_length]; simp [hs a (List.mem_cons_self ..)]
    cases i with
    | zero =>
      simp only [cw, List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ i =>
      rw [show cw (a :: X) = uw a.toList ++ cw X by simp [cw], List.getElem_cons_succ,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ha,
        show 64 * (i + 1) - 64 = 64 * i by omega]
      exact ih (fun x hx => hs x (List.mem_cons_of_mem a hx)) i (by simp at hi; omega)

/-- Block `i` of the octets of blocks is the octets of block `i`. -/
theorem blk_cw (X : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16) (i : Nat) (hi : i < X.length) :
    Scrypt.blk (bytes (cw X)) i = bytes (uw X[i].toList) := by
  rw [Scrypt.blk, extract_bytes, show 64 * i + 64 - 64 * i = 64 by omega, cw_chunk X hs i hi]

theorem bytes_append (a b : List UInt8) : bytes (a ++ b) = bytes a ++ bytes b := by
  apply ByteArray.ext; simp [bytes]

theorem concat_bytes (l : List (List UInt8)) : Scrypt.concat (l.map bytes) = bytes l.flatten := by
  have h : ∀ acc, (l.map bytes).foldl (· ++ ·) (bytes acc) = bytes (acc ++ l.flatten) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.flatten_cons]
      rw [← bytes_append, ih, List.append_assoc]
  have he : ByteArray.empty = bytes [] := by apply ByteArray.ext; simp [bytes]
  rw [Scrypt.concat, he, h []]
  rfl

theorem xorBytes_cw (X M : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16)
    (hm : ∀ x ∈ M, x.size = 16) (hl : X.length = M.length) :
    xorBytes (bytes (cw X)) (bytes (cw M)) =
      bytes (cw (List.zipWith (fun x y => Array.zipWith (· ^^^ ·) x y) X M)) := by
  rw [xorBytes_bytes]
  congr 1
  induction X generalizing M with
  | nil => simp [cw]
  | cons a X ih =>
    cases M with
    | nil => simp at hl
    | cons b M =>
      have ha := hs a (List.mem_cons_self ..)
      have hb := hm b (List.mem_cons_self ..)
      rw [show cw (a :: X) = uw a.toList ++ cw X by simp [cw],
        show cw (b :: M) = uw b.toList ++ cw M by simp [cw], List.zipWith_cons_cons,
        show ∀ y Y, cw (y :: Y) = uw y.toList ++ cw Y by simp [cw],
        List.zipWith_append (by simp [uw_length, ha, hb]),
        ih M (fun x hx => hs x (List.mem_cons_of_mem a hx)) (fun x hx => hm x (List.mem_cons_of_mem b hx))
          (by simpa using hl), Array.toList_zipWith, uw_xor _ _ (by simp [ha, hb])]

/-- `scryptBlockMix` (RFC 7914 section 4) on the words of the blocks `X`: `chain X r 0` is step 1's
`X = B[2 * r - 1]`, and `chain X r (i + 1)` is step 2's `Y[i]`. -/
def chain (X : List (Array UInt32)) (r : Nat) : Nat → Array UInt32
  | 0 => X[2 * r - 1]!
  | k + 1 => Scrypt.salsa20_8Words (Array.zipWith (· ^^^ ·) (chain X r k) X[k]!)

/-- Step 3's `B' = (Y[0], Y[2], …, Y[2 * r - 2], Y[1], Y[3], …, Y[2 * r - 1])` on words. -/
def blockMixW (r : Nat) (X : List (Array UInt32)) : List (Array UInt32) :=
  (List.range r).map (fun i => chain X r (2 * i + 1)) ++
    (List.range r).map (fun i => chain X r (2 * i + 2))

theorem chain_size (X : List (Array UInt32)) (r : Nat) (hX : X.length = 2 * r) (hr : 0 < r)
    (hs : ∀ x ∈ X, x.size = 16) (k : Nat) (hk : k ≤ 2 * r) : (chain X r k).size = 16 := by
  induction k with
  | zero =>
    rw [chain, getElem!_pos X (2 * r - 1) (by omega)]
    exact hs _ (List.getElem_mem ..)
  | succ k ih =>
    rw [chain, salsa_size, Array.size_zipWith, ih (by omega), getElem!_pos X k (by omega),
      hs _ (List.getElem_mem ..)]
    rfl

theorem blockMixW_length (r : Nat) (X : List (Array UInt32)) : (blockMixW r X).length = 2 * r := by
  simp [blockMixW]; omega

theorem blockMixW_size (X : List (Array UInt32)) (r : Nat) (hX : X.length = 2 * r) (hr : 0 < r)
    (hs : ∀ x ∈ X, x.size = 16) : ∀ x ∈ blockMixW r X, x.size = 16 := by
  intro x hx
  simp only [blockMixW, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact chain_size X r hX hr hs _ (by omega)

theorem blockMix_fold (r : Nat) (hr : 0 < r) (X : List (Array UInt32)) (hX : X.length = 2 * r)
    (hs : ∀ x ∈ X, x.size = 16) (k : Nat) (hk : k ≤ 2 * r) :
    (List.range k).foldl
      (fun (acc : ByteArray × Array ByteArray) i =>
        let Y := Scrypt.salsa (xorBytes acc.1 (Scrypt.blk (bytes (cw X)) i))
        (Y, acc.2.push Y))
      (Scrypt.blk (bytes (cw X)) (2 * r - 1), #[]) =
      (bytes (uw (chain X r k).toList),
        ((List.range k).map fun i => bytes (uw (chain X r (i + 1)).toList)).toArray) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.map_nil, chain]
    rw [blk_cw X hs _ (by omega), getElem!_pos X (2 * r - 1) (by omega)]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    have hc : chain X r (k + 1) =
        Scrypt.salsa20_8Words (Array.zipWith (· ^^^ ·) (chain X r k) X[k]!) := rfl
    have hxk : X[k]! = X[k] := getElem!_pos X k (by omega)
    have hsz : (chain X r k).size = 16 := chain_size X r hX hr hs k (by omega)
    have hxs : X[k].size = 16 := hs _ (List.getElem_mem ..)
    have hy : Scrypt.salsa (xorBytes (bytes (uw (chain X r k).toList))
        (Scrypt.blk (bytes (cw X)) k)) = bytes (uw (chain X r (k + 1)).toList) := by
      rw [blk_cw X hs k (by omega), xorBytes_bytes, ← uw_xor _ _ (by simp [hsz, hxs]),
        ← Array.toList_zipWith, salsa_uw _ (by simp [hsz, hxs]), hc, hxk]
    rw [hy]
    simp

/-- `scryptBlockMix` of the octets of `2 * r` blocks is the octets of `blockMixW`. -/
theorem blockMix_eq (r : Nat) (hr : 0 < r) (X : List (Array UInt32)) (hX : X.length = 2 * r)
    (hs : ∀ x ∈ X, x.size = 16) :
    Scrypt.blockMix r (bytes (cw X)) = bytes (cw (blockMixW r X)) := by
  unfold Scrypt.blockMix
  rw [blockMix_fold r hr X hX hs (2 * r) le_rfl]
  dsimp only
  have hY (j : Nat) (hj : j < 2 * r) :
      (((List.range (2 * r)).map fun i => bytes (uw (chain X r (i + 1)).toList)).toArray)[j]! =
        bytes (uw (chain X r (j + 1)).toList) := by
    rw [getElem!_pos _ j (by simpa using hj)]
    simp
  have e : ∀ f : Nat → List UInt8,
      (List.range r).map (fun i => bytes (f i)) = ((List.range r).map f).map bytes := by
    intro f; simp
  rw [List.map_congr_left (fun i hi => hY (2 * i) (by simp at hi; omega)),
    List.map_congr_left (fun i hi => hY (2 * i + 1) (by simp at hi; omega)),
    e (fun i => uw (chain X r (2 * i + 1)).toList), e (fun i => uw (chain X r (2 * i + 1 + 1)).toList),
    concat_bytes, concat_bytes, ← bytes_append, blockMixW, cw_append]
  simp [cw, List.flatMap, Function.comp_def]

/-- An octet list read as a little-endian integer, as `Scrypt.leNat` reads an octet string. -/
def leL (l : List UInt8) : Nat := l.foldr (fun x acc => x.toNat + 256 * acc) 0

theorem leNat_bytes (l : List UInt8) : Scrypt.leNat (bytes l) = leL l := by
  simp [Scrypt.leNat, bytes, leL]

theorem leL_append (a b : List UInt8) : leL (a ++ b) = leL a + 256 ^ a.length * leL b := by
  induction a with
  | nil => simp [leL]
  | cons x a ih =>
    simp only [leL, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]
    ring

theorem leL_ub (w : UInt32) : leL (ub w) = w.toNat := by
  have h := w.toNat_lt
  simp only [leL, ub, List.foldr_cons, List.foldr_nil, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftRight_eq_div_pow]
  omega

/-- `Integerify (X) mod N` for `N` dividing `2^64`: the last block's first two words. -/
theorem integerify_eq (r : Nat) (hr : 0 < r) (X : List (Array UInt32)) (hX : X.length = 2 * r)
    (hs : ∀ x ∈ X, x.size = 16) (N : Nat) (hN : N ∣ 2 ^ 64) :
    Scrypt.integerify r (bytes (cw X)) % N =
      ((X[2 * r - 1]!)[0]!.toNat + 2 ^ 32 * (X[2 * r - 1]!)[1]!.toNat) % N := by
  rw [Scrypt.integerify, blk_cw X hs _ (by omega), leNat_bytes, getElem!_pos X (2 * r - 1) (by omega)]
  have hsz : X[2 * r - 1].size = 16 := hs _ (List.getElem_mem ..)
  generalize X[2 * r - 1] = x at hsz ⊢
  obtain ⟨l⟩ := x
  simp only [List.size_toArray] at hsz
  match l, hsz with
  | a :: b :: rest, _ =>
    simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [show uw (a :: b :: rest) = ub a ++ (ub b ++ uw rest) by simp [uw], leL_append, leL_append,
      leL_ub, leL_ub, ub_length, ub_length]
    obtain ⟨c, hc⟩ := hN
    rw [show a.toNat + 256 ^ 4 * (b.toNat + 256 ^ 4 * leL (uw rest)) =
      a.toNat + 2 ^ 32 * b.toNat + N * (c * leL (uw rest)) by rw [← Nat.mul_assoc, ← hc]; ring,
      Nat.add_mul_mod_self_left]

theorem fold_iter {α : Type} (g : α → α) (n : Nat) (x : α) :
    (List.range n).foldl (fun X (_ : Nat) => g X) x = g^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

/-- Step 2 of `scryptROMix`: after `n` passes `X` is `f^[n] B` and `V[i]` is `f^[i] B`. -/
theorem table_fold (f : ByteArray → ByteArray) (n : Nat) (B : ByteArray) :
    (List.range n).foldl (fun (acc : ByteArray × Array ByteArray) _ => (f acc.1, acc.2.push acc.1))
      (B, #[]) = (f^[n] B, ((List.range n).map fun i => f^[i] B).toArray) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    simp

end Scrypt.ScryptP
