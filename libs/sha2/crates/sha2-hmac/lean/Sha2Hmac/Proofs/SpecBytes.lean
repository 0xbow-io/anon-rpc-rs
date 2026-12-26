import Sha2Hmac.Proofs.Model
import Mathlib.Tactic.Ring

/-!
# The specification on byte strings

The specification hashes bit strings; `Model` restates its preprocessing on byte lists. This file
proves the two agree: each byte-level hash of the specification (`Sha2.Spec.Bytes`) is the
`Model` hash of the same bytes, for every length. FIPS 180-4 bounds the message below `2^64` or
`2^128` bits, but both sides reduce the length field modulo that bound, so the equations need no
bound.
-/

namespace Sha2Hmac.SpecBytes

open Sha2.Spec Sha2Hmac.Model

/-! ## Bit strings of byte lists -/

theorem size_bytes (l : List UInt8) : (bytes l).size = l.length := rfl

theorem size_ofBytes (l : List UInt8) : (Bits.ofBytes (bytes l)).size = 8 * l.length := by
  simp [Bits.ofBytes, size_bytes]

theorem getElem_ofBytes (l : List UInt8) (i : Nat) (h : i < (Bits.ofBytes (bytes l)).size) :
    (Bits.ofBytes (bytes l))[i] =
      (l[i / 8]'(by rw [size_ofBytes] at h; omega)).toNat.testBit (7 - i % 8) := by
  have hi : i / 8 < l.length := by rw [size_ofBytes] at h; omega
  simp [Bits.ofBytes, bytes, ByteArray.get!, hi]

theorem ofBytes_nil : Bits.ofBytes (bytes []) = #[] := by
  simp [Bits.ofBytes, size_bytes]

theorem ofBytes_append (a b : List UInt8) :
    Bits.ofBytes (bytes (a ++ b)) = Bits.ofBytes (bytes a) ++ Bits.ofBytes (bytes b) := by
  apply Array.ext
  · simp [size_ofBytes]; omega
  · intro i h1 h2
    rw [getElem_ofBytes, Array.getElem_append]
    simp only [size_ofBytes, List.length_append] at h1 h2
    by_cases hi : i < 8 * a.length
    · rw [dite_eq_left (by simpa [size_ofBytes] using hi), getElem_ofBytes, List.getElem_append_left]
    · rw [dite_eq_right (by simpa [size_ofBytes] using hi), getElem_ofBytes,
        List.getElem_append_right (by omega)]
      have e1 : (i - (Bits.ofBytes (bytes a)).size) / 8 = i / 8 - a.length := by
        rw [size_ofBytes]; omega
      have e2 : (i - (Bits.ofBytes (bytes a)).size) % 8 = i % 8 := by rw [size_ofBytes]; omega
      simp only [e1, e2]

theorem ofBytes_replicate (k : Nat) :
    Bits.ofBytes (bytes (List.replicate k 0)) = Bits.zeros (8 * k) := by
  apply Array.ext
  · simp [size_ofBytes, Bits.zeros]
  · intro i h1 h2
    rw [getElem_ofBytes]
    simp [Bits.zeros]

theorem testBit_byte (x m r : Nat) (hr : r < 8) :
    ((x / 256 ^ m) % 256).testBit r = x.testBit (8 * m + r) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

theorem ofBytes_beBytes (w x : Nat) :
    Bits.ofBytes (bytes (beBytes w x)) = Bits.ofNat (8 * w) x := by
  apply Array.ext
  · simp [size_ofBytes, Bits.ofNat, beBytes]
  · intro i h1 h2
    have hw : i < 8 * w := by simpa [size_ofBytes, beBytes] using h1
    rw [getElem_ofBytes]
    simp only [beBytes, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat',
      Bits.ofNat, Array.getElem_ofFn]
    rw [show (2 : Nat) ^ 8 = 256 from rfl, testBit_byte _ _ _ (by omega)]
    congr 1
    omega

theorem ofBytes_single (b : UInt8) : Bits.ofBytes (bytes [b]) = Bits.ofNat 8 b.toNat := by
  apply Array.ext
  · simp [size_ofBytes, Bits.ofNat]
  · intro i h1 h2
    have hi : i < 8 := by simpa [size_ofBytes] using h1
    rw [getElem_ofBytes]
    simp only [Bits.ofNat, Array.getElem_ofFn]
    have e : i / 8 = 0 := by omega
    simp only [e, List.getElem_cons_zero]
    congr 1
    omega

theorem ofBytes_80 : Bits.ofBytes (bytes [0x80]) = #[true] ++ Bits.zeros 7 := by decide

/-! ## Big-endian integers of bit strings and byte lists -/

theorem foldl_digits (B : Nat) {α : Type} (d : α → Nat) (l : List α) (acc : Nat) :
    l.foldl (fun acc x => B * acc + d x) acc =
      acc * B ^ l.length + l.foldl (fun acc x => B * acc + d x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih (B * acc + d x), ih (B * 0 + d x), List.length_cons, Nat.pow_succ]
    ring

theorem toNat_append (a b : Bits) :
    Bits.toNat (a ++ b) = Bits.toNat a * 2 ^ b.size + Bits.toNat b := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  simp only [Bits.toNat, List.append_toArray, List.foldl_toArray', List.size_toArray,
    List.foldl_append]
  exact foldl_digits 2 (fun x : Bool => if x then 1 else 0) b _

theorem ofNat_succ (w x : Nat) :
    Bits.ofNat (w + 1) x = #[x.testBit w] ++ Bits.ofNat w x := by
  apply Array.ext
  · simp [Bits.ofNat, Nat.add_comm]
  · intro i h1 h2
    simp only [Bits.ofNat, Array.size_ofFn] at h1
    rw [Array.getElem_append]
    simp only [Bits.ofNat, Array.getElem_ofFn, List.size_toArray, List.length_singleton]
    split
    · simp only [List.getElem_toArray, List.getElem_singleton]
      congr 1
      omega
    · congr 1
      omega

theorem size_ofNat (w x : Nat) : (Bits.ofNat w x).size = w := by simp [Bits.ofNat]

theorem toNat_ofNat (w x : Nat) : Bits.toNat (Bits.ofNat w x) = x % 2 ^ w := by
  induction w with
  | zero => simp [Bits.ofNat, Bits.toNat, Nat.mod_one]
  | succ w ih =>
    rw [ofNat_succ, toNat_append, ih, size_ofNat, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [Bits.toNat, h]
    omega

theorem toNat_ofBytes (m : List UInt8) : Bits.toNat (Bits.ofBytes (bytes m)) = beNat m := by
  induction m with
  | nil => simp [ofBytes_nil, Bits.toNat, beNat]
  | cons b m ih =>
    rw [show b :: m = [b] ++ m from rfl, ofBytes_append, toNat_append, ih, ofBytes_single,
      toNat_ofNat, size_ofBytes, Nat.mod_eq_of_lt (UInt8.toNat_lt b)]
    show _ = List.foldl _ 0 (b :: m)
    rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add, foldl_digits 256 UInt8.toNat m b.toNat,
      Nat.pow_mul]
    rfl

/-! ## Words, blocks and digests -/

theorem extract_ofBytes (l : List UInt8) (a b : Nat) :
    (Bits.ofBytes (bytes l)).extract (8 * a) (8 * b) =
      Bits.ofBytes (bytes ((l.drop a).take (b - a))) := by
  apply Array.ext
  · simp [size_ofBytes]; omega
  · intro i h1 h2
    rw [Array.getElem_extract, getElem_ofBytes, getElem_ofBytes]
    simp only [List.getElem_take, List.getElem_drop]
    have e1 : (8 * a + i) / 8 = a + i / 8 := by omega
    have e2 : (8 * a + i) % 8 = i % 8 := by omega
    simp only [e1, e2]

theorem word32_ofBytes (l : List UInt8) (k : Nat) :
    Bits.word32 (Bits.ofBytes (bytes l)) k = word32 l (4 * k) := by
  have h1 : 32 * k = 8 * (4 * k) := by omega
  have h2 : 32 * k + 32 = 8 * (4 * k + 4) := by omega
  rw [Bits.word32, h2, h1, extract_ofBytes, toNat_ofBytes, Nat.add_sub_cancel_left, word32]

theorem parse512_ofBytes (L : List UInt8) :
    parse512 (Bits.ofBytes (bytes L)) = (blocks32 L).toArray := by
  apply Array.ext
  · simp [parse512, size_ofBytes, blocks32]; omega
  · intro i h1 h2
    simp only [parse512, Array.getElem_ofFn, List.getElem_toArray, blocks32, List.getElem_map,
      List.getElem_range, block32, word32_ofBytes]
    congr 1
    funext j
    congr 1
    omega

theorem toBytes_ofBytes (m : List UInt8) : Bits.toBytes (Bits.ofBytes (bytes m)) = bytes m := by
  unfold Bits.toBytes
  show ByteArray.mk _ = ByteArray.mk m.toArray
  congr 1
  apply Array.ext
  · simp [size_ofBytes]
  · intro j h1 h2
    have hj : j < m.length := by simpa using h2
    rw [Array.getElem_ofFn]
    simp only [show 8 * j + 8 = 8 * (j + 1) by omega, extract_ofBytes, toNat_ofBytes,
      Nat.add_sub_cancel_left, List.getElem_toArray]
    rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.take_zero]
    simp [beNat]

theorem leftmost_ofBytes (m : List UInt8) (k t : Nat) (ht : t = 8 * k) :
    Bits.leftmost t (Bits.ofBytes (bytes m)) = Bits.ofBytes (bytes (m.take k)) := by
  rw [Bits.leftmost, ht, show (0 : Nat) = 8 * 0 from rfl, extract_ofBytes]
  simp

theorem foldl_ofWord32 (ws : List UInt32) (acc : Bits) :
    ws.foldl (fun acc x => acc ++ Bits.ofWord32 x) acc =
      acc ++ Bits.ofBytes (bytes (ws.flatMap fun x => beBytes 4 x.toNat)) := by
  induction ws generalizing acc with
  | nil => simp [ofBytes_nil]
  | cons w ws ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, ofBytes_append, ofBytes_beBytes,
      Array.append_assoc]
    rfl

theorem toBits256 (H : Sha256.HashValue) :
    H.toBits = Bits.ofBytes (bytes (digest32 H)) := by
  rw [Sha256.HashValue.toBits, ← Array.foldl_toList, foldl_ofWord32, Array.empty_append]
  rfl

/-! ## Padding (FIPS 180-4 section 5.1.1) -/

theorem zeros_add (a b : Nat) : Bits.zeros (a + b) = Bits.zeros a ++ Bits.zeros b := by
  simp [Bits.zeros]

theorem padZeros_256 (n : Nat) : padZeros 512 64 (8 * n) = 7 + 8 * padZeros256 n := by
  simp only [padZeros, padZeros256]
  omega

theorem pad512_ofBytes (l : List UInt8) :
    Sha2.Spec.pad512 (Bits.ofBytes (bytes l)) = Bits.ofBytes (bytes (l ++ Model.pad256 l.length)) := by
  have e : Model.pad256 l.length =
      [0x80] ++ (List.replicate (padZeros256 l.length) 0 ++ beBytes 8 (8 * l.length)) := rfl
  rw [e, ofBytes_append, ofBytes_append, ofBytes_append, ofBytes_replicate, ofBytes_beBytes,
    ofBytes_80, Sha2.Spec.pad512, padding, size_ofBytes, padZeros_256, zeros_add]
  simp only [Array.append_assoc]

/-! ## SHA-224 and SHA-256 (FIPS 180-4 sections 6.2 and 6.3) -/

theorem hashBlocks256 (H : Sha256.HashValue) (L : List Block32) :
    Sha256.hashBlocks H L.toArray = L.foldl Sha256.compress H := by
  simp [Sha256.hashBlocks]

theorem finalHash256 (H0 : Sha256.HashValue) (l : List UInt8) :
    Sha256.finalHash H0 (Bits.ofBytes (bytes l)) = hash256 H0 l := by
  rw [Sha256.finalHash, pad512_ofBytes, parse512_ofBytes, hashBlocks256]
  rfl

theorem sha256_eq (l : List UInt8) :
    Bytes.sha256 (bytes l) = bytes (digest32 (hash256 Sha256.H0_256 l)) := by
  rw [Bytes.sha256, Sha256.sha256, finalHash256, toBits256, toBytes_ofBytes]

theorem sha224_eq (l : List UInt8) :
    Bytes.sha224 (bytes l) = bytes ((digest32 (hash256 Sha256.H0_224 l)).take 28) := by
  rw [Bytes.sha224, Sha256.sha224, finalHash256, toBits256, leftmost_ofBytes _ 28 224 rfl,
    toBytes_ofBytes]

/-! ## SHA-384, SHA-512, SHA-512/224 and SHA-512/256 (FIPS 180-4 sections 6.4 to 6.7) -/

theorem word64_ofBytes (l : List UInt8) (k : Nat) :
    Bits.word64 (Bits.ofBytes (bytes l)) k = word64 l (8 * k) := by
  have h1 : 64 * k = 8 * (8 * k) := by omega
  have h2 : 64 * k + 64 = 8 * (8 * k + 8) := by omega
  rw [Bits.word64, h2, h1, extract_ofBytes, toNat_ofBytes, Nat.add_sub_cancel_left, word64]

theorem parse1024_ofBytes (L : List UInt8) :
    parse1024 (Bits.ofBytes (bytes L)) = (blocks64 L).toArray := by
  apply Array.ext
  · simp [parse1024, size_ofBytes, blocks64]; omega
  · intro i h1 h2
    simp only [parse1024, Array.getElem_ofFn, List.getElem_toArray, blocks64, List.getElem_map,
      List.getElem_range, block64, word64_ofBytes]
    congr 1
    funext j
    congr 1
    omega

theorem foldl_ofWord64 (ws : List UInt64) (acc : Bits) :
    ws.foldl (fun acc x => acc ++ Bits.ofWord64 x) acc =
      acc ++ Bits.ofBytes (bytes (ws.flatMap fun x => beBytes 8 x.toNat)) := by
  induction ws generalizing acc with
  | nil => simp [ofBytes_nil]
  | cons w ws ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, ofBytes_append, ofBytes_beBytes,
      Array.append_assoc]
    rfl

theorem toBits512 (H : Sha512.HashValue) :
    H.toBits = Bits.ofBytes (bytes (digest64 H)) := by
  rw [Sha512.HashValue.toBits, ← Array.foldl_toList, foldl_ofWord64, Array.empty_append]
  rfl

theorem padZeros_512 (n : Nat) : padZeros 1024 128 (8 * n) = 7 + 8 * padZeros512 n := by
  simp only [padZeros, padZeros512]
  omega

theorem pad1024_ofBytes (l : List UInt8) :
    Sha2.Spec.pad1024 (Bits.ofBytes (bytes l)) =
      Bits.ofBytes (bytes (l ++ Model.pad512 l.length)) := by
  have e : Model.pad512 l.length =
      [0x80] ++ (List.replicate (padZeros512 l.length) 0 ++ beBytes 16 (8 * l.length)) := rfl
  rw [e, ofBytes_append, ofBytes_append, ofBytes_append, ofBytes_replicate, ofBytes_beBytes,
    ofBytes_80, Sha2.Spec.pad1024, padding, size_ofBytes, padZeros_512, zeros_add]
  simp only [Array.append_assoc]

theorem hashBlocks512 (H : Sha512.HashValue) (L : List Block64) :
    Sha512.hashBlocks H L.toArray = L.foldl Sha512.compress H := by
  simp [Sha512.hashBlocks]

theorem finalHash512 (H0 : Sha512.HashValue) (l : List UInt8) :
    Sha512.finalHash H0 (Bits.ofBytes (bytes l)) = hash512 H0 l := by
  rw [Sha512.finalHash, pad1024_ofBytes, parse1024_ofBytes, hashBlocks512]
  rfl

theorem sha512_eq (l : List UInt8) :
    Bytes.sha512 (bytes l) = bytes (digest64 (hash512 Sha512.H0_512 l)) := by
  rw [Bytes.sha512, Sha512.sha512, finalHash512, toBits512, toBytes_ofBytes]

theorem sha384_eq (l : List UInt8) :
    Bytes.sha384 (bytes l) = bytes ((digest64 (hash512 Sha512.H0_384 l)).take 48) := by
  rw [Bytes.sha384, Sha512.sha384, finalHash512, toBits512, leftmost_ofBytes _ 48 384 rfl,
    toBytes_ofBytes]

theorem sha512_224_eq (l : List UInt8) :
    Bytes.sha512_224 (bytes l) = bytes ((digest64 (hash512 Sha512.H0_512_224 l)).take 28) := by
  rw [Bytes.sha512_224, Sha512.sha512_224, finalHash512, toBits512,
    leftmost_ofBytes _ 28 224 rfl, toBytes_ofBytes]

theorem sha512_256_eq (l : List UInt8) :
    Bytes.sha512_256 (bytes l) = bytes ((digest64 (hash512 Sha512.H0_512_256 l)).take 32) := by
  rw [Bytes.sha512_256, Sha512.sha512_256, finalHash512, toBits512,
    leftmost_ofBytes _ 32 256 rfl, toBytes_ofBytes]

/-! ## The compression functions on bytes -/

theorem drop_flatMap {α : Type} (g : α → List UInt8) (w : Nat) (hg : ∀ x, (g x).length = w)
    (ws : List α) (j : Nat) : (ws.flatMap g).drop (w * j) = (ws.drop j).flatMap g := by
  induction ws generalizing j with
  | nil => simp
  | cons x ws ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.flatMap_cons, show w * (j + 1) = w + w * j by ring, ← List.drop_drop,
        List.drop_left' (hg x), ih, List.drop_succ_cons]

theorem take_drop_flatMap {α : Type} (g : α → List UInt8) (w : Nat)
    (hg : ∀ x, (g x).length = w) (ws : List α) (j : Nat) (hj : j < ws.length) :
    ((ws.flatMap g).drop (w * j)).take w = g ws[j] := by
  rw [drop_flatMap g w hg, List.drop_eq_getElem_cons hj, List.flatMap_cons,
    List.take_left' (hg _)]

theorem beNat_beBytes (w x : Nat) : beNat (beBytes w x) = x % 2 ^ (8 * w) := by
  rw [← toNat_ofBytes, ofBytes_beBytes, toNat_ofNat]

theorem state32_ofBytes (H : Sha256.HashValue) :
    (Vector.ofFn fun j : Fin 8 => Bits.word32 (Bits.ofBytes (bytes (digest32 H))) j.val) = H := by
  ext j hj
  simp only [Vector.getElem_ofFn, word32_ofBytes, word32, digest32]
  rw [take_drop_flatMap (fun x : UInt32 => beBytes 4 x.toNat) 4 (by simp [beBytes]) _ _
    (by simpa using hj), beNat_beBytes, show 8 * 4 = 32 from rfl,
    Nat.mod_eq_of_lt (UInt32.toNat_lt _), UInt32.ofNat_toNat]
  simp

theorem state64_ofBytes (H : Sha512.HashValue) :
    (Vector.ofFn fun j : Fin 8 => Bits.word64 (Bits.ofBytes (bytes (digest64 H))) j.val) = H := by
  ext j hj
  simp only [Vector.getElem_ofFn, word64_ofBytes, word64, digest64]
  rw [take_drop_flatMap (fun x : UInt64 => beBytes 8 x.toNat) 8 (by simp [beBytes]) _ _
    (by simpa using hj), beNat_beBytes, show 8 * 8 = 64 from rfl,
    Nat.mod_eq_of_lt (UInt64.toNat_lt _), UInt64.ofNat_toNat]
  simp

theorem block32_ofBytes (l : List UInt8) :
    (Vector.ofFn fun j : Fin 16 => Bits.word32 (Bits.ofBytes (bytes l)) j.val) = block32 l 0 := by
  simp [word32_ofBytes, block32]

theorem block64_ofBytes (l : List UInt8) :
    (Vector.ofFn fun j : Fin 16 => Bits.word64 (Bits.ofBytes (bytes l)) j.val) = block64 l 0 := by
  simp [word64_ofBytes, block64]

theorem sha256Compress_eq (H : Sha256.HashValue) (l : List UInt8) :
    Bytes.sha256Compress (bytes (digest32 H)) (bytes l) =
      bytes (digest32 (Sha256.compress H (block32 l 0))) := by
  simp only [Bytes.sha256Compress, state32_ofBytes, block32_ofBytes, toBits256, toBytes_ofBytes]

theorem sha512Compress_eq (H : Sha512.HashValue) (l : List UInt8) :
    Bytes.sha512Compress (bytes (digest64 H)) (bytes l) =
      bytes (digest64 (Sha512.compress H (block64 l 0))) := by
  simp only [Bytes.sha512Compress, state64_ofBytes, block64_ofBytes, toBits512, toBytes_ofBytes]

end Sha2Hmac.SpecBytes
