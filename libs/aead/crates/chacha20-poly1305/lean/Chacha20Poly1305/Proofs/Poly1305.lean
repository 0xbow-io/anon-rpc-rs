import Chacha20Poly1305.Proofs.Limbs64Tag
import Aead.Spec.Poly1305

/-!
# Poly1305 against RFC 8439 section 2.5.1

`poly1305::mac` (`src/poly1305/mod.rs`) returns the octets of `Aead.Spec.Poly1305.mac` for every
key and message (`mac_spec`). `new` sets up the clamped `r`, `s` and a zero accumulator, `absorb`
runs one `block` per 16 octets and pads the last partial block with `01` and zeros, and `tag`
adds `s` to the reduced accumulator modulo `2^128`.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.Poly1305
open Chacha20Poly1305.Limbs64

/-! ## Octet strings -/

/-- An extracted octet as a Lean `UInt8`. -/
def toU8 (x : Std.U8) : UInt8 := ⟨x.bv⟩

/-- Extracted octets as the spec's `ByteArray`. -/
def bytesOf (l : List Std.U8) : ByteArray := ⟨(l.map toU8).toArray⟩

/-- An extracted key as the spec's key. -/
def keyVec (k : Array Std.U8 32#usize) : Vector UInt8 32 := ⟨(k.val.map toU8).toArray, by simp⟩

/-- `UInt8` octets as a little-endian number. -/
def leU : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leU l

theorem leU_append (a b : List UInt8) : leU (a ++ b) = leU a + 256 ^ a.length * leU b := by
  induction a with
  | nil => simp [leU]
  | cons x a ih => simp only [List.cons_append, leU, ih, List.length_cons, Nat.pow_succ]; ring

theorem leU_map (l : List Std.U8) : leU (l.map toU8) = leNum l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (toU8 x).toNat + 256 * leU (l.map toU8) = x.bv.toNat + 256 * leNum l
    rw [ih]; rfl

theorem leBytesToNum_eq (b : ByteArray) : Aead.Spec.leBytesToNum b = leU b.data.toList := by
  unfold Aead.Spec.leBytesToNum
  rw [← Array.foldr_toList]
  generalize b.data.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldr_cons, leU, ih]; ring

theorem leU_inj : ∀ (a b : List UInt8), a.length = b.length → leU a = leU b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [leU] at h
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have e1 : x.toNat = y.toNat := by omega
    have e2 : leU a = leU b := by omega
    rw [UInt8.toNat_inj.mp e1, leU_inj a b (by simpa using hl) e2]

theorem leU_ofFn : ∀ (n a : Nat),
    leU (List.ofFn (n := n) fun i => UInt8.ofNat (a / 256 ^ i.val)) = a % 256 ^ n
  | 0, a => by simp [leU, Nat.mod_one]
  | n + 1, a => by
    rw [List.ofFn_succ]
    simp only [leU, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
    have e : ∀ i : Fin n, a / 256 ^ (i.val + 1) = a / 256 / 256 ^ i.val := by
      intro i; rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [e]
    rw [leU_ofFn n (a / 256), UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 by rfl, pow_succ',
      Nat.mod_mul]

theorem leNum_replicate_zero (n : Nat) : leNum (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (0#u8).bv.toNat + 256 * leNum (List.replicate n 0#u8) = 0
    rw [ih]; rfl

theorem slice_append_slice (l : List α) (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
    l.slice i k = l.slice i j ++ l.slice j k := by
  simp only [List.slice]
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
    show i + (j - i) = j by omega]

theorem slice_bytesOf (l : List Std.U8) (i j : Nat) :
    (Aead.Spec.slice (bytesOf l) i j).data.toList = (l.slice i j).map toU8 := by
  simp [Aead.Spec.slice, bytesOf, ByteArray.data_extract, List.slice,
    List.map_drop, List.map_take]

/-- Section 2.5.1's `n` for the octets from `i` to `j`, with `01` appended. -/
theorem num_spec (l : List Std.U8) (i j : Nat) :
    Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf l) i j ++ ⟨#[1]⟩) =
      leNum (l.slice i j) + 256 ^ (l.slice i j).length := by
  rw [leBytesToNum_eq, ByteArray.data_append, Array.toList_append, slice_bytesOf, leU_append,
    leU_map, List.length_map]
  simp [leU]

/-! ## The accumulator -/

/-- Section 2.5.1's loop body for block `i`. -/
def stepFn (r : Nat) (msg : ByteArray) (a i : Nat) : Nat :=
  (r * (a + Aead.Spec.leBytesToNum (Aead.Spec.slice msg (16 * i) (16 * i + 16) ++ ⟨#[1]⟩))) %
    Aead.Spec.Poly1305.P

/-- Section 2.5.1's accumulator after `k` blocks. -/
def accK (r : Nat) (msg : ByteArray) (k : Nat) : Nat := (List.range k).foldl (stepFn r msg) 0

theorem accK_succ (r : Nat) (msg : ByteArray) (k : Nat) :
    accK r msg (k + 1) = stepFn r msg (accK r msg k) k := by
  simp [accK, List.range_succ, List.foldl_append]

theorem accumulate_eq (r : Nat) (msg : ByteArray) :
    Aead.Spec.Poly1305.accumulate r msg = accK r msg ((msg.size + 15) / 16) := rfl

theorem P_eq : Aead.Spec.Poly1305.P = Limbs64.P := rfl

theorem mul_mod_P (a b r : Nat) : (a + b) * r % Limbs64.P = r * (a % Limbs64.P + b) % Limbs64.P := by
  rw [Nat.mul_comm r, Nat.mul_mod, Nat.add_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

/-! ## The key and the tag -/

/-- The key's `s` as `s0 + s1 · 2^64`. -/
def sval (st : poly1305.limbs64.Limbs64) : Nat := st.s.val[0]!.val + 2 ^ 64 * st.s.val[1]!.val

theorem and_split (lo hi m0 m1 : Nat) (hlo : lo < 2 ^ 64) (hm0 : m0 < 2 ^ 64) :
    (lo + 2 ^ 64 * hi) &&& (m0 + 2 ^ 64 * m1) = (lo &&& m0) + 2 ^ 64 * (hi &&& m1) := by
  have hz := Nat.mod_add_div ((lo + 2 ^ 64 * hi) &&& (m0 + 2 ^ 64 * m1)) (2 ^ 64)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hz
  have a1 : (lo + 2 ^ 64 * hi) % 2 ^ 64 = lo := by omega
  have a2 : (m0 + 2 ^ 64 * m1) % 2 ^ 64 = m0 := by omega
  have a3 : (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi := by omega
  have a4 : (m0 + 2 ^ 64 * m1) / 2 ^ 64 = m1 := by omega
  rw [a1, a2, a3, a4] at hz
  exact hz.symm

theorem clampMask_eq : Aead.Spec.Poly1305.clampMask =
    1152921487695413247 + 2 ^ 64 * 1152921487695413244 := by
  unfold Aead.Spec.Poly1305.clampMask; norm_num

theorem key_split (key : Array Std.U8 32#usize) (i : Nat) (h : i + 16 ≤ 32) :
    leNum (key.val.slice i (i + 16)) =
      leNum (key.val.slice i (i + 8)) + 2 ^ 64 * leNum (key.val.slice (i + 8) (i + 16)) := by
  have hl : key.val.length = 32 := by simp
  rw [slice_append_slice key.val i (i + 8) (i + 16) (by omega) (by omega), leNum, List.map_append,
    leNat_append, ← leNum, ← leNum, List.length_map]
  have : (key.val.slice i (i + 8)).length = 8 := by simp [List.slice]; omega
  rw [this]; rfl

theorem leBytes_slice (l : List Std.U8) (i j : Nat) :
    Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf l) i j) = leNum (l.slice i j) := by
  rw [leBytesToNum_eq, slice_bytesOf, leU_map]

set_option maxRecDepth 8192 in
/-- `new(key)`: the clamped `r`, `s`, and a zero accumulator. -/
theorem new_spec (key : Array Std.U8 32#usize) :
    poly1305.limbs64.Limbs64.new key ⦃ st => Inv st ∧ hval st.h = 0 ∧
      rval st = Aead.Spec.Poly1305.rOf (keyVec key) ∧ sval st = Aead.Spec.Poly1305.sOf (keyVec key) ⦄ := by
  unfold poly1305.limbs64.Limbs64.new
  have hks : (key.to_slice).val = key.val := by simp
  step as ⟨sa, hsa⟩
  step as ⟨i, hi⟩
  step as ⟨r0, hr0, _⟩
  step as ⟨sb, hsb⟩
  step as ⟨i1, hi1⟩
  step as ⟨r1, hr1, _⟩
  have br0 : r0.val ≤ 1152921487695413247 := by
    rw [hr0, UScalar.val_and]; exact Nat.and_le_right
  have br1 : r1.val ≤ 1152921487695413244 := by
    rw [hr1, UScalar.val_and]; exact Nat.and_le_right
  have hr1m : r1.val % 4 = 0 := by
    rw [hr1, UScalar.val_and, show (4 : Nat) = 2 ^ 2 by rfl, Nat.and_mod_two_pow]
    simp
  step as ⟨i2, hi2, _⟩
  step as ⟨i3, hi3⟩
  step as ⟨sc, hsc⟩
  step as ⟨i4, hi4⟩
  step as ⟨sd, hsd⟩
  step as ⟨i5, hi5⟩
  rw [hsa, hks] at hi
  rw [hsb, hks] at hi1
  rw [hsc, hks] at hi4
  rw [hsd, hks] at hi5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simpa [Array.make] using hr1m
  · simp only [Array.make]
    rw [hi3, hi2, Nat.shiftRight_eq_div_pow]; simp
  · simp [Array.repeat]
  · simp [hval, Array.repeat]
  · have e : ∀ (a b : Std.U64) h, (Array.make 2#usize [a, b] h).val[0]!.val +
        2 ^ 64 * (Array.make 2#usize [a, b] h).val[1]!.val = a.val + 2 ^ 64 * b.val := by
      intro a b h; simp [Array.make]
    have hr0' : r0.val = i.val &&& 1152921487695413247 := by rw [hr0, UScalar.val_and]; rfl
    have hr1' : r1.val = i1.val &&& 1152921487695413244 := by rw [hr1, UScalar.val_and]; rfl
    simp only [rval]
    rw [e, Aead.Spec.Poly1305.rOf, Aead.Spec.Poly1305.clamp]
    show _ = Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf key.val) 0 16) &&& _
    rw [leBytes_slice, key_split key 0 (by omega), clampMask_eq, ← hi, ← hi1,
      and_split _ _ _ _ (u64_lt i) (by norm_num), hr0', hr1']
  · have e : ∀ (a b : Std.U64) h, (Array.make 2#usize [a, b] h).val[0]!.val +
        2 ^ 64 * (Array.make 2#usize [a, b] h).val[1]!.val = a.val + 2 ^ 64 * b.val := by
      intro a b h; simp [Array.make]
    simp only [sval]
    rw [e, Aead.Spec.Poly1305.sOf]
    show _ = Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf key.val) 16 32)
    rw [leBytes_slice, key_split key 16 (by omega), ← hi4, ← hi5]

theorem join64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x ||| (y <<< 64) % 2 ^ 128) = x + 2 ^ 64 * y := by
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  ring

theorem leNum_to_le_bytes (x : Std.U128) :
    leNum (core.num.U128.to_le_bytes x).val = x.val := by
  simp only [core.num.U128.to_le_bytes, Array.from_val, leNum, List.map_map]
  have : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  rw [this, List.map_id, ← fromLEBytes_toNat, BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

set_option maxRecDepth 8192 in
/-- `tag()` for `h2 ≤ 4`: section 2.5.1's `(a + s) mod 2^128`, little-endian. -/
theorem tag_spec (st : poly1305.limbs64.Limbs64) (h2 : st.h.val[2]!.val ≤ 4) :
    poly1305.limbs64.Limbs64.tag st ⦃ t => leNum t.val = (hval st.h % Limbs64.P + sval st) % 2 ^ 128 ⦄ := by
  unfold poly1305.limbs64.Limbs64.tag
  step with reduced_spec st h2 as ⟨a, ha, ha2⟩
  step as ⟨h0, hh0⟩
  step as ⟨h1, hh1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  step as ⟨h, hh, _⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  step as ⟨s, hs, _⟩
  step as ⟨i8, hi8⟩
  rw [leNum_to_le_bytes, hi8, core.num.U128.wrapping_add_val_eq, hh, hs, UScalar.val_or,
    UScalar.val_or, hi2, hi7, hi, hi1, hi4, hi6]
  have hsz' : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  rw [hsz', join64 _ _ (u64_lt h0) (u64_lt h1), join64 _ _ (u64_lt i3) (u64_lt i5)]
  have hal : a.val.length = 3 := by simp
  have hsl : st.s.val.length = 2 := by simp
  have e0 : h0.val = a.val[0]!.val := by rw [hh0, getElem!_pos a.val 0 (by omega)]
  have e1 : h1.val = a.val[1]!.val := by rw [hh1, getElem!_pos a.val 1 (by omega)]
  have e3 : i3.val = st.s.val[0]!.val := by rw [hi3, getElem!_pos st.s.val 0 (by omega)]
  have e5 : i5.val = st.s.val[1]!.val := by rw [hi5, getElem!_pos st.s.val 1 (by omega)]
  rw [← ha, sval, ← e3, ← e5, limbs, ← e0, ← e1]
  rw [Nat.add_mod (_ + 2 ^ 128 * _), show h0.val + 2 ^ 64 * h1.val + 2 ^ 128 * a.val[2]!.val =
    h0.val + 2 ^ 64 * h1.val + a.val[2]!.val * 2 ^ 128 by ring, Nat.add_mul_mod_self_right,
    ← Nat.add_mod]
  simp [U128.size, U128.numBits]

/-! ## Padding and absorbing -/

theorem pad_block_loop_spec (chunk : Slice Std.U8) (block : Array Std.U8 16#usize)
    (i : Std.Usize) (hc : chunk.length < 16) (hi : i.val ≤ chunk.length)
    (hb : block.val = chunk.val.take i.val ++ List.replicate (16 - i.val) 0#u8) :
    poly1305.pad_block_loop chunk block i
      ⦃ b => b.val = chunk.val ++ List.replicate (16 - chunk.length) 0#u8 ⦄ := by
  unfold poly1305.pad_block_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U8 16#usize × Std.Usize) => chunk.length - p.2.val)
    (fun p => p.2.val ≤ chunk.length ∧
      p.1.val = chunk.val.take p.2.val ++ List.replicate (16 - p.2.val) 0#u8)
  · rintro ⟨b, j⟩ ⟨hj, hbj⟩
    simp only at hj hbj ⊢
    unfold poly1305.pad_block_loop.body
    dsimp only
    split
    · rename_i hlt
      have hcl : chunk.val.length = chunk.length := rfl
      have hjl : j.val < chunk.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ha, Array.set_val_eq, hbj, hj1, List.set_append_right _ _ (by simp)]
      have hlen : (List.take j.val chunk.val).length = j.val := by simp; omega
      rw [hlen, Nat.sub_self, show 16 - j.val = (16 - (j.val + 1)) + 1 by omega,
        List.replicate_succ, List.set_cons_zero, hx, show 16 - (j.val + 1) = 15 - j.val by omega,
        List.take_add_one, List.getElem?_eq_getElem (show j.val < chunk.val.length by omega)]
      simp only [Option.toList, List.append_assoc, List.cons_append, List.nil_append]
    · rename_i hge
      have hj' : j.val = chunk.length := by have := Slice.len_val chunk; scalar_tac
      simp only [WP.spec_ok]
      rw [hbj, hj', List.take_of_length_le (by simp)]
  · exact ⟨hi, hb⟩

/-- `pad_block(chunk)`: `chunk || 01 || 00 ...` (section 2.5.1). -/
theorem pad_block_spec (chunk : Slice Std.U8) (hc : chunk.length < 16) :
    poly1305.pad_block chunk
      ⦃ b => b.val = chunk.val ++ 1#u8 :: List.replicate (15 - chunk.length) 0#u8 ⦄ := by
  unfold poly1305.pad_block
  have hB : poly1305.BLOCK_BYTES = 16#usize := by simp [poly1305.BLOCK_BYTES]
  simp only [hB]
  step
  step with pad_block_loop_spec chunk (Array.repeat 16#usize 0#u8) 0#usize hc (by simp)
    (by simp [Array.repeat]) as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  rw [hb1, Array.set_val_eq, hb, Slice.len_val, List.set_append_right _ _ (by simp), Nat.sub_self,
    show 16 - chunk.length = (15 - chunk.length) + 1 by omega, List.replicate_succ,
    List.set_cons_zero]

theorem leNum_padded (c : List Std.U8) (n : Nat) :
    leNum (c ++ 1#u8 :: List.replicate n 0#u8) = leNum c + 256 ^ c.length := by
  rw [leNum, List.map_append, leNat_append, ← leNum, List.length_map]
  show _ + _ * ((1#u8).bv.toNat + 256 * leNum (List.replicate n 0#u8)) = _
  rw [leNum_replicate_zero]; simp

/-- What the accumulator keeps across `absorb`: `Inv`, the key from `st0`, and section 2.5.1's
accumulator after the blocks before `off`. -/
structure Absorbing (st0 : poly1305.limbs64.Limbs64) (msg : List Std.U8)
    (acc : poly1305.limbs64.Limbs64) (off : Nat) : Prop where
  inv : Inv acc
  r : acc.r = st0.r
  s : acc.s = st0.s
  aligned : off % 16 = 0
  le : off ≤ msg.length
  acc : hval acc.h % Limbs64.P = accK (rval st0) (bytesOf msg) (off / 16)

theorem rval_eq {a b : poly1305.limbs64.Limbs64} (h : a.r = b.r) : rval a = rval b := by
  simp only [rval, h]

theorem slice_length (l : List α) (i j : Nat) : (l.slice i j).length = min (j - i) (l.length - i) := by
  simp [List.slice]

theorem absorb_loop_spec (st0 : poly1305.limbs64.Limbs64) (msg : Slice Std.U8) (len : Std.Usize)
    (hlen : len.val = msg.length) (acc : poly1305.limbs64.Limbs64) (off : Std.Usize)
    (h : Absorbing st0 msg.val acc off.val) :
    poly1305.absorb_loop acc msg len off ⦃ p =>
      Absorbing st0 msg.val p.1 p.2.val ∧ msg.length - p.2.val < 16 ⦄ := by
  unfold poly1305.absorb_loop
  apply loop.spec_decr_nat
    (fun (p : poly1305.limbs64.Limbs64 × Std.Usize) => msg.length - p.2.val)
    (fun p => Absorbing st0 msg.val p.1 p.2.val)
  · rintro ⟨a, o⟩ ha
    simp only at ha ⊢
    unfold poly1305.absorb_loop.body
    have hB : poly1305.BLOCK_BYTES = 16#usize := by simp [poly1305.BLOCK_BYTES]
    simp only [hB]
    have hml : msg.val.length = msg.length := rfl
    have hle := ha.le
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ msg.length := by scalar_tac
      step with block_spec a ha.inv msg o true hat as ⟨a1, hinv, hr, hs1, hs, hh⟩
      step as ⟨o1, ho1⟩
      have hal := ha.aligned
      have hk : (o.val + 16) / 16 = o.val / 16 + 1 := by omega
      refine ⟨⟨hinv, hr.trans ha.r, hs.trans ha.s, by omega, by omega, ?_⟩, by omega⟩
      rw [hh, ho1, hk, accK_succ, stepFn, ← ha.acc, num_spec,
        show 16 * (o.val / 16) = o.val by omega, slice_length,
        show min (o.val + 16 - o.val) (msg.val.length - o.val) = 16 by omega, ← rval_eq ha.r, P_eq]
      simp only [↓reduceIte]
      rw [Nat.add_assoc, mul_mod_P]
      norm_num
    · rename_i hlt
      simp only [WP.spec_ok]
      exact ⟨ha, by scalar_tac⟩
  · exact h

theorem bytesOf_size (l : List Std.U8) : (bytesOf l).size = l.length := by
  simp [bytesOf, ByteArray.size]

/-- `absorb(acc, message)` from `new`'s state: section 2.5.1's accumulator over every block. -/
theorem absorb_spec (st0 : poly1305.limbs64.Limbs64) (msg : Slice Std.U8) (inv : Inv st0)
    (h0 : hval st0.h = 0) :
    poly1305.absorb st0 msg ⦃ acc => Inv acc ∧ acc.r = st0.r ∧ acc.s = st0.s ∧
      hval acc.h % Limbs64.P = Aead.Spec.Poly1305.accumulate (rval st0) (bytesOf msg.val) ⦄ := by
  unfold poly1305.absorb
  have hml : msg.val.length = msg.length := rfl
  step with absorb_loop_spec st0 msg (Slice.len msg) (by simp) st0 0#usize
    ⟨inv, rfl, rfl, by simp, by simp, by simp [h0, accK]⟩ as ⟨a, o, ha, hlt⟩
  rw [accumulate_eq, bytesOf_size]
  split
  · rename_i hol
    have hol' : o.val < msg.length := by scalar_tac
    step as ⟨sl, hsl⟩
    have hsll : sl.length = msg.length - o.val := by
      simp [Slice.length, hsl]
    step with pad_block_spec sl (by omega) as ⟨pb, hpb⟩
    step as ⟨s1, hs1⟩
    have hs1l : s1.length = 16 := by simp [hs1]
    step with block_spec a ha.inv s1 0#usize false (by simp [hs1l]) as ⟨a1, hinv, hr, _, hs, hh⟩
    have hk : (msg.length + 15) / 16 = o.val / 16 + 1 := by have := ha.aligned; omega
    refine ⟨hinv, hr.trans ha.r, hs.trans ha.s, ?_⟩
    rw [hh, hml, hk, accK_succ, stepFn, ← ha.acc, num_spec, show 16 * (o.val / 16) = o.val by
      have := ha.aligned; omega]
    have hs1v : s1.val = pb.val := by simp [hs1]
    have hsv : sl.val.length = sl.length := rfl
    have hsl' : s1.val.slice 0 (0 + 16) = sl.val ++ 1#u8 :: List.replicate (15 - sl.length) 0#u8 := by
      rw [hs1v, hpb, List.slice, List.drop_zero, Nat.sub_zero, List.take_of_length_le]
      simp; omega
    have hdrop : msg.val.slice o.val (o.val + 16) = sl.val := by
      rw [hsl, List.slice, List.take_of_length_le]; simp; omega
    rw [hsl', leNum_padded, hdrop, rval_eq ha.r, P_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [mul_mod_P]
  · rename_i hge
    have := ha.le
    have heq : o.val = msg.length := by scalar_tac
    have hk : (msg.length + 15) / 16 = o.val / 16 := by have := ha.aligned; omega
    simp only [WP.spec_ok]
    exact ⟨ha.inv, ha.r, ha.s, by rw [hml, hk]; exact ha.acc⟩

/-- `mac(key, message)` returns RFC 8439 section 2.5.1's `poly1305_mac(msg, key)`. -/
theorem mac_spec (key : Array Std.U8 32#usize) (msg : Slice Std.U8) :
    poly1305.mac key msg ⦃ t =>
      t.val.map toU8 = (Aead.Spec.Poly1305.mac (bytesOf msg.val) (keyVec key)).toList ⦄ := by
  unfold poly1305.mac
  step with new_spec key as ⟨st, hinv, h0, hr, hsv⟩
  step with absorb_spec st msg hinv h0 as ⟨acc, hinv', hr', hs', hacc⟩
  step with tag_spec acc hinv'.h2 as ⟨t, ht⟩
  apply leU_inj _ _ (by simp)
  rw [leU_map, ht, hacc, hr, show sval acc = sval st by simp only [sval, hs'], hsv,
    Aead.Spec.Poly1305.mac, Vector.toList_ofFn, leU_ofFn]
  rfl

end Chacha20Poly1305.Poly1305
