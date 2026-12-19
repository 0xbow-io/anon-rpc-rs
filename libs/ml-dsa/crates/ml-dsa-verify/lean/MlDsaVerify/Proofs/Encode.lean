/-
`src/encode.rs` on the extracted code: `unpack_bits` reads coefficient `i` as bits `c·i` to
`c·i + c - 1` of the little-endian integer the bytes encode, which `EncodeSpec` shows is
SimpleBitUnpack's coefficient; `unpack_t1` and `unpack_z` are pkDecode's and sigDecode's
unpackings.
-/
import MlDsaVerify.Proofs.Arith
import MlDsaVerify.Proofs.Basic
import MlDsaVerify.Proofs.EncodeSpec
import MlDsaVerify.Proofs.Ntt
import MlDsaVerify.Proofs.ParamsMatch

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- The extraction's bytes as the specification's byte string. -/
def bytesOf (l : List Std.U8) : Bytes := l.map fun x => UInt8.ofNat x.val

theorem bytesOf_length (l : List Std.U8) : (bytesOf l).length = l.length := by
  simp [bytesOf]

theorem bytesOf_take (l : List Std.U8) (n : Nat) : bytesOf (l.take n) = (bytesOf l).take n := by
  simp [bytesOf, List.map_take]

theorem bytesOf_get (l : List Std.U8) (n : Nat) (h : n < l.length) :
    (bytesOf l)[n]!.toNat = l[n]!.val := by
  have hb := (l[n]'h).hBounds
  simp only [UScalarTy.U8_numBits_eq] at hb
  simp [bytesOf, h]

/-- Appending a byte above `held` bits that fit below it adds it. -/
theorem or_shift_eq_add (acc b h : Nat) (hacc : acc < 2^h) : acc ||| b <<< h = acc + b * 2^h := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq]; ring

theorem unpack_inner_spec (bytes : Slice Std.U8) (bits : Std.U32) (i : Nat)
    (hb2 : bits.val ≤ 20) (hlen : bytes.length = 32 * bits.val) (hi : i < 256)
    (acc : Std.U64) (held : Std.U32) (next : Std.Usize)
    (hheld : held.val + bits.val * i = 8 * next.val) (hh8 : held.val < bits.val + 8)
    (hacc : acc.val = leNat (bytesOf (bytes.val.take next.val)) / 2^(bits.val * i))
    (hn : next.val ≤ bytes.length) :
    encode.unpack_bits_loop0_loop0 bytes bits acc held next ⦃ p =>
      bits.val ≤ p.2.1.val ∧ p.2.1.val < bits.val + 8 ∧
      p.2.1.val + bits.val * i = 8 * p.2.2.val ∧
      p.1.val = leNat (bytesOf (bytes.val.take p.2.2.val)) / 2^(bits.val * i) ∧
      p.2.2.val ≤ bytes.length ⦄ := by
  unfold encode.unpack_bits_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Std.U64 × Std.U32 × Std.Usize) => bits.val - p.2.1.val)
    (fun p => p.2.1.val + bits.val * i = 8 * p.2.2.val ∧ p.2.1.val < bits.val + 8 ∧
      p.1.val = leNat (bytesOf (bytes.val.take p.2.2.val)) / 2^(bits.val * i) ∧
      p.2.2.val ≤ bytes.length)
  · rintro ⟨acc, held, next⟩ ⟨hheld, hh8, hacc, hn⟩
    simp only at hheld hh8 hacc hn ⊢
    unfold encode.unpack_bits_loop0_loop0.body
    split
    · rename_i hlt
      have hlt' : held.val < bits.val := by scalar_tac
      have hbi : bits.val * i + bits.val ≤ bits.val * 256 := by
        have := Nat.mul_le_mul_left bits.val (show i + 1 ≤ 256 by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      have hnl : next.val < bytes.length := by omega
      step as ⟨x, hx⟩
      simp only [lift]
      have hxv : x = bytes.val[next.val]! := by rw [hx]; simp [hnl]
      have hx8 : x.val < 256 := by have := x.hBounds; simpa using this
      have hsh : (core.convert.num.FromU64U8.from x).val <<< held.val < U64.size := by
        rw [core.convert.num.FromU64U8.from_val_eq, Nat.shiftLeft_eq]
        have : 2^held.val ≤ 2^19 := Nat.pow_le_pow_right (by omega) (by omega)
        have : x.val * 2^held.val < 256 * 2^19 := by
          calc x.val * 2^held.val < 256 * 2^held.val := by
                apply Nat.mul_lt_mul_of_pos_right hx8; positivity
            _ ≤ 256 * 2^19 := Nat.mul_le_mul_left _ this
        have hs : U64.size = 2^64 := by rw [U64.size, U64.numBits]; rfl
        rw [hs]; omega
      step as ⟨y, hy, _⟩
      step as ⟨next1, hnext1⟩
      step as ⟨held1, hheld1⟩
      have hacc_lt : acc.val < 2^held.val := by
        rw [hacc, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
          show held.val + bits.val * i = 8 * next.val by omega]
        have := leNat_lt (bytesOf (bytes.val.take next.val))
        rwa [bytesOf_length, List.length_take, Nat.min_eq_left (by simpa using hn)] at this
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [UScalar.val_or, hy, Nat.mod_eq_of_lt hsh, or_shift_eq_add _ _ _ hacc_lt, hnext1,
        bytesOf_take, leNat_take_succ _ _ (by simpa [bytesOf_length] using hnl), ← bytesOf_take,
        hacc, core.convert.num.FromU64U8.from_val_eq, hxv, bytesOf_get _ _ (by simpa using hnl),
        show 8 * next.val = bits.val * i + held.val by omega, Nat.pow_add]
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      simp [Nat.mul_comm]
    · rename_i hge
      have hge' : bits.val ≤ held.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hge', hh8, hheld, hacc, hn⟩
  · exact ⟨hheld, hh8, hacc, hn⟩

theorem bmod32_small (n : Nat) (h : n < 2^31) : Int.bmod (n : Int) (2^32) = n := by
  rw [Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
  split <;> omega

/-- The bits from `b·i` to `b·i + b - 1` of `L + 2^(8n)·R`, when `8n ≥ b·i + b`, are those of
`L`. -/
theorem window_of_prefix (L R b i n held : Nat) (h : held + b * i = 8 * n) (hb : b ≤ held) :
    (L + 2^(8 * n) * R) / 2^(b * i) % 2^b = L / 2^(b * i) % 2^b := by
  rw [← h, Nat.pow_add, Nat.mul_comm (2^held), Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity),
    show 2^held * R = 2^b * (2^(held - b) * R) by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hb],
    Nat.add_mul_mod_self_left]

theorem unpack_outer_spec (bytes : Slice Std.U8) (bits : Std.U32) (mask : Std.U64)
    (hb2 : bits.val ≤ 20) (hlen : bytes.length = 32 * bits.val)
    (hmask : mask.val = 2^bits.val - 1)
    (out : Array Std.I32 256#usize) (acc : Std.U64) (held : Std.U32) (next i : Std.Usize)
    (hi : i.val ≤ 256) (hheld : held.val + bits.val * i.val = 8 * next.val) (hh8 : held.val < 8)
    (hacc : acc.val = leNat (bytesOf (bytes.val.take next.val)) / 2^(bits.val * i.val))
    (hn : next.val ≤ bytes.length)
    (hout : ∀ j < i.val, (out.val[j]!).val =
      ((leNat (bytesOf bytes.val) / 2^(j * bits.val) % 2^bits.val : Nat) : Int)) :
    encode.unpack_bits_loop0 bytes bits out mask acc held next i ⦃ r => ∀ j < 256,
      (r.val[j]!).val = ((leNat (bytesOf bytes.val) / 2^(j * bits.val) % 2^bits.val : Nat) : Int) ⦄ := by
  unfold encode.unpack_bits_loop0
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.U64 × Std.U32 × Std.Usize × Std.Usize) =>
      256 - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ 256 ∧ p.2.2.1.val + bits.val * p.2.2.2.2.val = 8 * p.2.2.2.1.val ∧
      p.2.2.1.val < 8 ∧
      p.2.1.val = leNat (bytesOf (bytes.val.take p.2.2.2.1.val)) / 2^(bits.val * p.2.2.2.2.val) ∧
      p.2.2.2.1.val ≤ bytes.length ∧
      (∀ j < p.2.2.2.2.val, (p.1.val[j]!).val =
        ((leNat (bytesOf bytes.val) / 2^(j * bits.val) % 2^bits.val : Nat) : Int)))
  · rintro ⟨out, acc, held, next, i⟩ ⟨hi, hheld, hh8, hacc, hn, hout⟩
    simp only at hi hheld hh8 hacc hn hout ⊢
    unfold encode.unpack_bits_loop0.body
    simp only [params.N]
    split
    · rename_i hlt
      have hi' : i.val < 256 := by scalar_tac
      step with unpack_inner_spec bytes bits i.val hb2 hlen hi' acc held next hheld (by omega)
        hacc hn as ⟨acc1, held1, next1, h1, h2, h3, h4, h5⟩
      simp only [lift]
      have hw : acc1.val % 2^bits.val =
          leNat (bytesOf bytes.val) / 2^(i.val * bits.val) % 2^bits.val := by
        rw [leNat_split (bytesOf bytes.val) next1.val (by simpa [bytesOf_length] using h5),
          ← bytesOf_take, Nat.mul_comm i.val, window_of_prefix _ _ _ _ _ _ h3 h1, h4]
      have hlt20 : acc1.val % 2^bits.val < 2^31 := by
        have := Nat.mod_lt acc1.val (show 0 < 2^bits.val by positivity)
        have : 2^bits.val ≤ 2^20 := Nat.pow_le_pow_right (by omega) hb2
        omega
      step as ⟨a, ha⟩
      step as ⟨acc2, hacc2, _⟩
      step as ⟨held2, hheld2⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega, ?_, h5, ?_, by omega⟩
      · rw [hheld2, hi3, Nat.mul_add, Nat.mul_one]; omega
      · rw [hacc2, Nat.shiftRight_eq_div_pow, h4, Nat.div_div_eq_div_mul, ← Nat.pow_add, hi3,
          Nat.mul_add, Nat.mul_one]
      · intro j hj
        rw [ha, arr_get_set _ _ _ _ hi' (by omega)]
        split
        · rename_i h; subst h
          rw [UScalar.hcast_val_eq, UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hw.symm]
          simp only [IScalarTy.I32_numBits_eq]
          rw [bmod32_small _ hlt20, hw]
        · exact hout j (by omega)
    · rename_i hge
      have hi' : i.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      intro j hj; exact hout j (by omega)
  · exact ⟨hi, hheld, hh8, hacc, hn, hout⟩

/-- `unpack_bits`: coefficient `j` is bits `b·j` to `b·j + b - 1` of the little-endian integer
the `32·b` bytes encode, so by `simpleBitUnpack_get` it is FIPS 204's SimpleBitUnpack. -/
theorem unpack_bits_spec (bytes : Slice Std.U8) (bits : Std.U32) (out : Array Std.I32 256#usize)
    (hb1 : 0 < bits.val) (hb2 : bits.val ≤ 20) (hlen : bytes.length = 32 * bits.val) :
    encode.unpack_bits bytes bits out ⦃ r => ∀ j < 256,
      (r.val[j]!).val = ((leNat (bytesOf bytes.val) / 2^(j * bits.val) % 2^bits.val : Nat) : Int) ⦄ := by
  unfold encode.unpack_bits
  simp only [encode.BITS_MAX]
  have hs : U64.size = 2^64 := by rw [U64.size, U64.numBits]; rfl
  have hbits : bits.val ≤ 20 := hb2
  step as ⟨_⟩
  step as ⟨_⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨_⟩
  step as ⟨i3, hi3, _⟩
  have hi3' : i3.val = 2^bits.val := by
    rw [hi3, hs, Nat.shiftLeft_eq, Nat.one_mul]
    apply Nat.mod_eq_of_lt
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : (1#u64 : Std.U64).val ≤ i3.val := by
    rw [hi3']; exact Nat.one_le_two_pow
  step as ⟨mask, hmask⟩
  apply unpack_outer_spec bytes bits mask hbits hlen (by rw [hmask, hi3']) out
    0#u64 0#u32 0#usize 0#usize (by decide) (by simp) (by decide) (by simp [leNat, bytesOf])
    (by simp) (fun j hj => by simp at hj)

theorem bytesOf_slice (l : List Std.U8) (a b : Nat) :
    bytesOf (l.slice a b) = slice (bytesOf l) a b := by
  simp [bytesOf, List.slice, slice, List.map_take, List.map_drop]

/-- `unpack_t1`: row `i` of `t1` is pkDecode's SimpleBitUnpack of its 320 bytes (FIPS 204
Algorithm 23 line 3), read from the key's `t1` bytes. -/
theorem unpack_t1_spec (t1 : Slice Std.U8) (i : Std.Usize) (out : Array Std.I32 256#usize)
    (hi : (i.val + 1) * 320 ≤ t1.length) :
    encode.unpack_t1 t1 i out ⦃ r => ∀ j < 256, (r.val[j]!).val =
      (SimpleBitUnpack (slice (bytesOf t1.val) (i.val * 320) ((i.val + 1) * 320))
        (2 ^ (bitlen (q - 1) - d) - 1))[j]! ⦄ := by
  unfold encode.unpack_t1
  simp only [params.T1_POLY_BYTES]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s, hs, hsl⟩
  have htl : t1.val.length = t1.length := rfl
  apply WP.spec_mono (unpack_bits_spec s 10#u32 out (by decide) (by decide)
    (by rw [hsl, hi3, hi1, hi2]; simp; omega))
  intro r hr j hj
  have hb : bitlen (2 ^ (bitlen (q - 1) - d) - 1) = 10 := by decide
  have hl : (slice (bytesOf t1.val) (i.val * 320) ((i.val + 1) * 320)).length =
      32 * bitlen (2 ^ (bitlen (q - 1) - d) - 1) := by
    rw [hb, slice, List.length_take, List.length_drop, bytesOf_length]; omega
  have hs' : s.val = List.slice (i.val * 320) ((i.val + 1) * 320) t1.val := by
    rw [hs, hi1, hi3, hi2]
  rw [simpleBitUnpack_get _ _ hl j hj, hb, hr j hj, ← bytesOf_slice, ← hs']
  rfl

/-- `unpack_z`: polynomial `z[i]` is sigDecode's BitUnpack(x_i, γ1 - 1, γ1) (FIPS 204
Algorithm 27 line 3), read from the signature's `z` bytes. -/
theorem unpack_z_spec (p : params.Params) (P : ParamSet) (hm : Matches p P)
    (z : Slice Std.U8) (i : Std.Usize) (out : Array Std.I32 256#usize)
    (hi : (i.val + 1) * (32 * (p.gamma1_log2.val + 1)) ≤ z.length) :
    encode.unpack_z p z i out ⦃ r => ∀ j < 256, (r.val[j]!).val =
      (BitUnpack (slice (bytesOf z.val) (i.val * (32 * (p.gamma1_log2.val + 1)))
        ((i.val + 1) * (32 * (p.gamma1_log2.val + 1)))) (P.γ₁ - 1) P.γ₁)[j]! ⦄ := by
  obtain ⟨_, _, _, _, hg, hg1, _⟩ := hm
  unfold encode.unpack_z params.Params.z_poly_bytes params.Params.z_bits params.Params.gamma1
  have hglt : p.gamma1_log2.val ≤ 19 := by omega
  step as ⟨zb, hzb⟩
  step as ⟨zbu, hzbu⟩
  step as ⟨len, hlen⟩
  have hlenv : len.val = 32 * (p.gamma1_log2.val + 1) := by
    rw [hlen, hzbu, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [hzb]; have : (2:Nat)^20 ≤ 2^UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> simp [*])
      omega), hzb]; ring
  have hzl : z.val.length = z.length := rfl
  have hzmax := z.property
  have hmul : i.val * len.val + len.val = (i.val + 1) * len.val := by ring
  rw [← hlenv] at hi
  have hle1 : i.val + 1 ≤ (i.val + 1) * len.val := Nat.le_mul_of_pos_right _ (by omega)
  have hzm : z.length ≤ Usize.max := by have := z.property; scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s, hs, hsl⟩
  have hs' : s.val = List.slice (i.val * len.val) ((i.val + 1) * len.val) z.val := by
    rw [hs, hi1, hi3, hi2]
  step as ⟨zb', hzb'⟩
  step with unpack_bits_spec s zb' out (by omega) (by omega)
    (by rw [hsl, hi3, hi1, hi2, hzb', ← hmul, hlenv]; omega)
    as ⟨out1, hout1⟩
  step as ⟨g1, hg1v, _⟩
  have hbl : bitlen (P.γ₁ - 1 + P.γ₁) = p.gamma1_log2.val + 1 := by
    rw [hg1]; rcases hg with h | h <;> rw [h] <;> decide
  have hg1' : g1.val = 2^p.gamma1_log2.val := by
    rcases hg with h | h <;>
      (rw [hg1v, h]; simp [I32.size, Int.shiftLeft_eq, Int.bmod_def, I32.numBits])
  have hzbv : zb'.val = p.gamma1_log2.val + 1 := by rw [hzb']; ring
  unfold encode.unpack_z_loop
  apply WP.spec_mono (map_loop_rel_spec (fun x => g1 - x)
    (fun x y => y.val = g1.val - x.val)
    (fun x => 0 ≤ x.val ∧ x.val < 2 * 2^p.gamma1_log2.val) ?_ ?_ out1 ?_)
  · intro r hr j hj
    rw [hr j hj, bitUnpack_get _ _ _ (by
        rw [hbl, slice, List.length_take, List.length_drop, bytesOf_length, ← hlenv]; omega) j hj,
      hout1 j hj, hg1', hbl, ← hlenv, ← bytesOf_slice, ← hs', hzbv, hg1]
    push_cast; ring_nf
  · intro x hx
    step as ⟨y, hy⟩; exact hy
  · intro b j; simp only [encode.unpack_z_loop.body, params.N]
  · intro j hj
    rw [hout1 j hj, hzbv]
    have : (2:Nat)^(p.gamma1_log2.val + 1) = 2 * 2^p.gamma1_log2.val := by ring
    constructor
    · positivity
    · have hm := Nat.mod_lt (leNat (bytesOf s.val) / 2 ^ (j * (p.gamma1_log2.val + 1)))
        (show 0 < 2^(p.gamma1_log2.val + 1) by positivity)
      have hm' : leNat (bytesOf s.val) / 2 ^ (j * (p.gamma1_log2.val + 1)) %
          2^(p.gamma1_log2.val + 1) < 2 * 2^p.gamma1_log2.val := by rw [← this]; exact hm
      exact_mod_cast hm'
