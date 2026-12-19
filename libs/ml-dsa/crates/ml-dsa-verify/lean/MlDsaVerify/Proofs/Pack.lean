/-
`pack_bits` in `src/encode.rs` on the extracted code: byte `k` of its output is byte `k` of
`Σ w[i]·2^(b·i)`, which `PackSpec` shows is FIPS 204's SimpleBitPack (Algorithm 16).
-/
import MlDsaVerify.Proofs.Encode
import MlDsaVerify.Proofs.PackSpec

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- The extraction's polynomial as the specification's integer polynomial. -/
def intPolyOf (a : Array Std.I32 256#usize) : IntPoly := Vector.ofFn fun i => (a.val[i.val]!).val

theorem intPolyOf_get (a : Array Std.I32 256#usize) (i : Nat) (hi : i < 256) :
    (intPolyOf a)[i]! = (a.val[i]!).val := by
  simp [intPolyOf, hi]

theorem i32_bv_toNat (x : Std.I32) (h : 0 ≤ x.val) : x.bv.toNat = x.val.toNat := by
  simp only [IScalar.val, BitVec.toInt_eq_toNat_cond] at h ⊢
  by_cases hc : 2 * x.bv.toNat < 2^32 <;> simp at h ⊢ <;> omega

/-- The bytes of `L + 2^m·R` below bit `m` are those of `L`. -/
theorem byte_of_prefix (L R m k : Nat) (h : 8 * k + 8 ≤ m) :
    (L + 2^m * R) / 2^(8 * k) % 256 = L / 2^(8 * k) % 256 := by
  rw [show 2^m * R = 2^(8 * k) * (256 * (2^(m - 8 * k - 8) * R)) by
      rw [show (256 : Nat) = 2^8 from rfl, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
        ← Nat.pow_add]; congr 2; omega,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem list_set_get! (l : List Std.U8) (i k : Nat) (x : Std.U8) (hk : k < l.length) :
    (l.set i x)[k]! = if i = k then x else l[k]! := by
  have h1 : k < (l.set i x).length := by simpa using hk
  rw [getElem!_pos (l.set i x) k h1, getElem!_pos l k hk, List.getElem_set]

theorem pack_inner_spec (bits : Std.U32) (i : Nat) (P N : Nat)
    (hb2 : bits.val ≤ 20) (hi : i < 256)
    (out : Slice Std.U8) (acc : Std.U64) (held : Std.U32) (next : Std.Usize)
    (hlen : out.length = 32 * bits.val)
    (hheld : held.val + 8 * next.val = bits.val * (i + 1)) (hh : held.val < 8 + bits.val)
    (hacc : acc.val = P / 2^(8 * next.val))
    (hNP : ∀ k, 8 * k + 8 ≤ bits.val * (i + 1) → N / 2^(8 * k) % 256 = P / 2^(8 * k) % 256)
    (hout : ∀ k < next.val, (out.val[k]!).val = N / 2^(8 * k) % 256) :
    encode.pack_bits_loop0_loop0 out acc held next ⦃ r =>
      r.1.length = 32 * bits.val ∧ r.2.2.1.val < 8 ∧
      r.2.2.1.val + 8 * r.2.2.2.val = bits.val * (i + 1) ∧
      r.2.1.val = P / 2^(8 * r.2.2.2.val) ∧
      ∀ k < r.2.2.2.val, (r.1.val[k]!).val = N / 2^(8 * k) % 256 ⦄ := by
  unfold encode.pack_bits_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U64 × Std.U32 × Std.Usize) => p.2.2.1.val)
    (fun p => p.1.length = 32 * bits.val ∧ p.2.2.1.val + 8 * p.2.2.2.val = bits.val * (i + 1) ∧
      p.2.2.1.val < 8 + bits.val ∧ p.2.1.val = P / 2^(8 * p.2.2.2.val) ∧
      ∀ k < p.2.2.2.val, (p.1.val[k]!).val = N / 2^(8 * k) % 256)
  · rintro ⟨out, acc, held, next⟩ ⟨hlen, hheld, hh, hacc, hout⟩
    simp only at hlen hheld hh hacc hout ⊢
    unfold encode.pack_bits_loop0_loop0.body
    split
    · rename_i hge
      have hge' : 8 ≤ held.val := by scalar_tac
      have hbi : bits.val * (i + 1) ≤ bits.val * 256 := Nat.mul_le_mul_left _ (by omega)
      have hn : next.val < out.length := by omega
      step as ⟨a, ha⟩
      have ha0 : 0 < a.val.length := by rw [ha]; simp
      step as ⟨x, hx⟩
      have hl : acc.bv.toLEBytes = acc.bv.setWidth 8 :: BitVec.toLEBytes ((acc.bv >>> 8).setWidth (64 - 8)) := by
        rw [BitVec.toLEBytes.eq_1]
        simp only [show (64 : Nat) > 0 from by decide, ↓reduceIte]
      have hxv : x.val = acc.val % 256 := by
        rw [hx]
        simp only [ha, hl, List.map_cons, List.getElem_cons_zero]
        show (acc.bv.setWidth 8).toNat = acc.val % 256
        rw [BitVec.toNat_setWidth, U64.bv_toNat]
      step as ⟨s, hs⟩
      step as ⟨next1, hnext1⟩
      step as ⟨acc1, hacc1, _⟩
      step as ⟨held1, hheld1⟩
      refine ⟨by rw [hs]; simpa using hlen, by omega, by omega, ?_, ?_, by omega⟩
      · rw [hacc1, Nat.shiftRight_eq_div_pow, hacc, Nat.div_div_eq_div_mul, ← Nat.pow_add, hnext1,
          Nat.mul_add, Nat.mul_one]
      · intro k hk
        rw [hs, Slice.set_val_eq]
        have hkl : k < out.val.length := by simp [Slice.length] at hlen ⊢; omega
        rw [list_set_get! _ _ _ _ hkl]
        split
        · rename_i hkn; subst hkn
          rw [hxv, hacc, hNP _ (by omega)]
        · exact hout k (by omega)
    · rename_i hlt
      have hlt' : held.val < 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hlen, hlt', hheld, hacc, hout⟩
  · exact ⟨hlen, hheld, hh, hacc, hout⟩

/-- Coefficient `i` of `w` as a natural number. -/
def coeffNat (w : Array Std.I32 256#usize) (i : Nat) : Nat := (w.val[i]!).val.toNat

theorem pack_outer_spec (w : Array Std.I32 256#usize) (bits : Std.U32)
    (hb2 : bits.val ≤ 20)
    (hw : ∀ i < 256, 0 ≤ (w.val[i]!).val ∧ (w.val[i]!).val < 2^bits.val)
    (out : Slice Std.U8) (acc : Std.U64) (held : Std.U32) (next i : Std.Usize)
    (hlen : out.length = 32 * bits.val) (hi : i.val ≤ 256)
    (hheld : held.val + 8 * next.val = bits.val * i.val) (hh : held.val < 8)
    (hacc : acc.val = packNat (coeffNat w) bits.val i.val / 2^(8 * next.val))
    (hout : ∀ k < next.val, (out.val[k]!).val =
      packNat (coeffNat w) bits.val 256 / 2^(8 * k) % 256) :
    encode.pack_bits_loop0 w bits out acc held next i ⦃ r =>
      r.length = 32 * bits.val ∧ ∀ k < 32 * bits.val, (r.val[k]!).val =
        packNat (coeffNat w) bits.val 256 / 2^(8 * k) % 256 ⦄ := by
  have hwn : ∀ j < 256, coeffNat w j < 2^bits.val := fun j hj => by
    have := hw j hj
    have e : ((2^bits.val : Nat) : Int) = (2 : Int)^bits.val := by push_cast; rfl
    unfold coeffNat; omega
  unfold encode.pack_bits_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U64 × Std.U32 × Std.Usize × Std.Usize) => 256 - p.2.2.2.2.val)
    (fun p => p.1.length = 32 * bits.val ∧ p.2.2.2.2.val ≤ 256 ∧
      p.2.2.1.val + 8 * p.2.2.2.1.val = bits.val * p.2.2.2.2.val ∧ p.2.2.1.val < 8 ∧
      p.2.1.val = packNat (coeffNat w) bits.val p.2.2.2.2.val / 2^(8 * p.2.2.2.1.val) ∧
      ∀ k < p.2.2.2.1.val, (p.1.val[k]!).val =
        packNat (coeffNat w) bits.val 256 / 2^(8 * k) % 256)
  · rintro ⟨out, acc, held, next, i⟩ ⟨hlen, hi, hheld, hh, hacc, hout⟩
    simp only at hlen hi hheld hh hacc hout ⊢
    unfold encode.pack_bits_loop0.body
    simp only [params.N]
    split
    · rename_i hlt
      have hi' : i.val < 256 := by scalar_tac
      step as ⟨x, hx⟩
      have hxw : x = w.val[i.val]! := by rw [hx]; simp [hi']
      have hx0 := hw i.val hi'
      rw [← hxw] at hx0
      step as ⟨u, hu⟩
      have huv : u.val = coeffNat w i.val := by
        have e : u.val = x.bv.toNat := by rw [← hu]; rfl
        rw [e, i32_bv_toNat _ hx0.1, coeffNat, hxw]
      simp only [lift]
      have hcw : coeffNat w i.val < 2^20 := by
        have := hwn i.val hi'
        have : 2^bits.val ≤ 2^20 := Nat.pow_le_pow_right (by omega) hb2
        omega
      have hs : U64.size = 2^64 := by rw [U64.size, U64.numBits]; rfl
      have hsh : (core.convert.num.FromU64U32.from u).val <<< held.val < U64.size := by
        rw [core.convert.num.FromU64U32.from_val_eq, Nat.shiftLeft_eq, huv, hs]
        have : 2^held.val ≤ 2^7 := Nat.pow_le_pow_right (by omega) (by omega)
        have : coeffNat w i.val * 2^held.val ≤ 2^20 * 2^7 :=
          Nat.mul_le_mul (by omega) this
        omega
      step as ⟨y, hy, _⟩
      have hacc_lt : acc.val < 2^held.val := by
        rw [hacc, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
          show held.val + 8 * next.val = bits.val * i.val by omega]
        exact packNat_lt _ _ _ (fun j hj => hwn j (by omega))
      have hacc1 : (acc ||| y).val = packNat (coeffNat w) bits.val (i.val + 1) / 2^(8 * next.val) := by
        rw [UScalar.val_or, hy, Nat.mod_eq_of_lt hsh, core.convert.num.FromU64U32.from_val_eq, huv,
          or_shift_eq_add _ _ _ hacc_lt, hacc, packNat,
          show bits.val * i.val = 8 * next.val + held.val by omega, Nat.pow_add,
          show coeffNat w i.val * (2^(8 * next.val) * 2^held.val) =
            2^(8 * next.val) * (coeffNat w i.val * 2^held.val) by ring,
          Nat.add_mul_div_left _ _ (by positivity)]
      step as ⟨held1, hheld1⟩
      obtain ⟨R, hR⟩ := packNat_split (coeffNat w) bits.val (i.val + 1) 256 (by omega)
      step with pack_inner_spec bits i.val (packNat (coeffNat w) bits.val (i.val + 1))
        (packNat (coeffNat w) bits.val 256) hb2 hi' out (acc ||| y) held1 next hlen
        (by rw [hheld1, Nat.mul_add, Nat.mul_one]; omega) (by omega) hacc1
        (fun k hk => by rw [hR]; exact byte_of_prefix _ _ _ _ hk) hout
        as ⟨out1, acc2, held2, next1, h1, h2, h3, h4, h5⟩
      step as ⟨i5, hi5⟩
      refine ⟨h1, by omega, by rw [hi5]; exact h3, h2, by rw [hi5]; exact h4, h5, by omega⟩
    · rename_i hge
      have hi' : i.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hlen, fun k hk => hout k ?_⟩
      rw [hi'] at hheld
      omega
  · exact ⟨hlen, hi, hheld, hh, hacc, hout⟩

/-- `pack_bits`: byte `k` of its `32·b` output bytes is byte `k` of `Σ w[i]·2^(b·i)`, when every
coefficient lies in `[0, 2^b)`. -/
theorem pack_bits_spec (w : Array Std.I32 256#usize) (bits : Std.U32) (out : Slice Std.U8)
    (hb1 : 0 < bits.val) (hb2 : bits.val ≤ 20) (hlen : out.length = 32 * bits.val)
    (hw : ∀ i < 256, 0 ≤ (w.val[i]!).val ∧ (w.val[i]!).val < 2^bits.val) :
    encode.pack_bits w bits out ⦃ r =>
      r.length = 32 * bits.val ∧ ∀ k < 32 * bits.val, (r.val[k]!).val =
        packNat (coeffNat w) bits.val 256 / 2^(8 * k) % 256 ⦄ := by
  unfold encode.pack_bits
  simp only [encode.BITS_MAX]
  step as ⟨_⟩
  step as ⟨_⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨_⟩
  apply pack_outer_spec w bits hb2 hw out 0#u64 0#u32 0#usize 0#usize hlen (by decide)
    (by simp) (by decide) (by simp [packNat]) (fun k hk => by simp at hk)

theorem list_eq_of_get! (l1 l2 : List UInt8) (h : l1.length = l2.length)
    (h2 : ∀ k < l1.length, l1[k]! = l2[k]!) : l1 = l2 :=
  List.ext_getElem h fun k h1 h1' => by have := h2 k h1; simpa [h1, h1'] using this

/-- `pack_bits` is FIPS 204's SimpleBitPack (Algorithm 16) with `bitlen b'` bits a coefficient. -/
theorem pack_bits_simpleBitPack (w : Array Std.I32 256#usize) (bits : Std.U32) (out : Slice Std.U8)
    (b : Nat) (hbits : bitlen b = bits.val)
    (hb1 : 0 < bits.val) (hb2 : bits.val ≤ 20) (hlen : out.length = 32 * bits.val)
    (hw : ∀ i < 256, 0 ≤ (w.val[i]!).val ∧ (w.val[i]!).val < 2^bits.val) :
    encode.pack_bits w bits out ⦃ r => bytesOf r.val = SimpleBitPack (intPolyOf w) b ⦄ := by
  apply WP.spec_mono (pack_bits_spec w bits out hb1 hb2 hlen hw)
  rintro r ⟨h1, h2⟩
  have hpw : ∀ i : Nat, i < 256 → 0 ≤ (intPolyOf w)[i]! ∧ (intPolyOf w)[i]!.toNat < 2^(bitlen b) := by
    intro i hi
    rw [intPolyOf_get _ _ hi, hbits]
    have := hw i hi
    have e : ((2^bits.val : Nat) : Int) = (2 : Int)^bits.val := by push_cast; rfl
    omega
  obtain ⟨g1, g2⟩ := simpleBitPack_get (intPolyOf w) b hpw
  have hfun : packNat (fun i : Nat => (intPolyOf w)[i]!.toNat) (bitlen b) 256 =
      packNat (coeffNat w) (bitlen b) 256 :=
    packNat_congr _ _ _ _ fun i hi => by rw [intPolyOf_get _ _ hi, coeffNat]
  apply list_eq_of_get!
  · rw [bytesOf_length, g1, hbits]; exact h1
  · intro k hk
    rw [bytesOf_length] at hk
    have hk' : k < 32 * bits.val := by rw [← h1]; simpa [Slice.length] using hk
    rw [g2 k (by rw [hbits]; exact hk'), hfun, hbits, ← h2 k hk']
    simp [bytesOf, hk]

end MlDsaVerify
