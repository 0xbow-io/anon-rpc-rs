/-
`VerifyingKey::decode` (`src/verify.rs`) against FIPS 204 Algorithm 23 pkDecode: it accepts exactly
the encodings of Table 2's length, and the key holds `ρ`, `tr = H(pk, 64)` (Algorithm 8 line 6) and
`NTT(𝐭₁ · 2^d)` (line 9) row by row, each coefficient in `(-q, q)`.
-/
import MlDsaVerify.Proofs.ParamSpec
import MlDsaVerify.Proofs.Shake
import MlDsaVerify.Proofs.PreHash

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

theorem toZq_congr (a b : Int) (h : a % Q = b % Q) : toZq a = toZq b := by
  rw [toZq_eq_iff]; simp only [Q] at h; omega

/-- A row of 256 `i32`s in `(-q, q)` that represents the polynomial `f` modulo `q`. -/
def RowIs (row : Array Std.I32 256#usize) (f : Poly) : Prop :=
  ∀ j < 256, toZq (row.val[j]!).val = f[j]! ∧ -Q < (row.val[j]!).val ∧ (row.val[j]!).val < Q

/-- `t₁[i] · 2^d` modulo `q`, from the public key. -/
def t1Row (P : ParamSet) (pk : Bytes) (i : Nat) : Poly :=
  ((pkDecode P pk).2[i]!).map fun x => toZq (x * 2 ^ d)

/-- `key` is what `VerifyingKey::decode` makes of the public key `pk` of the parameter set `P`. -/
structure KeyOf (P : ParamSet) (pk : Bytes) (key : verify.VerifyingKey) : Prop where
  set : psSpec key.set = P
  len : pk.length = P.pkLen
  rho : bytesOf key.rho.val = slice pk 0 32
  tr : bytesOf key.tr.val = H pk 64
  t1 : ∀ i < P.k, RowIs (key.t1_hat.val[i]!) (NTT (t1Row P pk i))

theorem slice_drop (L : Bytes) (n a b : Nat) : slice (L.drop n) a b = slice L (n + a) (n + b) := by
  simp [slice, List.drop_drop, show n + b - (n + a) = b - a by omega]

theorem t1Bytes_eq : t1Bytes = 320 := by decide

theorem t1_unpacked (P : ParamSet) (pk : Bytes) (i : Nat) (hi : i < P.k) :
    (pkDecode P pk).2[i]! = SimpleBitUnpack (slice (pk.drop 32) (i * 320) ((i + 1) * 320))
      (2 ^ (bitlen (q - 1) - d) - 1) := by
  rw [slice_drop]
  simp [pkDecode, hi, t1Bytes_eq]

/-- A `t₁` coefficient is ten bits. -/
theorem t1_range (v : Bytes) (hv : v.length = 320) (j : Nat) (hj : j < 256) :
    0 ≤ (SimpleBitUnpack v (2 ^ (bitlen (q - 1) - d) - 1))[j]! ∧
      (SimpleBitUnpack v (2 ^ (bitlen (q - 1) - d) - 1))[j]! < 1024 := by
  have hb : bitlen (2 ^ (bitlen (q - 1) - d) - 1) = 10 := by decide
  rw [simpleBitUnpack_get _ _ (by rw [hb]; omega) _ hj, hb]
  have := Nat.mod_lt (leNat v / 2 ^ (j * 10)) (show 0 < 2 ^ 10 by decide)
  constructor
  · positivity
  · exact_mod_cast this

/-- Lines 70 to 74: each coefficient times `2^13`. -/
theorem shift_loop_spec (row : Array Std.I32 256#usize)
    (h : ∀ j < 256, 0 ≤ (row.val[j]!).val ∧ (row.val[j]!).val < 1024) :
    verify.VerifyingKey.decode_loop0_loop0 row 0#usize ⦃ r => ∀ j < 256,
      (r.val[j]!).val = (row.val[j]!).val * 2 ^ 13 ⦄ := by
  unfold verify.VerifyingKey.decode_loop0_loop0
  apply map_loop_rel_spec (fun x : Std.I32 => x <<< params.D) (fun x y => y.val = x.val * 2 ^ 13)
    (fun x : Std.I32 => 0 ≤ x.val ∧ x.val < 1024)
  · rintro x ⟨h0, h1⟩
    simp only [params.D]
    step as ⟨y, hy, _⟩
    rw [hy]
    simp [I32.size, Int.shiftLeft_eq, Int.bmod_def, I32.numBits]
    omega
  · intro b j; simp only [verify.VerifyingKey.decode_loop0_loop0.body, params.N]
  · exact h

/-- One row of the decoded key. -/
theorem t1_row_spec (P : ParamSet) (pk : Bytes) (t1 : Slice Std.U8) (ht : bytesOf t1.val = pk.drop 32)
    (hl : pk.length = 32 + P.k * 320) (i : Std.Usize) (hi : i.val < P.k)
    (row : Array Std.I32 256#usize) :
    (do
      let row1 ← encode.unpack_t1 t1 i row
      let row2 ← verify.VerifyingKey.decode_loop0_loop0 row1 0#usize
      let row3 ← ntt.ntt row2
      arith.reduce_poly row3) ⦃ r => RowIs r (NTT (t1Row P pk i.val)) ⦄ := by
  have hlen : (i.val + 1) * 320 ≤ P.k * 320 := Nat.mul_le_mul_right _ (by omega)
  have htl : t1.val.length = P.k * 320 := by
    have := congrArg List.length ht
    rw [bytesOf_length, List.length_drop] at this
    omega
  step with unpack_t1_spec t1 i row (by rw [show t1.length = t1.val.length from rfl]; omega)
    as ⟨row1, h1⟩
  rw [ht] at h1
  have hsl : (slice (pk.drop 32) (i.val * 320) ((i.val + 1) * 320)).length = 320 := by
    rw [slice, List.length_take, List.length_drop, List.length_drop, hl]
    omega
  have hr := t1_range _ hsl
  step with shift_loop_spec row1 (fun j hj => by rw [h1 j hj]; exact hr j hj) as ⟨row2, h2⟩
  have hQ : Q = 8380417 := rfl
  step with ntt_spec row2 (2 ^ 23) (by rw [hQ]; norm_num) (fun j hj => by
    rw [h2 j hj, h1 j hj]; have := hr j hj; constructor <;> omega) as ⟨row3, h3⟩
  apply WP.spec_mono (reduce_poly_spec row3 (fun j hj => by
    have := (h3 j hj).2.2; rw [hQ] at this; omega))
  intro r hrr j hj
  obtain ⟨e, lo, hi'⟩ := hrr j hj
  refine ⟨?_, by rw [hQ]; omega, by rw [hQ]; omega⟩
  rw [toZq_congr _ _ e, (h3 j hj).1]
  suffices hp : polyOf row2 = t1Row P pk i.val by rw [hp]
  apply Vector.ext
  intro x hx
  rw [← getElem!_pos, ← getElem!_pos, polyOf_get _ _ hx, h2 x hx, h1 x hx, t1Row,
    t1_unpacked _ _ _ hi]
  generalize SimpleBitUnpack _ _ = S
  rw [getElem!_pos (Vector.map _ S) x hx, Vector.getElem_map, ← getElem!_pos S x hx]
  rfl

/-- `t1_row_spec` in front of a continuation, the form the row loop's body has. -/
theorem t1_row_then {β : Type} (P : ParamSet) (pk : Bytes) (t1 : Slice Std.U8)
    (ht : bytesOf t1.val = pk.drop 32) (hl : pk.length = 32 + P.k * 320) (i : Std.Usize)
    (hi : i.val < P.k) (row : Array Std.I32 256#usize) (K : Array Std.I32 256#usize → Result β)
    (post : β → Prop) (hK : ∀ r, RowIs r (NTT (t1Row P pk i.val)) → K r ⦃ x => post x ⦄) :
    (do
      let row1 ← encode.unpack_t1 t1 i row
      let row2 ← verify.VerifyingKey.decode_loop0_loop0 row1 0#usize
      let row3 ← ntt.ntt row2
      let row4 ← arith.reduce_poly row3
      K row4) ⦃ x => post x ⦄ := by
  have h := WP.spec_bind (t1_row_spec P pk t1 ht hl i hi row) hK
  simpa only [bind_tc_eq, Std.bind_assoc] using h

/-- The one-call SHAKE256 fills `out` with `H(message, |out|)`. -/
theorem shake256_H (message out : Slice Std.U8) :
    keccak_kmac.fips202.shake256 message out ⦃ r => r.val.length = out.val.length ∧
      bytesOf r.val = H (bytesOf message.val) out.val.length ⦄ := by
  obtain ⟨r, e, hr⟩ := keccak_kmac.Sponge.shake256_spec message out
  rw [toByteArray_bytesOf_k] at hr
  have hb : bytesOf r.val = H (bytesOf message.val) out.val.length := by rw [bytesOf_b8, hr]; rfl
  rw [e, WP.spec_ok]
  refine ⟨?_, hb⟩
  have := congrArg List.length hb
  rwa [bytesOf_length, H_length] at this

/-- Lines 65 to 78: every row of `t1_hat`. -/
theorem decode_loop_spec (p : params.Params) (P : ParamSet) (hg : Good p P) (pk : Bytes)
    (t1 : Slice Std.U8) (ht : bytesOf t1.val = pk.drop 32) (hl : pk.length = P.pkLen)
    (a : Array (Array Std.I32 256#usize) 8#usize) :
    verify.VerifyingKey.decode_loop0 p a t1 0#usize ⦃ r =>
      ∀ i < P.k, RowIs (r.val[i]!) (NTT (t1Row P pk i)) ⦄ := by
  have hk : p.k.val = P.k := hg.m.1
  have hk8 := hg.k8
  have hl' : pk.length = 32 + P.k * 320 := by rw [hl, hg.pk, hk]
  unfold verify.VerifyingKey.decode_loop0
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.I32 256#usize) 8#usize × Std.Usize) => p.k.val - s.2.val)
    (fun s => s.2.val ≤ p.k.val ∧ ∀ i < s.2.val, RowIs (s.1.val[i]!) (NTT (t1Row P pk i)))
  · rintro ⟨b, i⟩ ⟨hi, hdone⟩
    simp only at hi hdone ⊢
    unfold verify.VerifyingKey.decode_loop0.body
    have hbl : b.val.length = 8 := b.property
    split
    · rename_i hlt
      have hlt' : i.val < p.k.val := hlt
      step as ⟨row, back, hrow, hback⟩
      apply t1_row_then P pk t1 ht hl' i (by omega) row
      intro row4 h4
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun i' hi' => ?_, by omega⟩
      rw [hback, Array.set_val_eq]
      by_cases e : i' = i.val
      · subst e
        rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
        exact h4
      · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hdone i' (by omega)
    · rename_i hge
      have hge' : ¬ i.val < p.k.val := hge
      rw [WP.spec_ok]
      intro i' hi'
      exact hdone i' (by omega)
  · exact ⟨by simp, fun i hi => by simp at hi⟩

/-- `VerifyingKey::decode` (FIPS 204 Algorithm 23 pkDecode, with Algorithm 8 lines 6 and 9's
`tr` and `NTT(𝐭₁ · 2^d)`): it refuses every length but Table 2's, and accepts every other key. -/
theorem decode_spec (ps : params.ParameterSet) (encoded : Slice Std.U8) :
    verify.VerifyingKey.decode ps encoded ⦃ r =>
      if encoded.val.length = (psSpec ps).pkLen then
        ∃ key, r = .Ok key ∧ KeyOf (psSpec ps) (bytesOf encoded.val) key
      else r = .Err .Length ⦄ := by
  have hg := good ps
  have hk8 := hg.k8
  unfold verify.VerifyingKey.decode
  rw [params_eq, bind_ok]
  step with public_key_bytes_spec (prm ps) hk8 as ⟨i1, hi1⟩
  have hln : (Slice.len encoded).val = encoded.val.length := by simp [Slice.len]
  split
  · rename_i hne
    rw [WP.spec_ok, ite_eq_right_of_eq_false _ _ (eq_false _)]
    intro h
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    apply UScalar.eq_of_val_eq
    rw [hln, hi1, h, hg.pk]
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, not_not] at heq
    have hl : encoded.val.length = (psSpec ps).pkLen := by
      have := congrArg UScalar.val heq
      rw [hln, hi1] at this
      rw [this, hg.pk]
    have hle : 32 ≤ encoded.val.length := by rw [hl, hg.pk]; omega
    simp only [params.RHO_BYTES]
    step as ⟨s, back, hs, hback⟩
    have hsl : s.val.length = 32 := by rw [hs]; rfl
    step as ⟨s1, hs1, hs1l⟩
    step as ⟨s2, hs2⟩
    step as ⟨s3, back1, hs3, hback1⟩
    have hs3l : s3.val.length = 64 := by rw [hs3]; rfl
    step with shake256_H encoded s3 as ⟨s4, hs4l, hs4⟩
    step as ⟨t1, ht1, ht1l⟩
    step with decode_loop_spec (prm ps) (psSpec ps) hg (bytesOf encoded.val) t1
      (by rw [ht1]; simp [bytesOf, List.map_drop]) (by rw [bytesOf_length, hl]) as ⟨a6, h6⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
    refine ⟨_, rfl, ⟨rfl, by rw [bytesOf_length, hl], ?_, ?_, h6⟩⟩
    · show bytesOf (back s2).val = _
      rw [hback, hs2, Array.from_slice_val _ _ hs1l, hs1, bytesOf_slice]
    · show bytesOf (back1 s4).val = _
      rw [hback1, Array.from_slice_val _ _ (by rw [hs4l, hs3l]; rfl), hs4, hs3l]

end MlDsaVerify
