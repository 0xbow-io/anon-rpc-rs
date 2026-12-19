/-
The row loop of `verify_mu` (`src/verify.rs`) against FIPS 204 Algorithm 8 lines 9 to 12: each row
of `w'_Approx = NTT⁻¹(Â ∘ NTT(z) - NTT(c) ∘ NTT(t₁ · 2^d))` goes through UseHint and w1Encode into
the challenge hash. The factor `2^-32` of the Montgomery products cancels `invntt_tomont`'s `2^32`.
-/
import MlDsaVerify.Proofs.CommitSpec
import MlDsaVerify.Proofs.Decode
import MlDsaVerify.Proofs.Hint
import MlDsaVerify.Proofs.Pack

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

theorem mont_cancel (x : Zq) : (4193792 : Zq) * ((8265825 : Zq) * x) = x := by
  rw [← toZq_natCast x, show (4193792 : Zq) = toZq 4193792 from rfl,
    show (8265825 : Zq) = toZq 8265825 from rfl, ← toZq_mul, ← toZq_mul, toZq_eq_iff]
  omega

/-- `w1_row`: UseHint of `NTT⁻¹(X)` for a row holding `2^-32 · X`. -/
theorem w1_row_spec (p : params.Params) (positions : Slice Std.U8) (w : Array Std.I32 256#usize)
    (X : Poly) (hs : positions.val.Pairwise (fun a b => a.val < b.val))
    (hw : ∀ n < 256, toZq (w.val[n]!).val = (8265825 : Zq) * X[n]! ∧ (w.val[n]!).val ≤ 2 ^ 30) :
    verify.w1_row p positions w ⦃ r => ∀ n < 256, (r.val[n]!).val =
      UseHint (gamma2Nat p.gamma2) (hintAt positions.val n) ((NTTInv X)[n]!) ⦄ := by
  have hQ : Q = 8380417 := rfl
  unfold verify.w1_row
  step with reduce_poly_spec w (fun j hj => by have := (hw j hj).2; omega) as ⟨w1, h1⟩
  step with invntt_tomont_spec w1 (fun j hj => by
    have := (h1 j hj).2; rw [hQ]; omega) as ⟨w2, h2⟩
  step with caddq_poly_spec w2 (fun j hj => (h2 j hj).2) as ⟨w3, h3⟩
  have hp : polyOf w1 = scale 8265825 X := by
    apply Vector.ext
    intro x hx
    rw [← getElem!_pos, ← getElem!_pos, polyOf_get _ _ hx, scale_get, ← (hw x hx).1]
    exact toZq_congr _ _ (h1 x hx).1
  apply WP.spec_mono (use_hint_row_spec p.gamma2 positions w3 hs (fun j hj => by
    rw [h3 j hj, hQ]; omega))
  intro r hr n hn
  rw [hr n hn]
  congr 1
  rw [toZq_congr (w3.val[n]!).val (w2.val[n]!).val (by rw [h3 n hn, Int.emod_emod]), (h2 n hn).1,
    hp, nttInv_scale, scale_get, mont_cancel]

/-- One pass of the row loop: the bytes it appends to the hash. -/
def rowBytes (P : ParamSet) (H' : Hint) (W : Nat → Poly) (i : Nat) : Bytes :=
  SimpleBitPack (Vector.zipWith (UseHint P.γ₂) H'[i]! (NTTInv (W i))) ((q - 1) / (2 * P.γ₂) - 1)

theorem challenge_mul_range (c t : Int) (h1 : -(2 + 8 * Q) < c) (h2 : c < 2 + 8 * Q) (h3 : -Q < t)
    (h4 : t < Q) : -(2 ^ 31 * Q) < c * t ∧ c * t < 2 ^ 31 * Q := by
  simp only [Q] at *
  have h : |c * t| ≤ 67043338 * 8380417 := by
    rw [abs_mul]
    exact Int.mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_nonneg _) (by decide)
  have := abs_le.mp h
  constructor <;> omega

/-- The packed row: UseHint's values in `w1_bits` bits each. -/
theorem pack_row_spec (p : params.Params) (P : ParamSet) (hg : Good p P) (w : Array Std.I32 256#usize)
    (V : IntPoly) (hV : ∀ n < 256, (w.val[n]!).val = V[n]!)
    (hr : ∀ n < 256, (0 : Int) ≤ V[n]! ∧ V[n]! < (((q - 1) / (2 * P.γ₂) : Nat) : Int))
    (bits : Std.U32) (hb : bits.val = w1Bits p.gamma2) (out : Slice Std.U8)
    (ho : out.val.length = 32 * w1Bits p.gamma2) :
    encode.pack_bits w bits out ⦃ r => r.val.length = out.val.length ∧ bytesOf r.val =
      SimpleBitPack V ((q - 1) / (2 * P.γ₂) - 1) ⦄ := by
  have hm : (q - 1) / (2 * P.γ₂) ≤ 2 ^ w1Bits p.gamma2 := by
    rcases hg.w1m with h | h
    · omega
    · have h2 := hg.w1
      rw [h] at h2 ⊢
      rw [← h2]; decide
  have hp : intPolyOf w = V := by
    apply Vector.ext
    intro x hx
    rw [← getElem!_pos, ← getElem!_pos, intPolyOf_get _ _ hx, hV x hx]
  rw [← hp]
  have hb1 : 0 < bits.val := by rw [hb]; cases p.gamma2 <;> decide
  have hb2 : bits.val ≤ 20 := by rw [hb]; cases p.gamma2 <;> decide
  have hol : out.length = 32 * bits.val := by rw [hb]; exact ho
  have hw : ∀ n < 256, 0 ≤ (w.val[n]!).val ∧ (w.val[n]!).val < 2 ^ bits.val := fun n hn => by
    have := hr n hn
    rw [hV n hn, hb]
    have hm' : (((q - 1) / (2 * P.γ₂) : Nat) : Int) ≤ 2 ^ w1Bits p.gamma2 := by exact_mod_cast hm
    exact ⟨this.1, lt_of_lt_of_le this.2 hm'⟩
  refine WP.spec_and (WP.spec_mono (pack_bits_spec w bits out hb1 hb2 hol hw) fun r h => ?_)
    (pack_bits_simpleBitPack w bits out _ (by rw [hg.w1, hb]) hb1 hb2 hol hw)
  exact h.1.trans hol.symm

theorem verify_mu_loop_spec (p : params.Params) (P : ParamSet) (hg : Good p P)
    (t1 : Array (Array Std.I32 256#usize) 8#usize) (hint : Slice Std.U8)
    (c : Array Std.I32 256#usize) (w : Array (Array Std.I32 256#usize) 8#usize)
    (h : keccak_kmac.fips202.Shake256) (μ : Bytes) (C : Poly) (T Y : Nat → Poly)
    (hh : HAbs h μ) (hlen : hint.val.length = p.omega.val + p.k.val)
    (hv : hintValid (yArr hint) p.omega.val p.k.val)
    (hc : ∀ n < 256, toZq (c.val[n]!).val = C[n]! ∧ -(2 + 8 * Q) < (c.val[n]!).val ∧
      (c.val[n]!).val < 2 + 8 * Q)
    (ht : ∀ i < P.k, RowIs (t1.val[i]!) (T i))
    (hw : ∀ r < P.k, ∀ n < 256, toZq ((w.val[r]!).val[n]!).val = (8265825 : Zq) * (Y r)[n]! ∧
      -(7 * Q) ≤ ((w.val[r]!).val[n]!).val ∧ ((w.val[r]!).val[n]!).val ≤ 7 * Q) :
    verify.VerifyingKey.verify_mu_loop t1 p.k p.l p.tau p.c_tilde_bytes p.gamma1_log2 p.gamma2
      p.omega p.beta hint c w h 0#usize ⦃ r => HAbs r (μ ++ catTo (rowBytes P
        (hintVal (yArr hint) p.omega.val p.k.val) (fun i => SubNTT (Y i) (MultiplyNTT C (T i))))
        P.k) ⦄ := by
  have hQ : Q = 8380417 := rfl
  have hk : p.k.val = P.k := hg.m.1
  have hγ : gamma2Nat p.gamma2 = P.γ₂ := hg.m.2.2.2.2.2.2.1
  have hk8 := hg.k8
  have hom := hg.om
  generalize hF : rowBytes P (hintVal (yArr hint) p.omega.val p.k.val)
    (fun i => SubNTT (Y i) (MultiplyNTT C (T i))) = F
  unfold verify.VerifyingKey.verify_mu_loop
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.I32 256#usize) 8#usize × keccak_kmac.fips202.Shake256 × Std.Usize) =>
      p.k.val - s.2.2.val)
    (fun s => s.2.2.val ≤ p.k.val ∧ HAbs s.2.1 (μ ++ catTo F s.2.2.val) ∧
      ∀ r, s.2.2.val ≤ r → r < P.k → s.1.val[r]! = w.val[r]!)
  · rintro ⟨b, h, i⟩ ⟨hi, hH, hrest⟩
    simp only at hi hH hrest ⊢
    unfold verify.VerifyingKey.verify_mu_loop.body
    have hbl : b.val.length = 8 := b.property
    have htl : t1.val.length = 8 := t1.property
    split
    · rename_i hlt
      have hlt' : i.val < p.k.val := hlt
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      have ea1 : a1 = w.val[i.val]! := by
        rw [← hrest i.val (by omega) (by omega), ha1, getElem!_pos _ _ (by omega)]
      have ea2 : t1.val[i.val]! = a2 := by rw [ha2, getElem!_pos _ _ (by omega)]
      have hwi := hw i.val (by omega)
      rw [← ea1] at hwi
      have hti := ht i.val (by omega)
      rw [ea2] at hti
      step with pointwise_sub_spec a1 c a2
        (fun n hn => challenge_mul_range _ _ (hc n hn).2.1 (hc n hn).2.2 (hti n hn).2.1 (hti n hn).2.2)
        (fun n hn => by have := (hwi n hn).2; rw [hQ] at this ⊢; omega) as ⟨a3, ha3⟩
      change (do
        let s ← encode.hint_row p hint i
        _) ⦃ _ ⦄
      step with hint_row_spec p hint i hom hk8 hlen hlt' hv.1 as ⟨s, hs⟩
      have hrow := hint_row_pairwise hint p.omega.val i.val (by
        rw [show hint.length = hint.val.length from rfl, hlen]; omega) (hv.1 i.val hlt')
      rw [← hs] at hrow
      have hbk : (back a3).val[i.val]! = a3 := by
        rw [hback, Array.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
      have hbkl : (back a3).val.length = 8 := (back a3).property
      step as ⟨a4, back1, ha4, hback1⟩
      have ea4 : a4 = a3 := by rw [ha4, ← getElem!_pos _ _ (by omega), hbk]
      step with w1_row_spec p s a4 (SubNTT (Y i.val) (MultiplyNTT C (T i.val))) hrow
        (fun n hn => by
          rw [ea4]
          obtain ⟨e1, e2, e3⟩ := ha3 n hn
          obtain ⟨f1, f2, f3⟩ := hwi n hn
          refine ⟨?_, by rw [hQ] at e3 f3; omega⟩
          rw [e1, f1, (hc n hn).1, (hti n hn).1, zq_mul_sub]
          simp [SubNTT, MultiplyNTT, hn]) as ⟨a5, ha5⟩
      step with w1_poly_bytes_spec p as ⟨len, hlenv⟩
      have hbk1l : (back1 a5).val.length = 8 := (back1 a5).property
      step as ⟨a6, ha6⟩
      have ea6 : a6 = a5 := by
        rw [ha6, ← getElem!_pos _ _ (by omega), hback1, Array.set_val_eq,
          List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
      step with w1_bits_spec p.gamma2 as ⟨bits, hbits⟩
      have hwb : w1Bits p.gamma2 ≤ 6 := by cases p.gamma2 <;> decide
      step as ⟨s1, back2, hs1, hs1l, hback2⟩
      have hs1l' : s1.val.length = 32 * w1Bits p.gamma2 := by rw [← hlenv]; exact hs1l
      step with pack_row_spec p P hg a6 (Vector.zipWith (UseHint P.γ₂)
          ((hintVal (yArr hint) p.omega.val p.k.val)[i.val]!)
          (NTTInv (SubNTT (Y i.val) (MultiplyNTT C (T i.val)))))
        (fun n hn => by
          rw [ea6, ha5 n hn, hγ, hs, hint_row_hintVal hint _ _ hlen hv i.val hlt' n hn]
          simp [hn])
        (fun n hn => by
          have := useHint_range P.γ₂ (by rw [← hγ]; cases p.gamma2 <;> simp [gamma2Nat])
            (((hintVal (yArr hint) p.omega.val p.k.val)[i.val]!)[n]!)
            ((NTTInv (SubNTT (Y i.val) (MultiplyNTT C (T i.val))))[n]!)
          simpa [hn] using this) bits hbits s1 hs1l' as ⟨s2, hs2l, hs2⟩
      have hs2l' : s2.val.length = len.val := by rw [hs2l, hs1l']; exact hlenv.symm
      have hb2l : (back2 s2).val.length = 192 := (back2 s2).property
      step as ⟨s3, hs3, hs3l⟩
      have es3 : s3.val = s2.val := by
        rw [hs3, Array.val_to_slice, hback2, List.slice, List.drop_zero, Nat.sub_zero, ← hs2l']
        refine take_setSlice _ _ ?_
        have h192 : (Array.repeat 192#usize 0#u8).val.length = 192 :=
          (Array.repeat 192#usize 0#u8).property
        rw [hs2l', hlenv, h192]
        omega
      step with h_update h _ hH s3 as ⟨h1, hh1⟩
      step as ⟨i9, hi9⟩
      refine ⟨by omega, ?_, fun r hr hrk => ?_, by omega⟩
      · rw [es3, hs2, List.append_assoc] at hh1
        rw [hi9, catTo, ← hF]
        rw [← hF] at hh1
        exact hh1
      · rw [hback1, Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega),
          hback, Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hrest r (by omega) hrk
    · rename_i hge
      have hge' : ¬ i.val < p.k.val := hge
      rw [WP.spec_ok]
      rw [show P.k = i.val by omega]; exact hH
  · exact ⟨by simp, by simpa [catTo] using hh, fun _ _ _ => rfl⟩

end MlDsaVerify
