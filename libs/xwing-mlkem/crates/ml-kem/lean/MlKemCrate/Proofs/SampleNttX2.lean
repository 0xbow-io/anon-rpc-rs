/-
`sample_ntt_x2` (`src/mlkem/sample.rs`) is two `SampleNTT(ρ ‖ j ‖ i)` runs side by side, one
for each pair `ji[c] = (j, i)`, squeezing a block of each SHAKE128 stream per round while either
polynomial is unfilled, for at most `SAMPLE_NTT_MAX_BLOCKS = 5` rounds. A full polynomial's
`rejection_fill` returns at once, so each entry is `sample_ntt`'s run (`SampleNtt.lean`), and the
statements split the same way: both filled within 280 passes, or the assertion fails.
-/
import MlKemCrate.Proofs.SampleNtt

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Sample

theorem ite_eq_ite_of {α} {p q : Prop} [Decidable p] [Decidable q] {a b : α} (h : p ↔ q) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · rw [ite_pos' hp, ite_pos' (h.mp hp)]
  · rw [ite_neg' hp, ite_neg' (fun hq => hp (h.mpr hq))]

theorem x2_copy_spec (rho : Std.Array Std.U8 32#usize)
    (inputs : Std.Array (Std.Array Std.U8 34#usize) 2#usize) (k : Std.Usize) (hk : k.val < 2) :
    ml_kem.mlkem.sample.sample_ntt_x2_loop0_loop0 rho inputs k 0#usize ⦃ out =>
      ∀ c < 2, ∀ m < 34, ((out.val[c]!).val[m]!) =
        if c = k.val ∧ m < 32 then rho.val[m]! else (inputs.val[c]!).val[m]! ⦄ := by
  unfold ml_kem.mlkem.sample.sample_ntt_x2_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 34#usize) 2#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ c < 2, ∀ m < 34, ((x.1.val[c]!).val[m]!) =
        if c = k.val ∧ m < x.2.val then rho.val[m]! else (inputs.val[c]!).val[m]!)
  · rintro ⟨cur, b⟩ ⟨hb, hc⟩
    simp only at hb hc ⊢
    unfold ml_kem.mlkem.sample.sample_ntt_x2_loop0_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, fun c hc2 m hm => ?_, by scalar_tac⟩
      have h0 := hc c hc2 m hm
      rw [index_mut_back_post, a1_post, a_post, i_post, b1_post]
      by_cases hck : c = k.val
      · subst hck
        by_cases hmb : m = b.val
        · subst hmb
          rw [ite_pos' ⟨rfl, by omega⟩]
          simp_lists
        · rw [ite_eq_ite_of (show (k.val = k.val ∧ m < b.val + 1) ↔
            (k.val = k.val ∧ m < b.val) by omega)]
          rw [← h0]
          simp_lists
      · rw [ite_neg' (by tauto)]
        rw [ite_neg' (by tauto)] at h0
        rw [← h0]
        simp_lists
    · simp only [WP.spec_ok]
      intro c hc2 m hm
      rw [hc c hc2 m hm]
      have : b.val = 32 := by scalar_tac
      rw [this]
  · simp

theorem x2_inputs_spec (rho : Std.Array Std.U8 32#usize)
    (ji : Std.Array (Std.U8 × Std.U8) 2#usize) :
    ml_kem.mlkem.sample.sample_ntt_x2_loop0 rho ji
      (Array.repeat 2#usize (Array.repeat 34#usize 0#u8)) 0#usize ⦃ out =>
      ∀ c < 2, ∀ m < 34,
        (out.val[c]!).val[m]! = (rho.val ++ [(ji.val[c]!).1, (ji.val[c]!).2])[m]! ⦄ := by
  unfold ml_kem.mlkem.sample.sample_ntt_x2_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 34#usize) 2#usize × Std.Usize) => 2 - x.2.val)
    (fun x => x.2.val ≤ 2 ∧ ∀ c < 2, ∀ m < 34, ((x.1.val[c]!).val[m]!) =
        if c < x.2.val then (rho.val ++ [(ji.val[c]!).1, (ji.val[c]!).2])[m]! else 0#u8)
  · rintro ⟨cur, k⟩ ⟨hk, hc⟩
    simp only at hk hc ⊢
    unfold ml_kem.mlkem.sample.sample_ntt_x2_loop0.body
    split
    · have hk2 : k.val < 2 := by scalar_tac
      step with x2_copy_spec rho cur k hk2 as ⟨inputs1, h1⟩
      step*
      have e : ji.val[k.val]! = (i, i1) := by rw [i_post]; exact getElem!_pos _ _ _
      have hl : rho.val.length = 32 := by simp
      refine ⟨by scalar_tac, fun c hc2 m hm => ?_, by scalar_tac⟩
      rw [index_mut_back1_post, a3_post, a2_post, index_mut_back_post, a1_post, a_post, k1_post]
      by_cases hck : c = k.val
      · subst hck
        rw [ite_pos' (by omega), e]
        simp_lists
        rcases (by omega : m < 32 ∨ m = 32 ∨ m = 33) with h | rfl | rfl
        · have := h1 k.val hk2 m hm
          rw [ite_pos' ⟨rfl, h⟩] at this
          rw [List.getElem_set_ne (by simp; omega), List.getElem_set_ne (by simp; omega),
            List.getElem_append_left (by omega)]
          simp_lists at this
          exact this
        · simp [hl]
        · simp [hl]
      · have := h1 c hc2 m hm
        rw [ite_neg' (by tauto)] at this
        have h2 := hc c hc2 m hm
        simp_lists at this h2 ⊢
        rw [this, h2]
        refine ite_eq_ite_of ?_
        omega
    · simp only [WP.spec_ok]
      intro c hc2 m hm
      rw [hc c hc2 m hm, ite_pos' (by scalar_tac)]
  · simp only
    refine ⟨by simp, fun c hc2 m hm => ?_⟩
    simp_lists
    simp only [Array.repeat_val, List.getElem_replicate]
    rfl

theorem x2_loop_spec (M0 M1 : List Std.U8)
    (xof : keccak_kmac.x2.SpongeX2 168#usize) (hx : Reads2 xof M0 M1 0) (p0 p1 : ml_kem.mlkem.poly.Poly)
    (hq0 : InRange p0) (hq1 : InRange p1) (b0 b1 : Std.Array Std.U8 168#usize) :
    ml_kem.mlkem.sample.sample_ntt_x2_loop1 xof p0 p1 0#usize 0#usize b0 b1 0#usize ⦃
      p0' p1' f0' f1' =>
      (polyOf p0', f0'.val) = nttRun (shakeByte (specBytes M0)) 280 0 (polyOf p0, 0) ∧
      (polyOf p1', f1'.val) = nttRun (shakeByte (specBytes M1)) 280 0 (polyOf p1, 0) ∧
      f0'.val ≤ 256 ∧ f1'.val ≤ 256 ∧ InRange p0' ∧ InRange p1' ⦄ := by
  unfold ml_kem.mlkem.sample.sample_ntt_x2_loop1
  apply loop.spec_decr_nat
    (fun (x : keccak_kmac.x2.SpongeX2 168#usize × ml_kem.mlkem.poly.Poly ×
      ml_kem.mlkem.poly.Poly × Std.Usize × Std.Usize × Std.Array Std.U8 168#usize ×
      Std.Array Std.U8 168#usize × Std.Usize) => 5 - x.2.2.2.2.2.2.2.val)
    (fun x => Reads2 x.1 M0 M1 x.2.2.2.2.2.2.2.val ∧
      x.2.2.2.2.2.2.2.val ≤ 5 ∧ x.2.2.2.1.val ≤ 256 ∧ x.2.2.2.2.1.val ≤ 256 ∧
      InRange x.2.1 ∧ InRange x.2.2.1 ∧
      nttRun (shakeByte (specBytes M0)) (56 * (5 - x.2.2.2.2.2.2.2.val))
        (56 * x.2.2.2.2.2.2.2.val) (polyOf x.2.1, x.2.2.2.1.val) =
        nttRun (shakeByte (specBytes M0)) 280 0 (polyOf p0, 0) ∧
      nttRun (shakeByte (specBytes M1)) (56 * (5 - x.2.2.2.2.2.2.2.val))
        (56 * x.2.2.2.2.2.2.2.val) (polyOf x.2.2.1, x.2.2.2.2.1.val) =
        nttRun (shakeByte (specBytes M1)) 280 0 (polyOf p1, 0))
  · rintro ⟨xof, q0, q1, g0, g1, bl0, bl1, b⟩
      ⟨hs, hb, hg0, hg1, hq0, hq1, hR0, hR1⟩
    simp only at hs hb hg0 hg1 hq0 hq1 hR0 hR1 ⊢
    unfold ml_kem.mlkem.sample.sample_ntt_x2_loop1.body
    have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
    have hM : ml_kem.mlkem.sample.SAMPLE_NTT_MAX_BLOCKS.val = 5 := by
      simp [ml_kem.mlkem.sample.SAMPLE_NTT_MAX_BLOCKS]
    split
    · split
      · step with x2_squeeze_blocks168_spec xof bl0 bl1 M0 M1 b.val hs as ⟨xof1, c0, c1, ec0, ec1, es⟩
        have hf0 : ∀ k < 168, (c0.val[k]!).val =
            shakeByte (specBytes M0) (3 * (56 * b.val) + k) := by
          intro k hk
          rw [ec0, List.getElem!_drop, stream_byte M0 _ _ (by omega)]
          congr 1
          omega
        have hf1 : ∀ k < 168, (c1.val[k]!).val =
            shakeByte (specBytes M1) (3 * (56 * b.val) + k) := by
          intro k hk
          rw [ec1, List.getElem!_drop, stream_byte M1 _ _ (by omega)]
          congr 1
          omega
        step with rejection_fill_spec (shakeByte (specBytes M0)) (56 * b.val) q0 g0 c0 hf0 hg0 hq0
          as ⟨f01, p01, e0, hf01, hq01⟩
        step with rejection_fill_spec (shakeByte (specBytes M1)) (56 * b.val) q1 g1 c1 hf1 hg1 hq1
          as ⟨f11, p11, e1, hf11, hq11⟩
        step as ⟨b1', hb1⟩
        have hb5 : b.val < 5 := by scalar_tac
        refine ⟨by rw [hb1]; exact es, by scalar_tac, hf01, hf11, hq01, hq11, ?_, ?_,
          by scalar_tac⟩
        · rw [← hR0, hb1, show 56 * (5 - b.val) = 56 + 56 * (5 - (b.val + 1)) by omega,
            nttRun_add, ← e0, show 56 * b.val + 56 = 56 * (b.val + 1) by ring]
        · rw [← hR1, hb1, show 56 * (5 - b.val) = 56 + 56 * (5 - (b.val + 1)) by omega,
            nttRun_add, ← e1, show 56 * b.val + 56 = 56 * (b.val + 1) by ring]
      · have hb5 : b.val = 5 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨?_, ?_, hg0, hg1, hq0, hq1⟩
        · rw [← hR0, hb5]; rfl
        · rw [← hR1, hb5]; rfl
    · split
      · split
        · step with x2_squeeze_blocks168_spec xof bl0 bl1 M0 M1 b.val hs as ⟨xof1, c0, c1, ec0, ec1, es⟩
          have hf0 : ∀ k < 168, (c0.val[k]!).val =
              shakeByte (specBytes M0) (3 * (56 * b.val) + k) := by
            intro k hk
            rw [ec0, List.getElem!_drop, stream_byte M0 _ _ (by omega)]
            congr 1
            omega
          have hf1 : ∀ k < 168, (c1.val[k]!).val =
              shakeByte (specBytes M1) (3 * (56 * b.val) + k) := by
            intro k hk
            rw [ec1, List.getElem!_drop, stream_byte M1 _ _ (by omega)]
            congr 1
            omega
          step with rejection_fill_spec (shakeByte (specBytes M0)) (56 * b.val) q0 g0 c0 hf0 hg0 hq0
            as ⟨f01, p01, e0, hf01, hq01⟩
          step with rejection_fill_spec (shakeByte (specBytes M1)) (56 * b.val) q1 g1 c1 hf1 hg1 hq1
            as ⟨f11, p11, e1, hf11, hq11⟩
          step as ⟨b1', hb1⟩
          have hb5 : b.val < 5 := by scalar_tac
          refine ⟨by rw [hb1]; exact es, by scalar_tac, hf01, hf11, hq01, hq11, ?_, ?_,
            by scalar_tac⟩
          · rw [← hR0, hb1, show 56 * (5 - b.val) = 56 + 56 * (5 - (b.val + 1)) by omega,
              nttRun_add, ← e0, show 56 * b.val + 56 = 56 * (b.val + 1) by ring]
          · rw [← hR1, hb1, show 56 * (5 - b.val) = 56 + 56 * (5 - (b.val + 1)) by omega,
              nttRun_add, ← e1, show 56 * b.val + 56 = 56 * (b.val + 1) by ring]
        · have hb5 : b.val = 5 := by scalar_tac
          simp only [WP.spec_ok]
          refine ⟨?_, ?_, hg0, hg1, hq0, hq1⟩
          · rw [← hR0, hb5]; rfl
          · rw [← hR1, hb5]; rfl
      · have hg0' : 256 ≤ g0.val := by scalar_tac
        have hg1' : 256 ≤ g1.val := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨?_, ?_, hg0, hg1, hq0, hq1⟩
        · rw [← hR0, nttRun_done _ _ _ _ hg0']
        · rw [← hR1, nttRun_done _ _ _ _ hg1']
  · simp [hx, hq0, hq1]

theorem x2_rows (rho : Std.Array Std.U8 32#usize) (ji : Std.Array (Std.U8 × Std.U8) 2#usize)
    (inputs : Std.Array (Std.Array Std.U8 34#usize) 2#usize)
    (hpost : ∀ c < 2, ∀ m < 34,
      (inputs.val[c]!).val[m]! = (rho.val ++ [(ji.val[c]!).1, (ji.val[c]!).2])[m]!)
    (c : Nat) (hc : c < 2) (h : c < inputs.val.length) :
    (inputs.val[c]).val = rho.val ++ [(ji.val[c]!).1, (ji.val[c]!).2] := by
  rw [← getElem!_pos inputs.val c h]
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    have := hpost c hc m (by simpa using h1)
    rw [← getElem!_pos _ m h1, ← getElem!_pos _ m h2]
    exact this

/-- The bytes `ρ ‖ j ‖ i` that entry `c` of `sample_ntt_x2` samples from. -/
def x2Input (rho : Std.Array Std.U8 32#usize) (ji : Std.Array (Std.U8 × Std.U8) 2#usize)
    (c : Nat) : Bytes :=
  specBytes rho.val ++ [specByte (ji.val[c]!).1, specByte (ji.val[c]!).2]

theorem sample_ntt_x2_eq (rho : Std.Array Std.U8 32#usize)
    (ji : Std.Array (Std.U8 × Std.U8) 2#usize) :
    ∃ (M0 M1 : List Std.U8) (xof : keccak_kmac.x2.SpongeX2 168#usize),
      specBytes M0 = x2Input rho ji 0 ∧ specBytes M1 = x2Input rho ji 1 ∧ Reads2 xof M0 M1 0 ∧
      ml_kem.mlkem.sample.sample_ntt_x2 rho ji = (do
        let (p0, p1, filled0, filled1) ← ml_kem.mlkem.sample.sample_ntt_x2_loop1
          xof ml_kem.mlkem.poly.Poly.ZERO ml_kem.mlkem.poly.Poly.ZERO 0#usize 0#usize
          (Array.repeat 168#usize 0#u8) (Array.repeat 168#usize 0#u8) 0#usize
        massert (filled0 = ml_kem.mlkem.poly.N)
        massert (filled1 = ml_kem.mlkem.poly.N)
        ok (Array.make 2#usize [p0, p1] (by simp))) := by
  obtain ⟨inputs, hl0, hpost⟩ := ok_of_spec (x2_inputs_spec rho ji)
  have hlen : inputs.val.length = 2 := by simp
  obtain ⟨xof, ex, hx⟩ := ok_of_spec (x2_absorb_final_spec 168#usize
    (Array.to_slice (inputs.val[0]'(by omega))) (Array.to_slice (inputs.val[1]'(by omega)))
    (by decide) (by simp [Slice.length]) (by simp [Slice.length]))
  refine ⟨(inputs.val[0]'(by omega)).val, (inputs.val[1]'(by omega)).val, xof, ?_, ?_,
    by simpa using hx, ?_⟩
  · rw [x2_rows rho ji inputs hpost 0 (by omega), x2Input]
    simp [specBytes]
  · rw [x2_rows rho ji inputs hpost 1 (by omega), x2Input]
    simp [specBytes]
  · unfold ml_kem.mlkem.sample.sample_ntt_x2
    dsimp only
    rw [hl0]
    simp [lift, ml_kem.keccak.SHAKE_DS, ml_kem.keccak_kmac.sponge.Domain.SHAKE,
      Std.Array.index_usize, ex]

end MlKemCrate.Sample

namespace MlKemCrate

open Sample

@[step]
theorem sample_ntt_x2_spec (rho : Std.Array Std.U8 32#usize)
    (ji : Std.Array (Std.U8 × Std.U8) 2#usize)
    (h : ∀ c < 2, 256 ≤ (nttRun (shakeByte (x2Input rho ji c)) 280 0 nttInit).2) :
    ml_kem.mlkem.sample.sample_ntt_x2 rho ji ⦃ ps =>
      ∀ c < 2, SampleNTT XOF (x2Input rho ji c) = some (polyOf (ps.val[c]!)) ∧
        InRange (ps.val[c]!) ⦄ := by
  obtain ⟨M0, M1, xof, hM0, hM1, hx, heq⟩ := sample_ntt_x2_eq rho ji
  rw [heq]
  step with x2_loop_spec M0 M1 xof hx _ _
    inRange_zero
    inRange_zero (Array.repeat 168#usize 0#u8) (Array.repeat 168#usize 0#u8)
    as ⟨p0, p1, f0, f1, e0, e1, hb0, hb1, hq0, hq1⟩
  rw [polyOf_zero] at e0 e1
  have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
  have hf0 : f0.val = 256 := by
    have := congrArg Prod.snd e0
    have h0 := h 0 (by omega)
    rw [← hM0] at h0
    simp only at this
    unfold nttInit at h0
    omega
  have hf1 : f1.val = 256 := by
    have := congrArg Prod.snd e1
    have h1 := h 1 (by omega)
    rw [← hM1] at h1
    simp only at this
    unfold nttInit at h1
    omega
  step*
  intro c hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · simp only [Array.make_val, List.getElem!_cons_zero]
    refine ⟨?_, hq0⟩
    have h0 := h 0 (by omega)
    rw [← hM0] at h0 ⊢
    rw [sampleNTT_nttRun _ 280 h0]
    unfold nttInit
    rw [← e0]
  · simp only [Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero]
    refine ⟨?_, hq1⟩
    have h1 := h 1 (by omega)
    rw [← hM1] at h1 ⊢
    rw [sampleNTT_nttRun _ 280 h1]
    unfold nttInit
    rw [← e1]

theorem sample_ntt_x2_bound (rho : Std.Array Std.U8 32#usize)
    (ji : Std.Array (Std.U8 × Std.U8) 2#usize)
    (h : ∃ c < 2, (nttRun (shakeByte (x2Input rho ji c)) 280 0 nttInit).2 < 256) :
    ml_kem.mlkem.sample.sample_ntt_x2 rho ji = fail .assertionFailure := by
  obtain ⟨M0, M1, xof, hM0, hM1, hx, heq⟩ := sample_ntt_x2_eq rho ji
  rw [heq]
  obtain ⟨⟨p0, p1, f0, f1⟩, hl, e0, e1, _, _, _, _⟩ := ok_of_spec (x2_loop_spec M0 M1 xof hx
    _ _ inRange_zero inRange_zero (Array.repeat 168#usize 0#u8)
    (Array.repeat 168#usize 0#u8))
  rw [polyOf_zero] at e0 e1
  have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
  have a0 := congrArg Prod.snd e0
  have a1 := congrArg Prod.snd e1
  simp only at a0 a1
  obtain ⟨c, hc, hlt⟩ := h
  unfold nttInit at hlt
  rw [hl]
  by_cases hf0 : f0 = ml_kem.mlkem.poly.N
  · have hne : ¬ f1 = ml_kem.mlkem.poly.N := by
      intro hf1
      rw [hf0, hN] at a0
      rw [hf1, hN] at a1
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [← hM0] at hlt; omega
      · rw [← hM1] at hlt; omega
    simp [massert, hf0, hne]
  · simp [massert, hf0]

/-- What `sample_ntt` returns, when it returns, is `SampleNTT`'s polynomial. -/
theorem sample_ntt_ok (rho : Std.Array Std.U8 32#usize) (j i : Std.U8)
    (p : ml_kem.mlkem.poly.Poly) (hp : ml_kem.mlkem.sample.sample_ntt rho j i = ok p) :
    SampleNTT XOF (specBytes rho.val ++ [specByte j, specByte i]) = some (polyOf p) ∧
      InRange p := by
  by_cases h : 256 ≤ (nttRun (shakeByte (specBytes rho.val ++ [specByte j, specByte i])) 280 0
      nttInit).2
  · obtain ⟨p', hp', hpost⟩ := ok_of_spec (sample_ntt_spec rho j i h)
    rw [hp] at hp'
    simp only [ok.injEq] at hp'
    rw [hp']
    exact hpost
  · rw [sample_ntt_bound rho j i (by omega)] at hp
    simp at hp

/-- What `sample_ntt_x2` returns, when it returns, is `SampleNTT`'s polynomial at each entry. -/
theorem sample_ntt_x2_ok (rho : Std.Array Std.U8 32#usize)
    (ji : Std.Array (Std.U8 × Std.U8) 2#usize) (ps : Std.Array ml_kem.mlkem.poly.Poly 2#usize)
    (hp : ml_kem.mlkem.sample.sample_ntt_x2 rho ji = ok ps) :
    ∀ c < 2, SampleNTT XOF (x2Input rho ji c) = some (polyOf (ps.val[c]!)) ∧
      InRange (ps.val[c]!) := by
  by_cases h : ∀ c < 2, 256 ≤ (nttRun (shakeByte (x2Input rho ji c)) 280 0 nttInit).2
  · obtain ⟨ps', hp', hpost⟩ := ok_of_spec (sample_ntt_x2_spec rho ji h)
    rw [hp] at hp'
    simp only [ok.injEq] at hp'
    rw [hp']
    exact hpost
  · push Not at h
    rw [sample_ntt_x2_bound rho ji h] at hp
    simp at hp

end MlKemCrate
