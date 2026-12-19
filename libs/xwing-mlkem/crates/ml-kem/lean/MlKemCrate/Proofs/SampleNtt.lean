/-
`rejection_fill` and `sample_ntt` (`src/mlkem/sample.rs`) against FIPS 203 Algorithm 7
`SampleNTT(ρ ‖ j ‖ i)`.

Algorithm 7's loop is unbounded; the Rust squeezes at most `SAMPLE_NTT_MAX_BLOCKS = 5` blocks of
168 bytes, 280 passes of 3 bytes, and asserts the polynomial is full. `nttRun f n t` runs at most
`n` passes of the loop body (`nttStep`) on the byte stream `f` from pass `t`, stopping once
`j = 256`. `sampleNTT_nttRun` shows that when `n` passes fill the polynomial, `SampleNTT` returns
what they built, so the statements split on whether 280 passes over SHAKE128's output fill it:
if they do, `sample_ntt` returns `SampleNTT`'s polynomial (`sample_ntt_spec`); if not, it fails
its assertion (`sample_ntt_bound`). Appendix B puts the chance of the second case below 2^-261.

The specification's XOF recomputes a longer SHAKE128 prefix as it squeezes and the Rust model
reads prefixes of one stream; `shakeByte B k`, byte `k` of `SHAKE128(B)`, is the same in every
prefix longer than `k`, which ties both to one byte stream.

`rejection_fill` on a block whose bytes are `f (3t)` onwards is `nttRun f 56 t`: each of its 56
passes is `nttStep` on the Rust's 12-bit halves, `d1 = b0 + 256 (b1 mod 16)` and
`d2 = ⌊b1 / 16⌋ + 16 b2`, and a coefficient below `q` stored as an `i16` stands for itself in
`ℤ_q`. Every coefficient stays in `[0, q)` (`InRange`).
-/
import MlKemCrate.Proofs.SampleHash
import MlKemCrate.Proofs.SampleCbd

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Sample

/-- One pass of FIPS 203 Algorithm 7's loop body (lines 5 to 15) on the three bytes `c0 c1 c2`,
on the pair `(â, j)`. -/
def nttStep (c0 c1 c2 : Nat) (st : Poly × Nat) : Poly × Nat :=
  let d₁ := c0 + 256 * (c1 % 16)
  let d₂ := c1 / 16 + 16 * c2
  let st := if d₁ < q then (st.1.set! st.2 (toZq d₁), st.2 + 1) else st
  if d₂ < q ∧ st.2 < 256 then (st.1.set! st.2 (toZq d₂), st.2 + 1) else st

/-- At most `n` passes of Algorithm 7's loop, the first reading bytes `3t` to `3t + 2` of the
stream `f`; it stops once `j` reaches 256, as the loop does. -/
def nttRun (f : Nat → Nat) : Nat → Nat → Poly × Nat → Poly × Nat
  | 0, _, st => st
  | n + 1, t, st =>
    if st.2 < 256 then
      nttRun f n (t + 1) (nttStep (f (3 * t)) (f (3 * t + 1)) (f (3 * t + 2)) st)
    else st

theorem nttRun_done (f : Nat → Nat) (n t : Nat) (st : Poly × Nat) (h : 256 ≤ st.2) :
    nttRun f n t st = st := by
  cases n <;> simp [nttRun, Nat.not_lt.mpr h]

theorem nttRun_add (f : Nat → Nat) (n m t : Nat) (st : Poly × Nat) :
    nttRun f (n + m) t st = nttRun f m (t + n) (nttRun f n t st) := by
  induction n generalizing t st with
  | zero => simp [nttRun]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [nttRun]
    by_cases h : st.2 < 256
    · simp only [h, ite_true]
      rw [ih]
      congr 1
      omega
    · simp only [h, ite_false]
      rw [nttRun_done _ _ _ _ (by omega)]

/-- Byte `k` of SHAKE128's output on `B`, which any output longer than `k` agrees on. -/
def shakeByte (B : Bytes) (k : Nat) : Nat := ((SHAKE128 B (k + 1))[k]!).toNat

theorem shake_getElem (B : Bytes) (L k : Nat) (hk : k < L) :
    ((SHAKE128 B L)[k]!).toNat = shakeByte B k := by
  unfold shakeByte
  rw [SHAKE128_prefix B (k + 1) L (by omega)]
  have : k < (SHAKE128 B L).length := by rw [SHAKE128_length]; exact hk
  simp [this]

theorem xof_squeeze3 (B : Bytes) (t : Nat) (ctx : ShakeCtx) (hi : ctx.input = B)
    (hp : ctx.pos = 3 * t) (hs : ctx.stream = SHAKE128 B ctx.stream.length) :
    ShakeCtx.input (XOF.squeeze ctx 3).1 = B ∧
    ShakeCtx.pos (XOF.squeeze ctx 3).1 = 3 * (t + 1) ∧
    ShakeCtx.stream (XOF.squeeze ctx 3).1 =
      SHAKE128 B (ShakeCtx.stream (XOF.squeeze ctx 3).1).length ∧
    ∀ i < 3, ((XOF.squeeze ctx 3).2[i]!).toNat = shakeByte B (3 * t + i) := by
  simp only [XOF]
  have key : ∃ S, (if ctx.pos + 3 ≤ ctx.stream.length then ctx.stream
      else SHAKE128 ctx.input (max (ctx.pos + 3) (max (2 * ctx.stream.length) shakeAhead))) = S ∧
      S = SHAKE128 B S.length ∧ ctx.pos + 3 ≤ S.length := by
    split
    · exact ⟨_, rfl, hs, by assumption⟩
    · exact ⟨_, rfl, by rw [SHAKE128_length, hi], by rw [SHAKE128_length]; omega⟩
  obtain ⟨S, hS, hSs, hSl⟩ := key
  rw [hS]
  refine ⟨hi, by omega, hSs, fun i hi3 => ?_⟩
  have e := shake_getElem B S.length (3 * t + i) (by omega)
  rw [← hSs] at e
  rw [← e, hp]
  have h1 : 3 * t + i < S.length := by omega
  simp [slice, hi3, h1]

theorem loop_nttRun (B : Bytes) : ∀ (n t : Nat) (ctx : ShakeCtx) (st : Poly × Nat),
    ctx.input = B → ctx.pos = 3 * t → ctx.stream = SHAKE128 B ctx.stream.length →
    256 ≤ (nttRun (shakeByte B) n t st).2 →
    SampleNTT.loop XOF ctx st.2 st.1 = some (nttRun (shakeByte B) n t st).1 := by
  intro n
  induction n with
  | zero =>
    intro t ctx st _ _ _ h
    simp only [nttRun] at h ⊢
    rw [SampleNTT.loop.eq_1 XOF ctx]
    simp [Nat.not_lt.mpr h]
  | succ n ih =>
    intro t ctx st hi hp hs h
    by_cases hj : st.2 < 256
    · simp only [nttRun, hj, ite_true] at h ⊢
      rw [SampleNTT.loop.eq_1 XOF ctx]
      obtain ⟨hi', hp', hs', hc⟩ := xof_squeeze3 B t ctx hi hp hs
      obtain ⟨ctx', C, hsq⟩ : ∃ ctx' C, XOF.squeeze ctx 3 = (ctx', C) := ⟨_, _, rfl⟩
      rw [hsq] at hi' hp' hs' hc
      rw [ite_pos' hj, hsq]
      dsimp only
      rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), ← ih (t + 1) ctx' _ hi' hp' hs' h]
      rfl
    · rw [nttRun_done _ _ _ _ (by omega)]
      rw [SampleNTT.loop.eq_1 XOF ctx]
      simp [hj]

/-- The empty polynomial and `j = 0`, where Algorithm 7 starts. -/
def nttInit : Poly × Nat := (Vector.replicate 256 0, 0)

theorem sampleNTT_nttRun (B : Bytes) (n : Nat)
    (h : 256 ≤ (nttRun (shakeByte B) n 0 nttInit).2) :
    SampleNTT XOF B = some (nttRun (shakeByte B) n 0 nttInit).1 := by
  have hs : ([] : Bytes) = SHAKE128 B 0 :=
    (List.eq_nil_of_length_eq_zero (SHAKE128_length B 0)).symm
  exact loop_nttRun B n 0 { input := B, pos := 0, stream := [] } nttInit rfl rfl hs h

/-- Every coefficient in `[0, q)`. -/
def InRange (p : ml_kem.mlkem.poly.Poly) : Prop :=
  ∀ k < 256, 0 ≤ (p.val[k]!).val ∧ (p.val[k]!).val < 3329

@[step]
theorem u16_from_u8 (x : Std.U8) :
    lift (core.convert.num.FromU16U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact core.convert.num.FromU16U8.from_val_eq x

theorem d1_nat (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    (b0 ||| b1 <<< 8 % 65536) &&& 4095 = b0 + 256 * (b1 % 16) := by
  have e1 : b1 <<< 8 % 65536 = b1 <<< 8 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [e1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b0 < 2 ^ 8),
    show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

theorem d2_nat (b1 b2 : Nat) (h1 : b1 < 256) (h2 : b2 < 256) :
    (b1 >>> 4 ||| b2 <<< 4 % 65536) = b1 / 16 + 16 * b2 := by
  have e1 : b2 <<< 4 % 65536 = b2 <<< 4 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : b1 >>> 4 = b1 / 16 := Nat.shiftRight_eq_div_pow b1 4
  rw [e1, e2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b1 / 16 < 2 ^ 4),
    Nat.shiftLeft_eq]
  omega

theorem q_u16 (y : Std.U16) (h : y.bv = ml_kem.mlkem.poly.Q.bv) : y.val = 3329 := by
  have : y.val = y.bv.toNat := rfl
  rw [this, h]
  unfold ml_kem.mlkem.poly.Q
  rfl

theorem i16_cast (d : Std.U16) (y : Std.I16) (h : y.bv = d.bv) (hd : d.val < 3329) :
    y.val = d.val := by
  have e1 : y.val = y.bv.toInt := rfl
  have e2 : d.val = d.bv.toNat := rfl
  rw [e1, h, BitVec.toInt_eq_toNat_cond, ← e2]
  split <;> omega

theorem polyOf_set (p : ml_kem.mlkem.poly.Poly) (g : Std.Usize) (v : Std.I16) (d : Nat)
    (hv : v.val = d) (hd : d < 3329) (hg : g.val < 256) :
    polyOf (p.set g v) = (polyOf p).set! g.val (toZq d) := by
  apply Vector.ext
  intro i hi
  rw [Vector.set!_eq_setIfInBounds, Vector.getElem_setIfInBounds hi]
  simp only [polyOf, coeff, Vector.getElem_ofFn]
  by_cases h : g.val = i
  · subst h
    rw [ite_pos' rfl]
    simp_lists
    rw [hv]
    apply Fin.ext
    simp [zq, toZq, q]
    omega
  · rw [ite_neg' h]
    simp_lists

theorem inRange_set (p : ml_kem.mlkem.poly.Poly) (g : Std.Usize) (v : Std.I16) (hp : InRange p)
    (hv0 : 0 ≤ v.val) (hv1 : v.val < 3329) : InRange (p.set g v) := by
  intro k hk
  have hpk := hp k hk
  by_cases h : k = g.val
  · subst h
    simp_lists
    exact ⟨hv0, hv1⟩
  · simp_lists at hpk ⊢
    exact hpk

theorem block_byte (block : Std.Array Std.U8 168#usize) (f : Nat → Nat) (t : Nat)
    (hf : ∀ k < 168, (block.val[k]!).val = f (3 * t + k)) (k : Nat) (hk : k < 168)
    (h : k < block.val.length) : (block.val[k]'h).val = f (3 * t + k) := by
  rw [← hf k hk, getElem!_pos]

theorem fill_first (q0 : ml_kem.mlkem.poly.Poly) (g : Std.Usize) (d i13 : Std.U16)
    (h13 : i13.val = 3329) (hg : g.val < 256) (hq : InRange q0) :
    (if d < i13 then do
        let i14 ← core.num.U16.cast_signed d
        let a ← Std.Array.update q0 g i14
        let filled2 ← g + 1#usize
        ok (a, filled2)
      else ok (q0, g)) ⦃ p1 f1 =>
      (polyOf p1, f1.val) = (if d.val < q then ((polyOf q0).set! g.val (toZq d.val), g.val + 1)
        else (polyOf q0, g.val)) ∧ f1.val ≤ 256 ∧ InRange p1 ⦄ := by
  split
  · rename_i hlt
    have hd : d.val < 3329 := by scalar_tac
    step*
    have hv := i16_cast d i14 i14_post hd
    rw [ite_pos' hd]
    refine ⟨?_, by scalar_tac, ?_⟩
    · rw [a_post, polyOf_set q0 g i14 d.val (by rw [hv]) hd hg, filled2_post]
    · rw [a_post]; exact inRange_set q0 g i14 hq (by rw [hv]; omega) (by rw [hv]; omega)
  · rename_i hlt
    have hd : ¬ d.val < 3329 := by scalar_tac
    rw [WP.spec_ok, ite_neg' hd]
    exact ⟨rfl, by omega, hq⟩

theorem fill_second (p1 : ml_kem.mlkem.poly.Poly) (f1 : Std.Usize) (d i13 : Std.U16)
    (h13 : i13.val = 3329) (hf1 : f1.val ≤ 256) (hq : InRange p1) :
    (if d < i13 then
        if f1 < ml_kem.mlkem.poly.N then do
          let i14 ← core.num.U16.cast_signed d
          let a ← Std.Array.update p1 f1 i14
          let filled3 ← f1 + 1#usize
          ok (a, filled3)
        else ok (p1, f1)
      else ok (p1, f1)) ⦃ p2 f2 =>
      (polyOf p2, f2.val) = (if d.val < q ∧ f1.val < 256 then
        ((polyOf p1).set! f1.val (toZq d.val), f1.val + 1) else (polyOf p1, f1.val)) ∧
      f2.val ≤ 256 ∧ InRange p2 ⦄ := by
  have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
  split
  · rename_i hlt
    have hd : d.val < 3329 := by scalar_tac
    split
    · rename_i hf
      have hf' : f1.val < 256 := by scalar_tac
      step*
      have hv := i16_cast d i14 i14_post hd
      rw [ite_pos' ⟨hd, hf'⟩]
      refine ⟨?_, by scalar_tac, ?_⟩
      · rw [a_post, polyOf_set p1 f1 i14 d.val (by rw [hv]) hd hf', filled3_post]
      · rw [a_post]; exact inRange_set p1 f1 i14 hq (by rw [hv]; omega) (by rw [hv]; omega)
    · rename_i hf
      have hf' : ¬ f1.val < 256 := by scalar_tac
      rw [WP.spec_ok, ite_neg' (by tauto)]
      exact ⟨rfl, hf1, hq⟩
  · rename_i hlt
    have hd : ¬ d.val < 3329 := by scalar_tac
    rw [WP.spec_ok, ite_neg' (by tauto)]
    exact ⟨rfl, hf1, hq⟩

@[step]
theorem rejection_fill_spec (f : Nat → Nat) (t : Nat) (p : ml_kem.mlkem.poly.Poly)
    (filled : Std.Usize) (block : Std.Array Std.U8 168#usize)
    (hf : ∀ k < 168, (block.val[k]!).val = f (3 * t + k)) (hfl : filled.val ≤ 256)
    (hp : InRange p) :
    ml_kem.mlkem.sample.rejection_fill p filled block ⦃ filled' p' =>
      (polyOf p', filled'.val) = nttRun f 56 t (polyOf p, filled.val) ∧ filled'.val ≤ 256 ∧
      InRange p' ⦄ := by
  unfold ml_kem.mlkem.sample.rejection_fill ml_kem.mlkem.sample.rejection_fill_loop
  apply loop.spec_decr_nat
    (fun (x : ml_kem.mlkem.poly.Poly × Std.Usize × Std.Usize) => 56 - x.2.2.val)
    (fun x => x.2.2.val ≤ 56 ∧ x.2.1.val ≤ 256 ∧ InRange x.1 ∧
      nttRun f (56 - x.2.2.val) (t + x.2.2.val) (polyOf x.1, x.2.1.val) =
        nttRun f 56 t (polyOf p, filled.val))
  · rintro ⟨q0, g, i⟩ ⟨hi, hg, hq, hr⟩
    simp only at hi hg hq hr ⊢
    unfold ml_kem.mlkem.sample.rejection_fill_loop.body
    have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
    simp only [ml_kem.keccak_kmac.fips202.SHAKE128_RATE, keccak_kmac.fips202.SHAKE128_RATE]
    step*
    · have hb0 : b0.val = f (3 * (t + i.val)) := by
        rw [b0_post, i4_post, block_byte block f t hf _ (by scalar_tac), i3_post]
        ring_nf
      have hb1 : b1.val = f (3 * (t + i.val) + 1) := by
        rw [b1_post, i6_post, block_byte block f t hf _ (by scalar_tac), i5_post, i3_post]
        ring_nf
      have hb2 : b2.val = f (3 * (t + i.val) + 2) := by
        rw [b2_post, i8_post, block_byte block f t hf _ (by scalar_tac), i7_post, i3_post]
        ring_nf
      have hd1 : d1.val = b0.val + 256 * (b1.val % 16) := by
        rw [d1_post, UScalar.val_and, i10_post, UScalar.val_or, i9_post,
          show U16.size = 65536 by simp [U16.size, U16.numBits],
          show (4095#u16).val = 4095 from rfl]
        exact d1_nat b0.val b1.val (by rw [b0_post]; scalar_tac) (by rw [b1_post]; scalar_tac)
      have hd2 : d2.val = b1.val / 16 + 16 * b2.val := by
        rw [d2_post, UScalar.val_or, i11_post, i12_post,
          show U16.size = 65536 by simp [U16.size, U16.numBits]]
        exact d2_nat b1.val b2.val (by rw [b1_post]; scalar_tac) (by rw [b2_post]; scalar_tac)
      have h13 := q_u16 _ i13_post
      have hg' : g.val < 256 := by scalar_tac
      step with fill_first q0 g d1 i13 h13 hg' hq as ⟨p1, f1, e1, hf1, hq1⟩
      step with fill_second p1 f1 d2 i13 h13 hf1 hq1 as ⟨p2, f2, e2, hf2, hq2⟩
      step as ⟨i14, hi14⟩
      have hnt : nttStep (f (3 * (t + i.val))) (f (3 * (t + i.val) + 1)) (f (3 * (t + i.val) + 2))
          (polyOf q0, g.val) = (polyOf p2, f2.val) := by
        rw [← hb0, ← hb1, ← hb2]
        unfold nttStep
        dsimp only
        rw [← hd1, ← hd2, ← e1]
        dsimp only
        exact e2.symm
      have hi56 : i.val < 56 := by scalar_tac
      refine ⟨by scalar_tac, hf2, hq2, ?_, by scalar_tac⟩
      rw [← hr, show 56 - i.val = (55 - i.val) + 1 by omega, nttRun, ite_pos' hg', hnt, hi14,
        show 56 - (i.val + 1) = 55 - i.val by omega, show t + (i.val + 1) = t + i.val + 1 by omega]
    · have hg' : 256 ≤ g.val := by scalar_tac
      refine ⟨?_, by omega, hq⟩
      rw [← hr, nttRun_done _ _ _ _ hg']
    · have hi' : i.val = 56 := by scalar_tac
      refine ⟨?_, hg, hq⟩
      rw [← hr, hi', Nat.sub_self, nttRun]
  · simp [hfl, hp]

theorem sample_ntt_eq (rho : Std.Array Std.U8 32#usize) (j i : Std.U8) :
    ∃ reader, Reads reader (rho.val ++ [j, i]) 0 ∧
    ml_kem.mlkem.sample.sample_ntt rho j i = (do
      let (p, filled) ← ml_kem.mlkem.sample.sample_ntt_loop reader
        ml_kem.mlkem.poly.Poly.ZERO 0#usize (Array.repeat 168#usize 0#u8) 0#usize
      massert (filled = ml_kem.mlkem.poly.N)
      ok p) := by
  have hl : rho.val.length = 32 := by simp
  let input : Slice Std.U8 := Slice.from (rho.val ++ [j, i]) (by simp [hl]; scalar_tac)
  obtain ⟨s0, e0, a0⟩ := ok_of_spec shake128_new_spec
  obtain ⟨s1, e1, a1⟩ := ok_of_spec (shake128_update_spec s0 input [] a0)
  obtain ⟨reader, e2, a2⟩ := ok_of_spec (shake128_finalize_spec s1 _ a1)
  refine ⟨reader, by simpa [input] using a2, ?_⟩
  unfold ml_kem.mlkem.sample.sample_ntt
  simp [lift, core.array.Array.index_mut, core.slice.Slice.copy_from_slice, e0,
    core.ops.index.IndexMutSlice, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Std.Array.update, Slice.len]
  rw [show ∀ x : Slice Std.U8, x.val = rho.val ++ [j, i] →
    keccak_kmac.fips202.Shake128.update s0 x = ok s1 from fun x hx => by
      rw [← e1]; congr 1; exact Slice.ext _ _ (by rw [hx]; simp [input])]
  · simp [e2]
  apply List.ext_getElem
  · simp [hl]
  · intro n h1 h2
    rcases (by simp [hl] at h2; omega : n < 32 ∨ n = 32 ∨ n = 33) with h | rfl | rfl
    · simp_lists
    all_goals simp_lists; simp

theorem stream_byte (M : List Std.U8) (L k : Nat) (hk : k < L) :
    ((keccakSponge 168 SHAKE_DOMAIN M L)[k]!).val =
      shakeByte (specBytes M) k := by
  rw [sponge_shake128, rustBytes,
    ← shake_getElem (specBytes M) L k hk]
  have : k < (SHAKE128 (specBytes M) L).length := by rw [SHAKE128_length]; exact hk
  simp [this]
  rfl

theorem sample_ntt_loop_spec (M : List Std.U8)
    (reader : keccak_kmac.sponge.Squeezing 168#usize)
    (hr : Reads reader M 0) (p : ml_kem.mlkem.poly.Poly) (hp : InRange p)
    (block : Std.Array Std.U8 168#usize) :
    ml_kem.mlkem.sample.sample_ntt_loop reader p 0#usize block 0#usize ⦃ p' filled' =>
      (polyOf p', filled'.val) = nttRun (shakeByte (specBytes M)) 280 0 (polyOf p, 0) ∧
      filled'.val ≤ 256 ∧ InRange p' ⦄ := by
  unfold ml_kem.mlkem.sample.sample_ntt_loop
  apply loop.spec_decr_nat
    (fun (x : keccak_kmac.sponge.Squeezing 168#usize × ml_kem.mlkem.poly.Poly × Std.Usize ×
      Std.Array Std.U8 168#usize × Std.Usize) => 5 - x.2.2.2.2.val)
    (fun x => Reads x.1 M (168 * x.2.2.2.2.val) ∧ x.2.2.2.2.val ≤ 5 ∧ x.2.2.1.val ≤ 256 ∧
      InRange x.2.1 ∧
      nttRun (shakeByte (specBytes M)) (56 * (5 - x.2.2.2.2.val)) (56 * x.2.2.2.2.val)
        (polyOf x.2.1, x.2.2.1.val) = nttRun (shakeByte (specBytes M)) 280 0 (polyOf p, 0))
  · rintro ⟨rd, q0, g, blk, b⟩ ⟨hs, hb, hg, hq, hR⟩
    simp only at hs hb hg hq hR ⊢
    unfold ml_kem.mlkem.sample.sample_ntt_loop.body
    have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
    have hM : ml_kem.mlkem.sample.SAMPLE_NTT_MAX_BLOCKS.val = 5 := by
      simp [ml_kem.mlkem.sample.SAMPLE_NTT_MAX_BLOCKS]
    split
    · split
      · step with squeeze_block168_spec rd blk M b.val hs as ⟨rd1, blk1, eb, es⟩
        have hf : ∀ k < 168, (blk1.val[k]!).val =
            shakeByte (specBytes M) (3 * (56 * b.val) + k) := by
          intro k hk
          rw [eb, List.getElem!_drop, stream_byte M _ _ (by omega)]
          congr 1
          omega
        step with rejection_fill_spec (shakeByte (specBytes M)) (56 * b.val) q0 g blk1 hf hg hq
          as ⟨f1, p1, e1, hf1, hq1⟩
        step as ⟨b1, hb1⟩
        refine ⟨by rw [hb1]; exact es, by scalar_tac, hf1, hq1, ?_,
          by scalar_tac⟩
        have hb5 : b.val < 5 := by scalar_tac
        rw [← hR, hb1, show 56 * (5 - b.val) = 56 + 56 * (5 - (b.val + 1)) by omega, nttRun_add,
          ← e1, show 56 * b.val + 56 = 56 * (b.val + 1) by ring]
      · have hb5 : b.val = 5 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨?_, hg, hq⟩
        rw [← hR, hb5]
        rfl
    · have hg' : 256 ≤ g.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, hg, hq⟩
      rw [← hR, nttRun_done _ _ _ _ hg']
  · simp [hr, hp]

theorem zero_getElem (k : Nat) (hk : k < 256) :
    (ml_kem.mlkem.poly.Poly.ZERO.val[k]!).val = 0 := by
  unfold ml_kem.mlkem.poly.Poly.ZERO
  simp_lists
  simp only [Array.repeat_val, List.getElem_replicate]
  rfl

theorem polyOf_zero : polyOf ml_kem.mlkem.poly.Poly.ZERO = Vector.replicate 256 0 := by
  apply Vector.ext
  intro k hk
  simp only [polyOf, coeff, Vector.getElem_ofFn, Vector.getElem_replicate, zero_getElem k hk]
  rfl

theorem inRange_zero : InRange ml_kem.mlkem.poly.Poly.ZERO := by
  intro k hk
  rw [zero_getElem k hk]
  omega

end MlKemCrate.Sample

namespace MlKemCrate

open Sample

@[step]
theorem sample_ntt_spec (rho : Std.Array Std.U8 32#usize) (j i : Std.U8)
    (h : 256 ≤ (nttRun (shakeByte (specBytes rho.val ++ [specByte j, specByte i])) 280 0
      nttInit).2) :
    ml_kem.mlkem.sample.sample_ntt rho j i ⦃ p =>
      SampleNTT XOF (specBytes rho.val ++ [specByte j, specByte i]) = some (polyOf p) ∧
      InRange p ⦄ := by
  have hB : specBytes rho.val ++ [specByte j, specByte i] = specBytes (rho.val ++ [j, i]) := by
    simp [specBytes]
  rw [hB] at h ⊢
  obtain ⟨reader, hr, e⟩ := sample_ntt_eq rho j i
  rw [e]
  step with sample_ntt_loop_spec (rho.val ++ [j, i]) reader hr _
    inRange_zero
    (Array.repeat 168#usize 0#u8) as ⟨p, filled, e, hf, hp⟩
  have e' : (polyOf p, filled.val) =
      nttRun (shakeByte (specBytes (rho.val ++ [j, i]))) 280 0 nttInit := by
    rw [e, polyOf_zero]; rfl
  have hfill : filled.val = 256 := by
    have := congrArg Prod.snd e'
    simp only at this
    omega
  have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
  step*
  refine ⟨?_, hp⟩
  rw [sampleNTT_nttRun _ 280 h, ← e']

theorem sample_ntt_bound (rho : Std.Array Std.U8 32#usize) (j i : Std.U8)
    (h : (nttRun (shakeByte (specBytes rho.val ++ [specByte j, specByte i])) 280 0 nttInit).2 <
      256) :
    ml_kem.mlkem.sample.sample_ntt rho j i = fail .assertionFailure := by
  have hB : specBytes rho.val ++ [specByte j, specByte i] = specBytes (rho.val ++ [j, i]) := by
    simp [specBytes]
  rw [hB] at h
  obtain ⟨reader, hr, e⟩ := sample_ntt_eq rho j i
  rw [e]
  obtain ⟨⟨p, filled⟩, hl, e, _, _⟩ := ok_of_spec
    (sample_ntt_loop_spec (rho.val ++ [j, i]) reader hr _
    inRange_zero (Array.repeat 168#usize 0#u8))
  have e' : (polyOf p, filled.val) =
      nttRun (shakeByte (specBytes (rho.val ++ [j, i]))) 280 0 nttInit := by
    rw [e, polyOf_zero]; rfl
  have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
  have hne : ¬ filled = ml_kem.mlkem.poly.N := by
    intro hc
    have := congrArg Prod.snd e'
    simp only at this
    rw [hc, hN] at this
    omega
  rw [hl]
  simp [massert, hne]

end MlKemCrate
