/-
`accumulate_az` (`src/verify.rs`) against FIPS 204: the entries it samples one, two or four at a
time are Algorithm 32 ExpandA's, and each row it accumulates is Algorithm 48 MatrixVectorNTT's, up
to the factor `2^-32` that Montgomery multiplication leaves.
-/
import MlDsaVerify.Proofs.ExpandSpec
import MlDsaVerify.Proofs.Decode
import MlDsaVerify.Proofs.Sample

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-! ## The seeds -/

theorem integerToBytes_one (x : Nat) : IntegerToBytes x 1 = [UInt8.ofNat (x % 256)] := by
  simp [IntegerToBytes, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rfl

theorem seed_list {α : Type} (z a b : α) (L : List α) (hL : L.length = 32) :
    ((((List.replicate 34 z).setSlice! 0 L).set 32 a).set 33 b) = L ++ [a] ++ [b] := by
  have h : (List.replicate 34 z).setSlice! 0 L = L ++ [z, z] := by
    simp [List.setSlice!, hL]
  rw [h]
  simp [hL]

theorem w8_cast (x : Std.Usize) :
    UInt8.ofNat (UScalar.cast .U8 x).val = UInt8.ofNat (x.val % 256) := by
  rw [UScalar.cast_val_eq]; rfl

/-- `a_seed` builds Algorithm 32's seed of entry `Â[r, s]`. -/
@[step] theorem a_seed_spec (rho : Array Std.U8 32#usize) (r s : Std.Usize) :
    sample.a_seed rho r s ⦃ a => bytesOf a.val = entrySeed (bytesOf rho.val) r.val s.val ⦄ := by
  have hrl : rho.val.length = 32 := rho.property
  unfold sample.a_seed
  simp only [params.RHO_BYTES]
  step as ⟨s1, back, hs1, hs1l, hback⟩
  step as ⟨s2, hs2⟩
  have hs2l : s2.val.length = 32 := by rw [hs2, Array.val_to_slice, hrl]
  step as ⟨s3, hs3⟩
  step as ⟨i, hi⟩
  step as ⟨a1, ha1⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨a2, ha2⟩
  rw [ha2, Array.set_val_eq, ha1, Array.set_val_eq, hback, hs3, hs2, Array.val_to_slice, hi1,
    show (Array.repeat 34#usize 0#u8).val = List.replicate 34 0#u8 from rfl]
  rw [show (32#usize : Std.Usize).val = 32 from rfl, seed_list _ _ _ _ hrl]
  simp only [bytesOf, List.map_append, List.map_cons, List.map_nil, entrySeed, integerToBytes_one,
    hi, hi2, w8_cast]

@[step] theorem lanes_spec (n : Std.Usize) (h0 : 0 < n.val) :
    verify.lanes n ⦃ l => (l.val = 1 ∨ l.val = 2 ∨ l.val = 4) ∧ l.val ≤ n.val ⦄ := by
  unfold verify.lanes
  split <;> rw [WP.spec_ok] <;> simp_all
  omega

/-- `sample_entries` is Algorithm 30 on each of its lanes' seeds. -/
theorem sample_entries_spec (seeds : Array (Array Std.U8 34#usize) 4#usize) (lanes : Std.Usize)
    (hl : lanes.val = 1 ∨ lanes.val = 2 ∨ lanes.val = 4)
    (a : Array (Array Std.I32 256#usize) 4#usize) :
    verify.sample_entries seeds lanes a ⦃ p => LanesMatch seeds lanes.val p.1 p.2 ⦄ := by
  unfold verify.sample_entries
  split
  · rename_i h; rw [h]; exact rej_ntt_poly_x4_correct seeds a
  · rename_i h; rw [h]; exact rej_ntt_poly_x2_correct seeds a
  · rename_i h4 h2
    have h1 : lanes.val = 1 := by
      rcases hl with h | h | h
      · exact h
      · exact absurd h h2
      · exact absurd h h4
    have hsl : seeds.val.length = 4 := seeds.property
    have hal : a.val.length = 4 := a.property
    step
    step as ⟨s0, hs0⟩
    step as ⟨a0, back, ha0, hback⟩
    step with rej_ntt_poly_correct s0 a0 as ⟨r, a1, h⟩
    rw [h1]
    have e0 : seeds.val[0]! = s0 := by rw [hs0, getElem!_pos _ 0 (by omega)]
    cases r with
    | Ok u =>
      intro l hl
      obtain rfl : l = 0 := by omega
      rw [hback, Array.set_val_eq, e0, show (0#usize : Std.Usize).val = 0 from rfl,
        List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
      exact h
    | Err e => exact ⟨0, by omega, by rw [e0]; exact h⟩

/-! ## The loops -/

/-- Lines 245 to 248: lane `l`'s seed is entry `e + l`'s. -/
theorem seeds_loop_spec (l rho e lanes) (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (hl : 0 < l.val) (h4 : lanes.val ≤ 4) (he : e.val + lanes.val ≤ 56) :
    verify.accumulate_az_loop0_loop0 l rho seeds e lanes 0#usize ⦃ r => ∀ x < lanes.val,
      bytesOf (r.val[x]!).val =
        entrySeed (bytesOf rho.val) ((e.val + x) / l.val) ((e.val + x) % l.val) ⦄ := by
  unfold verify.accumulate_az_loop0_loop0
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.U8 34#usize) 4#usize × Std.Usize) => lanes.val - s.2.val)
    (fun s => s.2.val ≤ lanes.val ∧ ∀ x < s.2.val, bytesOf (s.1.val[x]!).val =
      entrySeed (bytesOf rho.val) ((e.val + x) / l.val) ((e.val + x) % l.val))
  · rintro ⟨b, i⟩ ⟨hi, hdone⟩
    simp only at hi hdone ⊢
    unfold verify.accumulate_az_loop0_loop0.body
    have hbl : b.val.length = 4 := b.property
    split
    · rename_i hlt
      have hlt' : i.val < lanes.val := hlt
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨b1, hb1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, fun x hx => ?_, by omega⟩
      rw [hb1, Array.set_val_eq]
      by_cases e' : x = i.val
      · subst e'
        rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩, ha, hi2, hi3, hi1]
      · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hdone x (by omega)
    · rename_i hge
      have hge' : ¬ i.val < lanes.val := hge
      rw [WP.spec_ok]
      exact fun x hx => hdone x (by omega)
  · exact ⟨by simp, fun x hx => by simp at hx⟩

/-- `g 0 + … + g (m - 1)`. -/
def sumTo (g : Nat → Zq) : Nat → Zq
  | 0 => 0
  | m + 1 => sumTo g m + g m

/-- Entry `Â[r, s]` where its sampling succeeds. -/
def entryOf (ρ : Bytes) (r s : Nat) : Poly :=
  match (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run with
  | some (.ok V) => V
  | _ => polyZero

/-- Entry `Â[r, s]`'s sampling succeeds. -/
def EntryOk (ρ : Bytes) (r s : Nat) : Prop :=
  (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run = some (.ok (entryOf ρ r s))

/-- The entries of row `r` among the first `e` of the matrix, taken row by row. -/
def cnt (l r e : Nat) : Nat := min l (e - r * l)

theorem cnt_at (l e : Nat) (hl : 0 < l) :
    cnt l (e / l) e = e % l ∧ cnt l (e / l) (e + 1) = e % l + 1 := by
  have h1 := Nat.div_add_mod e l
  have h2 := Nat.mod_lt e hl
  have h3 : l * (e / l) = e / l * l := Nat.mul_comm _ _
  unfold cnt
  omega

theorem cnt_other (l e r : Nat) (hl : 0 < l) (hr : r ≠ e / l) : cnt l r (e + 1) = cnt l r e := by
  have h1 := Nat.div_add_mod e l
  have h2 := Nat.mod_lt e hl
  have h3 : l * (e / l) = e / l * l := Nat.mul_comm _ _
  unfold cnt
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have : (r + 1) * l ≤ e / l * l := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this; omega
  · have : (e / l + 1) * l ≤ r * l := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this; omega

/-- The rows after the first `e` entries: partial sums, each addend moving a coefficient by at
most `q`. -/
def Acc (ρ : Bytes) (zh : Nat → Poly) (k l : Nat) (w : Array (Array Std.I32 256#usize) 8#usize)
    (e : Nat) : Prop :=
  ∀ r < k, ∀ n < 256,
    toZq ((w.val[r]!).val[n]!).val =
      (8265825 : Zq) * sumTo (fun j => (entryOf ρ r j)[n]! * (zh j)[n]!) (cnt l r e) ∧
    -(cnt l r e * Q) ≤ ((w.val[r]!).val[n]!).val ∧ ((w.val[r]!).val[n]!).val ≤ cnt l r e * Q

theorem mul_add_zq (c a b : Zq) : c * a + c * b = c * (a + b) := by
  rw [← toZq_natCast c, ← toZq_natCast a, ← toZq_natCast b]
  simp only [← toZq_mul, ← toZq_add, Int.mul_add]

/-- A residue times an `i32` is within Montgomery reduction's range. -/
theorem residue_mul_range (u : Zq) (y : Std.I32) :
    -(2 ^ 31 * Q) < (u.val : Int) * y.val ∧ (u.val : Int) * y.val < 2 ^ 31 * Q := by
  have h1 := u.isLt
  have h2 := y.hBounds
  simp only [IScalarTy.I32_numBits_eq] at h2
  simp only [q] at h1
  simp only [Q]
  generalize u.val = u at h1 ⊢
  generalize y.val = y at h2 ⊢
  have a1 := Int.mul_le_mul_of_nonneg_left (show y ≤ 2 ^ 31 by omega) (Int.natCast_nonneg u)
  have a2 := Int.mul_le_mul_of_nonneg_left (show -2 ^ 31 ≤ y by omega) (Int.natCast_nonneg u)
  constructor <;> omega

/-- Lines 252 to 256: the sampled entries times their `z_hat` polynomials, into their rows. -/
theorem acc_loop_spec (ρ : Bytes) (zh : Nat → Poly) (k : Nat) (l : Std.Usize)
    (z_hat : Array (Array Std.I32 256#usize) 7#usize)
    (w : Array (Array Std.I32 256#usize) 8#usize) (a : Array (Array Std.I32 256#usize) 4#usize)
    (e lanes : Std.Usize) (hk : k ≤ 8) (hl : 0 < l.val) (hl7 : l.val ≤ 7) (h4 : lanes.val ≤ 4)
    (he : e.val + lanes.val ≤ k * l.val)
    (hz : ∀ s < l.val, ∀ n < 256, toZq ((z_hat.val[s]!).val[n]!).val = (zh s)[n]!)
    (ha : ∀ x < lanes.val, ∀ n < 256, ((a.val[x]!).val[n]!).val =
      (((entryOf ρ ((e.val + x) / l.val) ((e.val + x) % l.val))[n]!).val : Int))
    (hw : Acc ρ zh k l.val w e.val) :
    verify.accumulate_az_loop0_loop1 l z_hat w a e lanes 0#usize ⦃ r =>
      Acc ρ zh k l.val r (e.val + lanes.val) ⦄ := by
  have hQ : Q = 8380417 := rfl
  have hkl : k * l.val ≤ 8 * 7 := Nat.mul_le_mul hk hl7
  unfold verify.accumulate_az_loop0_loop1
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.I32 256#usize) 8#usize × Std.Usize) => lanes.val - s.2.val)
    (fun s => s.2.val ≤ lanes.val ∧ Acc ρ zh k l.val s.1 (e.val + s.2.val))
  · rintro ⟨b, i⟩ ⟨hi, hA⟩
    simp only at hi hA ⊢
    unfold verify.accumulate_az_loop0_loop1.body
    have hbl : b.val.length = 8 := b.property
    have hal : a.val.length = 4 := a.property
    have hzl : z_hat.val.length = 7 := z_hat.property
    split
    · rename_i hlt
      have hlt' : i.val < lanes.val := hlt
      step as ⟨i1, hi1⟩
      step as ⟨r, hr⟩
      step as ⟨s, hs⟩
      have hrk : r.val < k := by
        rw [hr]; exact (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
      have hsl : s.val < l.val := by rw [hs]; exact Nat.mod_lt _ hl
      have hc := cnt_at l.val (e.val + i.val) hl
      rw [← hi1, ← hr, ← hs] at hc
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      have ea1 : b.val[r.val]! = a1 := by rw [ha1, getElem!_pos _ _ (by omega)]
      have ea2 : a.val[i.val]! = a2 := by rw [ha2, getElem!_pos _ _ (by omega)]
      have ea3 : z_hat.val[s.val]! = a3 := by rw [ha3, getElem!_pos _ _ (by omega)]
      have hA1 := hA r.val hrk
      rw [ea1, ← hi1, hc.1] at hA1
      have hv := ha i.val hlt'
      rw [ea2, ← hi1, ← hr, ← hs] at hv
      have hzs := hz s.val hsl
      rw [ea3] at hzs
      have hsQ : (s.val : Int) * Q ≤ 6 * Q := by
        have : (s.val : Int) ≤ 6 := by omega
        rw [hQ]; omega
      step with pointwise_acc_spec a1 a2 a3 (fun n hn => by
          rw [hv n hn]
          exact residue_mul_range _ _)
        (fun n hn => by have := (hA1 n hn).2; rw [hQ] at this hsQ ⊢; omega) as ⟨a4, ha4⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      intro r' hr' n hn
      rw [hback, Array.set_val_eq, hi2, ← Nat.add_assoc, ← hi1]
      by_cases e' : r' = r.val
      · subst e'
        rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩, hc.2]
        obtain ⟨p1, p2, p3⟩ := ha4 n hn
        obtain ⟨q1, q2, q3⟩ := hA1 n hn
        refine ⟨?_, ?_, ?_⟩
        · rw [p1, q1, hv n hn, hzs n hn, toZq_natCast, mul_add_zq]; rfl
        · push_cast; rw [Int.add_mul]; omega
        · push_cast; rw [Int.add_mul]; omega
      · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega),
          cnt_other _ _ _ hl (by rw [← hr]; exact e'), hi1]
        exact hA r' hr' n hn
    · rename_i hge
      have hge' : ¬ i.val < lanes.val := hge
      rw [WP.spec_ok]
      have : i.val = lanes.val := by omega
      rw [← this]; exact hA
  · exact ⟨by simp, by simpa using hw⟩

/-! ## The whole product -/

/-- Under `Bounds.profile` an entry's sampling ends: with its polynomial, or at the bound. -/
theorem entry_or (ρ : Bytes) (r s : Nat) : EntryOk ρ r s ∨
    (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run = some (.error .reached) := by
  let M : List Std.U8 := (entrySeed ρ r s).map keccak_kmac.Sponge.ofb8
  have hM : bytesOf M = entrySeed ρ r s := by
    rw [bytesOf_b8]
    simp only [M, List.map_map]
    conv_rhs => rw [← List.map_id (entrySeed ρ r s)]
    apply List.map_congr_left
    intro x _
    exact keccak_kmac.Sponge.b8_ofb8 x
  rcases rejNTTPoly_spec _ _ (shake128_xof M) with ⟨_, h⟩ | ⟨_, V, h, _⟩
  · rw [hM] at h; exact .inr h
  · rw [hM] at h
    refine .inl ?_
    unfold EntryOk entryOf
    rw [h]

theorem entry_of_ok (ρ : Bytes) (r s : Nat) (V : Poly)
    (h : (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run = some (.ok V)) :
    entryOf ρ r s = V ∧ EntryOk ρ r s := by
  have e : entryOf ρ r s = V := by unfold entryOf; rw [h]
  exact ⟨e, by rw [EntryOk, e]; exact h⟩

/-- The result of the sampling loop: every entry sampled and the rows full, or some entry at its
bound. -/
def AzResult (ρ : Bytes) (zh : Nat → Poly) (k l : Nat)
    (p : core.result.Result Unit sample.SamplingBound × Array (Array Std.I32 256#usize) 8#usize) :
    Prop :=
  match p.1 with
  | .Ok _ => (∀ r < k, ∀ s < l, EntryOk ρ r s) ∧ Acc ρ zh k l p.2 (k * l)
  | .Err _ => ∃ r < k, ∃ s < l,
      (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run = some (.error .reached)

theorem az_loop_spec (rho : Array Std.U8 32#usize) (zh : Nat → Poly) (k : Nat) (l : Std.Usize)
    (z_hat : Array (Array Std.I32 256#usize) 7#usize)
    (w : Array (Array Std.I32 256#usize) 8#usize) (entries : Std.Usize)
    (a : Array (Array Std.I32 256#usize) 4#usize) (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (hk : k ≤ 8) (hl : 0 < l.val) (hl7 : l.val ≤ 7) (he : entries.val = k * l.val)
    (hz : ∀ s < l.val, ∀ n < 256, toZq ((z_hat.val[s]!).val[n]!).val = (zh s)[n]!)
    (hw : Acc (bytesOf rho.val) zh k l.val w 0) :
    verify.accumulate_az_loop0 l rho z_hat w entries a seeds 0#usize ⦃ r =>
      AzResult (bytesOf rho.val) zh k l.val r ⦄ := by
  have hkl : k * l.val ≤ 8 * 7 := Nat.mul_le_mul hk hl7
  unfold verify.accumulate_az_loop0
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.I32 256#usize) 8#usize × Array (Array Std.I32 256#usize) 4#usize ×
      Array (Array Std.U8 34#usize) 4#usize × Std.Usize) => entries.val - s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ entries.val ∧
      (∀ e < s.2.2.2.val, EntryOk (bytesOf rho.val) (e / l.val) (e % l.val)) ∧
      Acc (bytesOf rho.val) zh k l.val s.1 s.2.2.2.val)
  · rintro ⟨b, a, sd, i⟩ ⟨hi, hok, hA⟩
    simp only at hi hok hA ⊢
    unfold verify.accumulate_az_loop0.body
    split
    · rename_i hlt
      have hlt' : i.val < entries.val := hlt
      step as ⟨rem, hrem⟩
      step with lanes_spec rem (by omega) as ⟨lanes, hl1, hl2⟩
      step with seeds_loop_spec l rho i lanes sd hl (by omega) (by omega) as ⟨sd1, hsd⟩
      step with sample_entries_spec sd1 lanes hl1 a as ⟨res, a1, hres⟩
      cases res with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hV : ∀ x < lanes.val,
            EntryOk (bytesOf rho.val) ((i.val + x) / l.val) ((i.val + x) % l.val) ∧
            ∀ n < 256, ((a1.val[x]!).val[n]!).val = (((entryOf (bytesOf rho.val)
              ((i.val + x) / l.val) ((i.val + x) % l.val))[n]!).val : Int) := by
          intro x hx
          obtain ⟨V, h1, h2⟩ := hres x hx
          rw [hsd x hx] at h1
          obtain ⟨e1, e2⟩ := entry_of_ok _ _ _ _ h1
          exact ⟨e2, fun n hn => by rw [e1]; exact h2 n hn⟩
        step with acc_loop_spec (bytesOf rho.val) zh k l z_hat b a1 i lanes hk hl hl7 (by omega)
          (by omega) hz (fun x hx => (hV x hx).2) hA as ⟨w1, hw1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun e he' => ?_, by rw [hi1]; exact hw1, by omega⟩
        by_cases h : e < i.val
        · exact hok e h
        · have := (hV (e - i.val) (by omega)).1
          rwa [show i.val + (e - i.val) = e by omega] at this
      | Err x =>
        obtain ⟨x, hx, hbad⟩ := hres
        rw [hsd x hx] at hbad
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine WP.spec_bind (Pₘ := fun r => ∃ e, r = .Err e)
          (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).mpr trivial)
            fun _ _ => (WP.spec_ok _).mpr ⟨_, rfl⟩) ?_
        rintro _ ⟨e, rfl⟩
        rw [WP.spec_ok]
        exact ⟨_, (Nat.div_lt_iff_lt_mul hl).mpr (by omega), _, Nat.mod_lt _ hl, hbad⟩
    · rename_i hge
      have hge' : ¬ i.val < entries.val := hge
      have hie : i.val = k * l.val := by omega
      rw [WP.spec_ok]
      refine ⟨fun r hr s hs => ?_, by rw [← hie]; exact hA⟩
      have hlt : r * l.val + s < i.val := by
        have : (r + 1) * l.val ≤ k * l.val := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul] at this; omega
      have h := hok _ hlt
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hs, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs] at h
  · exact ⟨by simp, fun e he => by simp at he, hw⟩

theorem sumTo_dot (M : PolyMat) (v : PolyVec) (i n m : Nat) :
    sumTo (fun j => ((M[i]!)[j]!)[n]! * (v[j]!)[n]!) m = dot M v i n m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, dot, ih]

theorem sumTo_congr (f g : Nat → Zq) (m : Nat) (h : ∀ j < m, f j = g j) : sumTo f m = sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, sumTo, ih fun j hj => h j (by omega), h m (by omega)]

/-- `accumulate_az` is ExpandA and then MatrixVectorNTT: `w[r] = 2^-32 · (Â ∘ ẑ)[r]` in `ℤ_q`,
within `±ℓq`, or ExpandA reached its bound. -/
theorem accumulate_az_spec (p : params.Params) (P : ParamSet) (hg : Good p P)
    (rho : Array Std.U8 32#usize) (z_hat : Array (Array Std.I32 256#usize) 7#usize)
    (w : Array (Array Std.I32 256#usize) 8#usize) (zh : PolyVec)
    (hz : ∀ s < P.ℓ, ∀ n < 256, toZq ((z_hat.val[s]!).val[n]!).val = (zh[s]!)[n]!)
    (hw : ∀ r < P.k, ∀ n < 256, ((w.val[r]!).val[n]!).val = 0) :
    verify.accumulate_az p rho z_hat w ⦃ res =>
      match res.1 with
      | .Ok _ => ∃ A, ExpandAWith Bounds.profile P (bytesOf rho.val) = pure A ∧
          ∀ r < P.k, ∀ n < 256,
            toZq ((res.2.val[r]!).val[n]!).val =
              (8265825 : Zq) * ((MatrixVectorNTT P.k P.ℓ A zh)[r]!)[n]! ∧
            -(7 * Q) ≤ ((res.2.val[r]!).val[n]!).val ∧ ((res.2.val[r]!).val[n]!).val ≤ 7 * Q
      | .Err _ => ExpandAWith Bounds.profile P (bytesOf rho.val) = throw .reached ⦄ := by
  have hk : p.k.val = P.k := hg.m.1
  have hl : p.l.val = P.ℓ := hg.m.2.1
  have hk8 := hg.k8
  have hl0 := hg.l0
  have hl7 := hg.l7
  have hkl : p.k.val * p.l.val ≤ 8 * 7 := Nat.mul_le_mul hk8 hl7
  unfold verify.accumulate_az verify.A_ENTRIES_MAX
  simp only [params.K_MAX, params.L_MAX]
  step as ⟨entries, hen⟩
  step as ⟨m, hm⟩
  step
  apply WP.spec_mono (az_loop_spec rho (fun s => zh[s]!) P.k p.l z_hat w entries _ _ (by omega)
    hl0 hl7 (by rw [hen, hk]) (by rw [hl]; exact hz) (fun r hr n hn => by
      rw [hw r hr n hn]
      simp only [cnt, Nat.zero_sub, Nat.min_zero, sumTo]
      refine ⟨?_, by simp, by simp⟩
      rw [Fin.mul_zero]; rfl))
  rintro ⟨res, w'⟩ h
  cases res with
  | Ok u =>
    obtain ⟨hok, hA⟩ := h
    rw [hl] at hok hA
    obtain ⟨A, hA1, hA2⟩ := expandA_ok Bounds.profile P (bytesOf rho.val) _ hok
    refine ⟨A, hA1, fun r hr n hn => ?_⟩
    have hc : cnt P.ℓ r (P.k * P.ℓ) = P.ℓ := by
      have : (r + 1) * P.ℓ ≤ P.k * P.ℓ := Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul] at this; unfold cnt; omega
    obtain ⟨h1, h2, h3⟩ := hA r hr n hn
    rw [hc] at h1 h2 h3
    have hQ : Q = 8380417 := rfl
    refine ⟨?_, by rw [hQ] at h2 ⊢; omega, by rw [hQ] at h3 ⊢; omega⟩
    rw [h1, (matrixVector_get P.k P.ℓ A zh).2 r hr n hn, ← sumTo_dot]
    congr 1
    exact sumTo_congr _ _ _ fun j hj => by rw [hA2 r hr j hj]
  | Err e =>
    obtain ⟨r, hr, s, hs, hbad⟩ := h
    rw [hl] at hs
    exact expandA_err _ _ _ (fun r s => (entry_or _ r s).imp (fun h => ⟨_, h⟩) id)
      ⟨r, hr, s, hs, hbad⟩

end MlDsaVerify
