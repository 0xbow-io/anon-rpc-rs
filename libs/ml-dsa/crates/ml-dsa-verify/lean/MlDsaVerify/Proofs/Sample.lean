/-
`src/sample.rs` on the extracted code: `rej_ntt_fill` runs Algorithm 30's loop over the 56
triples of one SHAKE128 block, and `rej_ntt_poly`, `rej_ntt_poly_x2` and `rej_ntt_poly_x4`
read six blocks per lane, so with keccak-kmac's sponge theorems each lane gives
RejNTTPolyWith under `Bounds.profile`.
-/
import MlDsaVerify.Proofs.SampleSpec
import MlDsaVerify.Proofs.Encode

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- A lane after triple `T` of `g`: the count and the coefficients written so far. -/
def LaneOK (g : Nat → Nat) (T : Nat) (filled : Std.Usize) (poly : Array Std.I32 256#usize) :
    Prop :=
  filled.val = (rejState g T).1 ∧ ∀ x < filled.val, (poly.val[x]!).val = ((rejState g T).2 x : Int)

theorem z_nat (a b c : Nat) (ha : a < 256) (hb : b < 256) (_hc : c < 128) :
    (a ||| b <<< 8) ||| c <<< 16 = 65536 * c + 256 * b + a := by
  rw [or_shift_eq_add _ _ _ (by omega : a < 2^8)]
  rw [or_shift_eq_add _ _ _ (by omega : a + b * 2^8 < 2^16)]
  omega

theorem z_toNat (b0 b1 b2 : Std.U8) :
    ((b0.bv.setWidth 32 ||| b1.bv.setWidth 32 <<< 8) |||
        (b2.bv &&& 127#8).setWidth 32 <<< 16).toNat =
      65536 * (b2.val % 128) + 256 * b1.val + b0.val := by
  have h0 : b0.val < 256 := by scalar_tac
  have h1 : b1.val < 256 := by scalar_tac
  have h2 : b2.val < 256 := by scalar_tac
  have e127 : b2.val &&& 127 = b2.val % 128 :=
    Nat.and_two_pow_sub_one_eq_mod b2.val 7
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and,
    UScalar.bv_toNat]
  rw [show (127#8 : BitVec 8).toNat = 127 from rfl, e127]
  rw [Nat.mod_eq_of_lt (show b0.val < 2^32 by omega),
    Nat.mod_eq_of_lt (show b1.val < 2^32 by omega),
    Nat.mod_eq_of_lt (show b2.val % 128 < 2^32 by omega),
    Nat.mod_eq_of_lt (show b1.val <<< 8 < 2^32 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show (b2.val % 128) <<< 16 < 2^32 by rw [Nat.shiftLeft_eq]; omega)]
  exact z_nat _ _ _ h0 h1 (Nat.mod_lt _ (by omega))

theorem blk_get (a : Array Std.U8 168#usize) (k : Std.Usize) (n : Nat) (h : k.val = n)
    (hk : k.val < a.val.length) : a.val[k.val]'hk = a.val[n]! := by
  subst h; exact (getElem!_pos a.val k.val hk).symm

theorem i32_val_of_toNat (x : Std.I32) (n : Nat) (h : x.bv.toNat = n) (hn : n < 2^31) :
    x.val = n := by
  have e : (2:Nat)^IScalarTy.I32.numBits = 2^32 := rfl
  simp only [IScalar.val, BitVec.toInt_eq_toNat_cond, h, e]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- One triple of Algorithm 30 on a lane with fewer than 256 coefficients. -/
theorem rejState_succ (g : Nat → Nat) (T : Nat) (h : (rejState g T).1 < 256) :
    rejState g (T + 1) = match coeffAt g T with
      | some z => ((rejState g T).1 + 1, Function.update (rejState g T).2 (rejState g T).1 z)
      | none => rejState g T := by
  rw [rejState, rejStep, ite_eq_left_of_eq_true _ _ (eq_true h)]
  cases coeffAt g T <;> rfl

/-- `rej_ntt_fill`'s loop from triple `t` of block `r`, whose bytes are `g`'s from `168r`. -/
theorem fill_loop_spec (g : Nat → Nat) (r : Nat) (block : Array Std.U8 168#usize)
    (hb : ∀ i < 168, (block.val[i]!).val = g (168 * r + i))
    (poly : Array Std.I32 256#usize) (filled t : Std.Usize) (ht : t.val ≤ 56)
    (hl : LaneOK g (56 * r + t.val) filled poly) :
    sample.rej_ntt_fill_loop block poly filled t ⦃ p => LaneOK g (56 * r + 56) p.1 p.2 ⦄ := by
  unfold sample.rej_ntt_fill_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize) => 56 - p.2.2.val)
    (fun p => p.2.2.val ≤ 56 ∧ LaneOK g (56 * r + p.2.2.val) p.2.1 p.1)
  · rintro ⟨poly, filled, t⟩ ⟨ht, hl⟩
    simp only at ht hl ⊢
    unfold sample.rej_ntt_fill_loop.body
    simp only [sample.TRIPLES_PER_BLOCK, ml_dsa_verify.keccak_kmac.fips202.SHAKE128_RATE,
      _root_.keccak_kmac.fips202.SHAKE128_RATE, bind_ok]
    step as ⟨tpb, htpb⟩
    have htpb' : tpb.val = 56 := by rw [htpb]
    split
    · rename_i hlt
      have ht' : t.val < 56 := by scalar_tac
      split
      · rename_i hf
        have hf' : filled.val < 256 := by simp only [params.N] at hf; scalar_tac
        simp only [I32.Insts.CoreConvertFromU8.from, bind_ok, lift]
        step as ⟨i1, hi1⟩
        step as ⟨b0, hb0⟩
        step as ⟨i4, hi4⟩
        step as ⟨b1, hb1⟩
        step as ⟨i7, hi7v, hi7⟩
        step as ⟨i9, hi9⟩
        step as ⟨b2, hb2⟩
        step as ⟨i13, hi13v, hi13⟩
        have hbl : block.val.length = 168 := block.property
        have hg0 : b0.val = g (3 * (56 * r + t.val)) := by
          rw [hb0, blk_get _ _ (3 * t.val) (by omega), hb _ (by omega)]; congr 1; ring
        have hg1 : b1.val = g (3 * (56 * r + t.val) + 1) := by
          rw [hb1, blk_get _ _ (3 * t.val + 1) (by omega), hb _ (by omega)]; congr 1; ring
        have hg2 : b2.val = g (3 * (56 * r + t.val) + 2) := by
          rw [hb2, blk_get _ _ (3 * t.val + 2) (by omega), hb _ (by omega)]; congr 1; ring
        have hzn : ((⟨BitVec.setWidth 32 b0.bv⟩ : Std.I32) ||| i7 ||| i13).bv.toNat =
            65536 * (b2.val % 128) + 256 * b1.val + b0.val := by
          rw [IScalar.bv_or, IScalar.bv_or, hi7, hi13]
          exact z_toNat b0 b1 b2
        have hb0' : b0.val < 256 := by scalar_tac
        have hb1' : b1.val < 256 := by scalar_tac
        have hzv := i32_val_of_toNat _ _ hzn (by omega)
        have hlt0 := hl.1
        have hst := rejState_succ g (56 * r + t.val) (by omega)
        split
        · rename_i hq
          have hq' : 65536 * (b2.val % 128) + 256 * b1.val + b0.val < 8380417 := by
            have : ((⟨BitVec.setWidth 32 b0.bv⟩ : Std.I32) ||| i7 ||| i13).val < params.Q.val :=
              hq
            rw [hzv] at this; simp only [params.Q] at this; scalar_tac
          have hc : coeffAt g (56 * r + t.val) =
              some (65536 * (b2.val % 128) + 256 * b1.val + b0.val) := by
            unfold coeffAt
            rw [← hg0, ← hg1, ← hg2, ite_eq_left_of_eq_true _ _ (eq_true hq')]
          rw [hc] at hst
          step as ⟨a, ha⟩
          step as ⟨f2, hf2⟩
          step as ⟨t1, ht1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [show 56 * r + t1.val = 56 * r + t.val + 1 by omega, LaneOK, hst]
          refine ⟨by simp only; omega, fun x hx => ?_⟩
          simp only at hx ⊢
          rw [ha, arr_get_set _ _ _ _ (by omega) (by omega)]
          by_cases hx' : x = filled.val
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hx'), hzv, hx', hlt0]; simp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hx'),
              Function.update_of_ne (by rw [← hlt0]; exact hx')]
            exact hl.2 x (by omega)
        · rename_i hq
          have hq' : ¬ 65536 * (b2.val % 128) + 256 * b1.val + b0.val < 8380417 := by
            have : ¬ ((⟨BitVec.setWidth 32 b0.bv⟩ : Std.I32) ||| i7 ||| i13).val < params.Q.val :=
              hq
            rw [hzv] at this; simp only [params.Q] at this; scalar_tac
          have hc : coeffAt g (56 * r + t.val) = none := by
            unfold coeffAt
            rw [← hg0, ← hg1, ← hg2, ite_eq_right_of_eq_false _ _ (eq_false hq')]
          rw [hc] at hst
          step as ⟨t1, ht1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [show 56 * r + t1.val = 56 * r + t.val + 1 by omega, LaneOK, hst]
          exact hl
      · rename_i hf
        have hf' : filled.val = 256 := by
          have h1 := hl.1
          have h2 := rejState_le g (56 * r + t.val)
          have h3 : ¬ filled.val < 256 := by simp only [params.N] at hf; scalar_tac
          omega
        simp only [WP.spec_ok]
        have hs := rejState_stable g (56 * r + t.val) (by rw [← hl.1]; exact hf') (56 - t.val)
        rw [show 56 * r + t.val + (56 - t.val) = 56 * r + 56 by omega] at hs
        unfold LaneOK; rw [hs]; exact hl
    · rename_i hge
      have ht' : t.val = 56 := by scalar_tac
      simp only [WP.spec_ok]
      rw [ht'] at hl; exact hl
  · exact ⟨ht, hl⟩

theorem fill_spec (g : Nat → Nat) (r : Nat) (block : Array Std.U8 168#usize)
    (hb : ∀ i < 168, (block.val[i]!).val = g (168 * r + i))
    (poly : Array Std.I32 256#usize) (filled : Std.Usize) (hl : LaneOK g (56 * r) filled poly) :
    sample.rej_ntt_fill block poly filled ⦃ p => LaneOK g (56 * r + 56) p.1 p.2 ⦄ := by
  unfold sample.rej_ntt_fill
  exact fill_loop_spec g r block hb poly filled 0#usize (by simp) (by simpa using hl)

/-- A lane that sampled all 256 coefficients within the six blocks. -/
def Sampled (g : Nat → Nat) (o : Array Std.I32 256#usize) : Prop :=
  (rejState g 336).1 = 256 ∧ ∀ x < 256, (o.val[x]!).val = ((rejState g 336).2 x : Int)

/-- What a sampler's result says about one lane: success with its coefficients, or the bound. -/
def LaneResult (g : Nat → Nat) (res : core.result.Result Unit sample.SamplingBound)
    (o : Array Std.I32 256#usize) : Prop :=
  match res with
  | .Ok _ => Sampled g o
  | .Err _ => (rejState g 336).1 < 256

theorem lane_done (g : Nat → Nat) (r : Nat) (filled : Std.Usize) (poly : Array Std.I32 256#usize)
    (hr : r + 1 ≤ 6) (hl : LaneOK g (56 * r + 56) filled poly) (hf : filled.val = 256) :
    Sampled g poly := by
  have hs := rejState_stable g (56 * r + 56) (by rw [← hl.1]; exact hf) (336 - (56 * r + 56))
  rw [show 56 * r + 56 + (336 - (56 * r + 56)) = 336 by omega] at hs
  exact ⟨by rw [hs, ← hl.1, hf], fun x hx => by rw [hs]; exact hl.2 x (by omega)⟩

/-- The SHAKE128 stream of keccak-kmac over `M`, as numbers. -/
abbrev shakeG (M : List Std.U8) : Nat → Nat := strm 168 M

theorem rej_ntt_poly_loop_spec (M : List Std.U8) (out : Array Std.I32 256#usize)
    (reader : keccak_kmac.sponge.Squeezing 168#usize) (block : Array Std.U8 168#usize)
    (filled round : Std.Usize) (hrd : ReaderAt M round.val reader) (hr : round.val ≤ 6)
    (hl : LaneOK (shakeG M) (56 * round.val) filled out) (hf : filled.val < 256) :
    sample.rej_ntt_poly_loop out reader block filled round ⦃ p =>
      LaneResult (shakeG M) p.1 p.2 ⦄ := by
  unfold sample.rej_ntt_poly_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × keccak_kmac.sponge.Squeezing 168#usize ×
      Array Std.U8 168#usize × Std.Usize × Std.Usize) => 6 - p.2.2.2.2.val)
    (fun p => ReaderAt M p.2.2.2.2.val p.2.1 ∧ p.2.2.2.2.val ≤ 6 ∧
      LaneOK (shakeG M) (56 * p.2.2.2.2.val) p.2.2.2.1 p.1 ∧ p.2.2.2.1.val < 256)
  · rintro ⟨out, reader, block, filled, round⟩ ⟨hrd, hr, hl, hf⟩
    simp only at hrd hr hl hf ⊢
    unfold sample.rej_ntt_poly_loop.body
    split
    · rename_i hlt
      have hr' : round.val < 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hlt; scalar_tac
      step with squeeze_block_spec M round.val reader hrd block as ⟨reader1, block1, hrd1, hb1⟩
      step with fill_spec (shakeG M) round.val block1 hb1 out filled hl as ⟨filled1, out1, hl1⟩
      split
      · rename_i heq
        simp only [WP.spec_ok, LaneResult]
        exact lane_done _ round.val filled1 out1 (by omega) hl1
          (by simp only [params.N] at heq; rw [heq]; rfl)
      · rename_i hne
        have hne' : filled1.val ≠ 256 := by
          intro h; apply hne; simp only [params.N]; scalar_tac
        have hle := rejState_le (shakeG M) (56 * round.val + 56)
        have h1 := hl1.1
        step as ⟨round1, hround1⟩
        refine ⟨by rw [hround1]; exact hrd1, by omega, ?_, by omega, by omega⟩
        rw [hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]
        exact hl1
    · rename_i hge
      have hr' : round.val = 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hge; scalar_tac
      simp only [WP.spec_ok, LaneResult]
      rw [hr'] at hl
      rw [← hl.1]; exact hf
  · exact ⟨hrd, hr, hl, hf⟩

theorem lane_start (g : Nat → Nat) (out : Array Std.I32 256#usize) :
    LaneOK g (56 * (0#usize : Std.Usize).val) 0#usize out :=
  ⟨rfl, fun x hx => by simp at hx⟩

/-- `rej_ntt_poly`: one lane of SHAKE128 over the seed. -/
theorem rej_ntt_poly_lane (seed : Array Std.U8 34#usize) (out : Array Std.I32 256#usize) :
    sample.rej_ntt_poly seed out ⦃ p => LaneResult (shakeG seed.val) p.1 p.2 ⦄ := by
  obtain ⟨a, a1, q, ha, ha1, hq, hQ⟩ := shake128_start seed.to_slice
  unfold sample.rej_ntt_poly
  rw [ha, bind_ok]
  simp only [lift, bind_ok]
  rw [ha1, bind_ok, hq, bind_ok]
  rw [Array.val_to_slice] at hQ
  exact rej_ntt_poly_loop_spec seed.val out _ _ 0#usize 0#usize hQ (by simp)
    (lane_start _ out) (by simp)

theorem arrN_get_set {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (k : Std.Usize)
    (x : α) (i : Nat) (hk : k.val < n.val) (hi : i < n.val) :
    (a.set k x).val[i]! = if i = k.val then x else a.val[i]! := by
  have hl : a.val.length = n.val := a.property
  rw [Array.set_val_eq]
  split
  · rename_i h; subst h; exact List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩
  · rename_i h; exact List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)

theorem arrN_get {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (k : Nat)
    (hk : k < a.val.length) : a.val[k]'hk = a.val[k]! := (getElem!_pos a.val k hk).symm

/-- Lane `l`'s SHAKE128 stream: the seed in slot `l`. -/
abbrev seedG (seeds : Array (Array Std.U8 34#usize) 4#usize) (l : Nat) : Nat → Nat :=
  shakeG (seeds.val[l]!).val

/-- What a sampler's result says about its first `lanes` lanes: all sampled, or one reached the
bound. -/
def LanesResult (G : Nat → Nat → Nat) (lanes : Nat)
    (res : core.result.Result Unit sample.SamplingBound)
    (out : Array (Array Std.I32 256#usize) 4#usize) : Prop :=
  match res with
  | .Ok _ => ∀ l < lanes, Sampled (G l) (out.val[l]!)
  | .Err _ => ∃ l < lanes, (rejState (G l) 336).1 < 256

theorem LaneOK.after_le (g : Nat → Nat) (r : Nat) (f : Std.Usize) (o : Array Std.I32 256#usize)
    (h : LaneOK g r f o) : f.val ≤ 256 := by
  rw [h.1]; exact rejState_le g r

theorem rej_ntt_poly_x2_loop_spec (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) (sponge : keccak_kmac.x2.SpongeX2 168#usize)
    (ba bb : Array Std.U8 168#usize) (fa fb round : Std.Usize)
    (ha : PendingAt (seeds.val[0]!).val round.val sponge.a)
    (hb : PendingAt (seeds.val[1]!).val round.val sponge.b) (hr : round.val ≤ 6)
    (hla : LaneOK (seedG seeds 0) (56 * round.val) fa (out.val[0]!))
    (hlb : LaneOK (seedG seeds 1) (56 * round.val) fb (out.val[1]!))
    (hf : fa.val < 256 ∨ fb.val < 256) :
    sample.rej_ntt_poly_x2_loop out sponge ba bb fa fb round ⦃ p =>
      LanesResult (seedG seeds) 2 p.1 p.2 ⦄ := by
  unfold sample.rej_ntt_poly_x2_loop
  apply loop.spec_decr_nat
    (fun (p : Array (Array Std.I32 256#usize) 4#usize × keccak_kmac.x2.SpongeX2 168#usize ×
      Array Std.U8 168#usize × Array Std.U8 168#usize × Std.Usize × Std.Usize × Std.Usize) =>
      6 - p.2.2.2.2.2.2.val)
    (fun p => PendingAt (seeds.val[0]!).val p.2.2.2.2.2.2.val p.2.1.a ∧
      PendingAt (seeds.val[1]!).val p.2.2.2.2.2.2.val p.2.1.b ∧ p.2.2.2.2.2.2.val ≤ 6 ∧
      LaneOK (seedG seeds 0) (56 * p.2.2.2.2.2.2.val) p.2.2.2.2.1 (p.1.val[0]!) ∧
      LaneOK (seedG seeds 1) (56 * p.2.2.2.2.2.2.val) p.2.2.2.2.2.1 (p.1.val[1]!) ∧
      (p.2.2.2.2.1.val < 256 ∨ p.2.2.2.2.2.1.val < 256))
  · rintro ⟨out, sponge, ba, bb, fa, fb, round⟩ ⟨ha, hb, hr, hla, hlb, hf⟩
    simp only at ha hb hr hla hlb hf ⊢
    unfold sample.rej_ntt_poly_x2_loop.body
    have hol : out.val.length = 4 := out.property
    split
    · rename_i hlt
      have hr' : round.val < 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hlt; scalar_tac
      step with x2_squeeze_spec (seeds.val[0]!).val (seeds.val[1]!).val round.val sponge ha hb ba bb
        as ⟨sp1, blkA, blkB, ha1, hb1, hba, hbb⟩
      step as ⟨a, back, hav, hback⟩
      rw [arrN_get] at hav
      rw [← hav] at hla
      step with fill_spec (seedG seeds 0) round.val _ hba a fa hla as ⟨fa1, a1, hla1⟩
      step as ⟨a2, back1, ha2v, hback1⟩
      rw [arrN_get, hback, arrN_get_set _ _ _ _ (by simp) (by simp)] at ha2v
      simp only [show ¬ (1 = (0#usize : Std.Usize).val) from by simp, ite_false] at ha2v
      rw [← ha2v] at hlb
      step with fill_spec (seedG seeds 1) round.val _ hbb a2 fb hlb as ⟨fb1, a3, hlb1⟩
      have hget0 : (((out.set 0#usize a1).set 1#usize a3).val[0]!) = a1 := by
        rw [arrN_get_set _ _ _ _ (by simp) (by simp), arrN_get_set _ _ _ _ (by simp) (by simp)]
        simp
      have hget1 : (((out.set 0#usize a1).set 1#usize a3).val[1]!) = a3 := by
        rw [arrN_get_set _ _ _ _ (by simp) (by simp)]; simp
      have hfa1 := LaneOK.after_le _ _ _ _ hla1
      have hfb1 := LaneOK.after_le _ _ _ _ hlb1
      rw [hback1, hback]
      split
      · rename_i hea
        split
        · rename_i heb
          simp only [WP.spec_ok, LanesResult]
          intro l hl
          have hea' : fa1.val = 256 := by simp only [params.N] at hea; rw [hea]; rfl
          have heb' : fb1.val = 256 := by simp only [params.N] at heb; rw [heb]; rfl
          rcases (by omega : l = 0 ∨ l = 1) with h | h <;> subst h
          · rw [hget0]; exact lane_done _ round.val fa1 a1 (by omega) hla1 hea'
          · rw [hget1]; exact lane_done _ round.val fb1 a3 (by omega) hlb1 heb'
        · rename_i heb
          have heb' : fb1.val ≠ 256 := by intro h; apply heb; simp only [params.N]; scalar_tac
          step as ⟨round1, hround1⟩
          have hA : PendingAt (seeds.val[0]!).val round1.val sp1.a := by
            rw [hround1]; exact ha1
          have hB : PendingAt (seeds.val[1]!).val round1.val sp1.b := by
            rw [hround1]; exact hb1
          have hLA : LaneOK (seedG seeds 0) (56 * round1.val) fa1
              (((out.set 0#usize a1).set 1#usize a3).val[0]!) := by
            rw [hget0, hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]; exact hla1
          have hLB : LaneOK (seedG seeds 1) (56 * round1.val) fb1
              (((out.set 0#usize a1).set 1#usize a3).val[1]!) := by
            rw [hget1, hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]; exact hlb1
          have hR : round1.val ≤ 6 := by omega
          have hF : fa1.val < 256 ∨ fb1.val < 256 := by omega
          have hM : 6 - round1.val < 6 - round.val := by omega
          exact ⟨hA, hB, hR, hLA, hLB, hF, hM⟩
      · rename_i hea
        have hea' : fa1.val ≠ 256 := by intro h; apply hea; simp only [params.N]; scalar_tac
        step as ⟨round1, hround1⟩
        have hA : PendingAt (seeds.val[0]!).val round1.val sp1.a := by
          rw [hround1]; exact ha1
        have hB : PendingAt (seeds.val[1]!).val round1.val sp1.b := by
          rw [hround1]; exact hb1
        have hLA : LaneOK (seedG seeds 0) (56 * round1.val) fa1
            (((out.set 0#usize a1).set 1#usize a3).val[0]!) := by
          rw [hget0, hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]; exact hla1
        have hLB : LaneOK (seedG seeds 1) (56 * round1.val) fb1
            (((out.set 0#usize a1).set 1#usize a3).val[1]!) := by
          rw [hget1, hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]; exact hlb1
        have hR : round1.val ≤ 6 := by omega
        have hF : fa1.val < 256 ∨ fb1.val < 256 := by omega
        have hM : 6 - round1.val < 6 - round.val := by omega
        exact ⟨hA, hB, hR, hLA, hLB, hF, hM⟩
    · rename_i hge
      have hr' : round.val = 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hge; scalar_tac
      simp only [WP.spec_ok, LanesResult]
      rw [hr'] at hla hlb
      rcases hf with h | h
      · exact ⟨0, by omega, by rw [← hla.1]; exact h⟩
      · exact ⟨1, by omega, by rw [← hlb.1]; exact h⟩
  · exact ⟨ha, hb, hr, hla, hlb, hf⟩

theorem eq4_spec (f : Array Std.Usize 4#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize f
      (Array.repeat 4#usize params.N) ⦃ b => (b = true ↔ ∀ l < 4, (f.val[l]!).val = 256) ⦄ := by
  have hl : f.val.length = 4 := f.property
  obtain ⟨a, b, c, d, hf⟩ : ∃ a b c d, f.val = [a, b, c, d] := by
    rcases h : f.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> rw [h] at hl <;>
      simp at hl
    exact ⟨a, b, c, d, rfl⟩
  unfold core.array.equality.PartialEqArray.eq
  simp only [Array.length, hf, Array.repeat, params.N]
  simp [List.allM, List.replicate, UScalar.eq_equiv]
  have hall : (∀ l < 4, ([a, b, c, d][l]?.getD default).val = 256) ↔
      (a.val = 256 ∧ b.val = 256 ∧ c.val = 256 ∧ d.val = 256) := by
    constructor
    · intro h
      exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩
    · rintro ⟨h0, h1, h2, h3⟩ l hl
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with e | e | e | e <;> subst e <;>
        assumption
  rw [hall]
  by_cases h0 : a.val = 256 <;> by_cases h1 : b.val = 256 <;> by_cases h2 : c.val = 256 <;>
    by_cases h3 : d.val = 256 <;> simp [h0, h1, h2, h3] <;> exact (WP.spec_ok _).2 rfl

theorem index_usize_eq {α : Type} [Inhabited α] {n : Std.Usize} (v : Array α n) (k : Std.Usize)
    (hk : k.val < v.val.length) : Array.index_usize v k = ok (v.val[k.val]!) := by
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hk, getElem!_pos]

theorem index_full (a : Array Std.U8 34#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a () = ok a.to_slice := rfl

theorem shake_domain :
    ml_dsa_verify.keccak_kmac.sponge.Domain.SHAKE = ok _root_.keccak_kmac.sponge.Domain.SHAKE :=
  rfl

theorem seed_len (seeds : Array (Array Std.U8 34#usize) 4#usize) (l : Nat) :
    (seeds.val[l]!).to_slice.val.length < 168 := by
  rw [Array.val_to_slice, (seeds.val[l]!).property]; decide

/-- `rej_ntt_poly_x2`: lanes 0 and 1, each SHAKE128 over its seed. -/
theorem rej_ntt_poly_x2_spec (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) :
    sample.rej_ntt_poly_x2 seeds out ⦃ p => LanesResult (seedG seeds) 2 p.1 p.2 ⦄ := by
  have hsl : seeds.val.length = 4 := seeds.property
  unfold sample.rej_ntt_poly_x2
  rw [index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok,
    index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok, shake_domain, bind_ok]
  obtain ⟨sp, e, ha, hb⟩ := x2_absorb_spec _ _ (seed_len seeds _) (seed_len seeds _)
  rw [e, bind_ok]
  rw [Array.val_to_slice] at ha hb
  exact rej_ntt_poly_x2_loop_spec seeds out sp _ _ 0#usize 0#usize 0#usize ha hb (by simp)
    (lane_start _ _) (lane_start _ _) (by simp)

/-- `rej_ntt_poly_x4`'s inner loop: one block into each lane from `lane` on. -/
theorem x4_fill_loop (G : Nat → Nat → Nat) (r : Nat)
    (blocks : Array (Array Std.U8 168#usize) 4#usize)
    (hb : ∀ l < 4, ∀ i < 168, ((blocks.val[l]!).val[i]!).val = G l (168 * r + i))
    (out : Array (Array Std.I32 256#usize) 4#usize) (filled : Array Std.Usize 4#usize)
    (lane : Std.Usize) (hlane : lane.val ≤ 4)
    (hdone : ∀ l < lane.val, LaneOK (G l) (56 * r + 56) (filled.val[l]!) (out.val[l]!))
    (htodo : ∀ l < 4, lane.val ≤ l → LaneOK (G l) (56 * r) (filled.val[l]!) (out.val[l]!)) :
    sample.rej_ntt_poly_x4_loop0_loop0 out blocks filled lane ⦃ p =>
      ∀ l < 4, LaneOK (G l) (56 * r + 56) (p.2.val[l]!) (p.1.val[l]!) ⦄ := by
  unfold sample.rej_ntt_poly_x4_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Array (Array Std.I32 256#usize) 4#usize × Array Std.Usize 4#usize × Std.Usize) =>
      4 - p.2.2.val)
    (fun p => p.2.2.val ≤ 4 ∧
      (∀ l < p.2.2.val, LaneOK (G l) (56 * r + 56) (p.2.1.val[l]!) (p.1.val[l]!)) ∧
      (∀ l < 4, p.2.2.val ≤ l → LaneOK (G l) (56 * r) (p.2.1.val[l]!) (p.1.val[l]!)))
  · rintro ⟨out, filled, lane⟩ ⟨hlane, hdone, htodo⟩
    simp only at hlane hdone htodo ⊢
    unfold sample.rej_ntt_poly_x4_loop0_loop0.body
    have hbl : blocks.val.length = 4 := blocks.property
    have hol : out.val.length = 4 := out.property
    have hfl : filled.val.length = 4 := filled.property
    split
    · rename_i hlt
      have hlt' : lane.val < 4 := by scalar_tac
      rw [index_usize_eq _ _ (by omega), bind_ok]
      step as ⟨a1, back, ha1, hback⟩
      rw [index_usize_eq _ _ (by omega), bind_ok]
      rw [arrN_get] at ha1
      have hT := htodo lane.val hlt' le_rfl
      rw [← ha1] at hT
      step with fill_spec (G lane.val) r (blocks.val[lane.val]!) (hb lane.val hlt')
        a1 (filled.val[lane.val]!) hT as ⟨f1, a2, hl2⟩
      step as ⟨fl1, hfl1⟩
      step as ⟨lane1, hlane1⟩
      have hgo : ∀ l < 4, (back a2).val[l]! = if l = lane.val then a2 else out.val[l]! := by
        intro l hl; rw [hback]; exact arrN_get_set _ _ _ _ (by simpa using hlt') (by simpa using hl)
      have hgf : ∀ l < 4, fl1.val[l]! = if l = lane.val then f1 else filled.val[l]! := by
        intro l hl; rw [hfl1]; exact arrN_get_set _ _ _ _ (by simpa using hlt') (by simpa using hl)
      refine ⟨by omega, fun l hl => ?_, fun l hl hle => ?_, by omega⟩
      · rw [hgo l (by omega), hgf l (by omega)]
        by_cases e : l = lane.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true e), ite_eq_left_of_eq_true _ _ (eq_true e), e]
          exact hl2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false e), ite_eq_right_of_eq_false _ _ (eq_false e)]
          exact hdone l (by omega)
      · rw [hgo l hl, hgf l hl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact htodo l hl (by omega)
    · rename_i hge
      have h4 : lane.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      intro l hl
      exact hdone l (by omega)
  · exact ⟨hlane, hdone, htodo⟩

/-- `rej_ntt_poly_x4`'s outer loop over at most six SHAKE128 blocks per lane. -/
theorem rej_ntt_poly_x4_loop_spec (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) (sponge : keccak_kmac.x4.SpongeX4 168#usize)
    (blocks : Array (Array Std.U8 168#usize) 4#usize) (filled : Array Std.Usize 4#usize)
    (round : Std.Usize)
    (hs : ∀ l < 4, PendingAt (seeds.val[l]!).val round.val (sponge.states.val[l]!))
    (hr : round.val ≤ 6)
    (hl : ∀ l < 4, LaneOK (seedG seeds l) (56 * round.val) (filled.val[l]!) (out.val[l]!))
    (hf : ∃ l < 4, (filled.val[l]!).val < 256) :
    sample.rej_ntt_poly_x4_loop0 out sponge blocks filled round ⦃ p =>
      LanesResult (seedG seeds) 4 p.1 p.2 ⦄ := by
  unfold sample.rej_ntt_poly_x4_loop0
  apply loop.spec_decr_nat
    (fun (p : Array (Array Std.I32 256#usize) 4#usize × keccak_kmac.x4.SpongeX4 168#usize ×
      Array (Array Std.U8 168#usize) 4#usize × Array Std.Usize 4#usize × Std.Usize) =>
      6 - p.2.2.2.2.val)
    (fun p => (∀ l < 4, PendingAt (seeds.val[l]!).val p.2.2.2.2.val (p.2.1.states.val[l]!)) ∧
      p.2.2.2.2.val ≤ 6 ∧
      (∀ l < 4, LaneOK (seedG seeds l) (56 * p.2.2.2.2.val) (p.2.2.2.1.val[l]!) (p.1.val[l]!)) ∧
      ∃ l < 4, (p.2.2.2.1.val[l]!).val < 256)
  · rintro ⟨out, sponge, blocks, filled, round⟩ ⟨hs, hr, hl, hf⟩
    simp only at hs hr hl hf ⊢
    unfold sample.rej_ntt_poly_x4_loop0.body
    split
    · rename_i hlt
      have hr' : round.val < 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hlt; scalar_tac
      step with x4_squeeze_spec (fun l => (seeds.val[l]!).val) round.val sponge hs blocks
        as ⟨sp1, blk1, hs1, hb1⟩
      step with x4_fill_loop (seedG seeds) round.val blk1 hb1 out filled 0#usize (by simp)
        (fun l hl' => by simp at hl') (fun l hl' _ => hl l hl') as ⟨out1, fl1, hl1⟩
      step with eq4_spec fl1 as ⟨b, hb⟩
      split
      · rename_i hbt
        rw [WP.spec_ok]
        intro l hlt
        exact lane_done _ round.val _ _ (by omega) (hl1 l hlt) ((hb.1 hbt) l hlt)
      · rename_i hbf
        step as ⟨round1, hround1⟩
        have hne : ∃ l < 4, (fl1.val[l]!).val < 256 := by
          by_contra hc
          push Not at hc
          apply hbf; apply hb.2
          intro l hlt
          have := LaneOK.after_le _ _ _ _ (hl1 l hlt)
          have := hc l hlt
          omega
        refine ⟨fun l hlt => by rw [hround1]; exact hs1 l hlt, by omega, fun l hlt => ?_, hne,
          by omega⟩
        rw [hround1, show 56 * (round.val + 1) = 56 * round.val + 56 by ring]
        exact hl1 l hlt
    · rename_i hge
      have hr' : round.val = 6 := by simp only [sample.REJ_NTT_POLY_MAX_BLOCKS] at hge; scalar_tac
      rw [WP.spec_ok]
      obtain ⟨l, hlt, hfl⟩ := hf
      have := hl l hlt
      rw [hr'] at this
      exact ⟨l, hlt, by rw [← this.1]; exact hfl⟩
  · exact ⟨hs, hr, hl, hf⟩

/-- `rej_ntt_poly_x4`: four lanes, each SHAKE128 over its seed. -/
theorem rej_ntt_poly_x4_spec (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) :
    sample.rej_ntt_poly_x4 seeds out ⦃ p => LanesResult (seedG seeds) 4 p.1 p.2 ⦄ := by
  have hsl : seeds.val.length = 4 := seeds.property
  unfold sample.rej_ntt_poly_x4
  rw [index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok,
    index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok,
    index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok,
    index_usize_eq _ _ (by simp [hsl]), bind_ok, index_full, bind_ok, shake_domain, bind_ok]
  obtain ⟨sp, e, h0, h1, h2, h3⟩ := x4_absorb_spec _ _ _ _ (seed_len seeds _) (seed_len seeds _)
    (seed_len seeds _) (seed_len seeds _)
  rw [e, bind_ok]
  rw [Array.val_to_slice] at h0 h1 h2 h3
  have hz : ∀ l < 4, ((Array.repeat 4#usize (0#usize : Std.Usize)).val[l]!) = 0#usize := by
    intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with e | e | e | e <;> subst e <;> rfl
  apply rej_ntt_poly_x4_loop_spec
  · intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with e | e | e | e <;> subst e
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · simp
  · intro l hl
    rw [hz l hl]; exact lane_start _ _
  · exact ⟨0, by omega, by rw [hz 0 (by omega)]; simp⟩

/-- One lane against FIPS 204 Algorithm 30 under `Bounds.profile`: the same coefficients, or the
same bound reached. -/
def LaneMatches (ρ : Bytes) (res : core.result.Result Unit sample.SamplingBound)
    (o : Array Std.I32 256#usize) : Prop :=
  match res with
  | .Ok _ => ∃ V : Poly, (RejNTTPolyWith Bounds.profile ρ).run = some (.ok V) ∧
      ∀ x < 256, (o.val[x]!).val = ((V[x]!).val : Int)
  | .Err _ => (RejNTTPolyWith Bounds.profile ρ).run = some (.error .reached)

theorem lane_matches (M : List Std.U8) (res : core.result.Result Unit sample.SamplingBound)
    (o : Array Std.I32 256#usize) (h : LaneResult (shakeG M) res o) :
    LaneMatches (bytesOf M) res o := by
  rcases rejNTTPoly_spec (bytesOf M) (shakeG M) (shake128_xof M) with
    ⟨hlt, hrun⟩ | ⟨heq, V, hrun, hV⟩
  · cases res with
    | Ok _ => exact absurd h.1 (by omega)
    | Err _ => exact hrun
  · cases res with
    | Ok _ => exact ⟨V, hrun, fun x hx => by rw [h.2 x hx, hV x hx]⟩
    | Err _ => exact absurd h (by simp [LaneResult]; omega)

/-- Lanes `0 .. lanes` against Algorithm 30: all sampled, or one reached the bound. -/
def LanesMatch (seeds : Array (Array Std.U8 34#usize) 4#usize) (lanes : Nat)
    (res : core.result.Result Unit sample.SamplingBound)
    (out : Array (Array Std.I32 256#usize) 4#usize) : Prop :=
  match res with
  | .Ok _ => ∀ l < lanes, LaneMatches (bytesOf (seeds.val[l]!).val) (.Ok ()) (out.val[l]!)
  | .Err _ => ∃ l < lanes, (RejNTTPolyWith Bounds.profile (bytesOf (seeds.val[l]!).val)).run =
      some (.error .reached)

theorem lanes_match (seeds : Array (Array Std.U8 34#usize) 4#usize) (lanes : Nat)
    (res : core.result.Result Unit sample.SamplingBound)
    (out : Array (Array Std.I32 256#usize) 4#usize) (h : LanesResult (seedG seeds) lanes res out) :
    LanesMatch seeds lanes res out := by
  cases res with
  | Ok _ => exact fun l hl => lane_matches _ (.Ok ()) _ (h l hl)
  | Err _ =>
    obtain ⟨l, hl, hlt⟩ := h
    exact ⟨l, hl, lane_matches _ (.Err ()) (out.val[l]!) hlt⟩

/-- `rej_ntt_poly` is FIPS 204 Algorithm 30 (RejNTTPoly) under the six-block bound. -/
theorem rej_ntt_poly_correct (seed : Array Std.U8 34#usize) (out : Array Std.I32 256#usize) :
    sample.rej_ntt_poly seed out ⦃ p => LaneMatches (bytesOf seed.val) p.1 p.2 ⦄ :=
  WP.spec_mono (rej_ntt_poly_lane seed out) fun _ h => lane_matches _ _ _ h

/-- `rej_ntt_poly_x2` is Algorithm 30 on seeds 0 and 1. -/
theorem rej_ntt_poly_x2_correct (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) :
    sample.rej_ntt_poly_x2 seeds out ⦃ p => LanesMatch seeds 2 p.1 p.2 ⦄ :=
  WP.spec_mono (rej_ntt_poly_x2_spec seeds out) fun _ h => lanes_match _ _ _ _ h

/-- `rej_ntt_poly_x4` is Algorithm 30 on all four seeds. -/
theorem rej_ntt_poly_x4_correct (seeds : Array (Array Std.U8 34#usize) 4#usize)
    (out : Array (Array Std.I32 256#usize) 4#usize) :
    sample.rej_ntt_poly_x4 seeds out ⦃ p => LanesMatch seeds 4 p.1 p.2 ⦄ :=
  WP.spec_mono (rej_ntt_poly_x4_spec seeds out) fun _ h => lanes_match _ _ _ _ h

end MlDsaVerify
