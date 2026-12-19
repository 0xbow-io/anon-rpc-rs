/-
`src/sample.rs`'s `sample_in_ball` on the extracted code: `BallStream` reads SHAKE256's output
byte by byte from at most two blocks, the signs are its first eight bytes, and each draw reads on
until a byte is at most `i`, so `sample_in_ball` is FIPS 204's SampleInBall under
`Bounds.profile`.
-/
import MlDsaVerify.Proofs.BallSpec
import MlDsaVerify.Proofs.Sample

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- A `BallStream` over SHAKE256(`M`) that has returned `k` bytes. -/
def StreamAt (M : List Std.U8) (k : Nat) (st : sample.BallStream) : Prop :=
  Reader136 M st.blocks.val st.reader ∧ st.blocks.val ≤ 2 ∧ st.pos.val ≤ 136 ∧
    k + 136 = 136 * st.blocks.val + st.pos.val ∧ (st.blocks.val = 0 → st.pos.val = 136) ∧
    (0 < st.blocks.val → ∀ i < 136,
      (st.block.val[i]!).val = strm 136 M (136 * (st.blocks.val - 1) + i))

theorem StreamAt.le (M : List Std.U8) (k : Nat) (st : sample.BallStream) (h : StreamAt M k st) :
    k ≤ 272 := by
  obtain ⟨_, h2, h3, h4, _⟩ := h; omega

/-- `BallStream::next`: byte `k` of the stream, or the bound once 272 bytes are read. -/
theorem next_spec (M : List Std.U8) (k : Nat) (st : sample.BallStream) (h : StreamAt M k st) :
    sample.BallStream.next st ⦃ p =>
      match p.1 with
      | .Ok b => k < 272 ∧ b.val = strm 136 M k ∧ StreamAt M (k + 1) p.2
      | .Err _ => k = 272 ⦄ := by
  obtain ⟨hr, hb, hp, hk, h0, hblk⟩ := h
  have hbl : st.block.val.length = 136 := st.block.property
  unfold sample.BallStream.next
  simp only [ml_dsa_verify.keccak_kmac.fips202.SHAKE256_RATE,
    _root_.keccak_kmac.fips202.SHAKE256_RATE, bind_ok]
  split
  · rename_i hpos
    have hpos' : st.pos.val = 136 := by rw [hpos]; rfl
    split
    · rename_i hbk
      have hbk' : st.blocks.val = 2 := by
        simp only [sample.SAMPLE_IN_BALL_MAX_BLOCKS] at hbk; rw [hbk]; rfl
      rw [WP.spec_ok]; omega
    · rename_i hbk
      have hbk' : st.blocks.val ≠ 2 := by
        simp only [sample.SAMPLE_IN_BALL_MAX_BLOCKS] at hbk; intro e; apply hbk; scalar_tac
      step with squeeze_block136_spec M st.blocks.val st.reader hr st.block as ⟨rd, blk, hrd, hblk1⟩
      step as ⟨b1, hb1⟩
      have hbl1 : blk.val.length = 136 := blk.property
      rw [index_usize_eq _ _ (by simp [hbl1]), bind_ok]
      step as ⟨p1, hp1⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [show (0#usize : Std.Usize).val = 0 from rfl, hblk1 0 (by omega)]; congr 1; omega
      · unfold StreamAt; dsimp only
        refine ⟨by rw [hb1]; exact hrd, by omega, by omega, by omega, fun e => by omega,
          fun _ i hi => ?_⟩
        rw [hblk1 i hi, hb1]; congr 1
  · rename_i hpos
    have hpos' : st.pos.val ≠ 136 := fun e => hpos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hb0 : 0 < st.blocks.val := by
      rcases Nat.eq_zero_or_pos st.blocks.val with e | e
      · exact absurd (h0 e) hpos'
      · exact e
    rw [index_usize_eq _ _ (by omega), bind_ok]
    step as ⟨p1, hp1⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [hblk hb0 _ (by omega)]; congr 1; omega
    · unfold StreamAt; dsimp only
      exact ⟨hr, hb, by omega, by omega, fun e => by omega, fun h i hi => hblk h i hi⟩

theorem signs_bits (M : List Std.U8) (bytes : Array Std.U8 8#usize)
    (hb : ∀ t < 8, (bytes.val[t]!).val = strm 136 M t) (v : Std.U64)
    (hv : v.bv = (BitVec.fromLEBytes (bytes.val.map U8.bv)).cast (by simp)) (m : Nat)
    (hm : m < 64) :
    v.val.testBit m = sgn (strm 136 M) m := by
  have hl : bytes.val.length = 8 := bytes.property
  have hw : m < 8 * (bytes.val.map U8.bv).length := by simp [hl]; omega
  have e : v.val = (BitVec.fromLEBytes (bytes.val.map U8.bv)).toNat := by
    have := congrArg BitVec.toNat hv
    simp only [BitVec.toNat_cast] at this
    rw [← this]; rfl
  rw [e, BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem hw, BitVec.fromLEBytes_getElem, sgn,
    ← hb _ (by omega)]
  simp only [List.getElem_map, Byte.testBit, UScalar.bv_toNat]
  rw [getElem!_pos bytes.val (m / 8) (by omega)]

/-- `BallStream::signs`: the first eight bytes, as the little-endian `u64` of the signs. -/
theorem signs_spec (M : List Std.U8) (st : sample.BallStream) (h : StreamAt M 0 st) :
    sample.BallStream.signs st ⦃ p =>
      match p.1 with
      | .Ok v => (∀ m < 64, v.val.testBit m = sgn (strm 136 M) m) ∧ StreamAt M 8 p.2
      | .Err _ => False ⦄ := by
  unfold sample.BallStream.signs sample.BallStream.signs_loop
  apply loop.spec_decr_nat
    (fun (p : sample.BallStream × Array Std.U8 8#usize × Std.Usize) => 8 - p.2.2.val)
    (fun p => p.2.2.val ≤ 8 ∧ StreamAt M p.2.2.val p.1 ∧
      ∀ t < p.2.2.val, (p.2.1.val[t]!).val = strm 136 M t)
  · rintro ⟨st, bytes, b⟩ ⟨hb8, hst, hbytes⟩
    simp only at hb8 hst hbytes ⊢
    unfold sample.BallStream.signs_loop.body
    have hbl : bytes.val.length = 8 := bytes.property
    split
    · rename_i hlt
      have hlt' : b.val < 8 := by simp only [sample.SIGN_BYTES] at hlt; scalar_tac
      step with next_spec M b.val st hst as ⟨r, st1, hr⟩
      cases r with
      | Err e => simp only at hr; omega
      | Ok byte =>
        obtain ⟨_, hbyte, hst1⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨bytes1, hbytes1⟩
        step as ⟨b1, hb1⟩
        refine ⟨by omega, by rw [hb1]; exact hst1, fun t ht => ?_, by omega⟩
        rw [hbytes1, arrN_get_set _ _ _ _ (by simpa using hlt') (by simp; omega)]
        by_cases e : t = b.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true e), hbyte, e]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]; exact hbytes t (by omega)
    · rename_i hge
      have h8 : b.val = 8 := by simp only [sample.SIGN_BYTES] at hge; scalar_tac
      step with core.num.U64.from_le_bytes.step_spec bytes as ⟨v, hv⟩
      refine ⟨fun m hm => signs_bits M bytes (fun t ht => hbytes t (by omega)) v hv m hm, ?_⟩
      rw [← h8]; exact hst
  · exact ⟨by simp, h, fun t ht => by simp at ht⟩

theorem StreamAt.pos (M : List Std.U8) (k : Nat) (st : sample.BallStream) (h : StreamAt M k st) :
    k + 136 = 136 * st.blocks.val + st.pos.val := h.2.2.2.1

/-- `BallStream::index_at_most`: the first byte from position `k` on that is at most `i`, or the
bound. -/
theorem index_at_most_spec (M : List Std.U8) (k : Nat) (st : sample.BallStream)
    (h : StreamAt M k st) (i : Std.Usize) :
    sample.BallStream.index_at_most st i ⦃ p =>
      match p.1 with
      | .Ok j => ∃ q, ballDraw (strm 136 M) i.val k (272 - k) = some q ∧
          j.val = strm 136 M q ∧ StreamAt M (q + 1) p.2
      | .Err _ => ballDraw (strm 136 M) i.val k (272 - k) = none ⦄ := by
  have hk := StreamAt.le M k st h
  unfold sample.BallStream.index_at_most
  step with next_spec M k st h as ⟨r, st1, hr⟩
  cases r with
  | Err e =>
    simp only at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [Bind.bind, bind_ok, WP.spec_ok]
    rw [hr]; rfl
  | Ok byte =>
    obtain ⟨hlt, hbyte, hst1⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    unfold sample.BallStream.index_at_most_loop
    apply loop.spec_decr_nat
      (fun (p : sample.BallStream × Std.Usize) => 408 - (136 * p.1.blocks.val + p.1.pos.val))
      (fun p => ∃ q, q < 272 ∧ StreamAt M (q + 1) p.1 ∧ p.2.val = strm 136 M q ∧
        ballDraw (strm 136 M) i.val k (272 - k) = ballDraw (strm 136 M) i.val q (272 - q))
    · rintro ⟨st, j⟩ ⟨q, hq, hst, hj, hd⟩
      simp only at hq hst hj hd ⊢
      have hpos := StreamAt.pos M _ st hst
      have hle := StreamAt.le M _ st hst
      unfold sample.BallStream.index_at_most_loop.body
      split
      · rename_i hgt
        have hgt' : strm 136 M q > i.val := by rw [← hj]; scalar_tac
        have hd' : ballDraw (strm 136 M) i.val q (272 - q) =
            ballDraw (strm 136 M) i.val (q + 1) (272 - (q + 1)) := by
          rw [show 272 - q = (272 - (q + 1)) + 1 by omega, ballDraw,
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        step with next_spec M (q + 1) st hst as ⟨r, st2, hr⟩
        cases r with
        | Err e =>
          simp only at hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp only [Bind.bind, bind_ok, WP.spec_ok]
          rw [hd, hd', hr]; rfl
        | Ok b2 =>
          obtain ⟨hlt2, hb2, hst2⟩ := hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok]
          have hpos2 := StreamAt.pos M _ _ hst2
          refine ⟨⟨q + 1, hlt2, hst2, by rw [core.convert.num.FromUsizeU8.from_val_eq, hb2],
            by rw [hd, hd']⟩, ?_⟩
          omega
      · rename_i hle'
        have hle'' : strm 136 M q ≤ i.val := by rw [← hj]; scalar_tac
        rw [WP.spec_ok]
        refine ⟨q, ?_, hj, hst⟩
        rw [hd, show 272 - q = (272 - (q + 1)) + 1 by omega, ballDraw,
          ite_eq_left_of_eq_true _ _ (eq_true hle'')]
    · exact ⟨k, hlt, hst1, by simp only; rw [core.convert.num.FromUsizeU8.from_val_eq, hbyte], rfl⟩

/-- What `sample_in_ball` returns against `ballRun`: its coefficients, or the bound. -/
def BallResult (g : Nat → Nat) (τ : Nat) (res : core.result.Result Unit sample.SamplingBound)
    (o : Array Std.I32 256#usize) : Prop :=
  match res with
  | .Ok _ => ∃ k c, ballRun g τ τ = some (k, c) ∧ ∀ x < 256, (o.val[x]!).val = c x
  | .Err _ => ballRun g τ τ = none

theorem sign_val (signs : Std.U64) (m : Nat) (x : Std.U64) (hx : x.val = signs.val >>> m)
    (b : Std.U64) (hb : b.val = (x &&& 1#u64).val) :
    (b = 1#u64) = (signs.val.testBit m = true) := by
  have hb' : b.val = signs.val / 2 ^ m % 2 := by
    rw [hb, UScalar.val_and, hx, Nat.shiftRight_eq_div_pow]
    simp only [show (1#u64 : Std.U64).val = 1 from rfl, Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply propext
  constructor
  · intro e; rw [e] at hb'; simp only [decide_eq_true_eq]; rw [← hb']; rfl
  · intro e; simp only [decide_eq_true_eq] at e
    apply UScalar.eq_of_val_eq; rw [hb', e]; rfl

/-- `sample_in_ball`'s loop from `i`, after `i + τ - 256` steps of `ballRun`. -/
theorem sample_in_ball_loop_spec (M : List Std.U8) (tau : Std.Usize) (htau : tau.val ≤ 64)
    (signs : Std.U64) (hs : ∀ m < 64, signs.val.testBit m = sgn (strm 136 M) m)
    (c : Array Std.I32 256#usize) (stream : sample.BallStream) (i : Std.Usize)
    (hi : 256 - tau.val ≤ i.val) (hi2 : i.val ≤ 256) (k : Nat) (cf : Nat → Int)
    (hrun : ballRun (strm 136 M) tau.val (i.val + tau.val - 256) = some (k, cf))
    (hst : StreamAt M k stream) (hc : ∀ x < 256, (c.val[x]!).val = cf x) :
    sample.sample_in_ball_loop tau c stream signs i ⦃ p =>
      BallResult (strm 136 M) tau.val p.1 p.2 ⦄ := by
  unfold sample.sample_in_ball_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × sample.BallStream × Std.Usize) => 256 - p.2.2.val)
    (fun p => 256 - tau.val ≤ p.2.2.val ∧ p.2.2.val ≤ 256 ∧ ∃ k cf,
      ballRun (strm 136 M) tau.val (p.2.2.val + tau.val - 256) = some (k, cf) ∧
      StreamAt M k p.2.1 ∧ ∀ x < 256, (p.1.val[x]!).val = cf x)
  · rintro ⟨c, stream, i⟩ ⟨hi, hi2, k, cf, hrun, hst, hc⟩
    simp only at hi hi2 hrun hst hc ⊢
    unfold sample.sample_in_ball_loop.body
    have hcl : c.val.length = 256 := c.property
    split
    · rename_i hlt
      have hlt' : i.val < 256 := by simp only [params.N] at hlt; scalar_tac
      step with index_at_most_spec M k stream hst i as ⟨r, st1, hr⟩
      cases r with
      | Err e =>
        simp only at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp only [Bind.bind, bind_ok, WP.spec_ok, BallResult]
        apply ballRun_none _ _ (i.val + tau.val - 256 + 1) _ tau.val (by omega)
        rw [ballRun, hrun, Option.bind_some, ballStep,
          show 256 - tau.val + (i.val + tau.val - 256) = i.val by omega, hr]
      | Ok j =>
        obtain ⟨q, hq, hj, hst1⟩ := hr
        obtain ⟨_, _, hgq⟩ := ballDraw_some _ _ _ _ _ hq
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hjl : j.val < 256 := by omega
        rw [index_usize_eq _ _ (by omega), bind_ok]
        step as ⟨c1, hc1⟩
        step as ⟨i2, hi2'⟩
        have hN : (params.N).val = 256 := by simp [params.N]
        step with UScalar.sub_spec (x := i2) (y := params.N) (by omega) as ⟨i3, hi3⟩
        have hi3m : i3.val < 64 := by omega
        step with UScalar.ShiftRight_spec signs i3 (by simpa using hi3m) as ⟨i4, hi4, _hi4b⟩
        step with UScalar.and_spec i4 1#u64 as ⟨bit, hbit, _hbitb⟩
        simp only [lift, bind_ok]
        have hsg := sign_val signs i3.val i4 hi4 bit hbit
        have hi5 : (core.convert.num.FromI32Bool.from (bit = 1#u64)).val = 0 ∨
            (core.convert.num.FromI32Bool.from (bit = 1#u64)).val = 1 := by
          unfold core.convert.num.FromI32Bool.from; split <;> simp
        step with IScalar.mul_spec (x := 2#i32)
            (y := core.convert.num.FromI32Bool.from (bit = 1#u64)) (by scalar_tac) (by scalar_tac)
          as ⟨i6, hi6⟩
        have hi6r : i6.val = 0 ∨ i6.val = 2 := by omega
        step with IScalar.sub_spec (x := 1#i32) (y := i6) (by scalar_tac) (by scalar_tac)
          as ⟨i7, hi7⟩
        step as ⟨a, ha⟩
        step as ⟨i8, hi8⟩
        refine ⟨by omega, by omega, ⟨q + 1, Function.update (Function.update cf i.val (cf j.val))
          j.val (if sgn (strm 136 M) (i.val + tau.val - 256) then -1 else 1), ?_, hst1, ?_⟩,
          by omega⟩
        · rw [show i8.val + tau.val - 256 = (i.val + tau.val - 256) + 1 by omega, ballRun, hrun,
            Option.bind_some, ballStep,
            show 256 - tau.val + (i.val + tau.val - 256) = i.val by omega,
            hq, hj]
        · intro x hx
          rw [ha, arrN_get_set _ _ _ _ (by simpa using hjl) (by simpa using hx)]
          by_cases e1 : x = j.val
          · rw [ite_eq_left_of_eq_true _ _ (eq_true e1), e1, Function.update_self, hi7, hi6]
            have hm : i3.val = i.val + tau.val - 256 := by omega
            rw [← hs _ (by omega), ← hm]
            by_cases hb : signs.val.testBit i3.val = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
              have : bit = 1#u64 := by rw [hsg]; exact hb
              simp [this, core.convert.num.FromI32Bool.from]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
              have : ¬ bit = 1#u64 := by rw [hsg]; exact hb
              simp [this, core.convert.num.FromI32Bool.from]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false e1), Function.update_of_ne e1, hc1,
              arrN_get_set _ _ _ _ (by simpa using hlt') (by simpa using hx)]
            by_cases e2 : x = i.val
            · rw [ite_eq_left_of_eq_true _ _ (eq_true e2), e2, Function.update_self,
                ← hc j.val hjl]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false e2), Function.update_of_ne e2]
              exact hc x hx
    · rename_i hge
      have h256 : i.val = 256 := by simp only [params.N] at hge; scalar_tac
      rw [WP.spec_ok]
      refine ⟨k, cf, ?_, hc⟩
      rw [← hrun, h256, show 256 + tau.val - 256 = tau.val by omega]
  · exact ⟨hi, hi2, k, cf, hrun, hst, hc⟩

theorem sample_in_ball_spec (c_tilde : Slice Std.U8) (tau : Std.Usize) (h0 : 0 < tau.val)
    (h64 : tau.val ≤ 64) (c : Array Std.I32 256#usize) :
    sample.sample_in_ball c_tilde tau c ⦃ p =>
      BallResult (strm 136 c_tilde.val) tau.val p.1 p.2 ⦄ := by
  obtain ⟨a, a1, q, ha, ha1, hq, hQ⟩ := shake256_start c_tilde
  have hN : (params.N).val = 256 := by simp [params.N]
  unfold sample.sample_in_ball
  rw [keccak_kmac.Sponge.massert_ok _ (by scalar_tac), bind_ok,
    keccak_kmac.Sponge.massert_ok _ (by scalar_tac), bind_ok, ha, bind_ok, ha1, bind_ok, hq,
    bind_ok]
  simp only [ml_dsa_verify.keccak_kmac.fips202.SHAKE256_RATE,
    _root_.keccak_kmac.fips202.SHAKE256_RATE, bind_ok]
  have hst0 : StreamAt c_tilde.val 0
      { reader := q, block := Array.repeat 136#usize 0#u8, blocks := 0#usize, pos := 136#usize } :=
    ⟨hQ, by simp, by simp, by simp, fun _ => rfl, fun h => by simp at h⟩
  step with signs_spec c_tilde.val _ hst0 as ⟨r, st1, hr⟩
  cases r with
  | Err e => exact absurd hr (by simp)
  | Ok v =>
    obtain ⟨hv, hst1⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with UScalar.sub_spec (x := params.N) (y := tau) (by omega) as ⟨i1, hi1⟩
    exact sample_in_ball_loop_spec c_tilde.val tau h64 v hv _ st1 i1 (by omega) (by omega) 8
      (fun _ => 0) (by rw [show i1.val + tau.val - 256 = 0 by omega]; rfl) hst1
      (fun x hx => by
        show ((Array.repeat 256#usize (0#i32 : Std.I32)).val[x]!).val = 0
        rw [Array.repeat_val,
          List.getElem!_replicate _ (show x < (256#usize : Std.Usize).val from hx)]
        rfl)

/-- `sample_in_ball` is FIPS 204 Algorithm 29 (SampleInBall) under the two-block bound: the
same coefficients, or a refusal exactly when SampleInBall needs a third SHAKE256 block. -/
theorem sample_in_ball_correct (P : ParamSet) (c_tilde : Slice Std.U8) (tau : Std.Usize)
    (hτ : P.τ = tau.val) (h0 : 0 < tau.val) (h64 : tau.val ≤ 64) (c : Array Std.I32 256#usize) :
    sample.sample_in_ball c_tilde tau c ⦃ p =>
      match p.1 with
      | .Ok _ => ∃ V : IntPoly,
          (SampleInBallWith Bounds.profile P (bytesOf c_tilde.val)).run = some (.ok V) ∧
          ∀ x < 256, (p.2.val[x]!).val = V[x]!
      | .Err _ => (SampleInBallWith Bounds.profile P (bytesOf c_tilde.val)).run =
          some (.error .reached) ⦄ := by
  apply WP.spec_mono (sample_in_ball_spec c_tilde tau h0 h64 c)
  rintro ⟨res, o⟩ h
  rcases sampleInBall_spec P (bytesOf c_tilde.val) (strm 136 c_tilde.val)
    (shake256_xof c_tilde.val) (by omega) with ⟨hn, hrun⟩ | ⟨k, cf, hk, V, hrun, hV⟩
  · cases res with
    | Ok _ =>
      obtain ⟨k, cf, hk, _⟩ := h
      rw [← hτ] at hk; rw [hk] at hn; simp at hn
    | Err _ => exact hrun
  · cases res with
    | Ok _ =>
      obtain ⟨k', cf', hk', hc⟩ := h
      rw [← hτ, hk] at hk'
      simp only [Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨-, rfl⟩ := hk'
      exact ⟨V, hrun, fun x hx => by rw [hc x hx, hV x hx]⟩
    | Err _ =>
      have := h; simp only [BallResult] at this
      rw [← hτ, hk] at this; simp at this

end MlDsaVerify
