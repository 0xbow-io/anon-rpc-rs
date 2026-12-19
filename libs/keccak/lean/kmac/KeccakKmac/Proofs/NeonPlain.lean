/-
The plain-NEON permutations a CPU without FEAT_SHA3 runs (`simd::neon::plain`): `x4` permutes
states 0 and 1 in lanes 0 and 1 of NEON registers and states 2 and 3 with the portable round, all
in one loop, and `x2` (behind `--cfg keccak_x2="hybrid"`) permutes `a` in lane 0 and `b` with the
portable round. The NEON round rotates with SHL and SRI and does chi with BIC, each defined by its
model of Arm's pseudocode in `lean/arm-a64`. Each lane of each instruction's result is the scalar
operation on that lane of its operands, so both lanes of every register follow the portable
round (`pround_both`), and `x4_hybrid_eq` and `x2_hybrid_eq` prove the permutations equal to the
portable Keccak-f[1600] on every state.
-/
import KeccakKmac.Proofs.NeonX2

open Aeneas Aeneas.Std Result
open ArmA64

namespace keccak_kmac.Neon

/-! ## Rotation and BIC on each lane -/

/-- A rotation as the plain round writes it: SHL by `r`, then SRI by `64 - r`. -/
def rolv (r : Nat) (t : BitVec 128) : BitVec 128 :=
  ArmA64.vsriq_n_u64 (64 - r) (ArmA64.vshlq_n_u64 r t) t

theorem rotl_eq (z : BitVec 64) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    (⟨ROL z r⟩ : U64) = core.num.U64.rotate_left ⟨z⟩
      (U32.ofNat r (Nat.le_trans (Nat.le_of_lt h) (by decide))) := by
  rw [ROL_eq _ r h0 h]
  simp only [core.num.U64.rotate_left, UScalar.rotate_left, UScalar.mk.injEq]
  congr 1

theorem lo_rolv (t : BitVec 128) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    lo (rolv r t) = core.num.U64.rotate_left (lo t)
      (U32.ofNat r (Nat.le_trans (Nat.le_of_lt h) (by decide))) := by
  obtain ⟨t0, t1, rfl⟩ := split t
  rw [rolv, ArmA64.vsriq_n_u64, ArmA64.vshlq_n_u64, SHL_SRI_lanes64 _ _ r h0 h, lo_lanes64,
    lo_lanes64]
  exact rotl_eq t0 r h0 h

theorem hi_rolv (t : BitVec 128) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    hi (rolv r t) = core.num.U64.rotate_left (hi t)
      (U32.ofNat r (Nat.le_trans (Nat.le_of_lt h) (by decide))) := by
  obtain ⟨t0, t1, rfl⟩ := split t
  rw [rolv, ArmA64.vsriq_n_u64, ArmA64.vshlq_n_u64, SHL_SRI_lanes64 _ _ r h0 h, hi_lanes64,
    hi_lanes64]
  exact rotl_eq t1 r h0 h

theorem lo_bic (n m : BitVec 128) : lo (ArmA64.vbicq_u64 n m) = ~~~lo m &&& lo n := by
  obtain ⟨n0, n1, rfl⟩ := split n
  obtain ⟨m0, m1, rfl⟩ := split m
  rw [ArmA64.vbicq_u64, BIC_lanes64, lo_lanes64, lo_lanes64, lo_lanes64,
    UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.bv_not, BitVec.and_comm]

theorem hi_bic (n m : BitVec 128) : hi (ArmA64.vbicq_u64 n m) = ~~~hi m &&& hi n := by
  obtain ⟨n0, n1, rfl⟩ := split n
  obtain ⟨m0, m1, rfl⟩ := split m
  rw [ArmA64.vbicq_u64, BIC_lanes64, hi_lanes64, hi_lanes64, hi_lanes64,
    UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.bv_not, BitVec.and_comm]

theorem u64_xor_assoc (a b c : U64) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.bv_xor, UScalar.bv_xor, UScalar.bv_xor, UScalar.bv_xor,
    BitVec.xor_assoc]

theorem bic_ok (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vbicq_u64 a b = ok (ArmA64.vbicq_u64 a b) := rfl

/-! The shifts at the immediates the plain round passes, each `ok` of its model. -/

theorem shl_1 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 1#i32 a = ok (ArmA64.vshlq_n_u64 1 a) :=
  rfl

theorem sri_1 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 63#i32 (ArmA64.vshlq_n_u64 1 t) t =
      ok (rolv 1 t) :=
  rfl

theorem shl_2 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 2#i32 a = ok (ArmA64.vshlq_n_u64 2 a) :=
  rfl

theorem sri_2 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 62#i32 (ArmA64.vshlq_n_u64 2 t) t =
      ok (rolv 2 t) :=
  rfl

theorem shl_3 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 3#i32 a = ok (ArmA64.vshlq_n_u64 3 a) :=
  rfl

theorem sri_3 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 61#i32 (ArmA64.vshlq_n_u64 3 t) t =
      ok (rolv 3 t) :=
  rfl

theorem shl_6 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 6#i32 a = ok (ArmA64.vshlq_n_u64 6 a) :=
  rfl

theorem sri_6 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 58#i32 (ArmA64.vshlq_n_u64 6 t) t =
      ok (rolv 6 t) :=
  rfl

theorem shl_8 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 8#i32 a = ok (ArmA64.vshlq_n_u64 8 a) :=
  rfl

theorem sri_8 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 56#i32 (ArmA64.vshlq_n_u64 8 t) t =
      ok (rolv 8 t) :=
  rfl

theorem shl_10 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 10#i32 a = ok (ArmA64.vshlq_n_u64 10 a) :=
  rfl

theorem sri_10 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 54#i32 (ArmA64.vshlq_n_u64 10 t) t =
      ok (rolv 10 t) :=
  rfl

theorem shl_14 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 14#i32 a = ok (ArmA64.vshlq_n_u64 14 a) :=
  rfl

theorem sri_14 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 50#i32 (ArmA64.vshlq_n_u64 14 t) t =
      ok (rolv 14 t) :=
  rfl

theorem shl_15 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 15#i32 a = ok (ArmA64.vshlq_n_u64 15 a) :=
  rfl

theorem sri_15 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 49#i32 (ArmA64.vshlq_n_u64 15 t) t =
      ok (rolv 15 t) :=
  rfl

theorem shl_18 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 18#i32 a = ok (ArmA64.vshlq_n_u64 18 a) :=
  rfl

theorem sri_18 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 46#i32 (ArmA64.vshlq_n_u64 18 t) t =
      ok (rolv 18 t) :=
  rfl

theorem shl_20 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 20#i32 a = ok (ArmA64.vshlq_n_u64 20 a) :=
  rfl

theorem sri_20 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 44#i32 (ArmA64.vshlq_n_u64 20 t) t =
      ok (rolv 20 t) :=
  rfl

theorem shl_21 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 21#i32 a = ok (ArmA64.vshlq_n_u64 21 a) :=
  rfl

theorem sri_21 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 43#i32 (ArmA64.vshlq_n_u64 21 t) t =
      ok (rolv 21 t) :=
  rfl

theorem shl_25 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 25#i32 a = ok (ArmA64.vshlq_n_u64 25 a) :=
  rfl

theorem sri_25 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 39#i32 (ArmA64.vshlq_n_u64 25 t) t =
      ok (rolv 25 t) :=
  rfl

theorem shl_27 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 27#i32 a = ok (ArmA64.vshlq_n_u64 27 a) :=
  rfl

theorem sri_27 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 37#i32 (ArmA64.vshlq_n_u64 27 t) t =
      ok (rolv 27 t) :=
  rfl

theorem shl_28 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 28#i32 a = ok (ArmA64.vshlq_n_u64 28 a) :=
  rfl

theorem sri_28 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 36#i32 (ArmA64.vshlq_n_u64 28 t) t =
      ok (rolv 28 t) :=
  rfl

theorem shl_36 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 36#i32 a = ok (ArmA64.vshlq_n_u64 36 a) :=
  rfl

theorem sri_36 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 28#i32 (ArmA64.vshlq_n_u64 36 t) t =
      ok (rolv 36 t) :=
  rfl

theorem shl_39 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 39#i32 a = ok (ArmA64.vshlq_n_u64 39 a) :=
  rfl

theorem sri_39 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 25#i32 (ArmA64.vshlq_n_u64 39 t) t =
      ok (rolv 39 t) :=
  rfl

theorem shl_41 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 41#i32 a = ok (ArmA64.vshlq_n_u64 41 a) :=
  rfl

theorem sri_41 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 23#i32 (ArmA64.vshlq_n_u64 41 t) t =
      ok (rolv 41 t) :=
  rfl

theorem shl_43 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 43#i32 a = ok (ArmA64.vshlq_n_u64 43 a) :=
  rfl

theorem sri_43 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 21#i32 (ArmA64.vshlq_n_u64 43 t) t =
      ok (rolv 43 t) :=
  rfl

theorem shl_44 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 44#i32 a = ok (ArmA64.vshlq_n_u64 44 a) :=
  rfl

theorem sri_44 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 20#i32 (ArmA64.vshlq_n_u64 44 t) t =
      ok (rolv 44 t) :=
  rfl

theorem shl_45 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 45#i32 a = ok (ArmA64.vshlq_n_u64 45 a) :=
  rfl

theorem sri_45 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 19#i32 (ArmA64.vshlq_n_u64 45 t) t =
      ok (rolv 45 t) :=
  rfl

theorem shl_55 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 55#i32 a = ok (ArmA64.vshlq_n_u64 55 a) :=
  rfl

theorem sri_55 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 9#i32 (ArmA64.vshlq_n_u64 55 t) t =
      ok (rolv 55 t) :=
  rfl

theorem shl_56 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 56#i32 a = ok (ArmA64.vshlq_n_u64 56 a) :=
  rfl

theorem sri_56 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 8#i32 (ArmA64.vshlq_n_u64 56 t) t =
      ok (rolv 56 t) :=
  rfl

theorem shl_61 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 61#i32 a = ok (ArmA64.vshlq_n_u64 61 a) :=
  rfl

theorem sri_61 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 3#i32 (ArmA64.vshlq_n_u64 61 t) t =
      ok (rolv 61 t) :=
  rfl

theorem shl_62 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 62#i32 a = ok (ArmA64.vshlq_n_u64 62 a) :=
  rfl

theorem sri_62 (t : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u64 2#i32 (ArmA64.vshlq_n_u64 62 t) t =
      ok (rolv 62 t) :=
  rfl

theorem pchi_loop_step (s b : Array (BitVec 128) 25#usize) (row : Usize) :
    simd.neon.plain.chi_iota_loop s b row =
      (simd.neon.plain.chi_iota_loop.body b s row >>= fun r =>
        match r with
        | ControlFlow.cont (s', row') => simd.neon.plain.chi_iota_loop s' b row'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.plain.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', row'⟩ | x <;> rfl


set_option maxRecDepth 8000 in
theorem ptheta_rho_pi_lo_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.plain.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
        ok (lo25 b) := by
  unfold simd.neon.plain.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok,
    shl_1, shl_2, shl_3, shl_6, shl_8, shl_10, shl_14, shl_15, shl_18, shl_20, shl_21, shl_25, shl_27, shl_28, shl_36, shl_39, shl_41, shl_43, shl_44, shl_45, shl_55, shl_56, shl_61, shl_62,
    sri_1, sri_2, sri_3, sri_6, sri_8, sri_10, sri_14, sri_15, sri_18, sri_20, sri_21, sri_25, sri_27, sri_28, sri_36, sri_39, sri_41, sri_43, sri_44, sri_45, sri_55, sri_56, sri_61, sri_62,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_make, List.map_cons, List.map_nil, lo_eor, lo_rolv,
    lo_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, u64_xor_assoc]

theorem pchi_iota_lo_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.plain.chi_iota s b rc = ok t ∧
      permutation.chi_iota (lo25 s) (lo25 b) rc = ok (lo25 t) := by
  unfold simd.neon.plain.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, pchi_loop_step]
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.plain.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bic_ok, eor_ok]
  simp only [bind_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_set, lo_eor, lo_dup, lo_bic, lo_getElem]

theorem pround_lo_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.plain.round s rc = ok t ∧ permutation.round (lo25 s) rc = ok (lo25 t) := by
  obtain ⟨b, hb, hb'⟩ := ptheta_rho_pi_lo_ok s
  obtain ⟨t, ht, ht'⟩ := pchi_iota_lo_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.plain.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
      ok (lo25 b) from hb']
    simpa only [bind_ok] using ht'


set_option maxRecDepth 8000 in
theorem ptheta_rho_pi_hi_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.plain.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
        ok (hi25 b) := by
  unfold simd.neon.plain.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok,
    shl_1, shl_2, shl_3, shl_6, shl_8, shl_10, shl_14, shl_15, shl_18, shl_20, shl_21, shl_25, shl_27, shl_28, shl_36, shl_39, shl_41, shl_43, shl_44, shl_45, shl_55, shl_56, shl_61, shl_62,
    sri_1, sri_2, sri_3, sri_6, sri_8, sri_10, sri_14, sri_15, sri_18, sri_20, sri_21, sri_25, sri_27, sri_28, sri_36, sri_39, sri_41, sri_43, sri_44, sri_45, sri_55, sri_56, sri_61, sri_62,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_make, List.map_cons, List.map_nil, hi_eor, hi_rolv,
    hi_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, u64_xor_assoc]

theorem pchi_iota_hi_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.plain.chi_iota s b rc = ok t ∧
      permutation.chi_iota (hi25 s) (hi25 b) rc = ok (hi25 t) := by
  unfold simd.neon.plain.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, pchi_loop_step]
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.plain.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bic_ok, eor_ok]
  simp only [bind_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_set, hi_eor, hi_dup, hi_bic, hi_getElem]

theorem pround_hi_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.plain.round s rc = ok t ∧ permutation.round (hi25 s) rc = ok (hi25 t) := by
  obtain ⟨b, hb, hb'⟩ := ptheta_rho_pi_hi_ok s
  obtain ⟨t, ht, ht'⟩ := pchi_iota_hi_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.plain.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
      ok (hi25 b) from hb']
    simpa only [bind_ok] using ht'


/-- Both lanes of every register follow the portable round. -/
theorem pround_both (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.plain.round s rc = ok t ∧ permutation.round (lo25 s) rc = ok (lo25 t) ∧
      permutation.round (hi25 s) rc = ok (hi25 t) := by
  obtain ⟨t, ht, ht'⟩ := pround_lo_ok s rc
  obtain ⟨u, hu, hu'⟩ := pround_hi_ok s rc
  rw [ht] at hu
  obtain rfl : t = u := by simpa only [ok.injEq] using hu
  exact ⟨t, ht, ht', hu'⟩

theorem round_exists (s : Array U64 25#usize) (i : Nat) (hi : i < 24) :
    ∃ t, permutation.round s permutation.RC.val[i]! = ok t :=
  ⟨_, Spec.round_spec s i hi⟩

/-! ## The hybrid two-state permutation -/

theorem px2_step (b : Array U64 25#usize) (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.plain.x2_loop b s index =
      (simd.neon.plain.x2_loop.body b s index >>= fun r =>
        match r with
        | ControlFlow.cont (b', s', index') => simd.neon.plain.x2_loop b' s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.plain.x2_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨b', s', index'⟩ | x <;> rfl

theorem px2_loop_inv (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (b : Array U64 25#usize)
      (s : Array (BitVec 128) 25#usize), i + n = 24 →
      ∃ b' s', simd.neon.plain.x2_loop b s (UScalar.ofNat (ty := .Usize) i hi') = ok (b', s') ∧
        rounds (lo25 s) i n = ok (lo25 s') ∧ rounds b i n = ok b' := by
  induction n with
  | zero =>
    intro i hi' b s h
    rw [px2_step]
    simp only [simd.neon.plain.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt,
      show ¬ i < 24 by omega, ite_false, bind_tc_eq, bind_ok]
    exact ⟨b, s, rfl, rfl, rfl⟩
  | succ n ih =>
    intro i hi' b s h
    have hlt : i < 24 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (24#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    obtain ⟨t, ht, htl, _⟩ := pround_both s permutation.RC.val[i]!
    obtain ⟨b1, hb1⟩ := round_exists b i hlt
    obtain ⟨b', s', e, h1, h2⟩ := ih (i + 1) hadd b1 t (by omega)
    refine ⟨b', s', ?_, ?_, ?_⟩
    · rw [px2_step]
      simp only [simd.neon.plain.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, hlt,
        ite_true, index_ok _ _ hidx, usize_val, bind_tc_eq, bind_ok, ht, scalar.round, hb1,
        usize_add i 1 hadd, e]
    · simp only [rounds, htl, bind_ok, h1]
    · simp only [rounds, hb1, bind_ok, h2]

/-- The hybrid two-state permutation is the portable Keccak-f[1600] on each state. -/
theorem x2_hybrid_eq (a b : Array U64 25#usize) :
    simd.neon.keccak_f1600_x2_hybrid a b = (do
      let a' ← permutation.keccak_f1600_portable a
      let b' ← permutation.keccak_f1600_portable b
      ok (a', b')) := by
  unfold simd.neon.keccak_f1600_x2_hybrid
  unfold simd.neon.plain.x2
  obtain ⟨S, hS, hlo, _⟩ := load_ok a (Array.repeat 25#usize 0#u64)
  obtain ⟨b', s', e, h1, h2⟩ := px2_loop_inv 24 0 (by rw [cMax_usize]; omega) b S rfl
  simp only [hS, bind_ok, e, Std.uncurry_apply_pair, store_ok]
  rw [portable_eq, portable_eq, ← hlo, h1, bind_ok, h2, bind_ok]

/-! ## The hybrid four-state permutation -/

theorem px4_step (X : States) (v : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.plain.x4_loop X v index =
      (simd.neon.plain.x4_loop.body X v index >>= fun r =>
        match r with
        | ControlFlow.cont (X', v', index') => simd.neon.plain.x4_loop X' v' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.plain.x4_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨X', v', index'⟩ | x <;> rfl

theorem px4_loop_inv (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (X : States) (v : Array (BitVec 128) 25#usize),
      i + n = 24 →
      ∃ X' v', simd.neon.plain.x4_loop X v (UScalar.ofNat (ty := .Usize) i hi') = ok (X', v') ∧
        rounds (lo25 v) i n = ok (lo25 v') ∧ rounds (hi25 v) i n = ok (hi25 v') ∧
        rounds X.val[2]! i n = ok X'.val[2]! ∧ rounds X.val[3]! i n = ok X'.val[3]! := by
  induction n with
  | zero =>
    intro i hi' X v h
    rw [px4_step]
    simp only [simd.neon.plain.x4_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt,
      show ¬ i < 24 by omega, ite_false, bind_tc_eq, bind_ok]
    exact ⟨X, v, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro i hi' X v h
    have hlt : i < 24 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (24#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    obtain ⟨t, ht, htl, hth⟩ := pround_both v permutation.RC.val[i]!
    obtain ⟨a1, ha1⟩ := round_exists X.val[2]! i hlt
    obtain ⟨a3, ha3⟩ := round_exists X.val[3]! i hlt
    have e3 : (X.set 2#usize a1).val[3]! = X.val[3]! := by
      rw [get_set4 _ _ _ _ (by decide), if_neg (by decide)]
    have e22 : ((X.set 2#usize a1).set 3#usize a3).val[2]! = a1 := by
      rw [get_set4 _ _ _ _ (by decide), if_neg (by decide), get_set4 _ _ _ _ (by decide),
        if_pos (by decide)]
    have e33 : ((X.set 2#usize a1).set 3#usize a3).val[3]! = a3 := by
      rw [get_set4 _ _ _ _ (by decide), if_pos (by decide)]
    obtain ⟨X', v', e, h1, h2, h3, h4⟩ := ih (i + 1) hadd ((X.set 2#usize a1).set 3#usize a3) t
      (by omega)
    rw [e22] at h3
    rw [e33] at h4
    refine ⟨X', v', ?_, ?_, ?_, ?_, ?_⟩
    · rw [px4_step]
      simp (disch := decide) only [simd.neon.plain.x4_loop.body, permutation.KECCAK_F1600_ROUNDS,
        usize_lt, hlt, ite_true, index_ok _ _ hidx, usize_val, bind_tc_eq, bind_ok,
        simd.neon.plain.rounds_x4, ht, Array.index_mut_usize, index_ok, Std.uncurry_apply_pair,
        scalar.round, ha1, e3, ha3, usize_add i 1 hadd, e]
    · simp only [rounds, htl, bind_ok, h1]
    · simp only [rounds, hth, bind_ok, h2]
    · simp only [rounds, ha1, bind_ok, h3]
    · simp only [rounds, ha3, bind_ok, h4]

/-- The hybrid four-state permutation is the portable Keccak-f[1600] on each state. -/
theorem x4_hybrid_eq (X : States) :
    ∃ r, simd.neon.keccak_f1600_x4_hybrid X = ok r ∧
      ∀ k, k < 4 → permutation.keccak_f1600_portable X.val[k]! = ok r.val[k]! := by
  unfold simd.neon.keccak_f1600_x4_hybrid
  unfold simd.neon.plain.x4
  obtain ⟨S, hS, hlo, hhi⟩ := load_ok X.val[0]! X.val[1]!
  obtain ⟨X', v', e, h1, h2, h3, h4⟩ := px4_loop_inv 24 0 (by rw [cMax_usize]; omega) X S rfl
  simp (disch := decide) only [index_ok, usize_val, bind_ok, hS, e, Std.uncurry_apply_pair]
  rw [store_at_ok v' X' 0 (by decide) (by decide) (by decide)]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  rw [portable_eq]
  simp only [get_set4 _ _ _ k hk, usize_val]
  rcases k with _|_|_|_|k
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hlo, h1]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hhi, h2]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    exact h3
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    exact h4
  · omega

end keccak_kmac.Neon

namespace keccak_kmac.Spec

/-- The hybrid two-state permutation is FIPS 202's Keccak-p[1600, 24] on each state. -/
theorem keccak_f1600_x2_hybrid_spec (a b : Array U64 25#usize) :
    simd.neon.keccak_f1600_x2_hybrid a b =
      ok (ofL (Keccak.Lanes.keccakPL 24 (toL a)), ofL (Keccak.Lanes.keccakPL 24 (toL b))) := by
  simp only [Neon.x2_hybrid_eq, portable_spec, bind_ok]

/-- The hybrid four-state permutation is FIPS 202's Keccak-p[1600, 24] on each state. -/
theorem keccak_f1600_x4_hybrid_spec (X : Neon.States) :
    ∃ r, simd.neon.keccak_f1600_x4_hybrid X = ok r ∧
      ∀ k, k < 4 → r.val[k]! = ofL (Keccak.Lanes.keccakPL 24 (toL X.val[k]!)) := by
  obtain ⟨r, hr, hk⟩ := Neon.x4_hybrid_eq X
  refine ⟨r, hr, fun k h => ?_⟩
  have e := hk k h
  rw [portable_spec] at e
  simpa only [ok.injEq] using e.symm

/-- `keccak_f1600_x4` is FIPS 202's Keccak-p[1600, 24] on each of the four states, whether or not
the CPU has `FEAT_SHA3`: with it, two states per register and the SHA-3 instructions; without,
the hybrid permutation. -/
theorem keccak_f1600_x4_spec (X : Neon.States) :
    ∃ r, x4.keccak_f1600_x4 X = ok r ∧
      ∀ k, k < 4 → r.val[k]! = ofL (Keccak.Lanes.keccakPL 24 (toL X.val[k]!)) := by
  unfold x4.keccak_f1600_x4 x4.permute_x4
  simp only [keccak_kmac.wipe.wipe_x4_frames, bind_ok, Std.bind_pure]
  cases hc : cpuHasSha3
  · obtain ⟨r, hr, hk⟩ := keccak_f1600_x4_hybrid_spec X
    exact ⟨r, by simp only [simd.neon.sha3_available, hc, bind_ok, Bool.false_eq_true, ite_false,
      hr], hk⟩
  · obtain ⟨r, hr, hk⟩ := Neon.x4_eq X
    refine ⟨r, ?_, ?_⟩
    · unfold simd.neon.keccak_f1600_x4_sha3
      simp only [simd.neon.sha3_available, hc, bind_ok, ite_true, massert, hr]
    · intro k h
      have e := hk k h
      rw [portable_spec] at e
      simpa only [ok.injEq] using e.symm

end keccak_kmac.Spec

