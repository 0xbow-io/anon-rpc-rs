/-
The WebAssembly backends (`src/simd/wasm.rs`, `src/x2.rs`, `src/x4.rs`, `src/permutation.rs`,
`src/node.rs`), extracted for wasm32 with simd128 (`KeccakKmac.Wasm32`). The simd128
permutation keeps `a` in lane 0 and `b` in lane 1 of 25 vectors and runs the round with XOR, OR,
ANDNOT and 64-bit shifts, whose models (`lean/wasm-simd128`) act on each lane. Each lane of every
vector follows the portable round (`round_ok`), so `keccak_f1600_x2` and `keccak_f1600_x4` are
the portable Keccak-f[1600] on each state (`x2_eq`, `x4_eq`), and `keccak_f1600_x2_spec`,
`keccak_f1600_x4_spec`, `keccak_f1600_spec` and `lanes_0_to_3_eq` state the wasm32 functions
against FIPS 202 and the host's proofs.
-/
import KeccakKmac.Proofs.Avx2
import KeccakKmac.Wasm32.Funs

open Aeneas Aeneas.Std Result
open keccak_kmac.Lanes64

namespace keccak_kmac.wasm32

/-- A vector of two 64-bit lanes. -/
abbrev V := core.core_arch.wasm32.simd128.v128

/-! ## Each intrinsic as a function of its lanes -/

theorem xor_ok (a b : V) : core.core_arch.wasm32.simd128.v128_xor a b = ok (vxor a b) := rfl

theorem or_ok (a b : V) : core.core_arch.wasm32.simd128.v128_or a b = ok (vor a b) := rfl

/-- `v128_andnot(a, b)` is `a AND NOT b`, written as the portable chi's `NOT b AND a`. -/
theorem andnot_ok (a b : V) :
    core.core_arch.wasm32.simd128.v128_andnot a b = ok (vand (vnot b) a) := by
  unfold core.core_arch.wasm32.simd128.v128_andnot
  congr 1
  funext k
  exact u64_and_comm _ _

theorem splat_ok (a : U64) : core.core_arch.wasm32.simd128.u64x2_splat a = ok (vsplat a) := rfl

theorem get0_ok (a : V) : core.core_arch.wasm32.simd128.u64x2_extract_lane 0#usize a = ok (a 0) := by
  unfold core.core_arch.wasm32.simd128.u64x2_extract_lane
  rfl

theorem get1_ok (a : V) : core.core_arch.wasm32.simd128.u64x2_extract_lane 1#usize a = ok (a 1) := by
  unfold core.core_arch.wasm32.simd128.u64x2_extract_lane
  rfl

theorem rc_eq : permutation.RC = keccak_kmac.permutation.RC := by
  unfold permutation.RC keccak_kmac.permutation.RC
  rfl

theorem lanes_eq : permutation.LANES = 25#usize := by
  unfold permutation.LANES
  rfl

theorem rounds_eq : permutation.KECCAK_F1600_ROUNDS = 24#usize := by
  unfold permutation.KECCAK_F1600_ROUNDS
  rfl

/-! The shifts at the amounts the round passes. -/

theorem shl_1 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 1#u32 = ok (vshl 1 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_1 : (64#u32 - 1#u32 : Result U32) = ok 63#u32 := by
  rfl

theorem shr_63 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 63#u32 = ok (vshr 63 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_2 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 2#u32 = ok (vshl 2 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_2 : (64#u32 - 2#u32 : Result U32) = ok 62#u32 := by
  rfl

theorem shr_62 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 62#u32 = ok (vshr 62 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_3 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 3#u32 = ok (vshl 3 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_3 : (64#u32 - 3#u32 : Result U32) = ok 61#u32 := by
  rfl

theorem shr_61 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 61#u32 = ok (vshr 61 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_6 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 6#u32 = ok (vshl 6 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_6 : (64#u32 - 6#u32 : Result U32) = ok 58#u32 := by
  rfl

theorem shr_58 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 58#u32 = ok (vshr 58 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_8 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 8#u32 = ok (vshl 8 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_8 : (64#u32 - 8#u32 : Result U32) = ok 56#u32 := by
  rfl

theorem shr_56 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 56#u32 = ok (vshr 56 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_10 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 10#u32 = ok (vshl 10 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_10 : (64#u32 - 10#u32 : Result U32) = ok 54#u32 := by
  rfl

theorem shr_54 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 54#u32 = ok (vshr 54 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_14 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 14#u32 = ok (vshl 14 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_14 : (64#u32 - 14#u32 : Result U32) = ok 50#u32 := by
  rfl

theorem shr_50 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 50#u32 = ok (vshr 50 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_15 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 15#u32 = ok (vshl 15 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_15 : (64#u32 - 15#u32 : Result U32) = ok 49#u32 := by
  rfl

theorem shr_49 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 49#u32 = ok (vshr 49 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_18 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 18#u32 = ok (vshl 18 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_18 : (64#u32 - 18#u32 : Result U32) = ok 46#u32 := by
  rfl

theorem shr_46 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 46#u32 = ok (vshr 46 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_20 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 20#u32 = ok (vshl 20 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_20 : (64#u32 - 20#u32 : Result U32) = ok 44#u32 := by
  rfl

theorem shr_44 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 44#u32 = ok (vshr 44 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_21 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 21#u32 = ok (vshl 21 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_21 : (64#u32 - 21#u32 : Result U32) = ok 43#u32 := by
  rfl

theorem shr_43 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 43#u32 = ok (vshr 43 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_25 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 25#u32 = ok (vshl 25 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_25 : (64#u32 - 25#u32 : Result U32) = ok 39#u32 := by
  rfl

theorem shr_39 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 39#u32 = ok (vshr 39 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_27 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 27#u32 = ok (vshl 27 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_27 : (64#u32 - 27#u32 : Result U32) = ok 37#u32 := by
  rfl

theorem shr_37 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 37#u32 = ok (vshr 37 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_28 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 28#u32 = ok (vshl 28 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_28 : (64#u32 - 28#u32 : Result U32) = ok 36#u32 := by
  rfl

theorem shr_36 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 36#u32 = ok (vshr 36 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_36 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 36#u32 = ok (vshl 36 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_36 : (64#u32 - 36#u32 : Result U32) = ok 28#u32 := by
  rfl

theorem shr_28 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 28#u32 = ok (vshr 28 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_39 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 39#u32 = ok (vshl 39 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_39 : (64#u32 - 39#u32 : Result U32) = ok 25#u32 := by
  rfl

theorem shr_25 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 25#u32 = ok (vshr 25 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_41 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 41#u32 = ok (vshl 41 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_41 : (64#u32 - 41#u32 : Result U32) = ok 23#u32 := by
  rfl

theorem shr_23 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 23#u32 = ok (vshr 23 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_43 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 43#u32 = ok (vshl 43 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_43 : (64#u32 - 43#u32 : Result U32) = ok 21#u32 := by
  rfl

theorem shr_21 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 21#u32 = ok (vshr 21 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_44 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 44#u32 = ok (vshl 44 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_44 : (64#u32 - 44#u32 : Result U32) = ok 20#u32 := by
  rfl

theorem shr_20 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 20#u32 = ok (vshr 20 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_45 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 45#u32 = ok (vshl 45 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_45 : (64#u32 - 45#u32 : Result U32) = ok 19#u32 := by
  rfl

theorem shr_19 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 19#u32 = ok (vshr 19 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_55 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 55#u32 = ok (vshl 55 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_55 : (64#u32 - 55#u32 : Result U32) = ok 9#u32 := by
  rfl

theorem shr_9 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 9#u32 = ok (vshr 9 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_56 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 56#u32 = ok (vshl 56 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_56 : (64#u32 - 56#u32 : Result U32) = ok 8#u32 := by
  rfl

theorem shr_8 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 8#u32 = ok (vshr 8 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_61 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 61#u32 = ok (vshl 61 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_61 : (64#u32 - 61#u32 : Result U32) = ok 3#u32 := by
  rfl

theorem shr_3 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 3#u32 = ok (vshr 3 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

theorem shl_62 (a : V) : core.core_arch.wasm32.simd128.i64x2_shl a 62#u32 = ok (vshl 62 a) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shl
  rfl

theorem sub_62 : (64#u32 - 62#u32 : Result U32) = ok 2#u32 := by
  rfl

theorem shr_2 (a : V) : core.core_arch.wasm32.simd128.u64x2_shr a 2#u32 = ok (vshr 2 a) := by
  unfold core.core_arch.wasm32.simd128.u64x2_shr
  rfl

/-! ## The round on lane `k` -/

set_option maxRecDepth 8000 in
theorem theta_rho_pi_ok (k : Fin 2) (s : Array V 25#usize) :
    ∃ b, simd.wasm.theta_rho_pi s = ok b ∧
      (do let d ← keccak_kmac.permutation.theta_effect (ln25 k s); keccak_kmac.permutation.rho_pi (ln25 k s) d) =
        ok (ln25 k b) := by
  unfold simd.wasm.theta_rho_pi keccak_kmac.permutation.theta_effect keccak_kmac.permutation.rho_pi
  rw [sub_1, sub_2, sub_3, sub_6, sub_8, sub_10, sub_14, sub_15, sub_18, sub_20, sub_21, sub_25, sub_27, sub_28, sub_36, sub_39, sub_41, sub_43, sub_44, sub_45, sub_55, sub_56, sub_61, sub_62]
  simp (config := { maxSteps := 4000000 }) (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, xor_ok, or_ok,
    shl_1, shl_2, shl_3, shl_6, shl_8, shl_10, shl_14, shl_15, shl_18, shl_20, shl_21, shl_25, shl_27, shl_28, shl_36, shl_39, shl_41, shl_43, shl_44, shl_45, shl_55, shl_56, shl_61, shl_62,
    shr_63, shr_62, shr_61, shr_58, shr_56, shr_54, shr_50, shr_49, shr_46, shr_44, shr_43, shr_39, shr_37, shr_36, shr_28, shr_25, shr_23, shr_21, shr_20, shr_19, shr_9, shr_8, shr_3, shr_2,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [ln25_make, List.map_cons, List.map_nil, vxor_k, vor_k, vshl_k,
    vshr_k,
    rol_1, rol_2, rol_3, rol_6, rol_8, rol_10, rol_14, rol_15, rol_18, rol_20, rol_21, rol_25, rol_27, rol_28, rol_36, rol_39, rol_41, rol_43, rol_44, rol_45, rol_55, rol_56, rol_61, rol_62,
    ln_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
    Neon.u64_xor_assoc]

theorem chi_loop_step' (s b : Array V 25#usize) (row : Usize) :
    simd.wasm.chi_iota_loop s b row =
      (simd.wasm.chi_iota_loop.body b s row >>= fun r =>
        match r with
        | ControlFlow.cont (s', row') => simd.wasm.chi_iota_loop s' b row'
        | ControlFlow.done x => ok x) := by
  unfold simd.wasm.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', row'⟩ | x <;> rfl

theorem chi_iota_ok (k : Fin 2) (s b : Array V 25#usize) (rc : U64) :
    ∃ t, simd.wasm.chi_iota s b rc = ok t ∧
      keccak_kmac.permutation.chi_iota (ln25 k s) (ln25 k b) rc = ok (ln25 k t) := by
  unfold simd.wasm.chi_iota keccak_kmac.permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [keccak_kmac.permutation.chi_iota_loop.body,
      simd.wasm.chi_iota_loop.body, keccak_kmac.permutation.LANES, index_ok, update_ok,
      usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok,
      Nat.reduceAdd, bind_tc_ok, andnot_ok, xor_ok]
  simp only [bind_ok, splat_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [ln25_set, ln_getElem, vxor_k, vand_k, vnot_k, vsplat_k]

theorem round_ok (k : Fin 2) (s : Array V 25#usize) (rc : U64) :
    ∃ t, simd.wasm.round s rc = ok t ∧ keccak_kmac.permutation.round (ln25 k s) rc = ok (ln25 k t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_ok k s
  obtain ⟨t, ht, ht'⟩ := chi_iota_ok k s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.wasm.round, hb, bind_ok, ht]
  · simp only [keccak_kmac.permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← keccak_kmac.permutation.theta_effect (ln25 k s); keccak_kmac.permutation.rho_pi (ln25 k s) d) =
      ok (ln25 k b) from hb']
    simpa only [bind_ok] using ht'

/-! ## The rounds loop -/

theorem rounds_step (s : Array V 25#usize) (index : Usize) :
    simd.wasm.rounds_loop s index =
      (simd.wasm.rounds_loop.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.wasm.rounds_loop s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.wasm.rounds_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem rounds_loop_eq (n : Nat) : ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize)
    (s : Array V 25#usize), i + n = 24 →
    simd.wasm.rounds_loop s (UScalar.ofNat (ty := .Usize) i hi) =
      vrounds simd.wasm.round s i n := by
  induction n with
  | zero =>
    intro i hi s h
    rw [rounds_step]
    simp only [simd.wasm.rounds_loop.body, rounds_eq, usize_lt,
      show ¬ i < 24 by omega, ite_false, bind_tc_eq, bind_ok, vrounds]
  | succ n ih =>
    intro i hi s h
    have hlt : i < 24 := by omega
    have hrc : (UScalar.ofNat (ty := .Usize) i hi).val < (24#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [rounds_step]
    simp only [simd.wasm.rounds_loop.body, rounds_eq, usize_lt, hlt, ite_true, rc_eq,
      index_ok _ _ hrc, usize_val, usize_add i 1 hadd, bind_tc_eq, bind_ok, Std.bind_assoc,
      vrounds]
    congr 1
    funext t
    exact ih (i + 1) hadd t (by omega)

theorem rounds_eq' (s : Array V 25#usize) :
    simd.wasm.rounds s = vrounds simd.wasm.round s 0 24 :=
  rounds_loop_eq 24 0 (by rw [cMax_usize]; omega) s rfl

/-! ## Loading and storing two states -/

theorem pair_ok (a b : U64) :
    core.core_arch.wasm32.simd128.u64x2 a b = ok (fun k => match k with
      | 0 => a
      | 1 => b) := by
  unfold core.core_arch.wasm32.simd128.u64x2
  congr 1
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

theorem load_step (a b : Array U64 25#usize) (s : Array V 25#usize) (i : Usize) :
    simd.wasm.load_loop a b s i =
      (simd.wasm.load_loop.body a b s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.wasm.load_loop a b s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.wasm.load_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

theorem load_inv (a b : Array U64 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (s : Array V 25#usize), i + n = 25 →
      (∀ j, j < i → s.val[j]! 0 = a.val[j]! ∧ s.val[j]! 1 = b.val[j]!) →
      ∃ S, simd.wasm.load_loop a b s (UScalar.ofNat (ty := .Usize) i hi') = ok S ∧
        ln25 0 S = a ∧ ln25 1 S = b := by
  induction n with
  | zero =>
    intro i hi' s h hs
    rw [load_step]
    simp only [simd.wasm.load_loop.body, lanes_eq, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok, ok.injEq, exists_eq_left']
    refine ⟨Neon.arr25_ext _ _ fun j hj => ?_, Neon.arr25_ext _ _ fun j hj => ?_⟩
    · rw [← ln_getElem _ s j hj]; exact (hs j (by omega)).1
    · rw [← ln_getElem _ s j hj]; exact (hs j (by omega)).2
  | succ n ih =>
    intro i hi' s h hs
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [load_step]
    simp only [simd.wasm.load_loop.body, lanes_eq, usize_lt, hlt, ite_true, index_ok _ _ hidx,
      update_ok _ _ _ hidx, usize_val, usize_add i 1 hadd, pair_ok, bind_tc_eq, bind_ok]
    apply ih (i + 1) hadd _ (by omega)
    intro j hj
    have hl : s.val.length = 25 := s.property
    rw [Array.set_val_eq, usize_val]
    by_cases e : j = i
    · subst e
      rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_self]
      exact ⟨rfl, rfl⟩
    · rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_ne (Ne.symm e),
        ← getElem!_pos s.val j (by omega)]
      exact hs j (by omega)

/-- `load` puts `a` in lane 0 and `b` in lane 1 of the vectors. -/
theorem load_ok (a b : Array U64 25#usize) :
    ∃ S, simd.wasm.load a b = ok S ∧ ln25 0 S = a ∧ ln25 1 S = b := by
  unfold simd.wasm.load
  rw [splat_ok, bind_ok]
  exact load_inv a b 25 0 (by rw [cMax_usize]; omega) _ rfl (fun _ h => absurd h (by omega))

theorem store_step (s : Array V 25#usize) (a b : Array U64 25#usize) (i : Usize) :
    simd.wasm.store_loop s a b i =
      (simd.wasm.store_loop.body s a b i >>= fun r =>
        match r with
        | ControlFlow.cont (a', b', i') => simd.wasm.store_loop s a' b' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.wasm.store_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨a', b', i'⟩ | x <;> rfl

theorem store_inv (s : Array V 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (a b : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → a.val[j]! = (ln25 0 s).val[j]! ∧ b.val[j]! = (ln25 1 s).val[j]!) →
      simd.wasm.store_loop s a b (UScalar.ofNat (ty := .Usize) i hi') =
        ok (ln25 0 s, ln25 1 s) := by
  induction n with
  | zero =>
    intro i hi' a b h hab
    rw [store_step]
    simp only [simd.wasm.store_loop.body, lanes_eq, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok]
    rw [Neon.arr25_ext a (ln25 0 s) (fun j hj => (hab j (by omega)).1),
      Neon.arr25_ext b (ln25 1 s) (fun j hj => (hab j (by omega)).2)]
  | succ n ih =>
    intro i hi' a b h hab
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [store_step]
    simp only [simd.wasm.store_loop.body, lanes_eq, usize_lt, hlt, ite_true,
      index_ok _ _ hidx, update_ok _ _ _ hidx, usize_val, usize_add i 1 hadd, bind_tc_eq,
      bind_ok, get0_ok, get1_ok]
    apply ih (i + 1) hadd _ _ (by omega)
    intro j hj
    have hla : a.val.length = 25 := a.property
    have hlb : b.val.length = 25 := b.property
    rw [Array.set_val_eq, Array.set_val_eq, usize_val, ln_getElem _ _ _ hlt,
      ln_getElem _ _ _ hlt]
    by_cases e : j = i
    · subst e
      refine ⟨?_, ?_⟩
      · rw [getElem!_pos _ j (by simp [hla]; omega), List.getElem_set_self]
      · rw [getElem!_pos _ j (by simp [hlb]; omega), List.getElem_set_self]
    · refine ⟨?_, ?_⟩
      · rw [getElem!_pos _ j (by simp [hla]; omega), List.getElem_set_ne (Ne.symm e),
          ← getElem!_pos a.val j (by omega)]
        exact (hab j (by omega)).1
      · rw [getElem!_pos _ j (by simp [hlb]; omega), List.getElem_set_ne (Ne.symm e),
          ← getElem!_pos b.val j (by omega)]
        exact (hab j (by omega)).2

/-- `store` writes lane 0 of the vectors to `a` and lane 1 to `b`. -/
theorem store_ok (s : Array V 25#usize) (a b : Array U64 25#usize) :
    simd.wasm.store s a b = ok (ln25 0 s, ln25 1 s) :=
  store_inv s 25 0 (by rw [cMax_usize]; omega) a b rfl (fun _ h => absurd h (by omega))

/-- Both lanes of every vector follow the portable rounds. -/
theorem rounds_both (s : Array V 25#usize) :
    ∃ t, simd.wasm.rounds s = ok t ∧ rounds (ln25 0 s) 0 24 = ok (ln25 0 t) ∧
      rounds (ln25 1 s) 0 24 = ok (ln25 1 t) := by
  obtain ⟨t, ht, hk⟩ := vrounds_all simd.wasm.round (fun k s rc => round_ok k s rc) 24 0 s
    (by decide)
  exact ⟨t, by rw [rounds_eq', ht], hk 0, hk 1⟩

/-- The two-state simd128 permutation is the portable Keccak-f[1600] on each state. -/
theorem x2_eq (a b : Array U64 25#usize) :
    simd.wasm.keccak_f1600_x2 a b = (do
      let a' ← keccak_kmac.permutation.keccak_f1600_portable a
      let b' ← keccak_kmac.permutation.keccak_f1600_portable b
      ok (a', b')) := by
  unfold simd.wasm.keccak_f1600_x2
  obtain ⟨S, hS, hlo, hhi⟩ := load_ok a b
  obtain ⟨t, ht, hl, hh⟩ := rounds_both S
  simp only [hS, bind_ok, ht, store_ok]
  rw [portable_eq, portable_eq, ← hlo, ← hhi, hl, bind_ok, hh, bind_ok]

theorem store_at_step (s : Array V 25#usize) (X : Neon.States) (first i : Usize) :
    simd.wasm.store_at_loop s X first i =
      (simd.wasm.store_at_loop.body s first X i >>= fun r =>
        match r with
        | ControlFlow.cont (X', i') => simd.wasm.store_at_loop s X' first i'
        | ControlFlow.done x => ok x) := by
  unfold simd.wasm.store_at_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨X', i'⟩ | x <;> rfl

theorem store_at_inv (s : Array V 25#usize) (S0 : Neon.States) (f : Nat)
    (hfm : f ≤ UScalar.cMax .Usize) (hf1 : f + 1 ≤ UScalar.cMax .Usize) (hf : f + 1 < 4)
    (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (A B : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → A.val[j]! = (ln25 0 s).val[j]! ∧ B.val[j]! = (ln25 1 s).val[j]!) →
      simd.wasm.store_at_loop s ((S0.set (UScalar.ofNat (ty := .Usize) f hfm) A).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) B) (UScalar.ofNat (ty := .Usize) f hfm)
        (UScalar.ofNat (ty := .Usize) i hi') =
      ok ((S0.set (UScalar.ofNat (ty := .Usize) f hfm) (ln25 0 s)).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) (ln25 1 s)) := by
  induction n with
  | zero =>
    intro i hi' A B h hab
    rw [store_at_step]
    simp only [simd.wasm.store_at_loop.body, lanes_eq, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok]
    rw [Neon.arr25_ext A (ln25 0 s) (fun j hj => (hab j (by omega)).1),
      Neon.arr25_ext B (ln25 1 s) (fun j hj => (hab j (by omega)).2)]
  | succ n ih =>
    intro i hi' A B h hab
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hf0 : (UScalar.ofNat (ty := .Usize) f hfm).val < (4#usize : Usize).val := by
      rw [usize_val]; show f < 4; omega
    have hf1' : (UScalar.ofNat (ty := .Usize) (f + 1) hf1).val < (4#usize : Usize).val := by
      rw [usize_val]; show f + 1 < 4; omega
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    have hne : (UScalar.ofNat (ty := .Usize) f hfm).val ≠
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1).val := by rw [usize_val, usize_val]; omega
    rw [store_at_step]
    simp only [simd.wasm.store_at_loop.body, lanes_eq, usize_lt, hlt, ite_true,
      index_ok _ _ hidx, index_ok _ _ hf0, usize_add i 1 hadd, usize_add f 1 hf1,
      bind_tc_eq, bind_ok, get0_ok, get1_ok, Array.index_mut_usize, Std.uncurry_apply_pair,
      Neon.get4_first _ _ _ _ _ hne hf0, update_ok _ _ _ hidx, index_ok _ _ hf1',
      Neon.get4_second _ _ _ _ _ _ hne hf1', Neon.set4_swap _ _ _ hne]
    apply ih (i + 1) hadd _ _ (by omega)
    intro j hj
    have hla : A.val.length = 25 := A.property
    have hlb : B.val.length = 25 := B.property
    rw [Array.set_val_eq, Array.set_val_eq, usize_val, ln_getElem 0 _ _ hlt, ln_getElem 1 _ _ hlt]
    by_cases e : j = i
    · subst e
      refine ⟨?_, ?_⟩
      · rw [getElem!_pos _ j (by simp [hla]; omega), List.getElem_set_self]
      · rw [getElem!_pos _ j (by simp [hlb]; omega), List.getElem_set_self]
    · refine ⟨?_, ?_⟩
      · rw [getElem!_pos _ j (by simp [hla]; omega), List.getElem_set_ne (Ne.symm e),
          ← getElem!_pos A.val j (by omega)]
        exact (hab j (by omega)).1
      · rw [getElem!_pos _ j (by simp [hlb]; omega), List.getElem_set_ne (Ne.symm e),
          ← getElem!_pos B.val j (by omega)]
        exact (hab j (by omega)).2

/-- `store_at` writes lane 0 of the vectors to state `first` and lane 1 to `first + 1`. -/
theorem store_at_ok (s : Array V 25#usize) (X : Neon.States) (f : Nat)
    (hfm : f ≤ UScalar.cMax .Usize) (hf1 : f + 1 ≤ UScalar.cMax .Usize) (hf : f + 1 < 4) :
    simd.wasm.store_at s X (UScalar.ofNat (ty := .Usize) f hfm) =
      ok ((X.set (UScalar.ofNat (ty := .Usize) f hfm) (ln25 0 s)).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) (ln25 1 s)) := by
  have e : (X.set (UScalar.ofNat (ty := .Usize) f hfm) X.val[f]!).set
      (UScalar.ofNat (ty := .Usize) (f + 1) hf1) X.val[f + 1]! = X := by
    apply Neon.arr4_ext
    intro k hk
    simp only [Neon.get_set4 _ _ _ k hk, usize_val]
    split_ifs <;> (subst_vars; rfl)
  have h := store_at_inv s X f hfm hf1 hf 25 0 (by rw [cMax_usize]; omega) X.val[f]!
    X.val[f + 1]! rfl (fun _ h => absurd h (by omega))
  rw [e] at h
  exact h

/-- The four-state simd128 permutation is the portable Keccak-f[1600] on each state. -/
theorem x4_eq (X : Neon.States) :
    ∃ r, simd.wasm.keccak_f1600_x4 X = ok r ∧
      ∀ k, k < 4 → keccak_kmac.permutation.keccak_f1600_portable X.val[k]! = ok r.val[k]! := by
  unfold simd.wasm.keccak_f1600_x4
  obtain ⟨S1, hS1, hlo1, hhi1⟩ := load_ok X.val[0]! X.val[1]!
  obtain ⟨t1, ht1, hl1, hh1⟩ := rounds_both S1
  simp (disch := decide) only [index_ok, usize_val, bind_ok, hS1, ht1]
  rw [store_at_ok t1 X 0 (by decide) (by decide) (by decide), bind_ok]
  simp (disch := decide) only [index_ok, usize_val, bind_ok, Neon.get_set4, Nat.reduceAdd,
    Nat.reduceEqDiff, ite_false]
  obtain ⟨S2, hS2, hlo2, hhi2⟩ := load_ok X.val[2]! X.val[3]!
  obtain ⟨t2, ht2, hl2, hh2⟩ := rounds_both S2
  rw [hS2, bind_ok, ht2, bind_ok, store_at_ok t2 _ 2 (by decide) (by decide) (by decide)]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  rw [portable_eq]
  simp only [Neon.get_set4 _ _ _ k hk, usize_val]
  rcases k with _|_|_|_|k
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hlo1, hl1]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hhi1, hh1]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hlo2, hl2]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [← hhi2, hh2]
  · omega

/-! ## The wasm32 functions against FIPS 202 -/

/-- `x2::keccak_f1600_x2` on wasm32 with simd128 is FIPS 202's Keccak-p[1600, 24] on each
state. -/
theorem keccak_f1600_x2_spec (a b : Array U64 25#usize) :
    x2.keccak_f1600_x2 a b = ok (x86.P a, x86.P b) := by
  simp only [x2.keccak_f1600_x2, x2.permute_x2, x2_eq, Spec.portable_spec, wipe.wipe_frames,
    bind_ok, Std.uncurry_apply_pair]

/-- `x4::keccak_f1600_x4` on wasm32 with simd128 is FIPS 202's Keccak-p[1600, 24] on each
state. -/
theorem keccak_f1600_x4_spec (X : Neon.States) :
    ∃ r, x4.keccak_f1600_x4 X = ok r ∧ ∀ k, k < 4 → r.val[k]! = x86.P X.val[k]! := by
  obtain ⟨r, hr, hk⟩ := x4_eq X
  refine ⟨r, by simp only [x4.keccak_f1600_x4, x4.permute_x4, hr, wipe.wipe_x4_frames, bind_ok],
    fun k h => ?_⟩
  have e := hk k h
  rw [Spec.portable_spec] at e
  simpa only [ok.injEq] using e.symm

/-- `permutation::keccak_f1600` on wasm32 is FIPS 202's Keccak-p[1600, 24]. -/
theorem keccak_f1600_spec (s : Array U64 25#usize) :
    permutation.keccak_f1600 s = ok (x86.P s) := by
  simp only [permutation.keccak_f1600, permutation.permute, wipe.wipe_frames, bind_ok]
  rw [show permutation.KECCAK_F1600_ROUNDS = keccak_kmac.permutation.KECCAK_F1600_ROUNDS by
    unfold permutation.KECCAK_F1600_ROUNDS keccak_kmac.permutation.KECCAK_F1600_ROUNDS; rfl]
  rw [Spec.keccak_p1600_24_spec s, bind_ok]

/-- The node path's last rounds on wasm32 are the scalar ones, so they return lanes 0 to 3 of
the portable Keccak-f[1600] (`keccak_kmac.lanes_0_to_3_eq`). -/
theorem lanes_0_to_3_eq {γ : Type} (s : Array U64 25#usize) (g : Array U64 4#usize → Result γ) :
    (do let r ← node.lanes_0_to_3 s; g r.1)
      = (do
        let t ← keccak_kmac.permutation.keccak_f1600_portable s
        g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
  simp only [node.lanes_0_to_3, keccak_kmac.bind_wipe_frames_pair]
  exact keccak_kmac.lanes_0_to_3_eq s g

end keccak_kmac.wasm32
