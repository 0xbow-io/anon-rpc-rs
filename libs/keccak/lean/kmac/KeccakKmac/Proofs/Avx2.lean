/-
The x86_64 backends (`src/simd/avx2.rs`, `src/x2.rs`, `src/x4.rs`, `src/permutation.rs`,
`src/node.rs`), extracted for the x86_64 baseline (`KeccakKmac.X86`). The AVX2 permutation keeps
lane `i` of state `k` in element `k` of register `i` and runs the round with XOR, OR, ANDNOT and
64-bit shifts, defined in X86/FunsExternal.lean on each element. Element `k` of every register
follows the portable round (`round_ok`), so `permute_x4` is the portable Keccak-f[1600] on each
of the four states (`avx2_eq`). `simd::avx2::available` reads the unknown `cpuHasAvx2`, so
`keccak_f1600_x4_spec` covers `x4::keccak_f1600_x4` whichever answer the run-time detection gives,
and it, `keccak_f1600_x2_spec`, `keccak_f1600_spec` and `lanes_0_to_3_eq` state the x86_64
functions against FIPS 202 and the host's proofs.
-/
import KeccakKmac.Proofs.Lanes64
import KeccakKmac.X86.Funs

open Aeneas Aeneas.Std Result
open keccak_kmac.Lanes64

namespace keccak_kmac.x86

/-- A register of four 64-bit elements. -/
abbrev V := core.core_arch.x86.__m256i

/-! ## Each intrinsic as a function of its elements -/

theorem xor_ok (a b : V) : core.core_arch.x86.avx2._mm256_xor_si256 a b = ok (vxor a b) := rfl

theorem or_ok (a b : V) : core.core_arch.x86.avx2._mm256_or_si256 a b = ok (vor a b) := rfl

theorem andnot_ok (a b : V) :
    core.core_arch.x86.avx2._mm256_andnot_si256 a b = ok (vand (vnot a) b) := rfl

theorem set1_ok (a : U64) :
    core.core_arch.x86.avx._mm256_set1_epi64x ⟨a.bv⟩ = ok (vsplat a) := rfl

theorem cast_signed_ok (x : U64) : core.num.U64.cast_signed x = ok ⟨x.bv⟩ := rfl

theorem cast_unsigned_ok (x : I64) : core.num.I64.cast_unsigned x = ok ⟨x.bv⟩ := rfl

theorem rc_eq : permutation.RC = keccak_kmac.permutation.RC := by
  unfold permutation.RC keccak_kmac.permutation.RC
  rfl

theorem lanes_eq : permutation.LANES = 25#usize := by
  unfold permutation.LANES
  rfl

theorem rounds_eq : permutation.KECCAK_F1600_ROUNDS = 24#usize := by
  unfold permutation.KECCAK_F1600_ROUNDS
  rfl

/-! The shifts at the immediates the round passes. -/

theorem slli_1 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 1#i32 a = ok (vshl 1 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_63 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 63#i32 a = ok (vshr 63 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_2 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 2#i32 a = ok (vshl 2 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_62 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 62#i32 a = ok (vshr 62 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_3 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 3#i32 a = ok (vshl 3 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_61 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 61#i32 a = ok (vshr 61 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_6 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 6#i32 a = ok (vshl 6 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_58 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 58#i32 a = ok (vshr 58 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_8 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 8#i32 a = ok (vshl 8 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_56 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 56#i32 a = ok (vshr 56 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_10 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 10#i32 a = ok (vshl 10 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_54 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 54#i32 a = ok (vshr 54 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_14 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 14#i32 a = ok (vshl 14 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_50 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 50#i32 a = ok (vshr 50 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_15 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 15#i32 a = ok (vshl 15 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_49 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 49#i32 a = ok (vshr 49 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_18 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 18#i32 a = ok (vshl 18 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_46 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 46#i32 a = ok (vshr 46 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_20 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 20#i32 a = ok (vshl 20 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_44 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 44#i32 a = ok (vshr 44 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_21 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 21#i32 a = ok (vshl 21 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_43 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 43#i32 a = ok (vshr 43 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_25 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 25#i32 a = ok (vshl 25 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_39 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 39#i32 a = ok (vshr 39 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_27 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 27#i32 a = ok (vshl 27 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_37 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 37#i32 a = ok (vshr 37 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_28 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 28#i32 a = ok (vshl 28 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_36 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 36#i32 a = ok (vshr 36 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_36 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 36#i32 a = ok (vshl 36 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_28 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 28#i32 a = ok (vshr 28 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_39 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 39#i32 a = ok (vshl 39 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_25 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 25#i32 a = ok (vshr 25 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_41 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 41#i32 a = ok (vshl 41 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_23 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 23#i32 a = ok (vshr 23 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_43 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 43#i32 a = ok (vshl 43 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_21 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 21#i32 a = ok (vshr 21 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_44 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 44#i32 a = ok (vshl 44 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_20 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 20#i32 a = ok (vshr 20 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_45 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 45#i32 a = ok (vshl 45 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_19 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 19#i32 a = ok (vshr 19 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_55 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 55#i32 a = ok (vshl 55 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_9 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 9#i32 a = ok (vshr 9 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_56 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 56#i32 a = ok (vshl 56 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_8 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 8#i32 a = ok (vshr 8 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_61 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 61#i32 a = ok (vshl 61 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_3 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 3#i32 a = ok (vshr 3 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

theorem slli_62 (a : V) :
    core.core_arch.x86.avx2._mm256_slli_epi64 62#i32 a = ok (vshl 62 a) := by
  unfold core.core_arch.x86.avx2._mm256_slli_epi64
  rfl

theorem srli_2 (a : V) :
    core.core_arch.x86.avx2._mm256_srli_epi64 2#i32 a = ok (vshr 2 a) := by
  unfold core.core_arch.x86.avx2._mm256_srli_epi64
  rfl

/-! ## The round on element `k` -/

set_option maxRecDepth 8000 in
theorem theta_rho_pi_ok (k : Fin 4) (s : Array V 25#usize) :
    ∃ b, simd.avx2.theta_rho_pi s = ok b ∧
      (do let d ← keccak_kmac.permutation.theta_effect (ln25 k s); keccak_kmac.permutation.rho_pi (ln25 k s) d) =
        ok (ln25 k b) := by
  unfold simd.avx2.theta_rho_pi keccak_kmac.permutation.theta_effect keccak_kmac.permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, xor_ok, or_ok,
    slli_1, slli_2, slli_3, slli_6, slli_8, slli_10, slli_14, slli_15, slli_18, slli_20, slli_21, slli_25, slli_27, slli_28, slli_36, slli_39, slli_41, slli_43, slli_44, slli_45, slli_55, slli_56, slli_61, slli_62,
    srli_63, srli_62, srli_61, srli_58, srli_56, srli_54, srli_50, srli_49, srli_46, srli_44, srli_43, srli_39, srli_37, srli_36, srli_28, srli_25, srli_23, srli_21, srli_20, srli_19, srli_9, srli_8, srli_3, srli_2,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [ln25_make, List.map_cons, List.map_nil, vxor_k, vor_k, vshl_k,
    vshr_k,
    rol_1, rol_2, rol_3, rol_6, rol_8, rol_10, rol_14, rol_15, rol_18, rol_20, rol_21, rol_25, rol_27, rol_28, rol_36, rol_39, rol_41, rol_43, rol_44, rol_45, rol_55, rol_56, rol_61, rol_62,
    ln_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
    Neon.u64_xor_assoc]

theorem chi_loop_step' (s b : Array V 25#usize) (row : Usize) :
    simd.avx2.chi_iota_loop s b row =
      (simd.avx2.chi_iota_loop.body b s row >>= fun r =>
        match r with
        | ControlFlow.cont (s', row') => simd.avx2.chi_iota_loop s' b row'
        | ControlFlow.done x => ok x) := by
  unfold simd.avx2.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', row'⟩ | x <;> rfl

theorem chi_iota_ok (k : Fin 4) (s b : Array V 25#usize) (rc : U64) :
    ∃ t, simd.avx2.chi_iota s b rc = ok t ∧
      keccak_kmac.permutation.chi_iota (ln25 k s) (ln25 k b) rc = ok (ln25 k t) := by
  unfold simd.avx2.chi_iota keccak_kmac.permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [keccak_kmac.permutation.chi_iota_loop.body,
      simd.avx2.chi_iota_loop.body, keccak_kmac.permutation.LANES, index_ok, update_ok,
      usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok,
      Nat.reduceAdd, bind_tc_ok, andnot_ok, xor_ok]
  simp only [bind_ok, cast_signed_ok, set1_ok, xor_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [ln25_set, ln_getElem, vxor_k, vand_k, vnot_k, vsplat_k]

theorem round_ok (k : Fin 4) (s : Array V 25#usize) (rc : U64) :
    ∃ t, simd.avx2.round s rc = ok t ∧ keccak_kmac.permutation.round (ln25 k s) rc = ok (ln25 k t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_ok k s
  obtain ⟨t, ht, ht'⟩ := chi_iota_ok k s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.avx2.round, hb, bind_ok, ht]
  · simp only [keccak_kmac.permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← keccak_kmac.permutation.theta_effect (ln25 k s); keccak_kmac.permutation.rho_pi (ln25 k s) d) =
      ok (ln25 k b) from hb']
    simpa only [bind_ok] using ht'

/-! ## The rounds loop -/

theorem loop1_step (s : Array V 25#usize) (index : Usize) :
    simd.avx2.permute_x4_loop1 s index =
      (simd.avx2.permute_x4_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.avx2.permute_x4_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.avx2.permute_x4_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem loop1_eq (n : Nat) : ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize) (s : Array V 25#usize),
    i + n = 24 →
    simd.avx2.permute_x4_loop1 s (UScalar.ofNat (ty := .Usize) i hi) =
      vrounds simd.avx2.round s i n := by
  induction n with
  | zero =>
    intro i hi s h
    rw [loop1_step]
    simp only [simd.avx2.permute_x4_loop1.body, rounds_eq, usize_lt,
      show ¬ i < 24 by omega, ite_false, bind_tc_eq, bind_ok, vrounds]
  | succ n ih =>
    intro i hi s h
    have hlt : i < 24 := by omega
    have hrc : (UScalar.ofNat (ty := .Usize) i hi).val < (24#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [loop1_step]
    simp only [simd.avx2.permute_x4_loop1.body, rounds_eq, usize_lt, hlt, ite_true, rc_eq,
      index_ok _ _ hrc, usize_val, usize_add i 1 hadd, bind_tc_eq, bind_ok, Std.bind_assoc,
      vrounds]
    congr 1
    funext t
    exact ih (i + 1) hadd t (by omega)

/-! ## Loading four states into the registers -/

/-- Four states. -/
abbrev States := Neon.States

theorem loop0_step (X : States) (s : Array V 25#usize) (i : Usize) :
    simd.avx2.permute_x4_loop0 X s i =
      (simd.avx2.permute_x4_loop0.body X s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.avx2.permute_x4_loop0 X s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.avx2.permute_x4_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

theorem set_epi64x_ok (a b c d : U64) :
    core.core_arch.x86.avx._mm256_set_epi64x ⟨d.bv⟩ ⟨c.bv⟩ ⟨b.bv⟩ ⟨a.bv⟩ =
      ok (fun k => match k with
        | 0 => a
        | 1 => b
        | 2 => c
        | 3 => d) := by
  unfold core.core_arch.x86.avx._mm256_set_epi64x
  congr 1

theorem load_inv (X : States) (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (s : Array V 25#usize), i + n = 25 →
      (∀ j, j < i → ∀ k : Fin 4, s.val[j]! k = X.val[k.val]!.val[j]!) →
      ∃ S, simd.avx2.permute_x4_loop0 X s (UScalar.ofNat (ty := .Usize) i hi') = ok S ∧
        ∀ j, j < 25 → ∀ k : Fin 4, S.val[j]! k = X.val[k.val]!.val[j]! := by
  induction n with
  | zero =>
    intro i hi' s h hs
    rw [loop0_step]
    simp only [simd.avx2.permute_x4_loop0.body, lanes_eq, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok, ok.injEq, exists_eq_left']
    exact fun j hj => hs j (by omega)
  | succ n ih =>
    intro i hi' s h hs
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [loop0_step]
    simp (disch := decide) only [simd.avx2.permute_x4_loop0.body, lanes_eq, usize_lt, hlt,
      ite_true, index_ok, index_ok _ _ hidx, update_ok _ _ _ hidx, usize_val,
      usize_add i 1 hadd, cast_signed_ok, set_epi64x_ok, bind_tc_eq, bind_ok]
    apply ih (i + 1) hadd _ (by omega)
    intro j hj k
    have hl : s.val.length = 25 := s.property
    rw [Array.set_val_eq, usize_val]
    by_cases e : j = i
    · subst e
      rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_self]
      rcases k with ⟨_ | _ | _ | _ | k, hk⟩
      all_goals first | rfl | omega
    · rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_ne (Ne.symm e),
        ← getElem!_pos s.val j (by omega)]
      exact hs j (by omega) k

/-! ## Storing the registers into the four states -/

theorem loop2_step (S : Array V 25#usize) (X : States) (i : Usize) :
    simd.avx2.permute_x4_loop2 X S i =
      (simd.avx2.permute_x4_loop2.body S X i >>= fun r =>
        match r with
        | ControlFlow.cont (X', i') => simd.avx2.permute_x4_loop2 X' S i'
        | ControlFlow.done x => ok x) := by
  unfold simd.avx2.permute_x4_loop2
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨X', i'⟩ | x <;> rfl

theorem extract_0 (a : V) :
    core.core_arch.x86_64.avx._mm256_extract_epi64 0#i32 a = ok ⟨(a 0).bv⟩ := by
  unfold core.core_arch.x86_64.avx._mm256_extract_epi64
  rfl

theorem extract_1 (a : V) :
    core.core_arch.x86_64.avx._mm256_extract_epi64 1#i32 a = ok ⟨(a 1).bv⟩ := by
  unfold core.core_arch.x86_64.avx._mm256_extract_epi64
  rfl

theorem extract_2 (a : V) :
    core.core_arch.x86_64.avx._mm256_extract_epi64 2#i32 a = ok ⟨(a 2).bv⟩ := by
  unfold core.core_arch.x86_64.avx._mm256_extract_epi64
  rfl

theorem extract_3 (a : V) :
    core.core_arch.x86_64.avx._mm256_extract_epi64 3#i32 a = ok ⟨(a 3).bv⟩ := by
  unfold core.core_arch.x86_64.avx._mm256_extract_epi64
  rfl

/-- Element `k` of `v` written to lane `i` of state `k`, for each `k`. -/
def setcol (X : States) (i : Usize) (v : V) : States :=
  (((X.set 0#usize (X.val[0]!.set i (v 0))).set 1#usize (X.val[1]!.set i (v 1))).set 2#usize
    (X.val[2]!.set i (v 2))).set 3#usize (X.val[3]!.set i (v 3))

theorem setcol_get (X : States) (i : Usize) (v : V) (k : Fin 4) :
    (setcol X i v).val[k.val]! = X.val[k.val]!.set i (v k) := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  all_goals first
    | omega
    | simp (disch := decide) only [setcol, Neon.get_set4, usize_val, Nat.reduceEqDiff, ite_true,
        ite_false]; rfl

theorem body2_ok (S : Array V 25#usize) (X : States) (i : Nat) (hi : i ≤ UScalar.cMax .Usize)
    (hlt : i < 25) (hadd : i + 1 ≤ UScalar.cMax .Usize) :
    simd.avx2.permute_x4_loop2.body S X (UScalar.ofNat (ty := .Usize) i hi) =
      ok (ControlFlow.cont (setcol X (UScalar.ofNat (ty := .Usize) i hi) S.val[i]!,
        UScalar.ofNat (ty := .Usize) (i + 1) hadd)) := by
  have hidx : (UScalar.ofNat (ty := .Usize) i hi).val < (25#usize : Usize).val := by
    rw [usize_val]; exact hlt
  unfold simd.avx2.permute_x4_loop2.body
  simp (disch := decide) only [lanes_eq, usize_lt, hlt, ite_true, index_ok _ _ hidx, usize_val,
    usize_add i 1 hadd, extract_0, extract_1, extract_2, extract_3, cast_unsigned_ok,
    Array.index_mut_usize, Std.uncurry_apply_pair, index_ok, update_ok _ _ _ hidx, bind_tc_eq,
    bind_ok, Neon.get_set4, Nat.reduceEqDiff, ite_false, Neon.mk_bv]
  rfl

theorem store_inv (S : Array V 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (X : States), i + n = 25 →
      (∀ k : Fin 4, ∀ j, j < i → X.val[k.val]!.val[j]! = S.val[j]! k) →
      ∃ R, simd.avx2.permute_x4_loop2 X S (UScalar.ofNat (ty := .Usize) i hi') = ok R ∧
        ∀ k : Fin 4, R.val[k.val]! = ln25 k S := by
  induction n with
  | zero =>
    intro i hi' X h hX
    rw [loop2_step]
    simp only [simd.avx2.permute_x4_loop2.body, lanes_eq, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok, ok.injEq, exists_eq_left']
    intro k
    apply Neon.arr25_ext
    intro j hj
    rw [← ln_getElem k S j hj]
    exact hX k j (by omega)
  | succ n ih =>
    intro i hi' X h hX
    have hlt : i < 25 := by omega
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [loop2_step, body2_ok S X i hi' hlt hadd]
    simp only [bind_tc_ok]
    apply ih (i + 1) hadd _ (by omega)
    intro k j hj
    have hl : (X.val[k.val]!).val.length = 25 := (X.val[k.val]!).property
    rw [setcol_get, Array.set_val_eq, usize_val]
    by_cases e : j = i
    · subst e
      rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_self]
    · rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_ne (Ne.symm e),
        ← getElem!_pos _ j (by omega)]
      exact hX k j (by omega)

/-! ## The four-state permutation -/

/-- `permute_x4` is the portable Keccak-f[1600] on each of the four states. -/
theorem avx2_eq (X : States) :
    ∃ r, simd.avx2.permute_x4 X = ok r ∧
      ∀ k, k < 4 → keccak_kmac.permutation.keccak_f1600_portable X.val[k]! = ok r.val[k]! := by
  unfold simd.avx2.permute_x4
  obtain ⟨S, hS, hSv⟩ := load_inv X 25 0 (by rw [cMax_usize]; omega)
    (Array.repeat 25#usize (vsplat 0#u64)) rfl (fun _ h => absurd h (by omega))
  obtain ⟨t, ht, htk⟩ := vrounds_all simd.avx2.round (fun k s rc => round_ok k s rc) 24 0 S
    (by decide)
  obtain ⟨R, hR, hRk⟩ := store_inv t 25 0 (by rw [cMax_usize]; omega) X rfl
    (fun _ _ h => absurd h (by omega))
  have h0 : core.core_arch.x86.avx._mm256_set1_epi64x 0#i64 = ok (vsplat 0#u64) := rfl
  have h1 := loop1_eq 24 0 (by rw [cMax_usize]; omega) S rfl
  have e0 : (UScalar.ofNat (ty := .Usize) 0 (by rw [cMax_usize]; omega) : Usize) = 0#usize := rfl
  rw [e0] at hS hR h1
  rw [h0, bind_ok]
  dsimp only
  rw [hS, bind_ok, h1, ht, bind_ok, hR]
  refine ⟨R, rfl, ?_⟩
  intro k hk
  have hl : ln25 ⟨k, hk⟩ S = X.val[k]! := by
    apply Neon.arr25_ext
    intro j hj
    rw [← ln_getElem _ S j hj]
    exact hSv j hj ⟨k, hk⟩
  rw [portable_eq, ← hl, htk ⟨k, hk⟩, hRk ⟨k, hk⟩]

/-! ## The loop a build without AVX2 runs -/

theorem x4_loop_step (X : States) (i : Usize) :
    x4.permute_x4_loop X i =
      (x4.permute_x4_loop.body X i >>= fun r =>
        match r with
        | ControlFlow.cont (X', i') => x4.permute_x4_loop X' i'
        | ControlFlow.done x => ok x) := by
  unfold x4.permute_x4_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨X', i'⟩ | x <;> rfl

/-- Keccak-f[1600] of one state, as FIPS 202 defines it. -/
abbrev P (s : Array U64 25#usize) : Array U64 25#usize :=
  Spec.ofL (Keccak.Lanes.keccakPL 24 (Spec.toL s))

/-- `keccak_p1600` with this extraction's round count, 24, is Keccak-f[1600]. -/
theorem p1600_spec (s : Array U64 25#usize) :
    permutation.keccak_p1600 s permutation.KECCAK_F1600_ROUNDS = ok (P s) := by
  rw [show permutation.KECCAK_F1600_ROUNDS = keccak_kmac.permutation.KECCAK_F1600_ROUNDS by
    unfold permutation.KECCAK_F1600_ROUNDS keccak_kmac.permutation.KECCAK_F1600_ROUNDS; rfl]
  exact Spec.keccak_p1600_24_spec s

theorem x4_loop_inv (X0 : States) (n : Nat) :
    ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize) (X : States), i + n = 4 →
      (∀ k, k < 4 → X.val[k]! = if k < i then P X0.val[k]! else X0.val[k]!) →
      ∃ R, x4.permute_x4_loop X (UScalar.ofNat (ty := .Usize) i hi) = ok R ∧
        ∀ k, k < 4 → R.val[k]! = P X0.val[k]! := by
  induction n with
  | zero =>
    intro i hi X h hX
    rw [x4_loop_step]
    simp only [x4.permute_x4_loop.body, usize_lt, show ¬ i < 4 by omega, ite_false,
      bind_tc_eq, bind_ok, ok.injEq, exists_eq_left']
    intro k hk
    rw [hX k hk, if_pos (by omega)]
  | succ n ih =>
    intro i hi X h hX
    have hlt : i < 4 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi).val < (4#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [x4_loop_step]
    simp only [x4.permute_x4_loop.body, usize_lt, hlt, ite_true, Array.index_mut_usize,
      index_ok _ _ hidx, Std.uncurry_apply_pair, p1600_spec, usize_add i 1 hadd,
      bind_tc_eq, bind_ok, usize_val]
    apply ih (i + 1) hadd _ (by omega)
    intro k hk
    rw [Neon.get_set4 _ _ _ k hk, usize_val]
    by_cases e : i = k
    · subst e
      rw [if_pos rfl, if_pos (by omega), hX i hk, if_neg (by omega)]
    · rw [if_neg e, hX k hk]
      by_cases hki : k < i
      · rw [if_pos hki, if_pos (by omega)]
      · rw [if_neg hki, if_neg (by omega)]

/-- The loop is Keccak-f[1600] on each of the four states. -/
theorem x4_loop_spec (X : States) :
    ∃ R, x4.permute_x4_loop X 0#usize = ok R ∧ ∀ k, k < 4 → R.val[k]! = P X.val[k]! :=
  x4_loop_inv X 4 0 (by rw [cMax_usize]; omega) X rfl
    (fun k _ => by rw [if_neg (by omega)])

/-! ## The x86_64 functions against FIPS 202 -/

/-- `simd::avx2::keccak_f1600_x4`, on a CPU with AVX2, is Keccak-f[1600] on each state. -/
theorem avx2_spec (hc : cpuHasAvx2 = true) (X : States) :
    ∃ r, simd.avx2.keccak_f1600_x4 X = ok r ∧ ∀ k, k < 4 → r.val[k]! = P X.val[k]! := by
  obtain ⟨r, hr, hk⟩ := avx2_eq X
  refine ⟨r, ?_, fun k h => ?_⟩
  · simp only [simd.avx2.keccak_f1600_x4, simd.avx2.available, hc, bind_ok, massert, ite_true, hr]
  · have e := hk k h
    rw [Spec.portable_spec] at e
    simpa only [ok.injEq] using e.symm

/-- `x4::keccak_f1600_x4` on x86_64 is FIPS 202's Keccak-p[1600, 24] on each state, whether or
not the CPU has AVX2: with it, the AVX2 permutation; without, the portable one per state. -/
theorem keccak_f1600_x4_spec (X : States) :
    ∃ r, x4.keccak_f1600_x4 X = ok r ∧ ∀ k, k < 4 → r.val[k]! = P X.val[k]! := by
  unfold x4.keccak_f1600_x4 x4.permute_x4
  simp only [wipe.wipe_x4_frames, bind_ok, Std.bind_pure]
  cases hc : cpuHasAvx2
  · obtain ⟨r, hr, hk⟩ := x4_loop_spec X
    exact ⟨r, by simp only [simd.avx2.available, hc, bind_ok, Bool.false_eq_true, ite_false, hr],
      hk⟩
  · obtain ⟨r, hr, hk⟩ := avx2_spec hc X
    exact ⟨r, by simp only [simd.avx2.available, hc, bind_ok, ite_true, hr], hk⟩

/-- `x2::keccak_f1600_x2` on x86_64 is FIPS 202's Keccak-p[1600, 24] on each state. -/
theorem keccak_f1600_x2_spec (a b : Array U64 25#usize) :
    x2.keccak_f1600_x2 a b = ok (P a, P b) := by
  simp only [x2.keccak_f1600_x2, x2.permute_x2, p1600_spec, wipe.wipe_frames,
    bind_ok, Std.uncurry_apply_pair]

/-- `permutation::keccak_f1600` on x86_64 is FIPS 202's Keccak-p[1600, 24]. -/
theorem keccak_f1600_spec (s : Array U64 25#usize) : permutation.keccak_f1600 s = ok (P s) := by
  simp only [permutation.keccak_f1600, permutation.permute, p1600_spec,
    wipe.wipe_frames, bind_ok]

/-- The node path's last rounds on x86_64 are the scalar ones, so they return lanes 0 to 3 of
the portable Keccak-f[1600] (`keccak_kmac.lanes_0_to_3_eq`). -/
theorem lanes_0_to_3_eq {γ : Type} (s : Array U64 25#usize) (g : Array U64 4#usize → Result γ) :
    (do let r ← node.lanes_0_to_3 s; g r.1)
      = (do
        let t ← keccak_kmac.permutation.keccak_f1600_portable s
        g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
  simp only [node.lanes_0_to_3, keccak_kmac.bind_wipe_frames_pair]
  exact keccak_kmac.lanes_0_to_3_eq s g

end keccak_kmac.x86
