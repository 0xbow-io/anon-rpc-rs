/-
The two-state NEON permutation with FEAT_SHA3 (`simd::neon::sha3::x2`): `load` puts state `a` in
lane 0 and state `b` in lane 1 of 25 registers, the loop runs the same 24 rounds as the one-state
permutation, and `store` reads the lanes back. Lane 1 of each instruction's result is the scalar
operation on lane 1 of its operands, as lane 0's is (`Neon.lean`), so lane 1 of every register
follows the portable round too (`round_hi_ok`), and `x2_eq` proves the permutation equal to the
portable Keccak-f[1600] on both states.
-/
import KeccakKmac.Proofs.Permutation

open Aeneas Aeneas.Std Result
open ArmA64

namespace keccak_kmac.Neon

/-! ## Lane 1 of each instruction -/

/-- Lane 1 of a register as a Rust `u64`. -/
def hi (v : BitVec 128) : U64 := ⟨elem v 1 64⟩

theorem hi_lanes64 (a b : BitVec 64) : hi (lanes64 a b) = ⟨b⟩ := by
  simp only [hi, elem_lanes64_1]

theorem hi_eor (x y : BitVec 128) : hi (ArmA64.veorq_u64 x y) = hi x ^^^ hi y := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.veorq_u64, EOR_lanes64, hi_lanes64, hi_lanes64, hi_lanes64]
  rfl

theorem hi_eor3 (x y z : BitVec 128) :
    hi (ArmA64.veor3q_u64 x y z) = hi x ^^^ hi y ^^^ hi z := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  obtain ⟨z0, z1, rfl⟩ := split z
  rw [ArmA64.veor3q_u64, EOR3_lanes64, hi_lanes64, hi_lanes64, hi_lanes64, hi_lanes64]
  rfl

theorem hi_rax1 (x y : BitVec 128) :
    hi (ArmA64.vrax1q_u64 x y) = hi x ^^^ core.num.U64.rotate_left (hi y) 1#u32 := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.vrax1q_u64, RAX1_lanes64, hi_lanes64, hi_lanes64, hi_lanes64,
    ROL_eq _ 1 (by decide) (by decide)]
  rfl

theorem hi_xar (x y : BitVec 128) (n : Nat) (h0 : 0 < n) (h : n < 64) :
    hi (ArmA64.vxarq_u64 n x y) = core.num.U64.rotate_left (hi x ^^^ hi y)
      (U32.ofNat (64 - n) (Nat.le_trans (Nat.sub_le 64 n) (by decide))) := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.vxarq_u64, XAR_lanes64, hi_lanes64, hi_lanes64, hi_lanes64, ROR_eq _ n h0 h,
    ror_rotl _ n h0 h]
  simp only [core.num.U64.rotate_left, UScalar.rotate_left, UScalar.mk.injEq]
  congr 1

theorem hi_bcax (x y z : BitVec 128) :
    hi (ArmA64.vbcaxq_u64 x y z) = hi x ^^^ (~~~hi z &&& hi y) := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  obtain ⟨z0, z1, rfl⟩ := split z
  rw [ArmA64.vbcaxq_u64, BCAX_lanes64, hi_lanes64, hi_lanes64, hi_lanes64, hi_lanes64,
    UScalar.eq_equiv_bv_eq, UScalar.bv_xor, UScalar.bv_and, UScalar.bv_not, BitVec.and_comm]

theorem hi_dup (v : U64) : hi (ArmA64.vdupq_n_u64 v.bv) = v := by
  rw [ArmA64.vdupq_n_u64, DUP64_lanes, hi_lanes64]

/-! ## Lane 1 of the state -/

/-- Lane 1 of each register. -/
def hi25 (s : Array (BitVec 128) 25#usize) : Array U64 25#usize :=
  Array.from (s.val.map hi) (by simp)

theorem hi_getElem (s : Array (BitVec 128) 25#usize) (i : Nat) (h : i < 25) :
    hi s.val[i]! = (hi25 s).val[i]! := by
  have hl := s.property
  have hi' : i < s.val.length := by simp [hl, h]
  simp only [hi25, Array.from_val, getElem!_pos s.val i hi',
    getElem!_pos (s.val.map hi) i (by simp [hl, h]), List.getElem_map]

theorem hi25_set (s : Array (BitVec 128) 25#usize) (i : Usize) (v : BitVec 128) :
    hi25 (s.set i v) = (hi25 s).set i (hi v) := by
  rw [Array.eq_iff]
  simp only [hi25, Array.from_val, Array.set_val_eq, List.map_set]

theorem hi25_make (l : List (BitVec 128)) (h : l.length = (25#usize : Usize).val) :
    hi25 (Array.make 25#usize l h) = Array.make 25#usize (l.map hi) (by simp [h]) := by
  rw [Array.eq_iff]
  simp only [hi25, Array.from_val, Array.make_val]

theorem theta_rho_pi_hi_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.sha3.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
        ok (hi25 b) := by
  unfold simd.neon.sha3.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok, eor3_ok, rax1_ok,
    xar_2, xar_3, xar_8, xar_9, xar_19, xar_20, xar_21, xar_23, xar_25, xar_28,
    xar_36, xar_37, xar_39, xar_43, xar_44, xar_46, xar_49, xar_50, xar_54, xar_56, xar_58, xar_61,
    xar_62, xar_63, ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_make, List.map_cons, List.map_nil, hi_eor, hi_eor3, hi_rax1,
    hi_xar, Nat.reduceSub, hi_getElem, Array.make_val, List.getElem!_cons_zero,
    List.getElem!_cons_succ]

theorem chi_iota_hi_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.sha3.chi_iota s b rc = ok t ∧
      permutation.chi_iota (hi25 s) (hi25 b) rc = ok (hi25 t) := by
  unfold simd.neon.sha3.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.sha3.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bcax_ok]
  simp only [bind_ok, eor_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_set, hi_eor, hi_dup, hi_bcax, hi_getElem]

theorem round_hi_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.sha3.round s rc = ok t ∧ permutation.round (hi25 s) rc = ok (hi25 t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_hi_ok s
  obtain ⟨t, ht, ht'⟩ := chi_iota_hi_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.sha3.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
      ok (hi25 b) from hb']
    simpa only [bind_ok] using ht'

theorem nrounds_hi_ok (n : Nat) : ∀ (i : Nat) (s : Array (BitVec 128) 25#usize),
    ∃ t, nrounds s i n = ok t ∧ rounds (hi25 s) i n = ok (hi25 t) := by
  induction n with
  | zero => intro i s; exact ⟨s, rfl, rfl⟩
  | succ n ih =>
    intro i s
    obtain ⟨t, ht, ht'⟩ := round_hi_ok s permutation.RC.val[i]!
    obtain ⟨u, hu, hu'⟩ := ih (i + 1) t
    exact ⟨u, by simp only [nrounds, ht, bind_ok, hu], by simp only [rounds, ht', bind_ok, hu']⟩

/-- Both lanes of every register follow the portable rounds. -/
theorem nrounds_both (n i : Nat) (s : Array (BitVec 128) 25#usize) :
    ∃ t, nrounds s i n = ok t ∧ rounds (lo25 s) i n = ok (lo25 t) ∧
      rounds (hi25 s) i n = ok (hi25 t) := by
  obtain ⟨t, ht, ht'⟩ := nrounds_ok n i s
  obtain ⟨u, hu, hu'⟩ := nrounds_hi_ok n i s
  rw [ht] at hu
  obtain rfl : t = u := by simpa only [ok.injEq] using hu
  exact ⟨t, ht, ht', hu'⟩

/-! ## The two-state rounds loop -/

theorem x2_loop_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.sha3.x2_loop s index =
      (simd.neon.sha3.x2_loop.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.sha3.x2_loop s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x2_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x2_loop_24 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x2_loop s 24#usize = ok s := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
    Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]

theorem x2_loop_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x2_loop s 12#usize = nrounds s 12 12 := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x2_loop_24]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

theorem x2_loop_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x2_loop s 0#usize = nrounds s 0 24 := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x2_loop_12]
  simp only [nrounds, Nat.reduceAdd]

/-! ## Loading and storing two states -/

theorem mk_bv (x : U64) : (⟨x.bv⟩ : U64) = x := rfl

theorem vcreate_ok (x : U64) :
    core.core_arch.arm_shared.neon.generated.vcreate_u64 x = ok x.bv := by
  show ok (ArmA64.vcreate_u64 x.bv) = ok x.bv
  rw [vcreate_u64_eq]

theorem vcombine_ok (l h : BitVec 64) :
    core.core_arch.arm_shared.neon.generated.vcombine_u64 l h = ok (lanes64 l h) := by
  show ok (ArmA64.vcombine_u64 l h) = ok (lanes64 l h)
  rw [vcombine_u64_lanes]

theorem zip1_ok (a0 a1 b0 b1 : BitVec 64) :
    core.core_arch.aarch64.neon.generated.vzip1q_u64 (lanes64 a0 a1) (lanes64 b0 b1) =
      ok (lanes64 a0 b0) := by
  show ok (ArmA64.vzip1q_u64 (lanes64 a0 a1) (lanes64 b0 b1)) = ok (lanes64 a0 b0)
  rw [ArmA64.vzip1q_u64, ZIP1_lanes64]

theorem zip2_ok (a0 a1 b0 b1 : BitVec 64) :
    core.core_arch.aarch64.neon.generated.vzip2q_u64 (lanes64 a0 a1) (lanes64 b0 b1) =
      ok (lanes64 a1 b1) := by
  show ok (ArmA64.vzip2q_u64 (lanes64 a0 a1) (lanes64 b0 b1)) = ok (lanes64 a1 b1)
  rw [ArmA64.vzip2q_u64, ZIP2_lanes64]

theorem set1_dup_ok (a b : U64) :
    core.core_arch.arm_shared.neon.generated.vsetq_lane_u64 1#i32 b (ArmA64.vdupq_n_u64 a.bv) =
      ok (lanes64 a.bv b.bv) := by
  show ok (ArmA64.vsetq_lane_u64 1 b.bv (ArmA64.vdupq_n_u64 a.bv)) = ok (lanes64 a.bv b.bv)
  rw [ArmA64.vsetq_lane_u64, ArmA64.vdupq_n_u64, DUP64_lanes, INS64_lanes_1]

theorem get1_ok (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 1#i32 v = ok (hi v) := by
  show ok (⟨ArmA64.vgetq_lane_u64 1 v⟩ : U64) = ok (hi v)
  obtain ⟨x0, x1, rfl⟩ := split v
  rw [ArmA64.vgetq_lane_u64, UMOV64_lanes_1, hi_lanes64]

theorem load_step (a b : Array U64 25#usize) (s : Array (BitVec 128) 25#usize) (i : Usize) :
    simd.neon.load_loop a b s i =
      (simd.neon.load_loop.body a b s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.neon.load_loop a b s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.load_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

theorem arr25_ext (x y : Array U64 25#usize)
    (h : ∀ j, j < 25 → x.val[j]! = y.val[j]!) : x = y := by
  rw [Array.eq_iff]
  have hx : x.val.length = 25 := x.property
  have hy : y.val.length = 25 := y.property
  apply List.ext_getElem (by rw [hx, hy])
  intro j h1 h2
  have e := h j (by omega)
  rwa [getElem!_pos x.val j h1, getElem!_pos y.val j h2] at e

/-- `load` puts `a` in lane 0 and `b` in lane 1 of the registers. -/
theorem load_ok (a b : Array U64 25#usize) :
    ∃ S, simd.neon.load a b = ok S ∧ lo25 S = a ∧ hi25 S = b := by
  unfold simd.neon.load
  simp only [dup_ok, bind_ok]
  iterate 13
    rw [load_step]
    simp (disch := decide) only [simd.neon.load_loop.body, permutation.LANES, index_ok,
      update_ok, usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, bind_ok,
      Nat.reduceAdd, bind_tc_ok, vcreate_ok, vcombine_ok, zip1_ok, zip2_ok]
  simp (disch := decide) only [permutation.LANES, usize_sub, usize_val, Nat.reduceSub, index_ok,
    dup_ok, set1_dup_ok, update_ok, bind_ok, ok.injEq, exists_eq_left']
  have ha : a.val.length = 25 := a.property
  have hb : b.val.length = 25 := b.property
  refine ⟨arr25_ext _ _ ?_, arr25_ext _ _ ?_⟩
  · simp only [lo25_set, lo_lanes64, mk_bv]
    intro j hj
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j
    all_goals first
      | omega
      | simp [Array.set_val_eq, getElem!_pos, ha]
  · simp only [hi25_set, hi_lanes64, mk_bv]
    intro j hj
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j
    all_goals first
      | omega
      | simp [Array.set_val_eq, getElem!_pos, hb]

theorem store_step (s : Array (BitVec 128) 25#usize) (a b : Array U64 25#usize) (i : Usize) :
    simd.neon.store_loop s a b i =
      (simd.neon.store_loop.body s a b i >>= fun r =>
        match r with
        | ControlFlow.cont (a', b', i') => simd.neon.store_loop s a' b' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.store_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨a', b', i'⟩ | x <;> rfl

theorem store_inv (s : Array (BitVec 128) 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (a b : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → a.val[j]! = (lo25 s).val[j]! ∧ b.val[j]! = (hi25 s).val[j]!) →
      simd.neon.store_loop s a b (UScalar.ofNat (ty := .Usize) i hi') = ok (lo25 s, hi25 s) := by
  induction n with
  | zero =>
    intro i hi' a b h hab
    rw [store_step]
    simp only [simd.neon.store_loop.body, permutation.LANES, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok]
    rw [arr25_ext a (lo25 s) (fun j hj => (hab j (by omega)).1),
      arr25_ext b (hi25 s) (fun j hj => (hab j (by omega)).2)]
  | succ n ih =>
    intro i hi' a b h hab
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi').val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [store_step]
    simp only [simd.neon.store_loop.body, permutation.LANES, usize_lt, hlt, ite_true,
      index_ok _ _ hidx, update_ok _ _ _ hidx, usize_val, usize_add i 1 hadd, bind_tc_eq,
      bind_ok, get0_ok, get1_ok]
    apply ih (i + 1) hadd _ _ (by omega)
    intro j hj
    have hla : a.val.length = 25 := a.property
    have hlb : b.val.length = 25 := b.property
    rw [Array.set_val_eq, Array.set_val_eq, usize_val, lo_getElem _ _ hlt, hi_getElem _ _ hlt]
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

/-- `store` writes lane 0 of the registers to `a` and lane 1 to `b`. -/
theorem store_ok (s : Array (BitVec 128) 25#usize) (a b : Array U64 25#usize) :
    simd.neon.store s a b = ok (lo25 s, hi25 s) :=
  store_inv s 25 0 (by rw [cMax_usize]; omega) a b rfl (fun _ h => absurd h (by omega))

/-- The two-state NEON permutation with FEAT_SHA3 is the portable Keccak-f[1600] on each state. -/
theorem x2_eq (a b : Array U64 25#usize) :
    simd.neon.sha3.x2 a b = (do
      let a' ← permutation.keccak_f1600_portable a
      let b' ← permutation.keccak_f1600_portable b
      ok (a', b')) := by
  unfold simd.neon.sha3.x2
  obtain ⟨S, hS, hlo, hhi⟩ := load_ok a b
  obtain ⟨t, ht, hl, hh⟩ := nrounds_both 24 0 S
  simp only [hS, bind_ok, x2_loop_eq, ht, store_ok]
  rw [portable_eq, portable_eq, ← hlo, ← hhi, hl, bind_ok, hh, bind_ok]

end keccak_kmac.Neon

namespace keccak_kmac.Spec

/-- `keccak_f1600_x2` is FIPS 202's Keccak-p[1600, 24] on each state, whether or not the CPU has
`FEAT_SHA3`. -/
theorem keccak_f1600_x2_spec (a b : Array U64 25#usize) :
    x2.keccak_f1600_x2 a b =
      ok (ofL (Keccak.Lanes.keccakPL 24 (toL a)), ofL (Keccak.Lanes.keccakPL 24 (toL b))) := by
  unfold x2.keccak_f1600_x2 x2.permute_x2 simd.neon.keccak_f1600_x2_sha3
  cases hc : cpuHasSha3 <;>
    simp only [simd.neon.sha3_available, hc, bind_ok, ite_true, Bool.false_eq_true, ite_false,
      massert, Neon.x2_eq, portable_spec, keccak_p1600_24_spec, Std.uncurry_apply_pair,
      wipe.wipe_frames]

end keccak_kmac.Spec

namespace keccak_kmac.Neon

/-! ## Four states, two per register -/

theorem x4_loop0_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.sha3.x4_loop0 s index =
      (simd.neon.sha3.x4_loop0.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.sha3.x4_loop0 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x4_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x4_loop0_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x4_loop0 s 0#usize = nrounds s 0 24 := by
  have e24 : ∀ s, simd.neon.sha3.x4_loop0 s 24#usize = ok s := by
    intro s
    rw [x4_loop0_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.sha3.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
      Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]
  have e12 : ∀ s, simd.neon.sha3.x4_loop0 s 12#usize = nrounds s 12 12 := by
    intro s
    rw [x4_loop0_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.sha3.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
      usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
      Std.bind_assoc, e24]
    simp only [nrounds, Nat.reduceAdd, Std.bind_pure]
  rw [x4_loop0_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, e12]
  simp only [nrounds, Nat.reduceAdd]

theorem x4_loop1_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.sha3.x4_loop1 s index =
      (simd.neon.sha3.x4_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.sha3.x4_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x4_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x4_loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x4_loop1 s 0#usize = nrounds s 0 24 := by
  have e24 : ∀ s, simd.neon.sha3.x4_loop1 s 24#usize = ok s := by
    intro s
    rw [x4_loop1_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.sha3.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
      Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]
  have e12 : ∀ s, simd.neon.sha3.x4_loop1 s 12#usize = nrounds s 12 12 := by
    intro s
    rw [x4_loop1_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.sha3.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
      usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
      Std.bind_assoc, e24]
    simp only [nrounds, Nat.reduceAdd, Std.bind_pure]
  rw [x4_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, e12]
  simp only [nrounds, Nat.reduceAdd]

/-- Four states. -/
abbrev States := Array (Array U64 25#usize) 4#usize

theorem arr4_ext (x y : States) (h : ∀ k, k < 4 → x.val[k]! = y.val[k]!) : x = y := by
  rw [Array.eq_iff]
  have hx : x.val.length = 4 := x.property
  have hy : y.val.length = 4 := y.property
  apply List.ext_getElem (by rw [hx, hy])
  intro j h1 h2
  have e := h j (by omega)
  rwa [getElem!_pos x.val j h1, getElem!_pos y.val j h2] at e

theorem get_set4 (X : States) (i : Usize) (v : Array U64 25#usize) (k : Nat) (hk : k < 4) :
    (X.set i v).val[k]! = if i.val = k then v else X.val[k]! := by
  have hl : X.val.length = 4 := X.property
  rw [Array.set_val_eq, getElem!_pos _ k (by simp [hl]; omega)]
  by_cases e : i.val = k
  · subst e
    rw [List.getElem_set_self, if_pos rfl]
  · rw [List.getElem_set_ne e, if_neg e, ← getElem!_pos X.val k (by omega)]

theorem get4_first (S0 : States) (F F1 : Usize) (A B : Array U64 25#usize) (hne : F.val ≠ F1.val)
    (hF : F.val < (4#usize : Usize).val) : ((S0.set F A).set F1 B).val[F.val]! = A := by
  rw [get_set4 _ _ _ _ hF, if_neg (Ne.symm hne), get_set4 _ _ _ _ hF, if_pos rfl]

theorem get4_second (S0 : States) (F F1 : Usize) (A B A' : Array U64 25#usize)
    (hne : F.val ≠ F1.val) (hF1 : F1.val < (4#usize : Usize).val) :
    (((S0.set F A).set F1 B).set F A').val[F1.val]! = B := by
  rw [get_set4 _ _ _ _ hF1, if_neg hne, get_set4 _ _ _ _ hF1, if_pos rfl]

theorem set4_swap (S0 : States) (F F1 : Usize) (hne : F.val ≠ F1.val)
    (A B A' B' : Array U64 25#usize) :
    (((S0.set F A).set F1 B).set F A').set F1 B' = (S0.set F A').set F1 B' := by
  apply arr4_ext
  intro k hk
  simp only [get_set4 _ _ _ k hk]
  split_ifs <;> first | rfl | omega

theorem store_at_step (s : Array (BitVec 128) 25#usize) (X : States) (first i : Usize) :
    simd.neon.store_at_loop s X first i =
      (simd.neon.store_at_loop.body s first X i >>= fun r =>
        match r with
        | ControlFlow.cont (X', i') => simd.neon.store_at_loop s X' first i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.store_at_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨X', i'⟩ | x <;> rfl

theorem store_at_inv (s : Array (BitVec 128) 25#usize) (S0 : States) (f : Nat)
    (hfm : f ≤ UScalar.cMax .Usize) (hf1 : f + 1 ≤ UScalar.cMax .Usize) (hf : f + 1 < 4)
    (n : Nat) :
    ∀ (i : Nat) (hi' : i ≤ UScalar.cMax .Usize) (A B : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → A.val[j]! = (lo25 s).val[j]! ∧ B.val[j]! = (hi25 s).val[j]!) →
      simd.neon.store_at_loop s ((S0.set (UScalar.ofNat (ty := .Usize) f hfm) A).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) B) (UScalar.ofNat (ty := .Usize) f hfm)
        (UScalar.ofNat (ty := .Usize) i hi') =
      ok ((S0.set (UScalar.ofNat (ty := .Usize) f hfm) (lo25 s)).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) (hi25 s)) := by
  induction n with
  | zero =>
    intro i hi' A B h hab
    rw [store_at_step]
    simp only [simd.neon.store_at_loop.body, permutation.LANES, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok]
    rw [arr25_ext A (lo25 s) (fun j hj => (hab j (by omega)).1),
      arr25_ext B (hi25 s) (fun j hj => (hab j (by omega)).2)]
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
    simp only [simd.neon.store_at_loop.body, permutation.LANES, usize_lt, hlt, ite_true,
      index_ok _ _ hidx, index_ok _ _ hf0, usize_add i 1 hadd, usize_add f 1 hf1,
      bind_tc_eq, bind_ok, get0_ok, get1_ok, Array.index_mut_usize, Std.uncurry_apply_pair,
      get4_first _ _ _ _ _ hne hf0, update_ok _ _ _ hidx, index_ok _ _ hf1',
      get4_second _ _ _ _ _ _ hne hf1', set4_swap _ _ _ hne]
    apply ih (i + 1) hadd _ _ (by omega)
    intro j hj
    have hla : A.val.length = 25 := A.property
    have hlb : B.val.length = 25 := B.property
    rw [Array.set_val_eq, Array.set_val_eq, usize_val, lo_getElem _ _ hlt, hi_getElem _ _ hlt]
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

/-- `store_at` writes lane 0 of the registers to state `first` and lane 1 to `first + 1`. -/
theorem store_at_ok (s : Array (BitVec 128) 25#usize) (X : States) (f : Nat)
    (hfm : f ≤ UScalar.cMax .Usize) (hf1 : f + 1 ≤ UScalar.cMax .Usize) (hf : f + 1 < 4) :
    simd.neon.store_at s X (UScalar.ofNat (ty := .Usize) f hfm) =
      ok ((X.set (UScalar.ofNat (ty := .Usize) f hfm) (lo25 s)).set
        (UScalar.ofNat (ty := .Usize) (f + 1) hf1) (hi25 s)) := by
  have e : (X.set (UScalar.ofNat (ty := .Usize) f hfm) X.val[f]!).set
      (UScalar.ofNat (ty := .Usize) (f + 1) hf1) X.val[f + 1]! = X := by
    apply arr4_ext
    intro k hk
    simp only [get_set4 _ _ _ k hk, usize_val]
    split_ifs <;> (subst_vars; rfl)
  have h := store_at_inv s X f hfm hf1 hf 25 0 (by rw [cMax_usize]; omega) X.val[f]!
    X.val[f + 1]! rfl (fun _ h => absurd h (by omega))
  rw [e] at h
  exact h

/-- The four-state NEON permutation with FEAT_SHA3 is the portable Keccak-f[1600] on each
state. -/
theorem x4_eq (X : States) :
    ∃ r, simd.neon.sha3.x4 X = ok r ∧
      ∀ k, k < 4 → permutation.keccak_f1600_portable X.val[k]! = ok r.val[k]! := by
  unfold simd.neon.sha3.x4
  obtain ⟨S1, hS1, hlo1, hhi1⟩ := load_ok X.val[0]! X.val[1]!
  obtain ⟨t1, ht1, hl1, hh1⟩ := nrounds_both 24 0 S1
  simp (disch := decide) only [index_ok, usize_val, bind_ok, hS1, x4_loop0_eq, ht1]
  rw [store_at_ok t1 X 0 (by decide) (by decide) (by decide), bind_ok]
  simp (disch := decide) only [index_ok, usize_val, bind_ok, get_set4, Nat.reduceAdd,
    Nat.reduceEqDiff, ite_false]
  obtain ⟨S2, hS2, hlo2, hhi2⟩ := load_ok X.val[2]! X.val[3]!
  obtain ⟨t2, ht2, hl2, hh2⟩ := nrounds_both 24 0 S2
  rw [hS2, bind_ok, x4_loop1_eq, ht2, bind_ok, store_at_ok t2 _ 2 (by decide) (by decide)
    (by decide)]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  rw [portable_eq]
  simp only [get_set4 _ _ _ k hk, usize_val]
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

end keccak_kmac.Neon

