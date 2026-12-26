import KeccakKmac.Proofs.Node
import ArmA64.Lanes

/-!
# The SHA-3 node permutation

`simd::neon::sha3::lanes_0_to_3` (`src/simd/neon.rs`) keeps lane `i` of the state in lane 0 of
register `i` and runs each round with EOR3, RAX1, XAR and BCAX, the intrinsics defined in
`FunsExternal.lean` by the models of Arm's pseudocode in `lean/arm-a64`. Lane 0 of each
instruction's result is the scalar operation on lane 0 of its operands (`lo_*`), so lane 0 of
every register follows the portable round (`round_ok`), the last round follows the scalar node
permutation's (`round_lanes_ok`), and the permutation returns lanes 0 to 3 of the portable
Keccak-f[1600] (`neon_lanes_0_to_3_eq`), through `Node.lean`'s `lanes_0_to_3_eq`.
-/

open Aeneas Aeneas.Std Result
open ArmA64

namespace keccak_kmac.Neon

/-! ## Lane 0 of each instruction -/

/-- Lane 0 of a register as a Rust `u64`. -/
def lo (v : BitVec 128) : U64 := ⟨elem v 0 64⟩

theorem lanes64_elem (v : BitVec 128) : lanes64 (elem v 0 64) (elem v 1 64) = v := by bits

theorem split (v : BitVec 128) : ∃ a b, v = lanes64 a b := ⟨_, _, (lanes64_elem v).symm⟩

theorem lo_lanes64 (a b : BitVec 64) : lo (lanes64 a b) = ⟨a⟩ := by
  simp only [lo, elem_lanes64_0]

theorem lo_eor (x y : BitVec 128) : lo (ArmA64.veorq_u64 x y) = lo x ^^^ lo y := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.veorq_u64, EOR_lanes64, lo_lanes64, lo_lanes64, lo_lanes64]
  rfl

theorem lo_eor3 (x y z : BitVec 128) :
    lo (ArmA64.veor3q_u64 x y z) = lo x ^^^ lo y ^^^ lo z := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  obtain ⟨z0, z1, rfl⟩ := split z
  rw [ArmA64.veor3q_u64, EOR3_lanes64, lo_lanes64, lo_lanes64, lo_lanes64, lo_lanes64]
  rfl

theorem lo_rax1 (x y : BitVec 128) :
    lo (ArmA64.vrax1q_u64 x y) = lo x ^^^ core.num.U64.rotate_left (lo y) 1#u32 := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.vrax1q_u64, RAX1_lanes64, lo_lanes64, lo_lanes64, lo_lanes64,
    ROL_eq _ 1 (by decide) (by decide)]
  rfl

theorem ror_rotl (z : BitVec 64) (n : Nat) (h0 : 0 < n) (h : n < 64) :
    z.rotateRight n = z.rotateLeft (64 - n) := by
  bits_sym [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]

/-- XAR by `n` is the scalar `rotate_left` by `64 - n`. -/
theorem lo_xar (x y : BitVec 128) (n : Nat) (h0 : 0 < n) (h : n < 64) :
    lo (ArmA64.vxarq_u64 n x y) = core.num.U64.rotate_left (lo x ^^^ lo y)
      (U32.ofNat (64 - n) (Nat.le_trans (Nat.sub_le 64 n) (by decide))) := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  rw [ArmA64.vxarq_u64, XAR_lanes64, lo_lanes64, lo_lanes64, lo_lanes64, ROR_eq _ n h0 h,
    ror_rotl _ n h0 h]
  simp only [core.num.U64.rotate_left, UScalar.rotate_left, UScalar.mk.injEq]
  congr 1

/-- `chi!(a, b, c)` is `vbcaxq_u64(a, c, b)`, `a ^ (c & !b)`: the portable `a ^ (!b & c)`. -/
theorem lo_bcax (x y z : BitVec 128) :
    lo (ArmA64.vbcaxq_u64 x y z) = lo x ^^^ (~~~lo z &&& lo y) := by
  obtain ⟨x0, x1, rfl⟩ := split x
  obtain ⟨y0, y1, rfl⟩ := split y
  obtain ⟨z0, z1, rfl⟩ := split z
  rw [ArmA64.vbcaxq_u64, BCAX_lanes64, lo_lanes64, lo_lanes64, lo_lanes64, lo_lanes64,
    UScalar.eq_equiv_bv_eq, UScalar.bv_xor, UScalar.bv_and, UScalar.bv_not, BitVec.and_comm]

theorem lo_dup (v : U64) : lo (ArmA64.vdupq_n_u64 v.bv) = v := by
  rw [ArmA64.vdupq_n_u64, DUP64_lanes, lo_lanes64]

theorem lo_set0 (v : U64) (x : BitVec 128) : lo (ArmA64.vsetq_lane_u64 0 v.bv x) = v := by
  obtain ⟨x0, x1, rfl⟩ := split x
  rw [ArmA64.vsetq_lane_u64, INS64_lanes_0, lo_lanes64]

theorem get0 (x : BitVec 128) : (⟨ArmA64.vgetq_lane_u64 0 x⟩ : U64) = lo x := by
  obtain ⟨x0, x1, rfl⟩ := split x
  rw [ArmA64.vgetq_lane_u64, UMOV64_lanes_0, lo_lanes64]

/-! The intrinsics at the immediates the permutation passes, each `ok` of its model. -/

theorem eor_ok (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.veorq_u64 a b = ok (ArmA64.veorq_u64 a b) := rfl

theorem eor3_ok (a b c : BitVec 128) :
    core.core_arch.aarch64.neon.generated.veor3q_u64 a b c = ok (ArmA64.veor3q_u64 a b c) := rfl

theorem rax1_ok (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vrax1q_u64 a b = ok (ArmA64.vrax1q_u64 a b) := rfl

theorem bcax_ok (a b c : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vbcaxq_u64 a b c = ok (ArmA64.vbcaxq_u64 a b c) := rfl

theorem dup_ok (v : U64) :
    core.core_arch.arm_shared.neon.generated.vdupq_n_u64 v = ok (ArmA64.vdupq_n_u64 v.bv) := rfl

theorem set0_ok (a : U64) (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vsetq_lane_u64 0#i32 a v =
      ok (ArmA64.vsetq_lane_u64 0 a.bv v) := rfl

theorem get0_ok (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 0#i32 v = ok (lo v) := by
  rw [← get0]
  rfl

theorem xar_2 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 2#i32 a b = ok (ArmA64.vxarq_u64 2 a b) :=
  rfl

theorem xar_3 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 3#i32 a b = ok (ArmA64.vxarq_u64 3 a b) :=
  rfl

theorem xar_8 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 8#i32 a b = ok (ArmA64.vxarq_u64 8 a b) :=
  rfl

theorem xar_9 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 9#i32 a b = ok (ArmA64.vxarq_u64 9 a b) :=
  rfl

theorem xar_19 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 19#i32 a b = ok (ArmA64.vxarq_u64 19 a b) :=
  rfl

theorem xar_20 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 20#i32 a b = ok (ArmA64.vxarq_u64 20 a b) :=
  rfl

theorem xar_21 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 21#i32 a b = ok (ArmA64.vxarq_u64 21 a b) :=
  rfl

theorem xar_23 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 23#i32 a b = ok (ArmA64.vxarq_u64 23 a b) :=
  rfl

theorem xar_25 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 25#i32 a b = ok (ArmA64.vxarq_u64 25 a b) :=
  rfl

theorem xar_28 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 28#i32 a b = ok (ArmA64.vxarq_u64 28 a b) :=
  rfl

theorem xar_36 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 36#i32 a b = ok (ArmA64.vxarq_u64 36 a b) :=
  rfl

theorem xar_37 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 37#i32 a b = ok (ArmA64.vxarq_u64 37 a b) :=
  rfl

theorem xar_39 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 39#i32 a b = ok (ArmA64.vxarq_u64 39 a b) :=
  rfl

theorem xar_43 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 43#i32 a b = ok (ArmA64.vxarq_u64 43 a b) :=
  rfl

theorem xar_44 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 44#i32 a b = ok (ArmA64.vxarq_u64 44 a b) :=
  rfl

theorem xar_46 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 46#i32 a b = ok (ArmA64.vxarq_u64 46 a b) :=
  rfl

theorem xar_49 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 49#i32 a b = ok (ArmA64.vxarq_u64 49 a b) :=
  rfl

theorem xar_50 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 50#i32 a b = ok (ArmA64.vxarq_u64 50 a b) :=
  rfl

theorem xar_54 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 54#i32 a b = ok (ArmA64.vxarq_u64 54 a b) :=
  rfl

theorem xar_56 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 56#i32 a b = ok (ArmA64.vxarq_u64 56 a b) :=
  rfl

theorem xar_58 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 58#i32 a b = ok (ArmA64.vxarq_u64 58 a b) :=
  rfl

theorem xar_61 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 61#i32 a b = ok (ArmA64.vxarq_u64 61 a b) :=
  rfl

theorem xar_62 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 62#i32 a b = ok (ArmA64.vxarq_u64 62 a b) :=
  rfl

theorem xar_63 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vxarq_u64 63#i32 a b = ok (ArmA64.vxarq_u64 63 a b) :=
  rfl

/-! ## Lane 0 of the state -/

/-- Lane 0 of each register: the scalar state the registers hold. -/
def lo25 (s : Array (BitVec 128) 25#usize) : Array U64 25#usize :=
  Array.from (s.val.map lo) (by simp)

theorem lo_getElem (s : Array (BitVec 128) 25#usize) (i : Nat) (h : i < 25) :
    lo s.val[i]! = (lo25 s).val[i]! := by
  have hl := s.property
  have hi : i < s.val.length := by simp [hl, h]
  simp only [lo25, Array.from_val, getElem!_pos s.val i hi,
    getElem!_pos (s.val.map lo) i (by simp [hl, h]), List.getElem_map]

theorem lo25_set (s : Array (BitVec 128) 25#usize) (i : Usize) (v : BitVec 128) :
    lo25 (s.set i v) = (lo25 s).set i (lo v) := by
  rw [Array.eq_iff]
  simp only [lo25, Array.from_val, Array.set_val_eq, List.map_set]

theorem lo25_make (l : List (BitVec 128)) (h : l.length = (25#usize : Usize).val) :
    lo25 (Array.make 25#usize l h) = Array.make 25#usize (l.map lo) (by simp [h]) := by
  rw [Array.eq_iff]
  simp only [lo25, Array.from_val, Array.make_val]

/-! ## Theta, rho and pi -/

theorem theta_rho_pi_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.sha3.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
        ok (lo25 b) := by
  unfold simd.neon.sha3.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok, eor3_ok, rax1_ok,
    xar_2, xar_3, xar_8, xar_9, xar_19, xar_20, xar_21, xar_23, xar_25, xar_28,
    xar_36, xar_37, xar_39, xar_43, xar_44, xar_46, xar_49, xar_50, xar_54, xar_56, xar_58, xar_61,
    xar_62, xar_63, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_make, List.map_cons, List.map_nil, lo_eor, lo_eor3, lo_rax1,
    lo_xar, Nat.reduceSub, lo_getElem, Array.make_val, List.getElem!_cons_zero,
    List.getElem!_cons_succ]

/-! ## Chi and iota -/

theorem chi_loop_step' (s b : Array (BitVec 128) 25#usize) (row : Usize) :
    simd.neon.sha3.chi_iota_loop s b row =
      (simd.neon.sha3.chi_iota_loop.body b s row >>= fun r =>
        match r with
        | ControlFlow.cont (s', row') => simd.neon.sha3.chi_iota_loop s' b row'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', row'⟩ | x <;> rfl

theorem chi_iota_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.sha3.chi_iota s b rc = ok t ∧
      permutation.chi_iota (lo25 s) (lo25 b) rc = ok (lo25 t) := by
  unfold simd.neon.sha3.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.sha3.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bcax_ok]
  simp only [bind_ok, eor_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_set, lo_eor, lo_dup, lo_bcax, lo_getElem]

/-! ## The rounds -/

theorem round_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.sha3.round s rc = ok t ∧ permutation.round (lo25 s) rc = ok (lo25 t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_ok s
  obtain ⟨t, ht, ht'⟩ := chi_iota_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.sha3.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
      ok (lo25 b) from hb']
    simpa only [bind_ok] using ht'

/-- The last round agrees with the scalar node permutation's on every lane. -/
theorem round_lanes_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.sha3.round_lanes_0_to_3 s rc = ok t ∧
      scalar.round_lanes_0_to_3 (lo25 s) rc = ok (lo25 t) := by
  unfold simd.neon.sha3.round_lanes_0_to_3 scalar.round_lanes_0_to_3
  simp (disch := decide) only [index_ok, update_ok, usize_val, lift_eq, bind_ok, eor_ok, eor3_ok,
    rax1_ok, bcax_ok, dup_ok, xar_20, xar_21, xar_43, xar_50, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_set, lo_eor, lo_eor3, lo_rax1, lo_xar, Nat.reduceSub,
    lo_bcax, lo_dup, lo_getElem, rotl0]

/-- `n` rounds of the NEON round from round index `i`. -/
def nrounds (s : Array (BitVec 128) 25#usize) (i : Nat) :
    Nat → Result (Array (BitVec 128) 25#usize)
  | 0 => ok s
  | n + 1 => do
    let t ← simd.neon.sha3.round s permutation.RC.val[i]!
    nrounds t (i + 1) n

theorem nrounds_ok (n : Nat) : ∀ (i : Nat) (s : Array (BitVec 128) 25#usize),
    ∃ t, nrounds s i n = ok t ∧ rounds (lo25 s) i n = ok (lo25 t) := by
  induction n with
  | zero => intro i s; exact ⟨s, rfl, rfl⟩
  | succ n ih =>
    intro i s
    obtain ⟨t, ht, ht'⟩ := round_ok s permutation.RC.val[i]!
    obtain ⟨u, hu, hu'⟩ := ih (i + 1) t
    exact ⟨u, by simp only [nrounds, ht, bind_ok, hu], by simp only [rounds, ht', bind_ok, hu']⟩

theorem loop1_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.sha3.lanes_0_to_3_loop1 s index =
      (simd.neon.sha3.lanes_0_to_3_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.sha3.lanes_0_to_3_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.lanes_0_to_3_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem loop1_23 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.lanes_0_to_3_loop1 s 23#usize = ok s := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok]

theorem loop1_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.lanes_0_to_3_loop1 s 12#usize = nrounds s 12 11 := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, loop1_23]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

/-- The loop runs rounds 1 to 22, eleven per iteration. -/
theorem loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.lanes_0_to_3_loop1 s 1#usize = nrounds s 1 22 := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, loop1_12]
  simp only [nrounds, Nat.reduceAdd]

/-! ## The state's registers -/

theorem loop0_step (u : BitVec 128) (state : Array U64 25#usize) (s : Array (BitVec 128) 25#usize)
    (i : Usize) :
    simd.neon.sha3.lanes_0_to_3_loop0 u state s i =
      (simd.neon.sha3.lanes_0_to_3_loop0.body u state s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.neon.sha3.lanes_0_to_3_loop0 u state s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.lanes_0_to_3_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

/-- The first loop puts lane `i` of the state in lane 0 of register `i`. -/
theorem loop0_ok (u : BitVec 128) (state : Array U64 25#usize) :
    ∃ t, simd.neon.sha3.lanes_0_to_3_loop0 u state (Array.repeat 25#usize u) 0#usize = ok t ∧
      lo25 t = state := by
  iterate 26
    rw [loop0_step]
    simp (disch := decide) only [simd.neon.sha3.lanes_0_to_3_loop0.body, permutation.LANES,
      index_ok, update_ok, usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, bind_ok,
      Nat.reduceAdd, bind_tc_ok, set0_ok]
  simp only [ok.injEq, exists_eq_left']
  simp only [lo25_set, lo_set0]
  have hl : state.val.length = 25 := state.property
  rw [Array.eq_iff]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    all_goals first
      | (exfalso; rw [hl] at h2; omega)
      | simp [lo25, Array.set_val_eq, getElem!_pos, hl]

/-! ## The permutation -/

/-- The NEON permutation returns lanes 0 to 3 of the scalar node permutation. -/
theorem neon_scalar_eq {γ : Type} (state : Array U64 25#usize)
    (g : Array U64 4#usize → Result γ) :
    (do let r ← simd.neon.sha3.lanes_0_to_3 state; g r)
      = (do let r ← scalar.keccak_f1600_lanes_0_to_3 state; g r.1) := by
  unfold simd.neon.sha3.lanes_0_to_3 scalar.keccak_f1600_lanes_0_to_3
  obtain ⟨S0, h0, hS0⟩ := loop0_ok (ArmA64.vdupq_n_u64 (0#u64 : U64).bv) state
  subst hS0
  obtain ⟨s2, h2, h2'⟩ := round_ok S0 permutation.RC.val[0]!
  obtain ⟨s3, h3, h3'⟩ := nrounds_ok 22 1 s2
  obtain ⟨s4, h4, h4'⟩ := round_lanes_ok s3 permutation.RC.val[23]!
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [dup_ok,
    bind_ok, h0, index_ok, usize_val, usize_sub, Nat.reduceSub,
    permutation.KECCAK_F1600_ROUNDS, scalar.round, h2, h2', loop1_eq, n_loop_eq, h3, h3', h4,
    h4', get0_ok, lo_getElem, bind_tc_ok]

/-- The NEON permutation returns lanes 0 to 3 of the portable Keccak-f[1600]. -/
theorem neon_lanes_0_to_3_eq {γ : Type} (state : Array U64 25#usize)
    (g : Array U64 4#usize → Result γ) :
    (do let r ← simd.neon.sha3.lanes_0_to_3 state; g r)
      = (do
        let t ← permutation.keccak_f1600_portable state
        g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
  exact (neon_scalar_eq state g).trans (lanes_0_to_3_eq state g)

end keccak_kmac.Neon
