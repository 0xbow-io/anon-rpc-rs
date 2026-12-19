/-
The XAR-only SHA-3 round that `--cfg keccak_neon_round="xar"` picks (`simd::neon::xar`): theta's
parities, its rotate and chi in plain Neon, and rho through `xar::xar`, one `XAR` instruction in
inline assembly that FunsExternal.lean defines by the instruction's model. Both lanes of every
register follow the portable round, so the module's one-, two- and four-state permutations and its
Keccak-256 node permutation are the portable ones (`x1_eq`, `x2_eq`, `x4_eq`,
`neon_lanes_0_to_3_eq`), and with `Spec.portable_spec` FIPS 202's Keccak-p[1600, 24]
(`x1_spec`, `x2_spec`, `x4_spec`). The loop and load and store proofs are the SHA-3 module's, on
this module's functions; the shared lane lemmas come from `keccak_kmac.Neon`.
-/
import KeccakKmac.Proofs.NeonPlain

open Aeneas Aeneas.Std Result
open ArmA64

namespace keccak_kmac.Neon.Xar

/-! ## `xar` at the rho offsets -/

theorem xx_2 (a b : BitVec 128) :
    simd.neon.xar.xar 2#u32 a b = ok (ArmA64.vxarq_u64 2 a b) :=
  rfl

theorem xx_3 (a b : BitVec 128) :
    simd.neon.xar.xar 3#u32 a b = ok (ArmA64.vxarq_u64 3 a b) :=
  rfl

theorem xx_8 (a b : BitVec 128) :
    simd.neon.xar.xar 8#u32 a b = ok (ArmA64.vxarq_u64 8 a b) :=
  rfl

theorem xx_9 (a b : BitVec 128) :
    simd.neon.xar.xar 9#u32 a b = ok (ArmA64.vxarq_u64 9 a b) :=
  rfl

theorem xx_19 (a b : BitVec 128) :
    simd.neon.xar.xar 19#u32 a b = ok (ArmA64.vxarq_u64 19 a b) :=
  rfl

theorem xx_20 (a b : BitVec 128) :
    simd.neon.xar.xar 20#u32 a b = ok (ArmA64.vxarq_u64 20 a b) :=
  rfl

theorem xx_21 (a b : BitVec 128) :
    simd.neon.xar.xar 21#u32 a b = ok (ArmA64.vxarq_u64 21 a b) :=
  rfl

theorem xx_23 (a b : BitVec 128) :
    simd.neon.xar.xar 23#u32 a b = ok (ArmA64.vxarq_u64 23 a b) :=
  rfl

theorem xx_25 (a b : BitVec 128) :
    simd.neon.xar.xar 25#u32 a b = ok (ArmA64.vxarq_u64 25 a b) :=
  rfl

theorem xx_28 (a b : BitVec 128) :
    simd.neon.xar.xar 28#u32 a b = ok (ArmA64.vxarq_u64 28 a b) :=
  rfl

theorem xx_36 (a b : BitVec 128) :
    simd.neon.xar.xar 36#u32 a b = ok (ArmA64.vxarq_u64 36 a b) :=
  rfl

theorem xx_37 (a b : BitVec 128) :
    simd.neon.xar.xar 37#u32 a b = ok (ArmA64.vxarq_u64 37 a b) :=
  rfl

theorem xx_39 (a b : BitVec 128) :
    simd.neon.xar.xar 39#u32 a b = ok (ArmA64.vxarq_u64 39 a b) :=
  rfl

theorem xx_43 (a b : BitVec 128) :
    simd.neon.xar.xar 43#u32 a b = ok (ArmA64.vxarq_u64 43 a b) :=
  rfl

theorem xx_44 (a b : BitVec 128) :
    simd.neon.xar.xar 44#u32 a b = ok (ArmA64.vxarq_u64 44 a b) :=
  rfl

theorem xx_46 (a b : BitVec 128) :
    simd.neon.xar.xar 46#u32 a b = ok (ArmA64.vxarq_u64 46 a b) :=
  rfl

theorem xx_49 (a b : BitVec 128) :
    simd.neon.xar.xar 49#u32 a b = ok (ArmA64.vxarq_u64 49 a b) :=
  rfl

theorem xx_50 (a b : BitVec 128) :
    simd.neon.xar.xar 50#u32 a b = ok (ArmA64.vxarq_u64 50 a b) :=
  rfl

theorem xx_54 (a b : BitVec 128) :
    simd.neon.xar.xar 54#u32 a b = ok (ArmA64.vxarq_u64 54 a b) :=
  rfl

theorem xx_56 (a b : BitVec 128) :
    simd.neon.xar.xar 56#u32 a b = ok (ArmA64.vxarq_u64 56 a b) :=
  rfl

theorem xx_58 (a b : BitVec 128) :
    simd.neon.xar.xar 58#u32 a b = ok (ArmA64.vxarq_u64 58 a b) :=
  rfl

theorem xx_61 (a b : BitVec 128) :
    simd.neon.xar.xar 61#u32 a b = ok (ArmA64.vxarq_u64 61 a b) :=
  rfl

theorem xx_62 (a b : BitVec 128) :
    simd.neon.xar.xar 62#u32 a b = ok (ArmA64.vxarq_u64 62 a b) :=
  rfl

theorem xx_63 (a b : BitVec 128) :
    simd.neon.xar.xar 63#u32 a b = ok (ArmA64.vxarq_u64 63 a b) :=
  rfl

/-! ## Lane 0 -/

set_option maxRecDepth 8000 in
theorem theta_rho_pi_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.xar.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
        ok (lo25 b) := by
  unfold simd.neon.xar.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok, shl_1, sri_1,
    xx_2, xx_3, xx_8, xx_9, xx_19, xx_20, xx_21, xx_23, xx_25, xx_28, xx_36, xx_37, xx_39, xx_43, xx_44, xx_46, xx_49, xx_50, xx_54, xx_56, xx_58, xx_61, xx_62, xx_63,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_make, List.map_cons, List.map_nil, lo_eor, lo_rolv, lo_xar,
    Nat.reduceSub, lo_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
    u64_xor_assoc]

theorem chi_loop_step' (s b : Array (BitVec 128) 25#usize) (row : Usize) :
    simd.neon.xar.chi_iota_loop s b row =
      (simd.neon.xar.chi_iota_loop.body b s row >>= fun r =>
        match r with
        | ControlFlow.cont (s', row') => simd.neon.xar.chi_iota_loop s' b row'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', row'⟩ | x <;> rfl

theorem chi_iota_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.xar.chi_iota s b rc = ok t ∧
      permutation.chi_iota (lo25 s) (lo25 b) rc = ok (lo25 t) := by
  unfold simd.neon.xar.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.xar.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bic_ok, eor_ok]
  simp only [bind_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_set, lo_eor, lo_dup, lo_bic, lo_getElem]

theorem round_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.xar.round s rc = ok t ∧ permutation.round (lo25 s) rc = ok (lo25 t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_ok s
  obtain ⟨t, ht, ht'⟩ := chi_iota_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.xar.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (lo25 s); permutation.rho_pi (lo25 s) d) =
      ok (lo25 b) from hb']
    simpa only [bind_ok] using ht'

set_option maxRecDepth 8000 in
/-- The last round agrees with the scalar node permutation's on every lane. -/
theorem round_lanes_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.xar.round_lanes_0_to_3 s rc = ok t ∧
      scalar.round_lanes_0_to_3 (lo25 s) rc = ok (lo25 t) := by
  unfold simd.neon.xar.round_lanes_0_to_3 scalar.round_lanes_0_to_3
  simp (disch := decide) only [index_ok, update_ok, usize_val, lift_eq, bind_ok, eor_ok, bic_ok,
    dup_ok, shl_1, sri_1, xx_20, xx_21, xx_43, xx_50, ok.injEq, exists_eq_left']
  simp (disch := decide) only [lo25_set, lo_eor, lo_rolv, lo_xar, Nat.reduceSub, lo_bic, lo_dup,
    lo_getElem, rotl0, u64_xor_assoc]

/-! ## Lane 1 -/

set_option maxRecDepth 8000 in
theorem theta_rho_pi_hi_ok (s : Array (BitVec 128) 25#usize) :
    ∃ b, simd.neon.xar.theta_rho_pi s = ok b ∧
      (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
        ok (hi25 b) := by
  unfold simd.neon.xar.theta_rho_pi permutation.theta_effect permutation.rho_pi
  simp (disch := decide) only [index_ok, usize_val, lift_eq, bind_ok, eor_ok, shl_1, sri_1,
    xx_2, xx_3, xx_8, xx_9, xx_19, xx_20, xx_21, xx_23, xx_25, xx_28, xx_36, xx_37, xx_39, xx_43, xx_44, xx_46, xx_49, xx_50, xx_54, xx_56, xx_58, xx_61, xx_62, xx_63,
    ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_make, List.map_cons, List.map_nil, hi_eor, hi_rolv, hi_xar,
    Nat.reduceSub, hi_getElem, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
    u64_xor_assoc]

theorem chi_iota_hi_ok (s b : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.xar.chi_iota s b rc = ok t ∧
      permutation.chi_iota (hi25 s) (hi25 b) rc = ok (hi25 t) := by
  unfold simd.neon.xar.chi_iota permutation.chi_iota
  iterate 6
    rw [chi_loop_step, chi_loop_step']
    simp (disch := decide) only [permutation.chi_iota_loop.body,
      simd.neon.xar.chi_iota_loop.body, permutation.LANES, index_ok, update_ok, usize_add,
      usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok, Nat.reduceAdd, bind_tc_ok,
      bic_ok, eor_ok]
  simp only [bind_ok, dup_ok, ok.injEq, exists_eq_left']
  simp (disch := decide) only [hi25_set, hi_eor, hi_dup, hi_bic, hi_getElem]

theorem round_hi_ok (s : Array (BitVec 128) 25#usize) (rc : U64) :
    ∃ t, simd.neon.xar.round s rc = ok t ∧ permutation.round (hi25 s) rc = ok (hi25 t) := by
  obtain ⟨b, hb, hb'⟩ := theta_rho_pi_hi_ok s
  obtain ⟨t, ht, ht'⟩ := chi_iota_hi_ok s b rc
  refine ⟨t, ?_, ?_⟩
  · simp only [simd.neon.xar.round, hb, bind_ok, ht]
  · simp only [permutation.round, ← Std.bind_assoc] at hb' ⊢
    rw [show (do let d ← permutation.theta_effect (hi25 s); permutation.rho_pi (hi25 s) d) =
      ok (hi25 b) from hb']
    simpa only [bind_ok] using ht'

/-! ## The rounds, the Keccak-256 node permutation and one state -/

/-- `n` rounds of the NEON round from round index `i`. -/
def nrounds (s : Array (BitVec 128) 25#usize) (i : Nat) :
    Nat → Result (Array (BitVec 128) 25#usize)
  | 0 => ok s
  | n + 1 => do
    let t ← simd.neon.xar.round s permutation.RC.val[i]!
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
    simd.neon.xar.lanes_0_to_3_loop1 s index =
      (simd.neon.xar.lanes_0_to_3_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.xar.lanes_0_to_3_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.lanes_0_to_3_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem loop1_23 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.lanes_0_to_3_loop1 s 23#usize = ok s := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok]

theorem loop1_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.lanes_0_to_3_loop1 s 12#usize = nrounds s 12 11 := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, loop1_23]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

/-- The loop runs rounds 1 to 22, eleven per iteration. -/
theorem loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.lanes_0_to_3_loop1 s 1#usize = nrounds s 1 22 := by
  rw [loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.lanes_0_to_3_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_sub,
    usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte,
    index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, loop1_12]
  simp only [nrounds, Nat.reduceAdd]

/-! ## The state's registers -/

theorem loop0_step (u : BitVec 128) (state : Array U64 25#usize) (s : Array (BitVec 128) 25#usize)
    (i : Usize) :
    simd.neon.xar.lanes_0_to_3_loop0 u state s i =
      (simd.neon.xar.lanes_0_to_3_loop0.body u state s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.neon.xar.lanes_0_to_3_loop0 u state s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.lanes_0_to_3_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

/-- The first loop puts lane `i` of the state in lane 0 of register `i`. -/
theorem loop0_ok (u : BitVec 128) (state : Array U64 25#usize) :
    ∃ t, simd.neon.xar.lanes_0_to_3_loop0 u state (Array.repeat 25#usize u) 0#usize = ok t ∧
      lo25 t = state := by
  iterate 26
    rw [loop0_step]
    simp (disch := decide) only [simd.neon.xar.lanes_0_to_3_loop0.body, permutation.LANES,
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
    (do let r ← simd.neon.xar.lanes_0_to_3 state; g r)
      = (do let r ← scalar.keccak_f1600_lanes_0_to_3 state; g r.1) := by
  unfold simd.neon.xar.lanes_0_to_3 scalar.keccak_f1600_lanes_0_to_3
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
    (do let r ← simd.neon.xar.lanes_0_to_3 state; g r)
      = (do
        let t ← permutation.keccak_f1600_portable state
        g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
  exact (neon_scalar_eq state g).trans (lanes_0_to_3_eq state g)

theorem x1_loop0_step (u : BitVec 128) (state : Array U64 25#usize)
    (s : Array (BitVec 128) 25#usize) (i : Usize) :
    simd.neon.xar.x1_loop0 u state s i =
      (simd.neon.xar.x1_loop0.body u state s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.neon.xar.x1_loop0 u state s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x1_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

/-- The first loop puts lane `i` of the state in lane 0 of register `i`. -/
theorem x1_loop0_ok (u : BitVec 128) (state : Array U64 25#usize) :
    ∃ t, simd.neon.xar.x1_loop0 u state (Array.repeat 25#usize u) 0#usize = ok t ∧
      lo25 t = state := by
  iterate 26
    rw [x1_loop0_step]
    simp (disch := decide) only [simd.neon.xar.x1_loop0.body, permutation.LANES,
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

theorem x1_loop1_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.xar.x1_loop1 s index =
      (simd.neon.xar.x1_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.xar.x1_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x1_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x1_loop1_24 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x1_loop1 s 24#usize = ok s := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
    Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]

theorem x1_loop1_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x1_loop1 s 12#usize = nrounds s 12 12 := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x1_loop1_24]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

/-- The loop runs the 24 rounds, twelve per iteration. -/
theorem x1_loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x1_loop1 s 0#usize = nrounds s 0 24 := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x1_loop1_12]
  simp only [nrounds, Nat.reduceAdd]

theorem x1_loop2_step (s : Array (BitVec 128) 25#usize) (state : Array U64 25#usize)
    (i : Usize) :
    simd.neon.xar.x1_loop2 state s i =
      (simd.neon.xar.x1_loop2.body s state i >>= fun r =>
        match r with
        | ControlFlow.cont (state', i') => simd.neon.xar.x1_loop2 state' s i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x1_loop2
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨state', i'⟩ | x <;> rfl

theorem x1_loop2_inv (s : Array (BitVec 128) 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize) (st : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → st.val[j]! = (lo25 s).val[j]!) →
      simd.neon.xar.x1_loop2 st s (UScalar.ofNat (ty := .Usize) i hi) = ok (lo25 s) := by
  induction n with
  | zero =>
    intro i hi st h hst
    rw [x1_loop2_step]
    simp only [simd.neon.xar.x1_loop2.body, permutation.LANES, usize_lt,
      show ¬ i < 25 by omega, ite_false, bind_tc_eq, bind_ok]
    congr 1
    rw [Array.eq_iff]
    have hl : st.val.length = 25 := st.property
    have hl' : (lo25 s).val.length = 25 := (lo25 s).property
    apply List.ext_getElem (by rw [hl, hl'])
    intro j h1 h2
    have e := hst j (by omega)
    rwa [getElem!_pos st.val j h1, getElem!_pos (lo25 s).val j h2] at e
  | succ n ih =>
    intro i hi st h hst
    have hlt : i < 25 := by omega
    have hidx : (UScalar.ofNat (ty := .Usize) i hi).val < (25#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [x1_loop2_step]
    simp only [simd.neon.xar.x1_loop2.body, permutation.LANES, usize_lt, hlt, ite_true,
      index_ok _ _ hidx, update_ok _ _ _ hidx, usize_val, usize_add i 1 hadd, bind_tc_eq,
      bind_ok, get0_ok]
    apply ih (i + 1) hadd _ (by omega)
    intro j hj
    have hl : st.val.length = 25 := st.property
    rw [Array.set_val_eq, usize_val, lo_getElem _ _ hlt]
    by_cases e : j = i
    · subst e
      rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_self]
    · rw [getElem!_pos _ j (by simp [hl]; omega), List.getElem_set_ne (Ne.symm e),
        ← getElem!_pos st.val j (by omega), hst j (by omega)]

/-- The last loop reads lane 0 of each register back into the state. -/
theorem x1_loop2_ok (state : Array U64 25#usize) (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x1_loop2 state s 0#usize = ok (lo25 s) :=
  x1_loop2_inv s 25 0 (by rw [cMax_usize]; omega) state rfl (fun _ h => absurd h (by omega))

/-- The NEON permutation with the XAR-only round is the portable Keccak-f[1600] on every lane. -/
theorem x1_eq (state : Array U64 25#usize) :
    simd.neon.xar.x1 state = permutation.keccak_f1600_portable state := by
  unfold simd.neon.xar.x1
  obtain ⟨S0, h0, hS0⟩ := x1_loop0_ok (ArmA64.vdupq_n_u64 (0#u64 : U64).bv) state
  obtain ⟨t, ht, ht'⟩ := nrounds_ok 24 0 S0
  simp only [dup_ok, bind_ok, h0, x1_loop1_eq, ht, x1_loop2_ok]
  rw [portable_eq, ← hS0, ht']


/-! ## Two and four states -/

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
    simd.neon.xar.x2_loop s index =
      (simd.neon.xar.x2_loop.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.xar.x2_loop s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x2_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x2_loop_24 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x2_loop s 24#usize = ok s := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
    Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]

theorem x2_loop_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x2_loop s 12#usize = nrounds s 12 12 := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x2_loop_24]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

theorem x2_loop_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x2_loop s 0#usize = nrounds s 0 24 := by
  rw [x2_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x2_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x2_loop_12]
  simp only [nrounds, Nat.reduceAdd]

theorem x2_eq (a b : Array U64 25#usize) :
    simd.neon.xar.x2 a b = (do
      let a' ← permutation.keccak_f1600_portable a
      let b' ← permutation.keccak_f1600_portable b
      ok (a', b')) := by
  unfold simd.neon.xar.x2
  obtain ⟨S, hS, hlo, hhi⟩ := load_ok a b
  obtain ⟨t, ht, hl, hh⟩ := nrounds_both 24 0 S
  simp only [hS, bind_ok, x2_loop_eq, ht, store_ok]
  rw [portable_eq, portable_eq, ← hlo, ← hhi, hl, bind_ok, hh, bind_ok]


/-! ## Four states, two per register -/

theorem x4_loop0_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.xar.x4_loop0 s index =
      (simd.neon.xar.x4_loop0.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.xar.x4_loop0 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x4_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x4_loop0_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x4_loop0 s 0#usize = nrounds s 0 24 := by
  have e24 : ∀ s, simd.neon.xar.x4_loop0 s 24#usize = ok s := by
    intro s
    rw [x4_loop0_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.xar.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
      Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]
  have e12 : ∀ s, simd.neon.xar.x4_loop0 s 12#usize = nrounds s 12 12 := by
    intro s
    rw [x4_loop0_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.xar.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
      usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
      Std.bind_assoc, e24]
    simp only [nrounds, Nat.reduceAdd, Std.bind_pure]
  rw [x4_loop0_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x4_loop0.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, e12]
  simp only [nrounds, Nat.reduceAdd]

theorem x4_loop1_step (s : Array (BitVec 128) 25#usize) (index : Usize) :
    simd.neon.xar.x4_loop1 s index =
      (simd.neon.xar.x4_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.xar.x4_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.xar.x4_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x4_loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.xar.x4_loop1 s 0#usize = nrounds s 0 24 := by
  have e24 : ∀ s, simd.neon.xar.x4_loop1 s 24#usize = ok s := by
    intro s
    rw [x4_loop1_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.xar.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
      Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]
  have e12 : ∀ s, simd.neon.xar.x4_loop1 s 12#usize = nrounds s 12 12 := by
    intro s
    rw [x4_loop1_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      simd.neon.xar.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
      usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
      Std.bind_assoc, e24]
    simp only [nrounds, Nat.reduceAdd, Std.bind_pure]
  rw [x4_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.xar.x4_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, e12]
  simp only [nrounds, Nat.reduceAdd]

theorem x4_eq (X : States) :
    ∃ r, simd.neon.xar.x4 X = ok r ∧
      ∀ k, k < 4 → permutation.keccak_f1600_portable X.val[k]! = ok r.val[k]! := by
  unfold simd.neon.xar.x4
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


/-- The XAR-only one-state permutation is FIPS 202's Keccak-p[1600, 24] on lanes. -/
theorem x1_spec (s : Array U64 25#usize) :
    simd.neon.xar.x1 s = ok (Spec.ofL (Keccak.Lanes.keccakPL 24 (Spec.toL s))) := by
  rw [x1_eq, Spec.portable_spec]

/-- The XAR-only two-state permutation is FIPS 202's Keccak-p[1600, 24] on each state. -/
theorem x2_spec (a b : Array U64 25#usize) :
    simd.neon.xar.x2 a b = ok (Spec.ofL (Keccak.Lanes.keccakPL 24 (Spec.toL a)),
      Spec.ofL (Keccak.Lanes.keccakPL 24 (Spec.toL b))) := by
  simp only [x2_eq, Spec.portable_spec, bind_ok]

/-- The XAR-only four-state permutation is FIPS 202's Keccak-p[1600, 24] on each state. -/
theorem x4_spec (X : States) :
    ∃ r, simd.neon.xar.x4 X = ok r ∧
      ∀ k, k < 4 → r.val[k]! = Spec.ofL (Keccak.Lanes.keccakPL 24 (Spec.toL X.val[k]!)) := by
  obtain ⟨r, hr, hk⟩ := x4_eq X
  refine ⟨r, hr, fun k h => ?_⟩
  have e := hk k h
  rw [Spec.portable_spec] at e
  simpa only [ok.injEq] using e.symm

end keccak_kmac.Neon.Xar
