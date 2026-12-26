/-
`keccak_f1600`, the permutation every sponge calls, on the extracted code: on aarch64 with
FEAT_SHA3 it runs `simd::neon::sha3::x1`, which keeps lane `i` of the state in lane 0 of register
`i`, runs 24 NEON rounds twelve per iteration, and reads lane 0 of each register back. Lane 0 of
every register follows the portable round (`Neon.nrounds_ok`), so `x1_eq` proves the NEON
permutation equal to the portable one on all 25 lanes, and `keccak_f1600_spec` proves the dispatch
equal to FIPS 202's Keccak-p[1600, 24] on lanes through `Spec.portable_spec`.
-/
import KeccakKmac.Proofs.Neon
import KeccakKmac.Proofs.Spec

open Aeneas Aeneas.Std Result
open ArmA64

namespace keccak_kmac.Neon

theorem x1_loop0_step (u : BitVec 128) (state : Array U64 25#usize)
    (s : Array (BitVec 128) 25#usize) (i : Usize) :
    simd.neon.sha3.x1_loop0 u state s i =
      (simd.neon.sha3.x1_loop0.body u state s i >>= fun r =>
        match r with
        | ControlFlow.cont (s', i') => simd.neon.sha3.x1_loop0 u state s' i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x1_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', i'⟩ | x <;> rfl

/-- The first loop puts lane `i` of the state in lane 0 of register `i`. -/
theorem x1_loop0_ok (u : BitVec 128) (state : Array U64 25#usize) :
    ∃ t, simd.neon.sha3.x1_loop0 u state (Array.repeat 25#usize u) 0#usize = ok t ∧
      lo25 t = state := by
  iterate 26
    rw [x1_loop0_step]
    simp (disch := decide) only [simd.neon.sha3.x1_loop0.body, permutation.LANES,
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
    simd.neon.sha3.x1_loop1 s index =
      (simd.neon.sha3.x1_loop1.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => simd.neon.sha3.x1_loop1 s' index'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x1_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem x1_loop1_24 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x1_loop1 s 24#usize = ok s := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_lt, usize_val,
    Nat.reduceLT, ↓reduceIte, bind_tc_eq, bind_ok]

theorem x1_loop1_12 (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x1_loop1 s 12#usize = nrounds s 12 12 := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x1_loop1_24]
  simp only [nrounds, Nat.reduceAdd, Std.bind_pure]

/-- The loop runs the 24 rounds, twelve per iteration. -/
theorem x1_loop1_eq (s : Array (BitVec 128) 25#usize) :
    simd.neon.sha3.x1_loop1 s 0#usize = nrounds s 0 24 := by
  rw [x1_loop1_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    simd.neon.sha3.x1_loop1.body, permutation.KECCAK_F1600_ROUNDS, usize_add, usize_lt,
    usize_val, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte, index_ok, bind_tc_eq, bind_ok,
    Std.bind_assoc, x1_loop1_12]
  simp only [nrounds, Nat.reduceAdd]

theorem x1_loop2_step (s : Array (BitVec 128) 25#usize) (state : Array U64 25#usize)
    (i : Usize) :
    simd.neon.sha3.x1_loop2 state s i =
      (simd.neon.sha3.x1_loop2.body s state i >>= fun r =>
        match r with
        | ControlFlow.cont (state', i') => simd.neon.sha3.x1_loop2 state' s i'
        | ControlFlow.done x => ok x) := by
  unfold simd.neon.sha3.x1_loop2
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨state', i'⟩ | x <;> rfl

theorem x1_loop2_inv (s : Array (BitVec 128) 25#usize) (n : Nat) :
    ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize) (st : Array U64 25#usize), i + n = 25 →
      (∀ j, j < i → st.val[j]! = (lo25 s).val[j]!) →
      simd.neon.sha3.x1_loop2 st s (UScalar.ofNat (ty := .Usize) i hi) = ok (lo25 s) := by
  induction n with
  | zero =>
    intro i hi st h hst
    rw [x1_loop2_step]
    simp only [simd.neon.sha3.x1_loop2.body, permutation.LANES, usize_lt,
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
    simp only [simd.neon.sha3.x1_loop2.body, permutation.LANES, usize_lt, hlt, ite_true,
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
    simd.neon.sha3.x1_loop2 state s 0#usize = ok (lo25 s) :=
  x1_loop2_inv s 25 0 (by rw [cMax_usize]; omega) state rfl (fun _ h => absurd h (by omega))

/-- The NEON permutation with FEAT_SHA3 is the portable Keccak-f[1600] on every lane. -/
theorem x1_eq (state : Array U64 25#usize) :
    simd.neon.sha3.x1 state = permutation.keccak_f1600_portable state := by
  unfold simd.neon.sha3.x1
  obtain ⟨S0, h0, hS0⟩ := x1_loop0_ok (ArmA64.vdupq_n_u64 (0#u64 : U64).bv) state
  obtain ⟨t, ht, ht'⟩ := nrounds_ok 24 0 S0
  simp only [dup_ok, bind_ok, h0, x1_loop1_eq, ht, x1_loop2_ok]
  rw [portable_eq, ← hS0, ht']

end keccak_kmac.Neon

namespace keccak_kmac.Spec

/-- `keccak_p1600` with 24 rounds is FIPS 202's Keccak-p[1600, 24] on lanes. -/
theorem keccak_p1600_24_spec (s : Array U64 25#usize) :
    permutation.keccak_p1600 s permutation.KECCAK_F1600_ROUNDS =
      ok (ofL (Keccak.Lanes.keccakPL 24 (toL s))) := by
  rw [← portable_spec]
  simp only [permutation.keccak_f1600_portable, bind_wipe_frames]

/-- `permute` is FIPS 202's Keccak-p[1600, 24] on lanes, whether or not the CPU has `FEAT_SHA3`:
the SHA-3 instructions' permutation and the portable one agree (`Neon.x1_eq`). -/
theorem permute_spec (s : Array U64 25#usize) :
    permutation.permute s = ok (ofL (Keccak.Lanes.keccakPL 24 (toL s))) := by
  have hp : permutation.keccak_p1600 s permutation.KECCAK_F1600_ROUNDS =
      permutation.keccak_f1600_portable s := by
    rw [keccak_p1600_24_spec, portable_spec]
  unfold permutation.permute simd.neon.keccak_f1600_sha3
  cases hc : cpuHasSha3 <;>
    simp only [simd.neon.sha3_available, hc, bind_ok, ite_true, Bool.false_eq_true, ite_false,
      massert, hp, Neon.x1_eq, portable_spec]

/-- `keccak_f1600` is FIPS 202's Keccak-p[1600, 24] on lanes: `permute`, then the stack wipe. -/
theorem keccak_f1600_spec (s : Array U64 25#usize) :
    permutation.keccak_f1600 s = ok (ofL (Keccak.Lanes.keccakPL 24 (toL s))) := by
  simp only [permutation.keccak_f1600, bind_wipe_frames, permute_spec]

/-- As `keccak_f1600_spec`, without the stack wipe. -/
theorem keccak_f1600_unwiped_spec (s : Array U64 25#usize) :
    permutation.keccak_f1600_unwiped s = ok (ofL (Keccak.Lanes.keccakPL 24 (toL s))) := by
  simp only [permutation.keccak_f1600_unwiped, permute_spec]

end keccak_kmac.Spec
