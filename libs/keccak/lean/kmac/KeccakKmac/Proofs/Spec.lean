/-
The portable permutation on the extracted code equals FIPS 202's Keccak-p[1600, n_r]: one round of
`src/permutation.rs` is the lane-level round `rndL` of `Keccak.Lanes` (`round_spec`), and the
portable Keccak-f[1600] is `keccakPL 24` (`portable_spec`), which `Keccak.Lanes.keccakP_ofLanes`
proves equal to the bit-level `keccakP1600` of FIPS 202 section 3.3.
-/
import KeccakKmac.Proofs.Node
import Keccak.Lanes

open Aeneas Aeneas.Std Result
open Keccak.Lanes

namespace keccak_kmac.Spec

/-! ## Lanes of the extraction and lanes of the specification -/

/-- An extracted lane as the specification's lane word: the same 64 bits. -/
def toW (x : U64) : UInt64 := UInt64.ofBitVec x.bv

/-- A specification lane word as an extracted lane. -/
def ofW (a : UInt64) : U64 := ⟨a.toBitVec⟩

/-- The extracted state as the specification's lanes, lane `i` at index `i` (`5y + x`). -/
def toL (s : Array U64 25#usize) : Lanes := Vector.ofFn fun i => toW (s.val[i.val]!)

/-- The specification's lanes as an extracted state. -/
def ofL (A : Lanes) : Array U64 25#usize := Array.make 25#usize (A.toList.map ofW) (by simp)

theorem ofW_toW (x : U64) : ofW (toW x) = x := rfl

theorem ofW_xor (a b : UInt64) : ofW (a ^^^ b) = ofW a ^^^ ofW b := rfl

theorem ofW_and (a b : UInt64) : ofW (a &&& b) = ofW a &&& ofW b := rfl

theorem ofW_not (a : UInt64) : ofW (~~~a) = ~~~ofW a := rfl

theorem rotl_toBitVec (a r : UInt64) (hr : r.toNat < 64) :
    (rotl a r).toBitVec = a.toBitVec.rotateLeft r.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have h := bit_rotl a r hr hz
  simp only [bit] at h
  rw [h, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
  by_cases hzr : z < r.toNat
  · simp only [hzr, ite_true]; congr 1; omega
  · simp only [hzr, ite_false, hz, decide_true, Bool.true_and]; congr 1; omega

theorem ofW_rotl (a r : UInt64) (hr : r.toNat < 64) :
    ofW (rotl a r) = core.num.U64.rotate_left (ofW a) ⟨BitVec.ofNat 32 r.toNat⟩ := by
  simp only [ofW, core.num.U64.rotate_left, UScalar.rotate_left, rotl_toBitVec a r hr]
  congr 2
  simp [UScalar.val]
  omega

/-! ## One round -/

theorem val25 (s : Array U64 25#usize) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 a22 a23 a24, s.val = [a0, a1, a2, a3, a4, a5, a6,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] := by
  have h : s.val.length = 25 := Array.length_eq s
  match hs : s.val, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, rfl⟩

/-- ι with the constant `c`. -/
def iotaC (A : Lanes) (c : UInt64) : Lanes := A.set 0 (A[0] ^^^ c)

theorem toL_val (s : Array U64 25#usize) (l : List U64) (hs : s.val = l) (i : Fin 25) :
    (toL s)[i] = toW l[i.val]! := by
  simp [toL, hs]

theorem toL_eq (s : Array U64 25#usize) {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    a17 a18 a19 a20 a21 a22 a23 a24 : U64} (hs : s.val = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24]) :
    toL s = #v[toW a0, toW a1, toW a2, toW a3, toW a4, toW a5, toW a6, toW a7, toW a8, toW a9,
      toW a10, toW a11, toW a12, toW a13, toW a14, toW a15, toW a16, toW a17, toW a18, toW a19,
      toW a20, toW a21, toW a22, toW a23, toW a24] := by
  apply Vector.ext
  intro i hi
  simp only [toL, Vector.getElem_ofFn, hs]
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem chiL_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : UInt64) :
    chiL #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] = #v[x0 ^^^ (~~~x1 &&& x2), x1 ^^^ (~~~x2 &&& x3), x2 ^^^ (~~~x3 &&& x4), x3 ^^^ (~~~x4 &&& x0), x4 ^^^ (~~~x0 &&& x1), x5 ^^^ (~~~x6 &&& x7), x6 ^^^ (~~~x7 &&& x8), x7 ^^^ (~~~x8 &&& x9), x8 ^^^ (~~~x9 &&& x5), x9 ^^^ (~~~x5 &&& x6), x10 ^^^ (~~~x11 &&& x12), x11 ^^^ (~~~x12 &&& x13), x12 ^^^ (~~~x13 &&& x14), x13 ^^^ (~~~x14 &&& x10), x14 ^^^ (~~~x10 &&& x11), x15 ^^^ (~~~x16 &&& x17), x16 ^^^ (~~~x17 &&& x18), x17 ^^^ (~~~x18 &&& x19), x18 ^^^ (~~~x19 &&& x15), x19 ^^^ (~~~x15 &&& x16), x20 ^^^ (~~~x21 &&& x22), x21 ^^^ (~~~x22 &&& x23), x22 ^^^ (~~~x23 &&& x24), x23 ^^^ (~~~x24 &&& x20), x24 ^^^ (~~~x20 &&& x21)] := rfl

theorem iotaC_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 c : UInt64) :
    iotaC #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] c = #v[x0 ^^^ c, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] := rfl

theorem map_ofW (l : List UInt64) (v : Vector UInt64 25) (h : v.toList = l) :
    v.toList.map ofW = l.map ofW := by rw [h]

set_option maxHeartbeats 1000000 in
theorem chi_spec (a b : Array U64 25#usize) (rc : U64) :
    permutation.chi_iota a b rc = ok (ofL (iotaC (chiL (toL b)) (toW rc))) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, ha⟩ := val25 a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, b24, hb⟩ := val25 b
  unfold permutation.chi_iota
  iterate 6
    rw [chi_loop_step]
    simp (disch := decide) only [permutation.chi_iota_loop.body, permutation.LANES, index_ok,
      update_ok, usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok,
      Nat.reduceAdd, bind_tc_ok]
  simp only [Result.ok.injEq]
  refine Aeneas.Std.Array.ext _ _ ?_
  simp only [Array.set_val_eq, usize_val, ha, hb, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  simp only [ofL, Array.make_val, toL_eq b hb, chiL_eq, iotaC_eq, Vector.toList_mk,
    List.map_cons, List.map_nil, ofW_xor, ofW_and, ofW_not, ofW_toW]
  done

theorem prt_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : UInt64) :
    piL (rhoL (thetaL #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24])) = #v[rotl (x0 ^^^ (((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) ^^^ rotl ((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) 1)) 0, rotl (x6 ^^^ (((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) ^^^ rotl ((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) 1)) 44, rotl (x12 ^^^ (((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) ^^^ rotl ((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) 1)) 43, rotl (x18 ^^^ (((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) ^^^ rotl ((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) 1)) 21, rotl (x24 ^^^ (((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) ^^^ rotl ((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) 1)) 14, rotl (x3 ^^^ (((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) ^^^ rotl ((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) 1)) 28, rotl (x9 ^^^ (((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) ^^^ rotl ((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) 1)) 20, rotl (x10 ^^^ (((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) ^^^ rotl ((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) 1)) 3, rotl (x16 ^^^ (((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) ^^^ rotl ((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) 1)) 45, rotl (x22 ^^^ (((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) ^^^ rotl ((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) 1)) 61, rotl (x1 ^^^ (((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) ^^^ rotl ((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) 1)) 1, rotl (x7 ^^^ (((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) ^^^ rotl ((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) 1)) 6, rotl (x13 ^^^ (((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) ^^^ rotl ((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) 1)) 25, rotl (x19 ^^^ (((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) ^^^ rotl ((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) 1)) 8, rotl (x20 ^^^ (((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) ^^^ rotl ((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) 1)) 18, rotl (x4 ^^^ (((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) ^^^ rotl ((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) 1)) 27, rotl (x5 ^^^ (((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) ^^^ rotl ((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) 1)) 36, rotl (x11 ^^^ (((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) ^^^ rotl ((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) 1)) 10, rotl (x17 ^^^ (((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) ^^^ rotl ((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) 1)) 15, rotl (x23 ^^^ (((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) ^^^ rotl ((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) 1)) 56, rotl (x2 ^^^ (((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) ^^^ rotl ((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) 1)) 62, rotl (x8 ^^^ (((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) ^^^ rotl ((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) 1)) 55, rotl (x14 ^^^ (((((x3 ^^^ x8) ^^^ x13) ^^^ x18) ^^^ x23) ^^^ rotl ((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) 1)) 39, rotl (x15 ^^^ (((((x4 ^^^ x9) ^^^ x14) ^^^ x19) ^^^ x24) ^^^ rotl ((((x1 ^^^ x6) ^^^ x11) ^^^ x16) ^^^ x21) 1)) 41, rotl (x21 ^^^ (((((x0 ^^^ x5) ^^^ x10) ^^^ x15) ^^^ x20) ^^^ rotl ((((x2 ^^^ x7) ^^^ x12) ^^^ x17) ^^^ x22) 1)) 2] := rfl

theorem mk_rotateLeft_zero (x : U64) : (⟨x.bv.rotateLeft 0⟩ : U64) = x := by
  have h := rotl0 x
  simp only [core.num.U64.rotate_left, UScalar.rotate_left] at h
  exact h

theorem ofW_rotl' (a r : UInt64) (hr : r.toNat < 64) :
    ofW (rotl a r) = ⟨(ofW a).bv.rotateLeft r.toNat⟩ := by
  simp only [ofW, rotl_toBitVec a r hr]

theorem u32_val (a : Nat) {ha} : (UScalar.ofNat (ty := .U32) a ha).val = a := rfl

theorem rotate_left_mk (x : U64) (n : U32) :
    core.num.U64.rotate_left x n = ⟨x.bv.rotateLeft n.val⟩ := rfl

set_option maxHeartbeats 2000000 in
theorem theta_rho_spec (s : Array U64 25#usize) :
    (do let d ← permutation.theta_effect s; permutation.rho_pi s d)
      = ok (ofL (piL (rhoL (thetaL (toL s))))) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, hs⟩ := val25 s
  simp (disch := decide) only [permutation.theta_effect, permutation.rho_pi, index_ok, usize_val,
    lift_eq, bind_tc_ok, bind_ok, Array.make_val, hs, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Result.ok.injEq]
  refine Aeneas.Std.Array.ext _ _ ?_
  simp only [ofL, Array.make_val, toL_eq s hs, prt_eq, Vector.toList_mk, List.map_cons,
    List.map_nil]
  simp (disch := decide) only [ofW_rotl', ofW_xor, ofW_toW, rotate_left_mk, u32_val,
    UInt64.reduceToNat, mk_rotateLeft_zero]
  done

theorem toL_ofL (A : Lanes) : toL (ofL A) = A := by
  apply Vector.ext
  intro i hi
  simp only [toL, ofL, Vector.getElem_ofFn, Array.make_val]
  rw [getElem!_pos (A.toList.map ofW) i (by simp only [List.length_map, Vector.length_toList]; omega)]
  simp only [List.getElem_map, Vector.getElem_toList]
  rfl

theorem ofL_toL (s : Array U64 25#usize) : ofL (toL s) = s := by
  refine Aeneas.Std.Array.ext _ _ ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, hs⟩ := val25 s
  simp only [ofL, Array.make_val, toL_eq s hs, Vector.toList_mk, List.map_cons, List.map_nil,
    ofW_toW, hs]

/-- The round on the extraction with the constant `rc`. -/
theorem round_eq (s : Array U64 25#usize) (rc : U64) :
    permutation.round s rc = ok (ofL (iotaC (chiL (piL (rhoL (thetaL (toL s))))) (toW rc))) := by
  have h := theta_rho_spec s
  simp only [permutation.round, ← Std.bind_assoc] at h ⊢
  rw [h, bind_ok, chi_spec, toL_ofL]

theorem rc_eq (i : Nat) (hi : i < 24) :
    toW (permutation.RC.val[i]!) = rcLane i := by
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Round `i` of the extraction is FIPS 202's `Rnd(A, i_r)` on lanes. -/
theorem round_spec (s : Array U64 25#usize) (i : Nat) (hi : i < 24) :
    permutation.round s (permutation.RC.val[i]!) = ok (ofL (rndL (toL s) i)) := by
  rw [round_eq, rc_eq i hi]
  rfl

theorem rounds_spec (n : Nat) : ∀ (i : Nat) (A : Lanes), i + n ≤ 24 →
    rounds (ofL A) i n = ok (ofL ((List.range' i n).foldl (fun A (k : Nat) => rndL A k) A)) := by
  induction n with
  | zero => intro i A _; rfl
  | succ n ih =>
    intro i A h
    simp only [rounds, round_spec _ i (by omega), bind_ok, toL_ofL, List.range'_succ,
      List.foldl_cons]
    exact ih (i + 1) _ (by omega)

/-- The extracted Keccak-p[1600, n_r] is FIPS 202's on lanes, for every round count up to 24: the
last `n` rounds of Keccak-f[1600]. -/
theorem keccak_p1600_spec (s : Array U64 25#usize) (n : Usize) (hn : n.val ≤ 24) :
    permutation.keccak_p1600 s n = ok (ofL (keccakPL n.val (toL s))) := by
  have hc : n.val ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  obtain ⟨m, hm, rfl⟩ : ∃ m, ∃ hm : m ≤ UScalar.cMax .Usize, n = UScalar.ofNat (ty := .Usize) m hm :=
    ⟨n.val, hc, UScalar.eq_of_val_eq (usize_val _).symm⟩
  rw [usize_val] at hn ⊢
  have hs : 24 - m ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  unfold permutation.keccak_p1600
  simp only [permutation.KECCAK_F1600_ROUNDS, massert, usize_le, hn, ite_true, bind_ok,
    usize_sub 24 m hn hs]
  rw [p_loop_eq m (24 - m) hs s (by omega), ← ofL_toL s, rounds_spec m (24 - m) _ (by omega),
    toL_ofL]
  simp only [keccakPL, List.range'_eq_map_range, List.foldl_map]
  congr 3
  funext A k
  congr 1
  omega

/-- The extracted portable Keccak-f[1600] is FIPS 202's `Keccak-p[1600, 24]` on lanes, which
`Keccak.Lanes.keccakP_ofLanes` carries to the bit-level `keccakP1600`. -/
theorem portable_spec (s : Array U64 25#usize) :
    permutation.keccak_f1600_portable s = ok (ofL (keccakPL 24 (toL s))) := by
  rw [portable_eq, ← ofL_toL s, rounds_spec 24 0 _ (by omega), toL_ofL]
  simp only [keccakPL, List.range_eq_range']
  congr 3
  funext A k
  congr 1
  omega

end keccak_kmac.Spec