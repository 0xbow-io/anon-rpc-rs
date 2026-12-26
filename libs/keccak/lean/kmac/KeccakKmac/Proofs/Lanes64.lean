/-
Lane `k` of 25 vectors of 64-bit lanes, for the AVX2 and simd128 backends, whose vector types
the x86_64 and WebAssembly extractions hold as their 64-bit elements (`Fin n → U64`, in
X86/TypesExternal.lean and Wasm32/TypesExternal.lean). Every intrinsic those backends call acts
on each element alone, so lane `k` of a vector computation is the scalar computation on lane `k`
of its operands. `rol_*` turn the rotations the backends write, a left shift by `r` ORed with a
right shift by `64 - r`, into the scalar `rotate_left` the portable round calls.
-/
import KeccakKmac.Proofs.NeonPlain

open Aeneas Aeneas.Std Result

namespace keccak_kmac.Lanes64

/-- Lane `k` of 25 vectors. -/
def ln25 {n : Nat} (k : Fin n) (s : Array (Fin n → U64) 25#usize) : Array U64 25#usize :=
  Array.from (s.val.map (fun v => v k)) (by simp)

theorem ln_getElem {n : Nat} (k : Fin n) (s : Array (Fin n → U64) 25#usize) (i : Nat)
    (h : i < 25) : s.val[i]! k = (ln25 k s).val[i]! := by
  have hl := s.property
  have hi : i < s.val.length := by simp [hl, h]
  simp only [ln25, Array.from_val, getElem!_pos s.val i hi,
    getElem!_pos (s.val.map (fun v => v k)) i (by simp [hl, h]), List.getElem_map]

theorem ln25_set {n : Nat} (k : Fin n) (s : Array (Fin n → U64) 25#usize) (i : Usize)
    (v : Fin n → U64) : ln25 k (s.set i v) = (ln25 k s).set i (v k) := by
  rw [Array.eq_iff]
  simp only [ln25, Array.from_val, Array.set_val_eq, List.map_set]

theorem ln25_make {n : Nat} (k : Fin n) (l : List (Fin n → U64))
    (h : l.length = (25#usize : Usize).val) :
    ln25 k (Array.make 25#usize l h) = Array.make 25#usize (l.map (fun v => v k)) (by simp [h]) := by
  rw [Array.eq_iff]
  simp only [ln25, Array.from_val, Array.make_val]

/-! Element-by-element operations, named so a proof keeps each one whole until it projects a
lane. -/

def vxor {n : Nat} (a b : Fin n → U64) : Fin n → U64 := fun k => a k ^^^ b k
def vor {n : Nat} (a b : Fin n → U64) : Fin n → U64 := fun k => a k ||| b k
def vand {n : Nat} (a b : Fin n → U64) : Fin n → U64 := fun k => a k &&& b k
def vnot {n : Nat} (a : Fin n → U64) : Fin n → U64 := fun k => ~~~(a k)
def vshl {n : Nat} (r : Nat) (a : Fin n → U64) : Fin n → U64 := fun k => ⟨(a k).bv <<< r⟩
def vshr {n : Nat} (r : Nat) (a : Fin n → U64) : Fin n → U64 := fun k => ⟨(a k).bv >>> r⟩
def vsplat {n : Nat} (x : U64) : Fin n → U64 := fun _ => x

theorem vxor_k {n : Nat} (a b : Fin n → U64) (k : Fin n) : vxor a b k = a k ^^^ b k := rfl
theorem vor_k {n : Nat} (a b : Fin n → U64) (k : Fin n) : vor a b k = a k ||| b k := rfl
theorem vand_k {n : Nat} (a b : Fin n → U64) (k : Fin n) : vand a b k = a k &&& b k := rfl
theorem vnot_k {n : Nat} (a : Fin n → U64) (k : Fin n) : vnot a k = ~~~(a k) := rfl
theorem vshl_k {n : Nat} (r : Nat) (a : Fin n → U64) (k : Fin n) :
    vshl r a k = ⟨(a k).bv <<< r⟩ := rfl
theorem vshr_k {n : Nat} (r : Nat) (a : Fin n → U64) (k : Fin n) :
    vshr r a k = ⟨(a k).bv >>> r⟩ := rfl
theorem vsplat_k {n : Nat} (x : U64) (k : Fin n) : (vsplat x : Fin n → U64) k = x := rfl

/-- A rotation as two shifts and an OR. -/
theorem rol_eq (x : U64) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    (⟨x.bv <<< r⟩ : U64) ||| ⟨x.bv >>> (64 - r)⟩ =
      core.num.U64.rotate_left x (U32.ofNat r (Nat.le_trans (Nat.le_of_lt h) (by decide))) := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.bv_or]
  simp only [core.num.U64.rotate_left, UScalar.rotate_left]
  rw [show (U32.ofNat r (Nat.le_trans (Nat.le_of_lt h) (by decide))).val = r from rfl,
    BitVec.rotateLeft_def]
  have e : r % UScalarTy.U64.numBits = r := Nat.mod_eq_of_lt h
  simp only [e]
  rfl

theorem u64_and_comm (a b : U64) : a &&& b = b &&& a := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.bv_and, BitVec.and_comm]

/-! The rotation amounts of the round, each in the literal form the extractions write. -/

theorem rol_1 (x : U64) :
    (⟨x.bv <<< 1⟩ : U64) ||| ⟨x.bv >>> 63⟩ = core.num.U64.rotate_left x 1#u32 :=
  rol_eq x 1 (by decide) (by decide)

theorem rol_2 (x : U64) :
    (⟨x.bv <<< 2⟩ : U64) ||| ⟨x.bv >>> 62⟩ = core.num.U64.rotate_left x 2#u32 :=
  rol_eq x 2 (by decide) (by decide)

theorem rol_3 (x : U64) :
    (⟨x.bv <<< 3⟩ : U64) ||| ⟨x.bv >>> 61⟩ = core.num.U64.rotate_left x 3#u32 :=
  rol_eq x 3 (by decide) (by decide)

theorem rol_6 (x : U64) :
    (⟨x.bv <<< 6⟩ : U64) ||| ⟨x.bv >>> 58⟩ = core.num.U64.rotate_left x 6#u32 :=
  rol_eq x 6 (by decide) (by decide)

theorem rol_8 (x : U64) :
    (⟨x.bv <<< 8⟩ : U64) ||| ⟨x.bv >>> 56⟩ = core.num.U64.rotate_left x 8#u32 :=
  rol_eq x 8 (by decide) (by decide)

theorem rol_10 (x : U64) :
    (⟨x.bv <<< 10⟩ : U64) ||| ⟨x.bv >>> 54⟩ = core.num.U64.rotate_left x 10#u32 :=
  rol_eq x 10 (by decide) (by decide)

theorem rol_14 (x : U64) :
    (⟨x.bv <<< 14⟩ : U64) ||| ⟨x.bv >>> 50⟩ = core.num.U64.rotate_left x 14#u32 :=
  rol_eq x 14 (by decide) (by decide)

theorem rol_15 (x : U64) :
    (⟨x.bv <<< 15⟩ : U64) ||| ⟨x.bv >>> 49⟩ = core.num.U64.rotate_left x 15#u32 :=
  rol_eq x 15 (by decide) (by decide)

theorem rol_18 (x : U64) :
    (⟨x.bv <<< 18⟩ : U64) ||| ⟨x.bv >>> 46⟩ = core.num.U64.rotate_left x 18#u32 :=
  rol_eq x 18 (by decide) (by decide)

theorem rol_20 (x : U64) :
    (⟨x.bv <<< 20⟩ : U64) ||| ⟨x.bv >>> 44⟩ = core.num.U64.rotate_left x 20#u32 :=
  rol_eq x 20 (by decide) (by decide)

theorem rol_21 (x : U64) :
    (⟨x.bv <<< 21⟩ : U64) ||| ⟨x.bv >>> 43⟩ = core.num.U64.rotate_left x 21#u32 :=
  rol_eq x 21 (by decide) (by decide)

theorem rol_25 (x : U64) :
    (⟨x.bv <<< 25⟩ : U64) ||| ⟨x.bv >>> 39⟩ = core.num.U64.rotate_left x 25#u32 :=
  rol_eq x 25 (by decide) (by decide)

theorem rol_27 (x : U64) :
    (⟨x.bv <<< 27⟩ : U64) ||| ⟨x.bv >>> 37⟩ = core.num.U64.rotate_left x 27#u32 :=
  rol_eq x 27 (by decide) (by decide)

theorem rol_28 (x : U64) :
    (⟨x.bv <<< 28⟩ : U64) ||| ⟨x.bv >>> 36⟩ = core.num.U64.rotate_left x 28#u32 :=
  rol_eq x 28 (by decide) (by decide)

theorem rol_36 (x : U64) :
    (⟨x.bv <<< 36⟩ : U64) ||| ⟨x.bv >>> 28⟩ = core.num.U64.rotate_left x 36#u32 :=
  rol_eq x 36 (by decide) (by decide)

theorem rol_39 (x : U64) :
    (⟨x.bv <<< 39⟩ : U64) ||| ⟨x.bv >>> 25⟩ = core.num.U64.rotate_left x 39#u32 :=
  rol_eq x 39 (by decide) (by decide)

theorem rol_41 (x : U64) :
    (⟨x.bv <<< 41⟩ : U64) ||| ⟨x.bv >>> 23⟩ = core.num.U64.rotate_left x 41#u32 :=
  rol_eq x 41 (by decide) (by decide)

theorem rol_43 (x : U64) :
    (⟨x.bv <<< 43⟩ : U64) ||| ⟨x.bv >>> 21⟩ = core.num.U64.rotate_left x 43#u32 :=
  rol_eq x 43 (by decide) (by decide)

theorem rol_44 (x : U64) :
    (⟨x.bv <<< 44⟩ : U64) ||| ⟨x.bv >>> 20⟩ = core.num.U64.rotate_left x 44#u32 :=
  rol_eq x 44 (by decide) (by decide)

theorem rol_45 (x : U64) :
    (⟨x.bv <<< 45⟩ : U64) ||| ⟨x.bv >>> 19⟩ = core.num.U64.rotate_left x 45#u32 :=
  rol_eq x 45 (by decide) (by decide)

theorem rol_55 (x : U64) :
    (⟨x.bv <<< 55⟩ : U64) ||| ⟨x.bv >>> 9⟩ = core.num.U64.rotate_left x 55#u32 :=
  rol_eq x 55 (by decide) (by decide)

theorem rol_56 (x : U64) :
    (⟨x.bv <<< 56⟩ : U64) ||| ⟨x.bv >>> 8⟩ = core.num.U64.rotate_left x 56#u32 :=
  rol_eq x 56 (by decide) (by decide)

theorem rol_61 (x : U64) :
    (⟨x.bv <<< 61⟩ : U64) ||| ⟨x.bv >>> 3⟩ = core.num.U64.rotate_left x 61#u32 :=
  rol_eq x 61 (by decide) (by decide)

theorem rol_62 (x : U64) :
    (⟨x.bv <<< 62⟩ : U64) ||| ⟨x.bv >>> 2⟩ = core.num.U64.rotate_left x 62#u32 :=
  rol_eq x 62 (by decide) (by decide)

/-- `n` rounds of a vector round from round index `i`, as `rounds` runs the portable one. -/
def vrounds {V : Type} (round : Array V 25#usize → U64 → Result (Array V 25#usize))
    (s : Array V 25#usize) (i : Nat) : Nat → Result (Array V 25#usize)
  | 0 => ok s
  | n + 1 => do
    let t ← round s permutation.RC.val[i]!
    vrounds round t (i + 1) n

/-- When lane `k` of the vector round follows the portable round, lane `k` of its rounds follows
the portable rounds. -/
theorem vrounds_ok {n : Nat} (round : Array (Fin n → U64) 25#usize → U64 →
      Result (Array (Fin n → U64) 25#usize)) (k : Fin n)
    (hr : ∀ s rc, ∃ t, round s rc = ok t ∧ permutation.round (ln25 k s) rc = ok (ln25 k t))
    (m : Nat) : ∀ (i : Nat) (s : Array (Fin n → U64) 25#usize),
    ∃ t, vrounds round s i m = ok t ∧ rounds (ln25 k s) i m = ok (ln25 k t) := by
  induction m with
  | zero => intro i s; exact ⟨s, rfl, rfl⟩
  | succ m ih =>
    intro i s
    obtain ⟨t, ht, ht'⟩ := hr s permutation.RC.val[i]!
    obtain ⟨u, hu, hu'⟩ := ih (i + 1) t
    exact ⟨u, by simp only [vrounds, ht, bind_ok, hu], by simp only [rounds, ht', bind_ok, hu']⟩

/-- The vector rounds give one result, whose every lane follows the portable rounds. -/
theorem vrounds_all {n : Nat} (round : Array (Fin n → U64) 25#usize → U64 →
      Result (Array (Fin n → U64) 25#usize))
    (hr : ∀ k s rc, ∃ t, round s rc = ok t ∧ permutation.round (ln25 k s) rc = ok (ln25 k t))
    (m i : Nat) (s : Array (Fin n → U64) 25#usize) (hn : 0 < n) :
    ∃ t, vrounds round s i m = ok t ∧ ∀ k, rounds (ln25 k s) i m = ok (ln25 k t) := by
  obtain ⟨t, ht, -⟩ := vrounds_ok round ⟨0, hn⟩ (hr ⟨0, hn⟩) m i s
  refine ⟨t, ht, fun k => ?_⟩
  obtain ⟨u, hu, hu'⟩ := vrounds_ok round k (hr k) m i s
  rw [ht] at hu
  obtain rfl : t = u := by simpa only [ok.injEq] using hu
  exact hu'

end keccak_kmac.Lanes64
