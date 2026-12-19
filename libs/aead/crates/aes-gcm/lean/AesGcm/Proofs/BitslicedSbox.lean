import Aead.Spec.Tables

/-!
# Boyar and Peralta's S-box circuit

`sub_bytes` (`src/aes/bitsliced.rs`) computes FIPS 197 section 5.1.1's `SBOX()` on every octet at
once with a straight line of XOR, AND and NOT gates on 64-bit words. Bit `j` of each output word
depends only on bit `j` of the eight input words, so the circuit is a function on one octet. Here
it is a list of gates (`prog`) with an evaluator over any type that has the three operations, and
`sbox_circuit` checks that on `Bool` it is Table 4 for all 256 octets.

The check evaluates the circuit once on 256-bit numbers, each holding one input bit of all 256
octets (a truth table), so the kernel runs 127 gates on big numbers instead of 256 · 127 gates on
`Bool`: evaluating octet by octet takes the kernel most of a second per octet.
-/

namespace AesGcm.Bitsliced

/-- A gate of the circuit. Operands count back from the latest value of the environment; `not`
ignores its second operand. -/
inductive Gate where
  | xor (a b : Nat)
  | and (a b : Nat)
  | not (a b : Nat)

/-- A gate's output on an environment, latest value first. -/
def Gate.eval {α : Type} [Inhabited α] (xr nd : α → α → α) (nt : α → α) (env : List α) :
    Gate → α
  | .xor a b => xr env[a]! env[b]!
  | .and a b => nd env[a]! env[b]!
  | .not a _ => nt env[a]!

/-- The environment after running `gs`: each gate's output pushed on top. -/
def evalG {α : Type} [Inhabited α] (xr nd : α → α → α) (nt : α → α) (env : List α) :
    List Gate → List α
  | [] => env
  | g :: gs => evalG xr nd nt (g.eval xr nd nt env :: env) gs

/-- Boyar and Peralta's circuit as `sub_bytes` runs it, gate by gate; operands count back
from the latest value. -/
def prog : List Gate := [
  .xor 4 2,
  .xor 8 2,
  .xor 9 6,
  .xor 10 5,
  .xor 10 9,
  .xor 0 5,
  .xor 0 10,
  .xor 5 6,
  .xor 2 15,
  .xor 3 10,
  .xor 0 6,
  .xor 14 3,
  .xor 0 14,
  .xor 1 19,
  .xor 1 14,
  .xor 2 10,
  .xor 2 13,
  .xor 17 0,
  .xor 2 1,
  .xor 3 15,
  .xor 15 3,
  .xor 19 0,
  .xor 29 1,
  .and 15 10,
  .and 13 9,
  .xor 0 1,
  .and 19 26,
  .xor 0 3,
  .and 26 7,
  .and 19 23,
  .xor 0 1,
  .and 22 13,
  .xor 0 3,
  .and 30 16,
  .and 33 15,
  .xor 0 1,
  .and 32 20,
  .xor 0 3,
  .xor 12 2,
  .xor 11 1,
  .xor 9 4,
  .xor 8 3,
  .xor 3 28,
  .xor 3 23,
  .xor 3 22,
  .xor 3 22,
  .xor 3 2,
  .and 4 2,
  .xor 2 0,
  .and 2 0,
  .xor 0 6,
  .xor 6 5,
  .xor 8 4,
  .and 0 1,
  .xor 0 8,
  .xor 10 0,
  .xor 7 1,
  .and 11 0,
  .xor 0 2,
  .xor 10 1,
  .and 9 0,
  .xor 14 0,
  .xor 0 3,
  .xor 12 8,
  .xor 13 2,
  .xor 10 6,
  .xor 2 3,
  .and 1 54,
  .and 9 53,
  .and 14 69,
  .and 5 49,
  .and 9 65,
  .and 21 54,
  .and 9 56,
  .and 7 55,
  .and 12 59,
  .and 10 68,
  .and 18 66,
  .and 23 71,
  .and 14 77,
  .and 18 70,
  .and 30 72,
  .and 18 79,
  .and 16 82,
  .and 21 80,
  .xor 2 1,
  .xor 8 7,
  .xor 14 6,
  .xor 11 10,
  .xor 19 9,
  .xor 20 17,
  .xor 16 15,
  .xor 24 21,
  .xor 19 18,
  .xor 10 9,
  .xor 15 7,
  .xor 6 3,
  .xor 25 11,
  .xor 27 4,
  .xor 13 2,
  .xor 18 3,
  .xor 9 3,
  .xor 13 4,
  .xor 31 4,
  .xor 3 2,
  .xor 36 2,
  .xor 7 3,
  .not 5 0,
  .xor 12 0,
  .not 9 0,
  .xor 22 0,
  .xor 7 6,
  .xor 19 6,
  .xor 22 7,
  .xor 27 9,
  .not 2 0,
  .xor 12 0,
  .not 5 0,
  .xor 23 0
]

/-- Where `sub_bytes` finds each output word `q[b]` in the final environment. -/
def outIdx : List Nat := [8, 10, 4, 5, 6, 0, 2, 12]

theorem map_getElem! {α β : Type} [Inhabited α] [Inhabited β] (h : α → β)
    (hd : h default = default) (l : List α) (i : Nat) : (l.map h)[i]! = h l[i]! := by
  by_cases hi : i < l.length
  · simp [getElem!_pos, hi]
  · rw [getElem!_neg (l.map h) i (by simpa using hi), getElem!_neg l i hi, hd]

/-- A map that commutes with the three gates commutes with the circuit. -/
theorem evalG_map {α β : Type} [Inhabited α] [Inhabited β] (h : α → β) (hd : h default = default)
    {xr nd : α → α → α} {nt : α → α} {xr' nd' : β → β → β} {nt' : β → β}
    (hxr : ∀ a b, h (xr a b) = xr' (h a) (h b)) (hnd : ∀ a b, h (nd a b) = nd' (h a) (h b))
    (hnt : ∀ a, h (nt a) = nt' (h a)) (env : List α) (gs : List Gate) :
    (evalG xr nd nt env gs).map h = evalG xr' nd' nt' (env.map h) gs := by
  induction gs generalizing env with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalG]
    rw [ih]
    congr 2
    cases g <;> simp [Gate.eval, map_getElem! h hd, hxr, hnd, hnt]

/-- All ones in the 256 bits of a truth table. -/
def ones : Nat := 2 ^ 256 - 1

/-- `evalG` on truth tables, written so that the kernel computes each gate's output once: the
`casesOn` forces the value before it goes on the environment. -/
def evalN (env : List Nat) : List Gate → List Nat
  | [] => env
  | g :: gs => Nat.casesOn (motive := fun _ => List Nat)
      (g.eval (· ^^^ ·) (· &&& ·) (· ^^^ ones) env)
      (evalN (0 :: env) gs) (fun n => evalN ((n + 1) :: env) gs)

theorem evalN_eq (env : List Nat) (gs : List Gate) :
    evalN env gs = evalG (· ^^^ ·) (· &&& ·) (· ^^^ ones) env gs := by
  induction gs generalizing env with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalN, evalG]
    cases h : g.eval (· ^^^ ·) (· &&& ·) (· ^^^ ones) env <;> simp only [ih] <;> rfl

/-- The number whose bit `x` is `p x`, for `x < n`. -/
def build (p : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0

theorem testBit_build (p : Nat → Bool) (n y : Nat) : (build p n).testBit y = (decide (y < n) && p y) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    simp only [build, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hy : y = n
      · subst hy; simp [*]
      · have hn : n ≠ y := fun h => hy h.symm
        by_cases hy' : y < n
        · simp [hy', hn, show y < n + 1 by omega]
        · simp [hy', hn, show ¬ y < n + 1 by omega]
    · rw [ih]
      by_cases hy : y = n
      · subst hy; simp [*]
      · by_cases hy' : y < n
        · simp [hy', show y < n + 1 by omega]
        · simp [hy', show ¬ y < n + 1 by omega]

/-- Input word `b`'s truth table: bit `x` is bit `b` of the octet `x`. -/
def inTable (b : Nat) : Nat := build (fun x => x.testBit b) 256

/-- Output word `b`'s truth table: bit `x` is bit `b` of Table 4's `SBOX(x)`. -/
def outTable (b : Nat) : Nat := build (fun x => (Aead.Spec.Tables.sboxTable[x]!).toNat.testBit b) 256

theorem circuit_tables :
    outIdx.map (fun i => (evalN ((List.range 8).map inTable) prog)[i]!) =
      (List.range 8).map outTable := by
  decide +kernel

theorem testBit_ones (x : Nat) (hx : x < 256) : ones.testBit x = true := by
  rw [ones, Nat.testBit_two_pow_sub_one]
  simp [hx]

/-- Section 5.1.1: on the bits of an octet `x`, word `b` holding bit `b`, the circuit's output
word `b` is bit `b` of `SBOX(x)` (Table 4). -/
theorem sbox_circuit (x : Nat) (hx : x < 256) (b : Nat) (hb : b < 8) :
    (evalG Bool.xor Bool.and Bool.not ((List.range 8).map x.testBit) prog)[outIdx[b]!]! =
      (Aead.Spec.Tables.sboxTable[x]!).toNat.testBit b := by
  have hb' : b < outIdx.length := by simp [outIdx]; omega
  have h := congrArg (fun l => l[b]!) circuit_tables
  rw [getElem!_pos _ b (by simp [outIdx]; omega), getElem!_pos _ b (by simp; omega)] at h
  simp only [List.getElem_map, List.getElem_range] at h
  have h2 := congrArg (fun n => n.testBit x) h
  simp only [outTable, testBit_build, hx, decide_true, Bool.true_and] at h2
  rw [getElem!_pos outIdx b hb', ← h2, evalN_eq]
  have hd : (fun n : Nat => n.testBit x) default = default := by
    show Nat.testBit 0 x = false
    simp
  have hm := evalG_map (fun n : Nat => n.testBit x) hd
    (xr := (· ^^^ ·)) (nd := (· &&& ·)) (nt := (· ^^^ ones))
    (xr' := Bool.xor) (nd' := Bool.and) (nt' := Bool.not)
    (by intro a c; simp [Nat.testBit_xor]) (by intro a c; simp [Nat.testBit_and])
    (by intro a; simp only [Nat.testBit_xor, testBit_ones x hx, Bool.xor_true])
    ((List.range 8).map inTable) prog
  have he : ((List.range 8).map inTable).map (fun n : Nat => n.testBit x) =
      (List.range 8).map x.testBit := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp, inTable, testBit_build, hx, decide_true, Bool.true_and]
  rw [he] at hm
  rw [← hm, map_getElem! _ hd]

end AesGcm.Bitsliced
