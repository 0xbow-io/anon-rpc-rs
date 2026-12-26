/-
# The aarch64 Adler-32 kernel

`arch::aarch64::adler32` (src/arch/aarch64.rs) sums whole 32-byte blocks in NEON registers, runs
of at most 173 blocks between reductions modulo 65521. Through the lane theorems of
`ArmA64.AdlerLanes`, `run_spec` gives a run's registers in closed form: lane `i` of the pairwise
sums is `runE`, of the sums before each block `runA`, and the columns `runC`. `run_identity` and
`blocks_run_spec` turn them into the run's byte sum and `L·S - isumFrom 0`, what RFC 1950's two
sums gain over the run (`fold_run`). `adler32_kernel` discharges `Adler32Kernel`, so
`adler32_rfc1950` holds for the shipped `adler32` with no premise.
-/
import Inflate.Proofs.Adler32
import Inflate.Proofs.Crc32Kernel
import ArmA64.AdlerLanes
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder
open ArmA64

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun p => f p + g p) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumTo (fun p => c * f p) n = c * sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, Nat.mul_add]

theorem sumTo_congr (f g : Nat → Nat) (n : Nat) (h : ∀ p < n, f p = g p) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih (fun p hp => h p (by omega)), h n (by omega)]

theorem sumTo_le (f : Nat → Nat) (c n : Nat) (h : ∀ p < n, f p ≤ c) :
    sumTo f n ≤ c * n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have := ih (fun p hp => h p (by omega)); have := h n (by omega)
    simp only [sumTo, Nat.mul_succ]; omega

theorem sumTo_front (f : Nat → Nat) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun p => f (p + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sumTo]; omega

/-- A list's sum, element by element. -/
theorem sum_sumTo (l : List Nat) : l.sum = sumTo (fun p => l.getD p 0) l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [List.length_cons, sumTo_front, List.sum_cons, ih]; simp

/-- An index-weighted sum, element by element. -/
theorem isumFrom_sumTo (k : Nat) (l : List Nat) :
    isumFrom k l = sumTo (fun p => (k + p) * l.getD p 0) l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons, sumTo_front, isumFrom, ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    congr 1
    apply sumTo_congr; intro p _; congr 1; omega

section Run

-- `x j p` is byte `p` of block `j`.
variable (x : Nat → Nat → Nat)

/-- Block `j`'s sum. -/
def blkSum (j : Nat) : Nat := sumTo (x j) 32

/-- The first `n` blocks' sum. -/
def runS (n : Nat) : Nat := sumTo (fun j => blkSum x j) n

/-- The first `n` blocks' sum, each byte weighted by its index in the run. -/
def runI (n : Nat) : Nat := sumTo (fun j => sumTo (fun p => (32 * j + p) * x j p) 32) n

/-- What block `j` adds to lane `i` of the pairwise sums: bytes `4i` to `4i + 3` of each half. -/
def egain (i j : Nat) : Nat := sumTo (fun q => x j (4 * i + q) + x j (16 + (4 * i + q))) 4

/-- Lane `i` of the pairwise sums after `n` blocks. -/
def runE (i n : Nat) : Nat := sumTo (egain x i) n

/-- Lane `i` of the sums of the pairwise sums before each block, after `n` blocks. -/
def runA (i n : Nat) : Nat := sumTo (runE x i) n

/-- Column `p`: byte `p` of every block, summed over `n` blocks. -/
def runC (p n : Nat) : Nat := sumTo (fun j => x j p) n

/-- The columns weighted by `32 - p`. -/
def runW (n : Nat) : Nat := sumTo (fun p => (32 - p) * runC x p n) 32

theorem egain_sum (j : Nat) : sumTo (fun i => egain x i j) 4 = blkSum x j := by
  simp only [egain, blkSum, sumTo, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add]; omega

theorem runE_sum (n : Nat) : sumTo (fun i => runE x i n) 4 = runS x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runE, runS, sumTo] at ih ⊢
    rw [← egain_sum x n]; simp only [sumTo]; omega

/-- The run's weighted sums and its index-weighted sum make up `32n` times its sum. -/
theorem run_identity (n : Nat) :
    32 * sumTo (fun i => runA x i n) 4 + runW x n + runI x n = 32 * n * runS x n := by
  induction n with
  | zero => simp [sumTo, runA, runW, runC, runI, runS]
  | succ n ih =>
    have hA : sumTo (fun i => runA x i (n + 1)) 4 = sumTo (fun i => runA x i n) 4 + runS x n := by
      rw [← runE_sum x n, ← sumTo_add]; rfl
    have hW : runW x (n + 1) = runW x n + sumTo (fun p => (32 - p) * x n p) 32 := by
      rw [runW, runW, ← sumTo_add]
      apply sumTo_congr; intro p _
      simp only [runC, sumTo, Nat.mul_add]
    have hI : runI x (n + 1) = runI x n + sumTo (fun p => (32 * n + p) * x n p) 32 := rfl
    have hS : runS x (n + 1) = runS x n + blkSum x n := rfl
    have hd : sumTo (fun p => (32 - p) * x n p) 32 + sumTo (fun p => (32 * n + p) * x n p) 32 =
        (32 * n + 32) * blkSum x n := by
      rw [← sumTo_add, blkSum, ← sumTo_mul]
      apply sumTo_congr; intro p hp
      rw [← Nat.add_mul]; congr 1; omega
    have hL : 32 * sumTo (fun i => runA x i (n + 1)) 4 + runW x (n + 1) + runI x (n + 1) =
        (32 * sumTo (fun i => runA x i n) 4 + runW x n + runI x n) + 32 * runS x n +
          (sumTo (fun p => (32 - p) * x n p) 32 + sumTo (fun p => (32 * n + p) * x n p) 32) := by
      rw [hA, hW, hI]; ring
    rw [hL, ih, hd, hS]; ring

/-! Bounds, every byte below 256. -/

variable (hx : ∀ j p, x j p ≤ 255)
include hx

theorem runC_le (p n : Nat) : runC x p n ≤ 255 * n := sumTo_le _ _ _ (fun j _ => hx j p)

theorem egain_le (i j : Nat) : egain x i j ≤ 2040 := by
  have := sumTo_le (fun q => x j (4 * i + q) + x j (16 + (4 * i + q))) 510 4
    (fun q _ => by have := hx j (4 * i + q); have := hx j (16 + (4 * i + q)); omega)
  unfold egain; omega

theorem runE_le (i n : Nat) : runE x i n ≤ 2040 * n :=
  sumTo_le _ _ _ (fun j _ => egain_le x hx i j)

theorem runA_le (i n : Nat) : runA x i n ≤ 1020 * n * n := by
  induction n with
  | zero => simp [runA, sumTo]
  | succ n ih =>
    have := runE_le x hx i n
    simp only [runA, sumTo] at ih ⊢
    have : 1020 * (n + 1) * (n + 1) = 1020 * n * n + 2040 * n + 1020 := by ring
    omega

end Run

theorem pair16 (a b : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vpadalq_u8 (vpaddlq_u8 a) b) 16 e =
      lane a 8 (2 * e) + lane a 8 (2 * e + 1) + lane b 8 (2 * e) + lane b 8 (2 * e + 1) := by
  rw [lane_vpadalq_u8 _ _ _ he, lane_vpaddlq_u8 _ _ he]
  have := lane_lt a 8 (2 * e); have := lane_lt a 8 (2 * e + 1)
  have := lane_lt b 8 (2 * e); have := lane_lt b 8 (2 * e + 1)
  exact Nat.mod_eq_of_lt (by simp at *; omega)

theorem pair32 (E a b : BitVec 128) (i : Nat) (hi : i < 4) :
    lane (vpadalq_u16 E (vpadalq_u8 (vpaddlq_u8 a) b)) 32 i =
      (lane E 32 i + (lane a 8 (4 * i) + lane a 8 (4 * i + 1) + lane a 8 (4 * i + 2) +
        lane a 8 (4 * i + 3) + lane b 8 (4 * i) + lane b 8 (4 * i + 1) + lane b 8 (4 * i + 2) +
        lane b 8 (4 * i + 3))) % 2 ^ 32 := by
  rw [lane_vpadalq_u16 _ _ _ hi, pair16 _ _ _ (by omega), pair16 _ _ _ (by omega)]
  rw [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega,
    show 4 * i + 2 + 1 = 4 * i + 3 by omega]
  congr 1; omega

section Block
variable (x : Nat → Nat → Nat) (hx : ∀ j p, x j p ≤ 255)

/-- The registers of `adler32_run` after `k` blocks. -/
def RunRegs (k : Nat) (E A C0 C1 C2 C3 : BitVec 128) : Prop :=
  (∀ i < 4, lane E 32 i = runE x i k) ∧ (∀ i < 4, lane A 32 i = runA x i k) ∧
  (∀ e < 8, lane C0 16 e = runC x e k) ∧ (∀ e < 8, lane C1 16 e = runC x (8 + e) k) ∧
  (∀ e < 8, lane C2 16 e = runC x (16 + e) k) ∧ (∀ e < 8, lane C3 16 e = runC x (24 + e) k)

include hx in
/-- One block: the loop body's instructions on block `k`'s two halves. -/
theorem run_block (k : Nat) (hk : k < 173) (E A C0 C1 C2 C3 a b : BitVec 128)
    (h : RunRegs x k E A C0 C1 C2 C3) (ha : ∀ e < 16, lane a 8 e = x k e)
    (hb : ∀ e < 16, lane b 8 e = x k (16 + e)) :
    RunRegs x (k + 1) (vpadalq_u16 E (vpadalq_u8 (vpaddlq_u8 a) b)) (vaddq_u32 A E)
      (vaddw_u8 C0 (vget_low a)) (vaddw_high_u8 C1 a) (vaddw_u8 C2 (vget_low b))
      (vaddw_high_u8 C3 b) := by
  obtain ⟨hE, hA, h0, h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_⟩
  · rw [pair32 _ _ _ _ hi, hE i hi, ha _ (by omega), ha _ (by omega), ha _ (by omega),
      ha _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    have hle := runE_le x hx i (k + 1)
    have e1 : runE x i (k + 1) = runE x i k + egain x i k := rfl
    simp only [egain, sumTo, Nat.add_zero, Nat.zero_add] at e1
    rw [e1] at hle ⊢
    omega
  · rw [lane_vaddq_u32 _ _ _ hi, hA i hi, hE i hi]
    have hle := runA_le x hx i (k + 1)
    have : 1020 * (k + 1) * (k + 1) ≤ 1020 * 173 * 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    show _ = runA x i k + runE x i k
    have : runA x i (k + 1) = runA x i k + runE x i k := rfl
    omega
  · rw [lane_vaddw_u8 _ _ _ he, h0 e he, ha e (by omega)]
    have := runC_le x hx e (k + 1)
    have : runC x (e) (k + 1) = runC x (e) k + x k (e) := rfl
    omega
  · rw [lane_vaddw_high_u8 _ _ _ he, h1 e he, ha _ (by omega)]
    have := runC_le x hx (8 + e) (k + 1)
    have : runC x (8 + e) (k + 1) = runC x (8 + e) k + x k (8 + e) := rfl
    omega
  · rw [lane_vaddw_u8 _ _ _ he, h2 e he, hb e (by omega)]
    have := runC_le x hx (16 + e) (k + 1)
    have : runC x (16 + e) (k + 1) = runC x (16 + e) k + x k (16 + e) := rfl
    omega
  · rw [lane_vaddw_high_u8 _ _ _ he, h3 e he, hb _ (by omega), show 16 + (8 + e) = 24 + e by omega]
    have := runC_le x hx (24 + e) (k + 1)
    have : runC x (24 + e) (k + 1) = runC x (24 + e) k + x k (24 + e) := rfl
    omega

/-- The weighted sum's lanes. -/
def weighed (A C0 C1 C2 C3 first second : BitVec 128) : BitVec 128 :=
  let w0 := vmovl_u8 (vget_low first)
  let w1 := vmovl_high_u8 first
  let w2 := vmovl_u8 (vget_low second)
  let w3 := vmovl_high_u8 second
  let v := vshlq_n_u32 5 A
  let v := vmlal_u16 v (vget_low C0) (vget_low w0)
  let v := vmlal_high_u16 v C0 w0
  let v := vmlal_u16 v (vget_low C1) (vget_low w1)
  let v := vmlal_high_u16 v C1 w1
  let v := vmlal_u16 v (vget_low C2) (vget_low w2)
  let v := vmlal_high_u16 v C2 w2
  let v := vmlal_u16 v (vget_low C3) (vget_low w3)
  vmlal_high_u16 v C3 w3

include hx in
theorem weighed_lane (n : Nat) (hn : n ≤ 173) (E A C0 C1 C2 C3 first second : BitVec 128)
    (h : RunRegs x n E A C0 C1 C2 C3) (hf : ∀ e < 16, lane first 8 e = 32 - e)
    (hs : ∀ e < 16, lane second 8 e = 16 - e) (i : Nat) (hi : i < 4) :
    lane (weighed A C0 C1 C2 C3 first second) 32 i =
      32 * runA x i n + (32 - i) * runC x i n + (28 - i) * runC x (4 + i) n +
        (24 - i) * runC x (8 + i) n + (20 - i) * runC x (12 + i) n +
        (16 - i) * runC x (16 + i) n + (12 - i) * runC x (20 + i) n +
        (8 - i) * runC x (24 + i) n + (4 - i) * runC x (28 + i) n := by
  obtain ⟨_, hA, h0, h1, h2, h3⟩ := h
  unfold weighed
  simp only []
  rw [lane_vmlal_high_u16 _ _ _ _ hi, lane_vmlal_u16 _ _ _ _ hi, lane_vmlal_high_u16 _ _ _ _ hi,
    lane_vmlal_u16 _ _ _ _ hi, lane_vmlal_high_u16 _ _ _ _ hi, lane_vmlal_u16 _ _ _ _ hi,
    lane_vmlal_high_u16 _ _ _ _ hi, lane_vmlal_u16 _ _ _ _ hi, lane_vshlq_n_u32 _ _ hi]
  rw [lane_vmovl_u8 _ _ (by omega), lane_vmovl_high_u8 _ _ (by omega), lane_vmovl_u8 _ _ (by omega),
    lane_vmovl_high_u8 _ _ (by omega), lane_vmovl_u8 _ _ (by omega),
    lane_vmovl_high_u8 _ _ (by omega), lane_vmovl_u8 _ _ (by omega),
    lane_vmovl_high_u8 _ _ (by omega)]
  rw [hA i hi, h0 i (by omega), h0 (4 + i) (by omega), h1 i (by omega), h1 (4 + i) (by omega),
    h2 i (by omega), h2 (4 + i) (by omega), h3 i (by omega), h3 (4 + i) (by omega)]
  rw [hf i (by omega), hf (4 + i) (by omega), hf (8 + i) (by omega), hf (8 + (4 + i)) (by omega),
    hs i (by omega), hs (4 + i) (by omega), hs (8 + i) (by omega), hs (8 + (4 + i)) (by omega)]
  simp only [show 8 + (4 + i) = 12 + i by omega, show 16 + (4 + i) = 20 + i by omega,
    show 24 + (4 + i) = 28 + i by omega]
  have hA' := runA_le x hx i n
  have hn2 : 1020 * n * n ≤ 1020 * 173 * 173 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
  have hc : ∀ p, runC x p n ≤ 255 * 173 := fun p =>
    le_trans (runC_le x hx p n) (Nat.mul_le_mul_left _ hn)
  have c0 := hc i; have c1 := hc (4 + i); have c2 := hc (8 + i); have c3 := hc (12 + i)
  have c4 := hc (16 + i); have c5 := hc (20 + i); have c6 := hc (24 + i); have c7 := hc (28 + i)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceAdd] at * <;> omega

end Block

/-- Byte `p` of block `j` of a list of blocks, as a number. -/
def rbyte (bs : List (Std.Array Std.U8 32#usize)) (j p : Nat) : Nat :=
  match bs[j]? with
  | some b => (nats b.val).getD p 0
  | none => 0

theorem nats_getD_le (l : List Std.U8) (p : Nat) : (nats l).getD p 0 ≤ 255 := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[p]? with
  | none => simp
  | some b => simp; have := b.hBounds; scalar_tac

theorem rbyte_le (bs : List (Std.Array Std.U8 32#usize)) (j p : Nat) : rbyte bs j p ≤ 255 := by
  unfold rbyte; split
  · exact nats_getD_le _ _
  · omega

theorem nats_getD (l : List Std.U8) (p : Nat) : (nats l).getD p 0 = (l.getD p 0#u8).val := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[p]? <;> simp

theorem halves_eq (block : Std.Array Std.U8 32#usize) (h : 0 < (16#usize : Std.Usize).val) :
    chunksOf 16#usize h block.val =
      [Std.Array.make 16#usize (block.val.take 16) (by simp),
        Std.Array.make 16#usize ((block.val.drop 16).take 16) (by simp)] := by
  have hl : block.val.length = 32 := by simp
  have h16 : (16#usize : Std.Usize).val = 16 := by simp
  rw [chunksOf, dif_pos (by simp [hl])]
  rw [chunksOf, dif_pos (by simp [hl])]
  rw [chunksOf, dite_eq_right (by simp [hl])]
  simp only [h16]

abbrev RunState :=
  core.slice.iter.Iter (Std.Array Std.U8 32#usize) × BitVec 128 × BitVec 128 × BitVec 128 ×
    BitVec 128 × BitVec 128 × BitVec 128

theorem load_lane (a : Std.Array Std.U8 16#usize) (e : Nat) (he : e < 16) :
    lane (vld1q_u8 fun e => (a.val.getD e 0#u8).bv) 8 e = (a.val.getD e 0#u8).val := by
  rw [lane_vld1q_u8 _ _ he]; rfl

/-- The loop over a run's blocks keeps `RunRegs`. -/
theorem run_loop_spec (run : Slice (Std.Array Std.U8 32#usize)) (hn : run.length ≤ 173)
    (it : core.slice.iter.Iter (Std.Array Std.U8 32#usize)) (hs : it.slice = run) (hi0 : it.i = 0)
    (E A C0 C1 C2 C3 : BitVec 128) (h : RunRegs (rbyte run.val) 0 E A C0 C1 C2 C3) :
    arch.aarch64.adler32_run_loop it E A C0 C1 C2 C3 ⦃ r =>
      RunRegs (rbyte run.val) run.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1
        r.2.2.2.2.2 ⦄ := by
  have h' : RunRegs (rbyte run.val) it.i E A C0 C1 C2 C3 := by rw [hi0]; exact h
  have hk0 : it.i ≤ run.length := by omega
  unfold arch.aarch64.adler32_run_loop
  have key := loop_run (α := RunState)
    (β := BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
      BitVec 128 × BitVec 128)
    (fun x => arch.aarch64.adler32_run_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.slice.length - x.1.i)
    (fun x => x.1.slice = run ∧ x.1.i ≤ run.length ∧
      RunRegs (rbyte run.val) x.1.i x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2)
    (fun _ r =>
      RunRegs (rbyte run.val) run.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
  have hbody : (fun (x : RunState) => match x with
      | (iter1, earlier1, ahead1, column01, column11, column21, column31) =>
        arch.aarch64.adler32_run_loop.body iter1 earlier1 ahead1 column01 column11 column21
          column31) = (fun x => arch.aarch64.adler32_run_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1
            x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
    funext ⟨a, b, c, d, e, f, g⟩; rfl
  rw [hbody]
  refine key ?_ (it, E, A, C0, C1, C2, C3) ⟨hs, hk0, h'⟩
  rintro ⟨⟨sl, k⟩, E, A, C0, C1, C2, C3⟩ ⟨hs, hk, hr⟩
  dsimp only at hs hk hr ⊢
  subst hs
  unfold arch.aarch64.adler32_run_loop.body
  rw [iter_next_eq]
  split
  · rename_i hlt
    have h16 : 0 < (16#usize : Std.Usize).val := by simp
    simp only [bind_ok]
    step*
    rw [s_post]
    simp only [Array.to_slice, core.slice.Slice.as_chunks, dite_eq_left h16, bind_ok,
      Slice.from_val, halves_eq _ h16]
    step*
    simp only [arch.aarch64.load_bytes, bind_ok]
    step*
    simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32,
      core.core_arch.arm_shared.neon.generated.vpaddlq_u8,
      core.core_arch.arm_shared.neon.generated.vpadalq_u8,
      core.core_arch.arm_shared.neon.generated.vpadalq_u16,
      core.core_arch.arm_shared.neon.generated.vget_low_u8,
      core.core_arch.arm_shared.neon.generated.vaddw_u8,
      core.core_arch.arm_shared.neon.generated.vaddw_high_u8, bind_ok, WP.spec_ok, Steps]
    have hx : ∀ p, rbyte sl.val k p = ((sl.val[k]'hlt).val.getD p 0#u8).val := by
      intro p; simp only [rbyte, List.getElem?_eq_getElem hlt, nats_getD]
    refine ⟨⟨trivial, by simp only [Slice.length] at hk hlt ⊢; omega,
      run_block (rbyte sl.val) (rbyte_le _) k (by simp only [Slice.length] at hn hlt; omega)
        _ _ _ _ _ _ _ _ hr (fun e he => ?_) (fun e he => ?_)⟩,
      by simp only [Slice.length] at hk hlt ⊢; omega, fun _ h => h⟩
    · rw [load_lane _ e he, a_post, hx]
      simp [List.getD_eq_getElem?_getD, he]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    · rw [load_lane _ e he, a2_post, hx]
      simp [List.getD_eq_getElem?_getD, he, List.getElem?_drop]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  · rename_i hge
    have : k = sl.length := by simp [Slice.length] at hk hge ⊢; omega
    simpa [Steps, ← this] using hr

theorem weights_val : arch.aarch64.ADLER_WEIGHTS.val =
    [Std.Array.make 16#usize [32#u8, 31#u8, 30#u8, 29#u8, 28#u8, 27#u8, 26#u8, 25#u8, 24#u8, 23#u8,
      22#u8, 21#u8, 20#u8, 19#u8, 18#u8, 17#u8] (by simp),
     Std.Array.make 16#usize [16#u8, 15#u8, 14#u8, 13#u8, 12#u8, 11#u8, 10#u8, 9#u8, 8#u8, 7#u8,
      6#u8, 5#u8, 4#u8, 3#u8, 2#u8, 1#u8] (by simp)] := by
  unfold arch.aarch64.ADLER_WEIGHTS; rfl

theorem weights0_get : ∀ e < 16, (([32#u8, 31#u8, 30#u8, 29#u8, 28#u8, 27#u8, 26#u8, 25#u8, 24#u8,
    23#u8, 22#u8, 21#u8, 20#u8, 19#u8, 18#u8, 17#u8] : List Std.U8).getD e 0#u8).val = 32 - e := by
  decide +kernel

theorem weights1_get : ∀ e < 16, (([16#u8, 15#u8, 14#u8, 13#u8, 12#u8, 11#u8, 10#u8, 9#u8, 8#u8,
    7#u8, 6#u8, 5#u8, 4#u8, 3#u8, 2#u8, 1#u8] : List Std.U8).getD e 0#u8).val = 16 - e := by
  decide +kernel

theorem regs_zero (x : Nat → Nat → Nat) :
    RunRegs x 0 (vdupq_n_u32 0#32) (vdupq_n_u32 0#32) (vdupq_n_u16 0#16) (vdupq_n_u16 0#16)
      (vdupq_n_u16 0#16) (vdupq_n_u16 0#16) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_⟩ <;>
  first
    | rw [lane_vdupq_n_u32 _ _ hi]; rfl
    | rw [lane_vdupq_n_u16 _ _ he]; rfl

theorem run_spec (run : Slice (Std.Array Std.U8 32#usize)) (hn : run.length ≤ 173) :
    arch.aarch64.adler32_run run ⦃ r =>
      r.1.val = runS (rbyte run.val) run.length ∧
        r.2.val = 32 * sumTo (fun i => runA (rbyte run.val) i run.length) 4 +
          runW (rbyte run.val) run.length ⦄ := by
  unfold arch.aarch64.adler32_run
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
    core.core_arch.arm_shared.neon.generated.vdupq_n_u16, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply WP.spec_bind (run_loop_spec run hn _ rfl rfl _ _ _ _ _ _ (regs_zero _))
  rintro ⟨E, A, C0, C1, C2, C3⟩ hr
  dsimp only at hr ⊢
  step*
  simp only [arch.aarch64.load_bytes, bind_ok]
  step*
  have h5 : (0 ≤ (5#i32 : Std.I32).val ∧ (5#i32 : Std.I32).val ≤ 31) := by decide
  have h5' : (5#i32 : Std.I32).val.toNat = 5 := by decide
  simp only [core.core_arch.arm_shared.neon.generated.vget_low_u8,
    core.core_arch.arm_shared.neon.generated.vget_low_u16,
    core.core_arch.arm_shared.neon.generated.vmovl_u8,
    core.core_arch.aarch64.neon.generated.vmovl_high_u8,
    core.core_arch.arm_shared.neon.generated.vshlq_n_u32, h5, ↓reduceIte, h5',
    core.core_arch.arm_shared.neon.generated.vmlal_u16,
    core.core_arch.aarch64.neon.generated.vmlal_high_u16,
    core.core_arch.aarch64.neon.generated.vaddvq_u32, bind_ok, WP.spec_ok]
  have hf : ∀ e < 16, lane (vld1q_u8 fun e => (a.val.getD e 0#u8).bv) 8 e = 32 - e := by
    intro e he; rw [load_lane _ e he, a_post]; simp only [weights_val]; exact weights0_get e he
  have hs : ∀ e < 16, lane (vld1q_u8 fun e => (a1.val.getD e 0#u8).bv) 8 e = 16 - e := by
    intro e he; rw [load_lane _ e he, a1_post]; simp only [weights_val]; exact weights1_get e he
  have hx := rbyte_le run.val
  simp only [and_self, ↓reduceIte, bind_ok, WP.spec_ok]
  constructor
  · show (vaddvq_u32 E).toNat = _
    rw [vaddvq_u32_toNat, hr.1 0 (by omega), hr.1 1 (by omega), hr.1 2 (by omega),
      hr.1 3 (by omega), ← runE_sum]
    have := runE_le _ hx 0 run.length; have := runE_le _ hx 1 run.length
    have := runE_le _ hx 2 run.length; have := runE_le _ hx 3 run.length
    simp only [sumTo]; omega
  · show (vaddvq_u32 (weighed A C0 C1 C2 C3 _ _)).toNat = _
    have hw := weighed_lane _ hx run.length hn E A C0 C1 C2 C3 _ _ hr hf hs
    rw [vaddvq_u32_toNat, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]
    have hA := fun i => runA_le _ hx i run.length
    have hn2 : 1020 * run.length * run.length ≤ 1020 * 173 * 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
    have hc : ∀ p, runC (rbyte run.val) p run.length ≤ 255 * 173 := fun p =>
      le_trans (runC_le _ hx p run.length) (Nat.mul_le_mul_left _ hn)
    have := hA 0; have := hA 1; have := hA 2; have := hA 3
    have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
    have := hc 6; have := hc 7; have := hc 8; have := hc 9; have := hc 10; have := hc 11
    have := hc 12; have := hc 13; have := hc 14; have := hc 15; have := hc 16; have := hc 17
    have := hc 18; have := hc 19; have := hc 20; have := hc 21; have := hc 22; have := hc 23
    have := hc 24; have := hc 25; have := hc 26; have := hc 27; have := hc 28; have := hc 29
    have := hc 30; have := hc 31
    simp only [runW, sumTo, Nat.reduceSub, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
    omega

/-- A 32-byte block. -/
abbrev Block32 := Std.Array Std.U8 32#usize

/-- The bytes of a list of 32-byte blocks, as numbers. -/
def flatN (bs : List Block32) : List Nat := nats (bs.map (·.val)).flatten

theorem flatN_append (a b : List Block32) :
    flatN (a ++ b) = flatN a ++ flatN b := by
  unfold flatN
  rw [List.map_append, List.flatten_append]
  exact nats_append _ _

theorem flatN_single (b : Block32) : flatN [b] = nats b.val := by
  simp [flatN]

theorem nats_length (l : List Std.U8) : (nats l).length = l.length := by simp [nats]

theorem flatN_length (bs : List Block32) : (flatN bs).length = 32 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    rw [show b :: t = [b] ++ t from rfl, flatN_append, flatN_single, List.length_append,
      nats_length, ih]
    simp; ring

theorem flat_take (bs : List Block32) (k : Nat) (hk : k ≤ bs.length) :
    (flatN (bs.take k)).length = 32 * k ∧ (flatN (bs.take k)).sum = runS (rbyte bs) k ∧
      isumFrom 0 (flatN (bs.take k)) = runI (rbyte bs) k := by
  induction k with
  | zero => simp [flatN, nats, runS, runI, sumTo, isumFrom]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hlt : k < bs.length := by omega
    have hl32 : (nats bs[k].val).length = 32 := by rw [nats_length]; simp
    have hx : ∀ p, rbyte bs k p = (nats bs[k].val).getD p 0 := by
      intro p; simp only [rbyte, List.getElem?_eq_getElem hlt]
    rw [List.take_succ_eq_append_getElem hlt, flatN_append, flatN_single]
    refine ⟨by rw [List.length_append, h1, hl32]; ring, ?_, ?_⟩
    · rw [List.sum_append, h2, sum_sumTo, hl32]
      show _ = runS (rbyte bs) k + sumTo (rbyte bs k) 32
      congr 1; apply sumTo_congr; intro p _; rw [hx]
    · rw [isumFrom_append, h3, h1, isumFrom_sumTo, hl32]
      show _ = runI (rbyte bs) k + sumTo (fun p => (32 * k + p) * rbyte bs k p) 32
      congr 1; apply sumTo_congr; intro p _; rw [hx]; congr 1; omega

/-- A run's total and weighted sum, as `run_sums` returns them for its bytes. -/
theorem blocks_run_spec (run : Slice Block32) (hn : run.length ≤ 173) :
    arch.aarch64.adler32_run run ⦃ r =>
      r.1.val = (flatN run.val).sum ∧
        r.2.val = (flatN run.val).length * (flatN run.val).sum -
          isumFrom 0 (flatN run.val) ⦄ := by
  apply WP.spec_mono (run_spec run hn)
  rintro ⟨t, w⟩ ⟨ht, hw⟩
  obtain ⟨h1, h2, h3⟩ := flat_take run.val run.length (le_refl _)
  rw [List.take_of_length_le (by simp [Slice.length])] at h1 h2 h3
  have hid := run_identity (rbyte run.val) run.length
  refine ⟨by rw [ht, h2], ?_⟩
  dsimp only at hw ⊢
  rw [hw, h1, h2, h3]
  omega

theorem run_blocks_ok : arch.aarch64.RUN_BLOCKS = ok 173#usize := by
  unfold arch.aarch64.RUN_BLOCKS adler32.RUN_BYTES arch.aarch64.BLOCK_BYTES
  rfl

abbrev BlocksState := Std.U64 × Std.U64 × Slice Block32

/-- The blocks' loop: from reduced sums, RFC 1950's sums after the blocks' bytes. -/
theorem blocks_loop_spec (modulus low high : Std.U64) (rest : Slice Block32)
    (hM : modulus.val = 65521) (hl : low.val < 65521) (hh : high.val < 65521) :
    arch.aarch64.adler32_blocks_loop modulus low high rest ⦃ r =>
      (r.1.val, r.2.val) = (flatN rest.val).foldl adlerStep (low.val, high.val) ⦄ := by
  unfold arch.aarch64.adler32_blocks_loop
  refine loop_run _ (fun x : BlocksState => x.2.2.length)
    (fun x : BlocksState => x.1.val < 65521 ∧ x.2.1.val < 65521)
    (fun (x : BlocksState) (r : Std.U64 × Std.U64) =>
      (r.1.val, r.2.val) = (flatN x.2.2.val).foldl adlerStep (x.1.val, x.2.1.val))
    ?_ (low, high, rest) ⟨hl, hh⟩
  rintro ⟨lo, hi, rest⟩ ⟨hl, hh⟩
  dsimp only at hl hh ⊢
  unfold arch.aarch64.adler32_blocks_loop.body
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  simp only [core.slice.Slice.is_empty, lift, Slice.len, core.cmp.impls.OrdUsize.min, bind_ok,
    run_blocks_ok]
  by_cases he : rest.val.length = 0
  · have : rest.val = [] := List.eq_nil_of_length_eq_zero he
    simp [Steps, this, flatN, nats]
  · simp only [he, decide_false, Bool.false_eq_true, ite_false, bind_ok]
    generalize hn : (if 173#usize < Usize.ofNatCore rest.val.length _ then 173#usize
      else Usize.ofNatCore rest.val.length _) = n
    have hn1 : n.val = min rest.length 173 := by
      rw [← hn]; split <;> simp [Slice.length] at * <;> omega
    step*
    have hr5 : run.length ≤ 173 := by rw [run_post, hn1]; omega
    step with blocks_run_spec run hr5 as ⟨total, weighted, ht, hw⟩
    have hBB : arch.aarch64.BLOCK_BYTES.val = 32 := by simp [arch.aarch64.BLOCK_BYTES]
    have hrl : (flatN run.val).length = 32 * run.length := flatN_length _
    have hb : ∀ x ∈ flatN run.val, x ≤ 255 := by
      intro x hx; simp only [flatN, nats, List.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx; scalar_tac
    have htot := sum_le _ hb
    have hil := isumFrom_le 0 (flatN run.val)
    rw [hrl] at htot hil hw
    simp only [Nat.zero_add] at hil
    have hrn : (Usize.ofNatCore run.val.length (by scalar_tac)).val = run.length := by
      simp [Slice.length]
    step*
    all_goals try subst r_post
    all_goals try simp only [core.result.Result.unwrap_or_ok] at *
    all_goals try (
      have hx : x.val = 32 * run.length := by rw [r_post1, i4_post, hBB, hrn]
      have hxl : x.val * lo.val ≤ 5536 * 65521 := Nat.mul_le_mul (by omega) (by omega)
      have hLS : 32 * run.length * (flatN run.val).sum ≤ 5536 * (255 * 5536) :=
        Nat.mul_le_mul (by omega) (by omega))
    all_goals try scalar_tac
    simp only [Steps]
    have hn0 : 1 ≤ n.val := by
      have : 0 < rest.length := by simp only [Slice.length]; omega
      omega
    have hsplit : flatN rest.val = flatN run.val ++ flatN after.val := by
      rw [run_post2, run_post3, ← flatN_append, List.take_append_drop]
    have hfold := fold_run (flatN run.val) lo.val hi.val hl hh
    rw [hrl] at hfold
    have hlow : low1.val = (lo.val + (flatN run.val).sum) % 65521 := by
      rw [low1_post, i10_post, hM, hfrom, ht]
    have hhigh : high1.val = (hi.val + 32 * run.length * (lo.val + (flatN run.val).sum) -
        isumFrom 0 (flatN run.val)) % 65521 := by
      rw [high1_post, i8_post, i6_post, i5_post, hM, hx, hfrom, hw, Nat.mul_add]
      congr 1
      generalize 32 * run.length * lo.val = P at *
      generalize 32 * run.length * (flatN run.val).sum = Q at *
      omega
    refine ⟨⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
    · rw [hlow]; exact Nat.mod_lt _ (by omega)
    · rw [hhigh]; exact Nat.mod_lt _ (by omega)
    · simp only [Slice.length] at run_post1 ⊢; omega
    · rw [hy, hsplit, fold_append, hfold, ← hlow, ← hhigh]

theorem blocks_spec (check : Std.U32) (blocks : Slice Block32)
    (hlo : check.val % 65536 < 65521) (hhi : check.val / 65536 < 65521) :
    arch.aarch64.adler32_blocks check blocks ⦃ r =>
      r.val = pack ((flatN blocks.val).foldl adlerStep
        (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold arch.aarch64.adler32_blocks
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [hfrom]; simp [adler32.MODULUS]
  simp only [lift, bind_ok]
  have hand : (check &&& 65535#u32).val = check.val % 65536 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod check.val 16
  step*
  have hi1 : i1.val = check.val / 65536 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  apply WP.spec_bind (blocks_loop_spec _ _ _ blocks hM (by rw [hfrom, hand]; exact hlo)
    (by rw [hfrom, hi1]; exact hhi))
  rintro ⟨lo, hi⟩ hfold
  simp only [hfrom, hand, hi1] at hfold
  have hred := fold_reduced (flatN blocks.val) (check.val % 65536, check.val / 65536) hlo hhi
  rw [← hfold] at hred ⊢
  obtain ⟨hl, hh⟩ := hred
  simp only at hl hh ⊢
  step*
  have hor : (i2 ||| lo).val = hi.val * 65536 + lo.val := by
    have h : hi.val <<< 16 < U64.size := by
      rw [Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
    rw [UScalar.val_or, i2_post, Nat.mod_eq_of_lt h,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 16), Nat.shiftLeft_eq]
  obtain ⟨x, hx, hxv⟩ := tryFrom_ok .U32 (i2 ||| lo) (by
    have h32 : UScalar.max .U32 = 4294967295 := by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    rw [h32]; omega)
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, hx, bind_ok, WP.spec_ok,
    core.result.Result.unwrap_or_ok, pack]
  rw [hxv, hor]

theorem chunksOf_flatten32 (l : List Std.U8) (h : 0 < (32#usize : Std.Usize).val) :
    ((chunksOf 32#usize h l).map (·.val)).flatten = l.take (l.length / 32 * 32) := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    unfold chunksOf
    split
    · rename_i hle
      have hm : (32#usize : Std.Usize).val = 32 := by simp
      simp only [hm] at hle ⊢
      simp only [List.map_cons, List.flatten_cons, Std.Array.make_val]
      rw [ih (l.length - 32) (by omega) (l.drop 32) (by simp)]
      have e : l.length / 32 * 32 = 32 + (l.length - 32) / 32 * 32 := by omega
      rw [← hl, e, List.take_add]
    · rename_i hlt
      simp only [List.map_nil, List.flatten_nil]
      have : l.length / 32 * 32 = 0 := by simp at hlt; omega
      rw [← hl, this, List.take_zero]

theorem adler32_kernel_spec (check : Std.U32) (bytes : Slice Std.U8)
    (hlo : check.val % 65536 < 65521) (hhi : check.val / 65536 < 65521) :
    arch.aarch64.adler32_kernel check bytes ⦃ r =>
      r.1.val = bytes.length / 32 * 32 ∧
        r.2.val = pack ((nats (bytes.val.take r.1.val)).foldl adlerStep
          (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold arch.aarch64.adler32_kernel
  have h32 : 0 < (32#usize : Std.Usize).val := by simp
  simp only [core.slice.Slice.as_chunks, dite_eq_left h32, bind_ok]
  apply WP.spec_bind (blocks_spec check _ hlo hhi)
  intro c hc
  have hlen : (chunksOf 32#usize h32 bytes.val).length = bytes.length / 32 := by
    rw [chunksOf_length]; simp [Slice.length]
  have hBB : arch.aarch64.BLOCK_BYTES.val = 32 := by simp [arch.aarch64.BLOCK_BYTES]
  step*
  have hi1 : i1.val = bytes.length / 32 * 32 := by
    rw [i1_post, hBB]; simp only [Slice.len_val]
    simp only [Slice.length, Slice.from_val, hlen]
  refine ⟨hi1, ?_⟩
  rw [hc, hi1]
  simp only [Slice.from_val, flatN]
  rw [chunksOf_flatten32]

/-- The NEON Adler-32 kernel consumes the whole 32-byte blocks and returns RFC 1950's check after
them. -/
theorem adler32_kernel : Adler32Kernel := by
  intro check bytes h1 h2
  unfold arch.aarch64.adler32
  apply WP.spec_mono (adler32_kernel_spec check bytes h1 h2)
  rintro ⟨n, c⟩ ⟨hn, hc⟩
  refine ⟨?_, ?_⟩
  · dsimp only; rw [hn]; exact Nat.div_mul_le_self _ _
  · exact hc

/-- The shipped Adler-32, its NEON kernel included, continues RFC 1950's check: given the check of
the bytes before, it returns the check of those bytes followed by these, for every input and every
split. -/
theorem adler32_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ :=
  adler32_rfc1950_of adler32_kernel prev check hc bytes

end inflate_decoder
