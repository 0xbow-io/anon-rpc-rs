/-
Keccak-256 of 64 bytes (`src/node.rs`), proven on the extracted code: the node path's padded
block, its scalar permutation and its digest equal the portable Keccak-f[1600] on Keccak-256's
padded block, read out as lanes 0 to 3 (`keccak256_64_eq`). The node permutation computes only
lanes 0 to 3 in its last round (`round_lanes_0_to_3_eq`) and unrolls rounds 1 to 22 eleven at a
time (`n_loop_eq`); both reach the same rounds as the portable loop (`p_loop_eq`). `Neon.lean`
proves the NEON permutation the node path takes on cores with FEAT_SHA3 equal to this one on
lanes 0 to 3.
-/
import KeccakKmac.Funs

open Aeneas Aeneas.Std Result

namespace keccak_kmac

/-- A computation whose result is returned unchanged. -/
theorem bind_ok_eq {α : Type} (x : Result α) : ((do let a ← x; ok a) : Result α) = x :=
  Std.bind_pure x

/-- `wipe_frames` after a computation leaves its result: it writes only stack the model has no
value in. -/
theorem bind_wipe_frames {α : Type} (x : Result α) :
    ((do let a ← x; wipe.wipe_frames; ok a) : Result α) = x := by
  simp only [wipe.wipe_frames, bind_ok, Std.bind_pure]

/-- As `bind_wipe_frames`, for a computation that returns a pair the caller destructures. -/
theorem bind_wipe_frames_pair {α β : Type} (x : Result (α × β)) :
    ((do let (a, b) ← x; wipe.wipe_frames; ok (a, b)) : Result (α × β)) = x := by
  conv_rhs => rw [← Std.bind_pure x]
  congr 1
  funext p
  cases p
  simp only [Std.uncurry_apply_pair, wipe.wipe_frames, bind_ok]

/-! ## The specification

Keccak-256 absorbs one block of rate 1088 bits (136 bytes, 17 lanes) for a message of 64 bytes.
The block is the message, then the multi-rate padding pad10*1 of FIPS 202, section 5.1, with no
domain bits: Keccak-256 predates the SHA-3 domain separation. With lanes read little-endian, the
padding's first bit is bit 0 of byte 64 and its last bit is bit 7 of byte 135. The state starts
at zero, so the absorbed state is the block in lanes 0 to 16 and zero in the capacity lanes 17 to
24. -/

/-- Byte `k` of the padded block for a message `msg` shorter than 135 bytes. -/
def padByte (msg : List U8) (k : Nat) : U8 :=
  if k < msg.length then msg[k]!
  else if k = msg.length then 1#u8
  else if k = 135 then 128#u8
  else 0#u8

/-- Lane `j` of the padded block: its 8 bytes read little-endian. -/
def rateLane (msg : List U8) (j : Nat) : U64 :=
  core.num.U64.from_le_bytes (Array.make 8#usize [padByte msg (8 * j), padByte msg (8 * j + 1),
    padByte msg (8 * j + 2), padByte msg (8 * j + 3), padByte msg (8 * j + 4),
    padByte msg (8 * j + 5), padByte msg (8 * j + 6), padByte msg (8 * j + 7)])

/-- The state after absorbing the padded block of `data` into the zero state. -/
def paddedState (data : Array U8 64#usize) : Array U64 25#usize :=
  Array.make 25#usize
    (List.ofFn (fun j : Fin 25 => if j.val < 17 then rateLane data.val j.val else 0#u64))
    (by simp)

/-- Keccak-256's digest: lanes 0 to 3 of the permuted state, each written little-endian. -/
def digestOf (t : Array U64 25#usize) : Array U8 32#usize :=
  Array.make 32#usize
    ((core.num.U64.to_le_bytes t.val[0]!).val ++ (core.num.U64.to_le_bytes t.val[1]!).val
      ++ (core.num.U64.to_le_bytes t.val[2]!).val ++ (core.num.U64.to_le_bytes t.val[3]!).val)
    (by simp only [List.length_append, Array.length_eq]; rfl)

/-! ## Constant-index arithmetic and array access -/

theorem usize_le (a b : Nat) {ha hb} :
    (UScalar.ofNat (ty := .Usize) a ha ≤ UScalar.ofNat (ty := .Usize) b hb) = (a ≤ b) := rfl

theorem usize_val (a : Nat) {ha} : (UScalar.ofNat (ty := .Usize) a ha).val = a := rfl

theorem usize_tryMk (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    UScalar.tryMk .Usize n = ok (UScalar.ofNat (ty := .Usize) n h) := by
  have hb := UScalar.bound_suffices .Usize n h
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left_of_eq_true
    (by simpa [UScalar.check_bounds_eq_inBounds, UScalar.inBounds] using hb)]
  rfl

theorem usize_add (a b : Nat) {ha hb} (h : a + b ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) a ha + UScalar.ofNat (ty := .Usize) b hb : Result Usize)
      = ok (UScalar.ofNat (ty := .Usize) (a + b) h) :=
  usize_tryMk (a + b) h

theorem usize_mul (a b : Nat) {ha hb} (h : a * b ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) a ha * UScalar.ofNat (ty := .Usize) b hb : Result Usize)
      = ok (UScalar.ofNat (ty := .Usize) (a * b) h) :=
  usize_tryMk (a * b) h

theorem usize_sub (a b : Nat) {ha hb} (hle : b ≤ a) (h : a - b ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) a ha - UScalar.ofNat (ty := .Usize) b hb : Result Usize)
      = ok (UScalar.ofNat (ty := .Usize) (a - b) h) := by
  show UScalar.sub _ _ = _
  unfold UScalar.sub
  have hbound := UScalar.bound_suffices .Usize (a - b) h
  simp only [usize_val, show ¬ a < b from Nat.not_lt.mpr hle, ite_false]
  simp only [UScalar.ofNat, UScalar.ofNatCore]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simpa using Nat.mod_eq_of_lt hbound

theorem usize_lt (a b : Nat) {ha hb} :
    (UScalar.ofNat (ty := .Usize) a ha < UScalar.ofNat (ty := .Usize) b hb) = (a < b) := rfl

-- Proven through `Eq.trans` so `simp` rewrites with it instead of casting by definitional
-- unfolding, which the elaborator's check of the cast does not reproduce.
theorem cMax_usize : UScalar.cMax .Usize = 4294967295 :=
  (rfl : UScalar.cMax .Usize = 4294967295).trans rfl

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

theorem index_ok {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok (a.val[i.val]!) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
    getElem!_pos a.val i.val hi]

theorem update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  rfl

theorem rotl0 (x : U64) : core.num.U64.rotate_left x 0#u32 = x := by
  have h : x.bv.rotateLeft 0 = x.bv := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (by simpa using x.bv.isLt), Nat.or_zero]
  simp only [core.num.U64.rotate_left, UScalar.rotate_left]
  exact congrArg UScalar.mk h

/-! ## The last round -/

theorem chi_loop_step (a b : Array U64 25#usize) (row : Usize) :
    permutation.chi_iota_loop a b row = (permutation.chi_iota_loop.body b a row >>= fun r =>
      match r with
      | ControlFlow.cont (a', row') => permutation.chi_iota_loop a' b row'
      | ControlFlow.done x => ok x) := by
  unfold permutation.chi_iota_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨a', row'⟩ | x <;> rfl

/-- Lanes 0 to 3 after chi and iota: row 0 of chi on `b`, with the round constant in lane 0. -/
theorem chi_iota_lanes {β : Type} (a b : Array U64 25#usize) (rc : U64)
    (f : U64 → U64 → U64 → U64 → β) :
    (do let t ← permutation.chi_iota a b rc; ok (f t.val[0]! t.val[1]! t.val[2]! t.val[3]!))
      = ok (f (b.val[0]! ^^^ (~~~ b.val[1]! &&& b.val[2]!) ^^^ rc)
        (b.val[1]! ^^^ (~~~ b.val[2]! &&& b.val[3]!))
        (b.val[2]! ^^^ (~~~ b.val[3]! &&& b.val[4]!))
        (b.val[3]! ^^^ (~~~ b.val[4]! &&& b.val[0]!))) := by
  have hl := a.property
  unfold permutation.chi_iota
  simp only [Std.bind_assoc]
  iterate 6
    rw [chi_loop_step]
    simp (disch := decide) only [permutation.chi_iota_loop.body, permutation.LANES, index_ok,
      update_ok, usize_add, usize_lt, usize_val, Nat.reduceLT, ↓reduceIte, lift_eq, bind_ok,
      Nat.reduceAdd, bind_tc_ok]
  simp [Array.set_val_eq, hl]

/-- The node permutation's last round agrees with the portable round on lanes 0 to 3, the
lanes the digest reads. -/
theorem round_lanes_0_to_3_eq {β : Type} (s : Array U64 25#usize) (rc : U64)
    (f : U64 → U64 → U64 → U64 → β) :
    (do let t ← scalar.round_lanes_0_to_3 s rc; ok (f t.val[0]! t.val[1]! t.val[2]! t.val[3]!))
      = (do let t ← permutation.round s rc; ok (f t.val[0]! t.val[1]! t.val[2]! t.val[3]!)) := by
  have hl := s.property
  simp only [permutation.round, Std.bind_assoc, chi_iota_lanes]
  simp (disch := decide) only [scalar.round_lanes_0_to_3, permutation.theta_effect,
    permutation.rho_pi, index_ok, update_ok, usize_val, lift_eq, bind_tc_ok, bind_ok,
    Array.make_val, rotl0]
  simp [Array.set_val_eq, hl]

/-! ## The rounds -/

/-- `n` rounds of the portable round from round index `i`. -/
def rounds (s : Array U64 25#usize) (i : Nat) : Nat → Result (Array U64 25#usize)
  | 0 => ok s
  | n + 1 => do
    let t ← permutation.round s permutation.RC.val[i]!
    rounds t (i + 1) n

theorem p_loop_step (s : Array U64 25#usize) (index : Usize) :
    permutation.keccak_p1600_loop s index
      = (permutation.keccak_p1600_loop.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => permutation.keccak_p1600_loop s' index'
        | ControlFlow.done x => ok x) := by
  unfold permutation.keccak_p1600_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

theorem n_loop_step (s : Array U64 25#usize) (index : Usize) :
    scalar.keccak_f1600_lanes_0_to_3_loop s index
      = (scalar.keccak_f1600_lanes_0_to_3_loop.body s index >>= fun r =>
        match r with
        | ControlFlow.cont (s', index') => scalar.keccak_f1600_lanes_0_to_3_loop s' index'
        | ControlFlow.done x => ok x) := by
  unfold scalar.keccak_f1600_lanes_0_to_3_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨s', index'⟩ | x <;> rfl

/-- The portable loop from round index `i` runs the remaining `24 - i` rounds. -/
theorem p_loop_eq (n : Nat) : ∀ (i : Nat) (hi : i ≤ UScalar.cMax .Usize)
    (s : Array U64 25#usize), i + n = 24 →
    permutation.keccak_p1600_loop s (UScalar.ofNat (ty := .Usize) i hi) = rounds s i n := by
  induction n with
  | zero =>
    intro i hi s h
    rw [p_loop_step]
    simp only [permutation.keccak_p1600_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt,
      show ¬ i < 24 by omega, ite_false, bind_tc_eq, bind_ok, rounds]
  | succ n ih =>
    intro i hi s h
    have hlt : i < 24 := by omega
    have hrc : (UScalar.ofNat (ty := .Usize) i hi).val < (24#usize : Usize).val := by
      rw [usize_val]; exact hlt
    have hadd : i + 1 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    rw [p_loop_step]
    simp only [permutation.keccak_p1600_loop.body, permutation.KECCAK_F1600_ROUNDS, usize_lt,
      hlt, ite_true, index_ok _ _ hrc, usize_val, usize_add i 1 hadd, bind_tc_eq, bind_ok,
      Std.bind_assoc, rounds]
    congr 1
    funext t
    exact ih (i + 1) hadd t (by omega)

theorem portable_eq (s : Array U64 25#usize) :
    permutation.keccak_f1600_portable s = rounds s 0 24 := by
  unfold permutation.keccak_f1600_portable permutation.keccak_p1600
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    permutation.KECCAK_F1600_ROUNDS, massert, usize_sub, Nat.sub_self, usize_le, Nat.le_refl,
    ite_true, bind_ok, bind_wipe_frames]
  exact p_loop_eq 24 0 _ s rfl

theorem n_loop_23 (s : Array U64 25#usize) :
    scalar.keccak_f1600_lanes_0_to_3_loop s 23#usize = ok s := by
  rw [n_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    scalar.keccak_f1600_lanes_0_to_3_loop.body, scalar.round, permutation.KECCAK_F1600_ROUNDS,
    usize_sub, usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd,
    ↓reduceIte, index_ok, bind_tc_eq, bind_ok]

theorem n_loop_12 (s : Array U64 25#usize) :
    scalar.keccak_f1600_lanes_0_to_3_loop s 12#usize = rounds s 12 11 := by
  rw [n_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    scalar.keccak_f1600_lanes_0_to_3_loop.body, scalar.round, permutation.KECCAK_F1600_ROUNDS,
    usize_sub, usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd,
    ↓reduceIte, index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, n_loop_23]
  simp only [rounds, Nat.reduceAdd]

/-- The node loop runs rounds 1 to 22, eleven per iteration. -/
theorem n_loop_eq (s : Array U64 25#usize) :
    scalar.keccak_f1600_lanes_0_to_3_loop s 1#usize = rounds s 1 22 := by
  rw [n_loop_step]
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    scalar.keccak_f1600_lanes_0_to_3_loop.body, scalar.round, permutation.KECCAK_F1600_ROUNDS,
    usize_sub, usize_add, usize_lt, usize_val, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd,
    ↓reduceIte, index_ok, bind_tc_eq, bind_ok, Std.bind_assoc, n_loop_12]
  simp only [rounds, Nat.reduceAdd]

/-! ## The permutation -/

theorem rounds_succ_right (n : Nat) : ∀ (i : Nat) (s : Array U64 25#usize),
    rounds s i (n + 1)
      = (do let t ← rounds s i n; permutation.round t permutation.RC.val[i + n]!) := by
  induction n with
  | zero => intro i s; simp only [rounds, Nat.add_zero, bind_ok, Std.bind_pure]
  | succ n ih =>
    intro i s
    simp only [rounds] at ih ⊢
    simp only [Std.bind_assoc] at ih ⊢
    congr 1
    funext t
    rw [ih (i + 1) t, show i + 1 + n = i + (n + 1) by omega]

theorem round_lanes_bind {γ : Type} (s : Array U64 25#usize) (rc : U64)
    (g : U64 → U64 → U64 → U64 → Result γ) :
    (do let t ← scalar.round_lanes_0_to_3 s rc; g t.val[0]! t.val[1]! t.val[2]! t.val[3]!)
      = (do let t ← permutation.round s rc; g t.val[0]! t.val[1]! t.val[2]! t.val[3]!) := by
  have h := congrArg (fun r => Std.bind r id) (round_lanes_0_to_3_eq s rc g)
  simpa only [bind_tc_eq, Std.bind_assoc, bind_ok, id] using h

/-- The node permutation returns lanes 0 to 3 of the portable Keccak-f[1600]. -/
theorem lanes_0_to_3_eq {γ : Type} (s : Array U64 25#usize) (g : Array U64 4#usize → Result γ) :
    (do let r ← scalar.keccak_f1600_lanes_0_to_3 s; g r.1)
      = (do
        let t ← permutation.keccak_f1600_portable s
        g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
  have h := round_lanes_bind (γ := γ)
  have h23 := rounds_succ_right 22 1
  simp only [Nat.reduceAdd] at h23
  rw [portable_eq, rounds]
  simp only [Nat.zero_add, h23]
  unfold scalar.keccak_f1600_lanes_0_to_3
  simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
    scalar.round, permutation.KECCAK_F1600_ROUNDS, usize_sub, usize_val, index_ok, n_loop_eq,
    Nat.reduceSub, bind_tc_eq, bind_ok, Std.bind_assoc] at h ⊢
  congr 1
  funext s1
  congr 1
  funext s2
  exact h s2 _ (fun a b c d => g (Array.make 4#usize [a, b, c, d]))

/-! ## The padded block and the digest -/

theorem pad_loop_step (data : Array U8 64#usize) (lanes : Array U64 25#usize) (i : Usize) :
    node.padded_block_loop data lanes i
      = (node.padded_block_loop.body data lanes i >>= fun r =>
        match r with
        | ControlFlow.cont (l', i') => node.padded_block_loop data l' i'
        | ControlFlow.done x => ok x) := by
  unfold node.padded_block_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨l', i'⟩ | x <;> rfl

theorem digest_loop_step (digest : Array U64 4#usize) (out : Array U8 32#usize) (i : Usize) :
    node.digest_bytes_loop digest out i
      = (node.digest_bytes_loop.body digest out i >>= fun r =>
        match r with
        | ControlFlow.cont (o', i') => node.digest_bytes_loop digest o' i'
        | ControlFlow.done x => ok x) := by
  unfold node.digest_bytes_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨o', i'⟩ | x <;> rfl

theorem shl_final : (128#u64 <<< 56#i32 : Result U64)
    = ok (core.num.U64.from_le_bytes
      (Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 128#u8])) := by
  show UScalar.shiftLeft_IScalar 128#u64 56#i32 = _
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  have h1 : (56#i32 : I32).val ≥ 0 := by decide
  have h2 : (56#i32 : I32).toNat < UScalarTy.U64.numBits := by decide
  simp only [h1, h2, ite_true]
  congr 1

theorem lane_one : (1#u64 : U64)
    = core.num.U64.from_le_bytes
      (Array.make 8#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by decide

theorem lane_zero : (0#u64 : U64)
    = core.num.U64.from_le_bytes
      (Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by decide

/-- `padded_block` builds the padded state of the specification. -/
theorem padded_block_eq (data : Array U8 64#usize) :
    node.padded_block data = ok (paddedState data) := by
  have hl : data.val.length = 64 := data.property
  unfold node.padded_block
  dsimp only
  iterate 9
    rw [pad_loop_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      node.padded_block_loop.body, usize_mul, usize_add, usize_lt, usize_val, Nat.reduceLT,
      Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, index_ok, update_ok, lift_eq, bind_tc_eq,
      bind_ok]
  simp only [shl_final, bind_ok]
  apply congrArg ok
  rw [Array.eq_iff]
  simp only [Array.set_val_eq, Array.repeat_val, usize_val, List.replicate_succ, List.replicate_zero,
    List.set_cons_succ, List.set_cons_zero, paddedState, Array.make_val, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [rateLane, padByte, hl, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff,
    ↓reduceIte, ← lane_one, ← lane_zero]

theorem val8 (x : Array U8 8#usize) :
    x.val = [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!, x.val[4]!, x.val[5]!, x.val[6]!,
      x.val[7]!] := by
  have h : x.val.length = 8 := x.length_eq
  revert h
  generalize x.val = l
  intro h
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-- `digest_bytes` writes lanes 0 to 3 little-endian, as the specification's digest does. -/
theorem digest_bytes_eq (t : Array U64 25#usize) :
    node.digest_bytes (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])
      = ok (digestOf t) := by
  unfold node.digest_bytes
  dsimp only
  iterate 5
    rw [digest_loop_step]
    simp (disch := first | (simp only [cMax_usize, usize_val]; omega) | decide) only [
      node.digest_bytes_loop.body, usize_mul, usize_add, usize_lt, usize_val, Nat.reduceLT,
      Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, index_ok, update_ok, lift_eq, Array.make_val,
      List.getElem!_cons_zero, List.getElem!_cons_succ, bind_tc_eq, bind_ok]
  apply congrArg ok
  rw [Array.eq_iff]
  simp only [digestOf, Array.make_val, Array.set_val_eq, Array.repeat_val, usize_val,
    List.replicate_succ, List.replicate_zero, List.set_cons_succ, List.set_cons_zero]
  rw [val8 (core.num.U64.to_le_bytes t.val[0]!), val8 (core.num.U64.to_le_bytes t.val[1]!),
    val8 (core.num.U64.to_le_bytes t.val[2]!), val8 (core.num.U64.to_le_bytes t.val[3]!)]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons_append, List.nil_append]

/-! ## Keccak-256 of 64 bytes -/

/-- The node path's padded block, permutation and digest compute Keccak-256 of `data`: the
portable Keccak-f[1600] on the padded state of the specification, read out as lanes 0 to 3. -/
theorem keccak256_64_eq (data : Array U8 64#usize) :
    (do
      let s ← node.padded_block data
      let r ← scalar.keccak_f1600_lanes_0_to_3 s
      node.digest_bytes r.1)
      = (do
        let t ← permutation.keccak_f1600_portable (paddedState data)
        ok (digestOf t)) := by
  rw [padded_block_eq]
  simp only [bind_tc_eq, bind_ok]
  have h := lanes_0_to_3_eq (paddedState data) node.digest_bytes
  simp only [bind_tc_eq] at h
  rw [h]
  congr 1
  funext t
  exact digest_bytes_eq t

end keccak_kmac
