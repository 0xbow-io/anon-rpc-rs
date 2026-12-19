import Sha2Hmac.Proofs.Total256

/-!
# PBKDF2's inner loop on SHA-256 words

`sha256.hmac_chain` (`src/sha256.rs`) runs `count` steps of PBKDF2's inner loop on the words of
`U` and `T`: each compresses the padded block of `U` into the inner keyed state, the padded block
of that hash into the outer keyed state, and XORs the result into `T`. `padBlock` is a digest's
block with the padding of a 32-byte message after one block, and `chainW` the loop on hash values.
The aarch64 kernel (`hw.aarch64.sha256.hmac_chain`) keeps the words in registers and runs
`compress_regs` twice a step; the portable loop builds each block in words and compresses it
through `compress`. Both are `chainW`, so `chain_words` is the portable loop on every
input, which is what the other targets' proofs rest on.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.C256

/-- Word `i` of the padding after a 32-byte digest that follows one 64-byte block: the bit "1",
zeros, and the bit length 768. -/
def tailW (i : Nat) : UInt32 := if i = 0 then 0x80000000 else if i = 7 then 0x300 else 0

/-- The block of a digest's words and the padding after it. -/
def padBlock (U : Sha256.HashValue) : Block32 :=
  Vector.ofFn fun i => if h : i.val < 8 then U[i.val] else tailW (i.val - 8)

/-- Two hash values XORed word by word. -/
def xorH (A B : Sha256.HashValue) : Sha256.HashValue := Vector.zipWith (· ^^^ ·) A B

/-- One step: the outer state over the padded inner hash of the padded `U`. -/
def chainStep (Si So U : Sha256.HashValue) : Sha256.HashValue :=
  Sha256.compress So (padBlock (Sha256.compress Si (padBlock U)))

/-- `n` steps from `(U, T)`: each takes `U` to `chainStep Si So U` and XORs that into `T`. -/
def chainW (Si So : Sha256.HashValue) : Nat → Sha256.HashValue × Sha256.HashValue →
    Sha256.HashValue × Sha256.HashValue
  | 0, p => p
  | n + 1, p => (chainStep Si So (chainW Si So n p).1,
      xorH (chainW Si So n p).2 (chainStep Si So (chainW Si So n p).1))

/-- Sixteen words as the specification's block. -/
def wb (w : Array Std.U32 16#usize) : Block32 := Vector.ofFn fun j => w32 (w.val.getD j 0#u32)

theorem chainW_succ (Si So : Sha256.HashValue) (n : Nat) (p : Sha256.HashValue × Sha256.HashValue) :
    chainW Si So (n + 1) p = (chainStep Si So (chainW Si So n p).1,
      xorH (chainW Si So n p).2 (chainStep Si So (chainW Si So n p).1)) := rfl

end Sha2Hmac.C256

namespace Sha2Hmac.Hw256

open Arm256 (L)
open C256 (sch hv padBlock tailW xorH chainStep chainW)

theorem xor_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ^^^ lanes32 e f g h = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  bits

theorem veor_L (a b c d e f g h : UInt32) :
    ArmA64.veorq (L a b c d) (L e f g h) = L (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  simp only [ArmA64.veorq, EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes, L,
    UInt32.toBitVec_xor]
  rw [BitVec.xor_comm, xor_lanes32]

theorem veor_HL (A B : Sha256.HashValue) : ArmA64.veorq (HL A) (HL B) = HL (xorH A B) := by
  simp only [HL, veor_L, xorH, Vector.getElem_zipWith]

theorem veor_HR (A B : Sha256.HashValue) : ArmA64.veorq (HR A) (HR B) = HR (xorH A B) := by
  simp only [HR, veor_L, xorH, Vector.getElem_zipWith]

/-- The padding's words in two registers. -/
def P0 : BitVec 128 := L (tailW 0) (tailW 1) (tailW 2) (tailW 3)
def P1 : BitVec 128 := L (tailW 4) (tailW 5) (tailW 6) (tailW 7)

/-- `TAIL_PAD` loads as the padding's two registers. -/
theorem tail_pad : HL (hv hw.aarch64.TAIL_PAD) = P0 ∧ HR (hv hw.aarch64.TAIL_PAD) = P1 := by
  simp only [HL, HR, P0, P1, hv, Vector.getElem_ofFn, hw.aarch64.TAIL_PAD]
  decide

theorem pad_lo (U : Sha256.HashValue) (i : Nat) (h : i < 8) :
    (padBlock U)[i]'(by omega) = U[i] := by
  simp [padBlock, h]

theorem pad_hi (U : Sha256.HashValue) (i : Nat) (h1 : 8 ≤ i) (h2 : i < 16) :
    (padBlock U)[i] = tailW (i - 8) := by
  simp [padBlock, show ¬ i < 8 by omega]

theorem Wq_pad (U : Sha256.HashValue) :
    Wq (padBlock U) 0 = HL U ∧ Wq (padBlock U) 4 = HR U ∧ Wq (padBlock U) 8 = P0 ∧
      Wq (padBlock U) 12 = P1 := by
  simp only [Wq, HL, HR, P0, P1, Nat.reduceAdd]
  rw [C256.sch_lt _ 0 (by decide), C256.sch_lt _ 1 (by decide), C256.sch_lt _ 2 (by decide),
    C256.sch_lt _ 3 (by decide), C256.sch_lt _ 4 (by decide), C256.sch_lt _ 5 (by decide),
    C256.sch_lt _ 6 (by decide), C256.sch_lt _ 7 (by decide), C256.sch_lt _ 8 (by decide),
    C256.sch_lt _ 9 (by decide), C256.sch_lt _ 10 (by decide), C256.sch_lt _ 11 (by decide),
    C256.sch_lt _ 12 (by decide), C256.sch_lt _ 13 (by decide), C256.sch_lt _ 14 (by decide),
    C256.sch_lt _ 15 (by decide), pad_lo U 0 (by decide), pad_lo U 1 (by decide),
    pad_lo U 2 (by decide), pad_lo U 3 (by decide), pad_lo U 4 (by decide), pad_lo U 5 (by decide),
    pad_lo U 6 (by decide), pad_lo U 7 (by decide), pad_hi U 8 (by decide) (by decide),
    pad_hi U 9 (by decide) (by decide), pad_hi U 10 (by decide) (by decide),
    pad_hi U 11 (by decide) (by decide), pad_hi U 12 (by decide) (by decide),
    pad_hi U 13 (by decide) (by decide), pad_hi U 14 (by decide) (by decide),
    pad_hi U 15 (by decide) (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `compress_regs` on a digest's words and the padding registers compresses the padded block. -/
theorem compress_regs_pad_spec (G U : Sha256.HashValue) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) :
    hw.aarch64.sha256.compress_regs (HL G, HR G) (HL U, HR U, P0, P1) kv ⦃ r =>
      r = (HL (Sha256.compress G (padBlock U)), HR (Sha256.compress G (padBlock U))) ⦄ := by
  have h := compress_regs_spec G (padBlock U) kv hk
  obtain ⟨h0, h4, h8, h12⟩ := Wq_pad U
  rwa [h0, h4, h8, h12] at h

/-- The kernel's loop: after `j` steps the registers hold `chainW`'s `U` and `T`. -/
theorem hmac_chain_loop_spec (Si So U0 T0 : Sha256.HashValue) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) (count : Std.U32) :
    hw.aarch64.sha256.hmac_chain_loop count kv P0 P1 (HL Si) (HR Si) (HL So) (HR So) (HL U0)
      (HR U0) (HL T0) (HR T0) 0#u32 ⦃ a b c d =>
      a = HL (chainW Si So count.val (U0, T0)).1 ∧ b = HR (chainW Si So count.val (U0, T0)).1 ∧
        c = HL (chainW Si So count.val (U0, T0)).2 ∧ d = HR (chainW Si So count.val (U0, T0)).2 ⦄ := by
  unfold hw.aarch64.sha256.hmac_chain_loop
  apply loop.spec_decr_nat (fun x => count.val - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ count.val ∧
      x.1 = HL (chainW Si So x.2.2.2.2.val (U0, T0)).1 ∧
      x.2.1 = HR (chainW Si So x.2.2.2.2.val (U0, T0)).1 ∧
      x.2.2.1 = HL (chainW Si So x.2.2.2.2.val (U0, T0)).2 ∧
      x.2.2.2.1 = HR (chainW Si So x.2.2.2.2.val (U0, T0)).2)
  · rintro ⟨a, b, c, d, j⟩ ⟨hj, ha, hb, hc, hd⟩
    simp only at hj ha hb hc hd ⊢
    subst ha hb hc hd
    unfold hw.aarch64.sha256.hmac_chain_loop.body
    split
    · rename_i hlt
      have hlt' : j.val < count.val := hlt
      step with compress_regs_pad_spec Si (chainW Si So j.val (U0, T0)).1 kv hk
        as ⟨h0, h1, hh0, hh1⟩
      subst hh0 hh1
      step with compress_regs_pad_spec So
        (Sha256.compress Si (padBlock (chainW Si So j.val (U0, T0)).1)) kv hk
        as ⟨v0, v1, hv0, hv1⟩
      subst hv0 hv1
      simp only [generated.veorq_u32, bind_ok, veor_HL, veor_HR]
      have hj1m : j.val + 1 ≤ Std.U32.max := by have := count.hmax; scalar_tac
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, ?_, ?_, ?_, by scalar_tac⟩ <;>
        rw [show j1.val = j.val + 1 by scalar_tac, C256.chainW_succ] <;> rfl
    · rename_i hge
      have hge' : ¬ j.val < count.val := hge
      have hjc : j.val = count.val := by omega
      rw [WP.spec_ok]
      rw [hjc]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> simp [C256.chainW]

/-- Loading a hash value's words into two registers gives `HL` and `HR` of it. -/
theorem load_pair_spec {β : Type} (a : Array Std.U32 8#usize)
    (k : uint32x4_t → uint32x4_t → Result β) (P : β → Prop) (h : k (HL (hv a)) (HR (hv a)) ⦃ P ⦄) :
    (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a { «end» := 4#usize }
      let r ← core.array.TryFromSharedArraySlice.try_from 4#usize s
      let b ← core.result.Result.expect core.fmt.DebugTryFromSliceError r (toStr "four words")
      let v ← hw.aarch64.load_u32x4 b
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32)) a { start := 4#usize }
      let r1 ← core.array.TryFromSharedArraySlice.try_from 4#usize s1
      let b1 ← core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (toStr "four words")
      let v1 ← hw.aarch64.load_u32x4 b1
      k v v1) ⦃ P ⦄ := by
  have hlen : a.val.length = 8 := by scalar_tac
  step as ⟨sa, hsa, hsal⟩
  have h1 : sa.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h1, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsa, Array.val_to_slice, bind_ok]
  step as ⟨sb, hsb, hsbl⟩
  have h2 : sb.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h2, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsb, Array.val_to_slice, bind_ok,
    getD_slice0, getD_drop, hlen, Nat.reduceAdd, state_lo, state_hi]
  exact h

/-- The kernel runs `count` steps on the words of `chained` and `sum`. -/
theorem hmac_chain_spec (inner outer chained sum : Array Std.U32 8#usize) (count : Std.U32) :
    hw.aarch64.sha256.hmac_chain inner outer chained sum count ⦃ c s =>
      (hv c, hv s) = chainW (hv inner) (hv outer) count.val (hv chained, hv sum) ⦄ := by
  unfold hw.aarch64.sha256.hmac_chain
  step with round_constants_spec as ⟨kv, hk⟩
  apply load_pair_spec
  apply load_pair_spec
  apply load_pair_spec
  apply load_pair_spec
  apply load_pair_spec
  rw [tail_pad.1, tail_pad.2]
  step with hmac_chain_loop_spec (hv inner) (hv outer) (hv chained) (hv sum) kv hk count
    as ⟨a, b, c, d, ha, hb, hc, hd⟩
  subst ha hb hc hd
  step with store_spec (Array.repeat 8#usize 0#u32) _ as ⟨last, hlast⟩
  step with store_spec (Array.repeat 8#usize 0#u32) _ as ⟨total, htotal⟩
  rw [hlast, htotal]

/-- With `FEAT_SHA256`, `sha256_hmac_chain` is the kernel. -/
theorem sha256_hmac_chain_spec (inner outer chained sum : Array Std.U32 8#usize) (count : Std.U32)
    (hc : cpuHasSha256 = true) :
    hw.aarch64.sha256_hmac_chain inner outer chained sum count ⦃ c s =>
      (hv c, hv s) = chainW (hv inner) (hv outer) count.val (hv chained, hv sum) ⦄ := by
  unfold hw.aarch64.sha256_hmac_chain
  simp only [hw.aarch64.sha256_available, hc, bind_ok]
  step
  exact hmac_chain_spec inner outer chained sum count

end Sha2Hmac.Hw256

namespace Sha2Hmac.C256

open Hw256 (usize_val lift_eq)

/-- The bytes of a list of `l.length` chunks of four: chunk `j` is bytes `4 j` to `4 j + 3`. -/
theorem chunk4 {α β : Type _} (l : List β) (g : β → List α) (hg : ∀ x, (g x).length = 4) (j : Nat)
    (hj : j < l.length) : ((l.flatMap g).drop (4 * j)).take 4 = g l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [hg x]),
        List.take_of_length_le (by rw [hg x])]
      rfl
    | succ j =>
      rw [show 4 * (j + 1) = (g x).length + 4 * j by rw [hg x]; omega, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih j (by simpa using hj)

theorem flatMap4_len {α β : Type _} (l : List β) (g : β → List α) (hg : ∀ x, (g x).length = 4) :
    (l.flatMap g).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hg x, ih, List.length_cons]; omega

theorem word32_beBytes (x : UInt32) : UInt32.ofNat (Model.beNat (Model.beBytes 4 x.toNat)) = x := by
  rw [SpecBytes.beNat_beBytes, Nat.mod_eq_of_lt (by have := x.toNat_lt; simpa using this)]
  exact UInt32.ofNat_toNat

theorem word32_digest (H : Sha256.HashValue) (j : Nat) (hj : j < 8) :
    Model.word32 (Model.digest32 H) (4 * j) = H[j] := by
  rw [Model.word32, Model.digest32, chunk4 H.toList (fun x : UInt32 => Model.beBytes 4 x.toNat)
    (fun x => beBytes_len 4 x.toNat) j (by simpa)]
  simp only [Vector.getElem_toList]
  exact word32_beBytes _

theorem byte_xor (a b : UInt32) (k : Nat) :
    UInt8.ofNat ((a ^^^ b).toNat / 256 ^ k) =
      UInt8.ofNat (a.toNat / 256 ^ k) ^^^ UInt8.ofNat (b.toNat / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_xor, UInt8.toNat_ofNat', UInt32.toNat_xor]
  rw [← Nat.xor_mod_two_pow]
  apply congrArg (· % 2 ^ 8)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]
  simp only [Nat.testBit_xor, Nat.testBit_div_two_pow]

theorem beBytes_xor (a b : UInt32) :
    Model.beBytes 4 (a ^^^ b).toNat =
      List.zipWith (· ^^^ ·) (Model.beBytes 4 a.toNat) (Model.beBytes 4 b.toNat) := by
  simp only [Model.beBytes, List.zipWith_map, List.zipWith_self, byte_xor]

theorem zipWith_flatMap4 (g : UInt32 → List UInt8) (hg : ∀ x, (g x).length = 4)
    (xs ys : List UInt32) (h : xs.length = ys.length) :
    List.zipWith (· ^^^ ·) (xs.flatMap g) (ys.flatMap g) =
      (List.zipWith (fun x y => List.zipWith (· ^^^ ·) (g x) (g y)) xs ys).flatten := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.zipWith_cons_cons, List.flatten_cons]
      rw [List.zipWith_append (by rw [hg, hg]), ih ys (by simpa using h)]

theorem digest32_xor (A B : Sha256.HashValue) :
    Model.digest32 (xorH A B) = List.zipWith (· ^^^ ·) (Model.digest32 A) (Model.digest32 B) := by
  rw [Model.digest32, Model.digest32, Model.digest32,
    zipWith_flatMap4 _ (fun x => beBytes_len 4 x.toNat) _ _ (by simp), xorH, Vector.toList_zipWith,
    List.flatMap_def, List.map_zipWith]
  simp only [beBytes_xor]

theorem beBytes_beNat (c : List UInt8) (hc : c.length = 4) :
    Model.beBytes 4 (UInt32.ofNat (Model.beNat c)).toNat = c := by
  match c, hc with
  | [a, b, d, e], _ =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hd := d.toNat_lt
    have he := e.toNat_lt
    simp only [Model.beNat, List.foldl_cons, List.foldl_nil, UInt32.toNat_ofNat', Model.beBytes,
      List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]
    have hlt : 256 * (256 * (256 * (256 * 0 + a.toNat) + b.toNat) + d.toNat) + e.toNat <
        2 ^ 32 := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;>
      omega

theorem chunks_eq (A B : List UInt8) (n : Nat) (hA : A.length = 4 * n) (hB : B.length = 4 * n)
    (h : ∀ j < n, (A.drop (4 * j)).take 4 = (B.drop (4 * j)).take 4) : A = B := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have hj : i / 4 < n := by omega
  have e := congrArg (fun l => l[i % 4]?) (h (i / 4) hj)
  simp only [List.getElem?_take, List.getElem?_drop] at e
  rw [if_pos (Nat.mod_lt _ (by omega)), if_pos (Nat.mod_lt _ (by omega)),
    show 4 * (i / 4) + i % 4 = i by omega] at e
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  exact Option.some.inj e

/-- A hash value whose words are the big-endian words of 32 bytes has those bytes as its
digest. -/
theorem digest32_words (H : Sha256.HashValue) (L : List UInt8) (hL : L.length = 32)
    (h : ∀ j (hj : j < 8), H[j] = Model.word32 L (4 * j)) : Model.digest32 H = L := by
  apply chunks_eq _ _ 8 (by rw [digest32_len]) hL
  intro j hj
  rw [Model.digest32, chunk4 H.toList (fun x : UInt32 => Model.beBytes 4 x.toNat)
    (fun x => beBytes_len 4 x.toNat) j (by simpa),
    Vector.getElem_toList, h j hj, Model.word32, beBytes_beNat _ (by simp; omega)]

/-- The bytes of a 32-byte digest and the padding after one 64-byte block are `padBlock`. -/
theorem block_pad (U : Sha256.HashValue) :
    Model.block32 (Model.digest32 U ++ Model.pad256 96) 0 = padBlock U := by
  apply Vector.ext
  intro j hj
  simp only [Model.block32, Vector.getElem_ofFn, padBlock, Nat.mul_zero, Nat.zero_add]
  split
  · rename_i h
    rw [word32_append_left _ _ _ (by rw [digest32_len]; omega), word32_digest U j h]
  · rename_i h
    rw [show 4 * j = (Model.digest32 U).length + 4 * (j - 8) by rw [digest32_len]; omega,
      word32_append_right]
    have : j - 8 < 8 := by omega
    generalize j - 8 = i at this ⊢
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The blocks of a 32-byte digest and the padding after one 64-byte block are `padBlock`. -/
theorem hl_pad (G U : Sha256.HashValue) :
    (Model.blocks32 (Model.digest32 U ++ Model.pad256 96)).foldl Sha256.compress G =
      Sha256.compress G (padBlock U) := by
  rw [blocks32_one _ (by simp [digest32_len, Model.pad256, Model.padZeros256, beBytes_len]),
    block_pad]
  rfl

/-- `block_bytes` writes the sixteen words big-endian. -/
def bytesW (w : Array Std.U32 16#usize) : List UInt8 :=
  (List.range 16).flatMap fun j => Model.beBytes 4 (w.val.getD j 0#u32).val

def preW (w : Array Std.U32 16#usize) (i : Nat) : List UInt8 :=
  (List.range i).flatMap fun j => Model.beBytes 4 (w.val.getD j 0#u32).val

theorem preW_len (w : Array Std.U32 16#usize) (i : Nat) : (preW w i).length = 4 * i := by
  rw [preW, flatMap4_len _ _ (fun x => beBytes_len 4 _), List.length_range]

theorem preW_succ (w : Array Std.U32 16#usize) (i : Nat) :
    preW w (i + 1) = preW w i ++ Model.beBytes 4 (w.val.getD i 0#u32).val := by
  simp [preW, List.range_succ, List.flatMap_append]

theorem block_bytes_loop_spec (w : Array Std.U32 16#usize) (block : Array Std.U8 64#usize)
    (i : Std.Usize) (hi : i.val ≤ 16)
    (hf : block.val.map w8 = preW w i.val ++ List.replicate (64 - 4 * i.val) 0) :
    sha256.block_bytes_loop w block i ⦃ f => f.val.map w8 = bytesW w ⦄ := by
  unfold sha256.block_bytes_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 64#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      x.1.val.map w8 = preW w x.2.val ++ List.replicate (64 - 4 * x.2.val) 0)
  · rintro ⟨f, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold sha256.block_bytes_loop.body
    split
    · step*
      have hil : i.val < 16 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hab : a.val.map w8 = Model.beBytes 4 (w.val.getD i.val 0#u32).val := by
        rw [a_post, be_bytes_w8 i3 4 rfl, i3_post, List.getD_eq_getElem]
      have hset := setSlice_append (preW w i.val) (List.replicate (64 - 4 * i.val) (0 : UInt8))
        (Model.beBytes 4 (w.val.getD i.val 0#u32).val) (by simp [beBytes_len]; omega)
      rw [preW_len] at hset
      rw [s_post2, List.map_setSlice!, hf, s2_post, s1_post, Array.val_to_slice, hab, i1_post,
        hset, i4_post, preW_succ, beBytes_len, List.drop_replicate,
        show 64 - 4 * i.val - 4 = 64 - 4 * (i.val + 1) by omega]
    · have : i.val = 16 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this, bytesW, preW] using hf
  · exact ⟨hi, hf⟩

theorem block_bytes_spec (w : Array Std.U32 16#usize) :
    sha256.block_bytes w ⦃ b => b.val.map w8 = bytesW w ⦄ := by
  unfold sha256.block_bytes
  exact block_bytes_loop_spec w _ 0#usize (by simp) (by simp [preW, Array.repeat]; rfl)

theorem bytesW_len (w : Array Std.U32 16#usize) : (bytesW w).length = 64 := by
  rw [bytesW, flatMap4_len _ _ (fun x => beBytes_len 4 _), List.length_range]

theorem block_bytesW (w : Array Std.U32 16#usize) : Model.block32 (bytesW w) 0 = wb w := by
  apply Vector.ext
  intro j hj
  simp only [Model.block32, Vector.getElem_ofFn, wb, Nat.mul_zero, Nat.zero_add, Model.word32,
    bytesW]
  rw [chunk4 _ _ (fun x => beBytes_len 4 _) j (by simpa using hj), List.getElem_range]
  have h := word32_beBytes (w32 (w.val.getD j 0#u32))
  exact h

/-- `compress_words` compresses the block of its sixteen words. -/
theorem compress_words_spec (state : Array Std.U32 8#usize) (w : Array Std.U32 16#usize) :
    sha256.compress_words state w ⦃ r => hv r = Sha256.compress (hv state) (wb w) ⦄ := by
  unfold sha256.compress_words
  step with block_bytes_spec w as ⟨b, hb⟩
  simp only [lift_eq, bind_ok]
  have hl : (Array.to_slice b).length = 64 := by simp [Slice.length, Array.val_to_slice]
  apply WP.spec_mono (compress_spec state _ (by rw [hl]))
  intro r hr
  rw [hr, Array.val_to_slice, hb, blocks32_one _ (bytesW_len w), block_bytesW]
  rfl

theorem pad_block_spec (w : Array Std.U32 8#usize) :
    sha256.pad_block w ⦃ b => wb b = padBlock (hv w) ⦄ := by
  unfold sha256.pad_block
  have hlen : w.val.length = 8 := by scalar_tac
  simp only [Hw256.index_ok w 0#usize (by decide),
    Hw256.index_ok w 1#usize (by decide),
    Hw256.index_ok w 2#usize (by decide),
    Hw256.index_ok w 3#usize (by decide),
    Hw256.index_ok w 4#usize (by decide),
    Hw256.index_ok w 5#usize (by decide),
    Hw256.index_ok w 6#usize (by decide),
    Hw256.index_ok w 7#usize (by decide), bind_ok, WP.spec_ok]
  apply Vector.ext
  intro j hj
  have : j < 16 := hj
  simp only [wb, padBlock, hv, Vector.getElem_ofFn]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
    j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp [Array.make, List.getD_eq_getElem?_getD, getElem!_pos, hlen, tailW,
      sha256.DIGEST_TAIL_BITS, w32] <;> rfl

theorem xor_words_spec (a b : Array Std.U32 8#usize) :
    sha256.xor_words a b ⦃ r => hv r = xorH (hv a) (hv b) ⦄ := by
  unfold sha256.xor_words
  have ha : a.val.length = 8 := by scalar_tac
  have hb : b.val.length = 8 := by scalar_tac
  step*
  apply Vector.ext
  intro j hj
  have : j < 8 := hj
  simp only [hv, xorH, Vector.getElem_ofFn, Vector.getElem_zipWith]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Array.make, List.getD_eq_getElem?_getD, w32]

theorem digest_words_loop_spec (b : Slice Std.U8) (hb : b.length = 32) (w : Array Std.U32 8#usize)
    (i : Std.Usize) (hi : i.val ≤ 8)
    (hw : ∀ j < i.val, w32 (w.val[j]!) = Model.word32 (b.val.map w8) (4 * j)) :
    sha256.digest_words_loop b w i ⦃ w' => ∀ j < 8,
      w32 (w'.val[j]!) = Model.word32 (b.val.map w8) (4 * j) ⦄ := by
  unfold sha256.digest_words_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U32 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      ∀ j < x.2.val, w32 (x.1.val[j]!) = Model.word32 (b.val.map w8) (4 * j))
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    simp only at hi hw ⊢
    unfold sha256.digest_words_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [a_post]
      by_cases hji : j = i.val
      · subst hji
        have e : w32 i9 = w32 (core.num.U32.from_be_bytes (Array.make 4#usize [i2, i4, i6, i8]
            (by simp))) := by
          simp only [w32, i9_post]; rfl
        simp_lists
        rw [e, w32_from_be_bytes, Model.word32, take4 _ _ (by simp; scalar_tac)]
        simp [Array.make, i2_post, i4_post, i6_post, i8_post, i1_post, i3_post, i5_post, i7_post]
      · have : j < i.val := by scalar_tac
        have h := hw j this
        simp_lists
        rw [← h, getElem!_pos]
    · have : i.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hw
  · exact ⟨hi, hw⟩

/-- `digest_words` reads the 32 bytes as the words of the hash value they are the digest of. -/
theorem digest_words_spec (bytes : Slice Std.U8) (hb : bytes.length = 32) :
    sha256.digest_words bytes ⦃ w => Model.digest32 (hv w) = bytes.val.map w8 ⦄ := by
  unfold sha256.digest_words
  have hL : sha256.SHA256_LEN.val = 32 := by simp [sha256.SHA256_LEN]
  step*
  have hbl : b.length = 32 := by rw [b_post1, hL]
  have hbv : b.val = bytes.val := by
    rw [b_post]
    have hl : bytes.val.length = 32 := hb
    simp [List.slice, hL, hl]
  apply WP.spec_mono (digest_words_loop_spec b hbl _ 0#usize (by simp) (by simp))
  intro w hw
  apply digest32_words _ _ (by simp [hb])
  intro j hj
  have hwl : w.val.length = 8 := by scalar_tac
  rw [← hbv, ← hw j hj, getElem!_pos w.val j (by omega)]
  simp only [hv, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < w.val.length by omega), Option.getD_some]

/-- The portable loop: after `j` steps `chained` and `sum` hold `chainW`'s `U` and `T`. -/
theorem chain_words_loop_spec (inner outer chained sum : Array Std.U32 8#usize) (count : Std.U32)
    (block : Array Std.U32 16#usize) (hash : Array Std.U32 8#usize) :
    sha256.chain_words_loop inner outer chained sum count block hash 0#u32 ⦃ c s _ _ =>
      (hv c, hv s) = chainW (hv inner) (hv outer) count.val (hv chained, hv sum) ⦄ := by
  unfold sha256.chain_words_loop
  apply loop.spec_decr_nat (fun x => count.val - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ count.val ∧
      (hv x.1, hv x.2.1) = chainW (hv inner) (hv outer) x.2.2.2.2.val (hv chained, hv sum))
  · rintro ⟨c, s, b, h, j⟩ ⟨hj, hcs⟩
    simp only at hj hcs ⊢
    unfold sha256.chain_words_loop.body
    split
    · rename_i hlt
      have hlt' : j.val < count.val := hlt
      step with pad_block_spec c as ⟨b1, hb1⟩
      step with compress_words_spec inner b1 as ⟨i1, hi1⟩
      step with pad_block_spec i1 as ⟨b2, hb2⟩
      step with compress_words_spec outer b2 as ⟨o1, ho1⟩
      step with xor_words_spec s o1 as ⟨s1, hs1⟩
      have hj1m : j.val + 1 ≤ Std.U32.max := by have := count.hmax; scalar_tac
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show j1.val = j.val + 1 by scalar_tac, chainW_succ, ← hcs]
      simp only [Prod.mk.injEq] at hcs ⊢
      have ho : hv o1 = chainStep (hv inner) (hv outer) (hv c) := by
        rw [ho1, hb2, hi1, hb1]; rfl
      exact ⟨ho, by rw [hs1, ho]⟩
    · rename_i hge
      have hge' : ¬ j.val < count.val := hge
      have hjc : j.val = count.val := by omega
      rw [WP.spec_ok]
      rw [← hjc]
      exact hcs
  · exact ⟨by simp, by simp [chainW]⟩

/-- `chain_words` runs `count` steps, through the kernel or the portable loop. -/
theorem chain_words_spec (inner outer chained sum : Array Std.U32 8#usize) (count : Std.U32) :
    sha256.chain_words inner outer chained sum count ⦃ c s =>
      (hv c, hv s) = chainW (hv inner) (hv outer) count.val (hv chained, hv sum) ⦄ := by
  unfold sha256.chain_words
  simp only [hw.aarch64.sha256_available, bind_ok]
  cases hc : cpuHasSha256
  · simp only [Bool.false_eq_true, ite_false]
    step with chain_words_loop_spec inner outer chained sum count _ _ as ⟨c, s, b, h, hcs⟩
    simp only [wipe.wipe_block32, wipe.wipe_words32, bind_ok, WP.spec_ok]
    exact hcs
  · simp only [ite_true]
    exact Hw256.sha256_hmac_chain_spec inner outer chained sum count hc

theorem hv_pair_injective {a b : Array Std.U32 8#usize × Array Std.U32 8#usize}
    (h : (hv a.1, hv a.2) = (hv b.1, hv b.2)) : a = b := by
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hv_injective h.1) (hv_injective h.2)

/-- On every input, `chain_words` is the portable loop. -/
theorem chain_words_eq : sha256.chain_words = fun inner outer chained sum count => (do
    let (c, s, b, h) ← sha256.chain_words_loop inner outer chained sum count
      (Array.repeat 16#usize 0#u32) (Array.repeat 8#usize 0#u32) 0#u32
    let _ ← wipe.wipe_block32 b
    let _ ← wipe.wipe_words32 h
    ok (c, s)) := by
  funext inner outer chained sum count
  have h1 := chain_words_spec inner outer chained sum count
  have h2 : (do
      let (c, s, b, h) ← sha256.chain_words_loop inner outer chained sum count
        (Array.repeat 16#usize 0#u32) (Array.repeat 8#usize 0#u32) 0#u32
      let _ ← wipe.wipe_block32 b
      let _ ← wipe.wipe_words32 h
      ok (c, s)) ⦃ c s =>
        (hv c, hv s) = chainW (hv inner) (hv outer) count.val (hv chained, hv sum) ⦄ := by
    step with chain_words_loop_spec inner outer chained sum count _ _ as ⟨c, s, b, h, hcs⟩
    simp only [wipe.wipe_block32, wipe.wipe_words32, bind_ok, WP.spec_ok]
    exact hcs
  obtain ⟨⟨x1, x2⟩, hx, px⟩ := ok_of_spec h1
  obtain ⟨⟨y1, y2⟩, hy, py⟩ := ok_of_spec h2
  rw [hx, hy, hv_pair_injective (a := (x1, x2)) (b := (y1, y2)) (px.trans py.symm)]

end Sha2Hmac.C256
