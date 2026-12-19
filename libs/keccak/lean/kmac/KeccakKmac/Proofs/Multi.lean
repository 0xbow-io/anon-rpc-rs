/-
The two- and four-state sponges (`src/x2.rs`, `src/x4.rs`) on the extracted code: each lane is an
independent run of the single-state sponge.

- `keccak_f1600_x2_eq`, `keccak_f1600_x4_eq` and `keccak_f1600_x4_lanes` make the two- and
  four-state permutations the one-state `keccak_f1600` on each state.
- `absorb_single_block_spec` makes a lane of `absorb_final` the single-state sponge's state over
  its input, padded and waiting for the permutation that `finalize` runs (`Pending`).
- `x2_absorb_final_spec`, `x2_squeeze_blocks_spec`, `x4_absorb_final_spec` and
  `x4_squeeze_blocks_spec` make each lane's block `r` bytes `R·r` to `R·r + R - 1` of the output
  stream that `Sponge.finalize_api` starts for the same input (`stream`).
- `squeeze_block_spec` reads the same blocks off the single-state `Squeezing`, and
  `x2_eq_single` and `x4_eq_single` make each lane write what an independent single-state reader
  over its input writes, block for block.
- `stream_hash`, `stream_shake128`, `stream_shake256` and `block_hash` make the stream FIPS 202's
  output, and `x2_shake128_blocks`, `x2_shake256_blocks` and `x4_shake128_blocks` state the
  blocks as SHAKE output directly.
- `x2_drop_spec` and `x4_drop_spec` make dropping a sponge zero every lane.
-/
import KeccakKmac.Proofs.Sponge
import KeccakKmac.Proofs.NeonPlain

open Aeneas Aeneas.Std Result
open Keccak.Lanes Keccak.SpongeBytes

namespace keccak_kmac.Multi

open keccak_kmac.Spec keccak_kmac.Sponge

/-! ## The permutations -/

/-- Keccak-f[1600] on an extracted state (`Spec.keccak_f1600_spec`). -/
def perm (s : Array U64 25#usize) : Array U64 25#usize := ofL (keccakPL 24 (toL s))

/-- Each of four states permuted. -/
def perm4 (X : Neon.States) : Neon.States :=
  Array.make 4#usize (X.val.map perm) (by rw [List.length_map]; exact X.property)

theorem perm4_get (X : Neon.States) (k : Nat) (hk : k < 4) :
    (perm4 X).val[k]! = perm (X.val[k]!) := by
  have hl : X.val.length = 4 := X.property
  simp only [perm4, Array.make_val]
  rw [getElem!_pos _ k (by rw [List.length_map]; omega), List.getElem_map,
    getElem!_pos X.val k (by omega)]

/-- `keccak_f1600_x2`'s stack wipe writes only memory the model has no value in: it returns what
`permute_x2` returns. -/
theorem keccak_f1600_x2_permute (a b : Array U64 25#usize) :
    x2.keccak_f1600_x2 a b = x2.permute_x2 a b := by
  unfold x2.keccak_f1600_x2
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
  conv => rhs; rw [← Std.bind_pure (x2.permute_x2 a b)]
  congr 1

/-- As `keccak_f1600_x2_permute`, for `keccak_f1600_x4` and `permute_x4`. -/
theorem keccak_f1600_x4_permute (X : Neon.States) : x4.keccak_f1600_x4 X = x4.permute_x4 X := by
  simp only [x4.keccak_f1600_x4, keccak_kmac.wipe.wipe_x4_frames, bind_ok, Std.bind_pure]

/-- `keccak_f1600_x2` is `keccak_f1600` on each state. -/
theorem keccak_f1600_x2_eq (a b : Array U64 25#usize) :
    x2.keccak_f1600_x2 a b = (do
      let a' ← permutation.keccak_f1600 a
      let b' ← permutation.keccak_f1600 b
      ok (a', b')) := by
  rw [Spec.keccak_f1600_x2_spec, Spec.keccak_f1600_spec, Spec.keccak_f1600_spec]
  simp only [bind_ok]

/-- `keccak_f1600_x4` is `keccak_f1600` on each of the four states. -/
theorem keccak_f1600_x4_eq (X : Neon.States) : x4.keccak_f1600_x4 X = ok (perm4 X) := by
  obtain ⟨r, hr, hk⟩ := Spec.keccak_f1600_x4_spec X
  rw [hr]
  apply congrArg ok
  exact Neon.arr4_ext _ _ fun k h => by rw [hk k h, perm4_get X k h]; rfl

/-- `keccak_f1600_x4_unwiped` is `keccak_f1600_x4` without the stack wipe: the same states. -/
theorem keccak_f1600_x4_unwiped_eq (X : Neon.States) :
    x4.keccak_f1600_x4_unwiped X = ok (perm4 X) := by
  rw [x4.keccak_f1600_x4_unwiped, ← keccak_f1600_x4_permute, keccak_f1600_x4_eq]

/-- `keccak_f1600_x4` returns, in place of each state, what `keccak_f1600` returns for it. -/
theorem keccak_f1600_x4_lanes (X : Neon.States) :
    ∃ r, x4.keccak_f1600_x4 X = ok r ∧
      ∀ k, k < 4 → permutation.keccak_f1600 (X.val[k]!) = ok (r.val[k]!) :=
  ⟨perm4 X, keccak_f1600_x4_eq X, fun k h => by
    rw [Spec.keccak_f1600_spec, perm4_get X k h]; rfl⟩

/-! ## The single-state stream a lane follows -/

/-- The state the single-state sponge of rate `R` bytes and domain byte `dom` reads its first output
block from, for the input `M` (`Sponge.finalize_api`). -/
def padded (R : Nat) (dom : UInt8) (M : List UInt8) : Lanes :=
  Keccak.SpongeBytes.pad R dom (absorb R (zeroL, 0) M)

/-- Byte `k` of that sponge's output stream. -/
def stream (R : Nat) (dom : UInt8) (M : List UInt8) (k : Nat) : UInt8 :=
  sqByte R (padded R dom M) 0 k

/-- A lane over the input `M` that has given `r` output blocks: the permutation it runs next gives
the state that block `r` of `M`'s stream is read from. -/
def Pending (R : Nat) (dom : UInt8) (M : List UInt8) (r : Nat) (a : Array U64 25#usize) : Prop :=
  keccakPL 24 (toL a) = iterP r (padded R dom M)

theorem pending_next (R : Nat) (dom : UInt8) (M : List UInt8) (r : Nat) (a : Array U64 25#usize)
    (h : Pending R dom M r a) : Pending R dom M (r + 1) (perm a) := by
  unfold Pending at *
  rw [perm, toL_ofL, h, iterP_succ]

theorem sqByte_block (R : Nat) (A : Lanes) (r i : Nat) (hi : i < R) :
    sqByte R A 0 (R * r + i) = getByte (iterP r A) i := by
  obtain ⟨e1, e2⟩ := divmod_eq r R i hi
  unfold sqByte
  rw [Nat.zero_add, Nat.mul_comm R r, e1, e2]

/-- Byte `k` of `hash` is byte `k` of the stream. -/
theorem stream_hash (R : Nat) (hR : 0 < R) (dom : UInt8) (M : List UInt8) (n k : Nat)
    (hk : k < n) : (Keccak.SpongeBytes.hash R dom M n)[k]! = stream R dom M k := by
  rw [stream_eq R hR, getElem!_pos _ k (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  rfl

/-- Byte `k` of FIPS 202's SHAKE128 of `B` is byte `k` of the rate-168 stream with SHAKE's domain
byte. -/
theorem stream_shake128 (B : ByteArray) (n k : Nat) (hk : k < n) :
    (Keccak.Spec.Bytes.shake128 B n).data.toList[k]! = stream 168 (b8 sponge.Domain.SHAKE)
      B.data.toList k := by
  rw [shake128_hash, b8_shake]
  exact stream_hash 168 (by decide) 0x1f _ n k hk

/-- Byte `k` of FIPS 202's SHAKE256 of `B` is byte `k` of the rate-136 stream with SHAKE's domain
byte. -/
theorem stream_shake256 (B : ByteArray) (n k : Nat) (hk : k < n) :
    (Keccak.Spec.Bytes.shake256 B n).data.toList[k]! = stream 136 (b8 sponge.Domain.SHAKE)
      B.data.toList k := by
  rw [shake256_hash, b8_shake]
  exact stream_hash 136 (by decide) 0x1f _ n k hk

/-- A block whose bytes are block `r` of the stream is the `R` bytes of `hash` from `R·r`. -/
theorem block_hash (R : Usize) (hR : 0 < R.val) (dom : UInt8) (M : List UInt8) (r : Nat)
    (out : Array U8 R) (h : ∀ i, i < R.val → b8 (out.val[i]!) = stream R.val dom M (R.val * r + i)) :
    out.val.map b8 = (Keccak.SpongeBytes.hash R.val dom M (R.val * r + R.val)).drop (R.val * r) := by
  have hl : out.val.length = R.val := out.property
  have hh := hash_len R.val hR dom M (R.val * r + R.val)
  apply List.ext_getElem (by rw [List.length_map, List.length_drop, hh, hl]; omega)
  intro i h1 h2
  rw [List.length_map, hl] at h1
  rw [List.getElem_map, List.getElem_drop, ← getElem!_pos out.val i (by omega), h i h1,
    ← getElem!_pos _ _ (by rw [hh]; omega), stream_hash R.val hR dom M _ _ (by omega)]

/-! ## Absorbing one block -/

/-- `absorb_single_block` is a lane over its input before its first block. -/
theorem absorb_single_block_spec (rate : Usize) (input : Slice U8) (dom : sponge.Domain)
    (h : input.val.length < rate.val) (hR : rate.val ≤ 200) :
    ∃ a, x2.absorb_single_block rate input dom = ok a ∧
      Pending rate.val (b8 dom) (input.val.map b8) 0 a := by
  unfold x2.absorb_single_block
  dsimp only
  have hlen : (Slice.len input).val = input.val.length := by simp [Slice.len]
  rw [massert_ok _ (by rw [ult, hlen]; exact h), bind_ok,
    massert_ok _ (show rate ≤ sponge.STATE_BYTES by rw [ule, v200]; exact hR), bind_ok,
    xor_bytes_spec _ _ _ (by have := v0; omega), bind_ok]
  simp only [sponge.Domain.byte, bind_ok]
  rw [xor_byte_spec _ _ _ (by rw [hlen]; omega), bind_ok, usub _ _ (by rw [v1]; omega), bind_ok,
    xor_byte_spec _ _ _ (by rw [core_val, v1]; omega)]
  refine ⟨_, rfl, ?_⟩
  unfold Pending padded
  rw [toL_ofL, toL_ofL, toL_ofL, toL_zero, absorb_lt rate.val _ _ 0 (by rw [List.length_map]; omega)]
  simp only [Keccak.SpongeBytes.pad, iterP, b8_0x80, List.length_map, Nat.zero_add, hlen, core_val]
  rw [xorG_congr _ _ _ (h := lg (input.val.map b8)) (fun k hk => ?_)]
  simp only [at8, lg, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
    getElem!_pos _ k hk]

/-- `absorb_single_block` panics on an input of `rate` bytes or more, so the bound on the input in
`absorb_single_block_spec` is the function's own precondition. -/
theorem absorb_single_block_refuses (rate : Usize) (input : Slice U8) (dom : sponge.Domain)
    (h : rate.val ≤ input.val.length) :
    x2.absorb_single_block rate input dom = fail .assertionFailure := by
  unfold x2.absorb_single_block
  have hlen : (Slice.len input).val = input.val.length := by simp [Slice.len]
  have hn : ¬ (Slice.len input < rate) := by rw [ult, hlen]; omega
  simp only [massert, hn, ite_false, bind_fail]

/-! ## Reading a block -/

theorem read_pending (R : Usize) (hR : R.val ≤ 200) (dom : UInt8) (M : List UInt8) (r : Nat)
    (a : Array U64 25#usize) (h : Pending R.val dom M r a) (out : Array U8 R) (i : Nat)
    (hi : i < R.val) :
    b8 ((Array.from_slice out (rdS (perm a) 0 (Array.to_slice out))).val[i]!) =
      stream R.val dom M (R.val * r + i) := by
  have hl : out.val.length = R.val := out.property
  have hs : (Array.to_slice out).val.length = R.val := by simp [Array.to_slice, hl]
  rw [Array.from_slice_val _ _ (by rw [rdS_len, hs]), rdS_get _ _ _ _ (by rw [hs]; exact hi),
    Nat.zero_add, byteU_spec _ _ (by omega), perm, toL_ofL, h, stream, sqByte_block _ _ _ _ hi]

theorem read_bytes_block (R : Usize) (hR : R.val ≤ 200) (lanes : Array U64 25#usize)
    (out : Array U8 R) :
    sponge.read_bytes lanes 0#usize (Array.to_slice out) = ok (rdS lanes 0 (Array.to_slice out)) := by
  have hl : out.val.length = R.val := out.property
  exact read_bytes_eq _ _ _ (by simp [Array.to_slice, hl]; omega)

/-! ## Two states -/

/-- `SpongeX2::absorb_final` over two inputs shorter than the rate: two lanes before their first
block, one per input. -/
theorem index_make {α : Type} {n : Usize} (l : List α) (h : l.length = n.val) (k : Usize)
    (hk : k.val < l.length) : Array.index_usize (Array.make n l h) k = ok (l[k.val]'hk) := by
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, Array.make_val, List.getElem?_eq_getElem hk]

theorem x2_absorb_final_spec (R : Usize) (a b : Slice U8) (dom : sponge.Domain) (hR : R.val ≤ 200)
    (ha : a.val.length < R.val) (hb : b.val.length < R.val) :
    ∃ s, x2.SpongeX2.absorb_final R (Array.make 2#usize [a, b]) dom = ok s ∧
      Pending R.val (b8 dom) (a.val.map b8) 0 s.a ∧
      Pending R.val (b8 dom) (b.val.map b8) 0 s.b := by
  obtain ⟨a0, e0, p0⟩ := absorb_single_block_spec R _ dom ha hR
  obtain ⟨a1, e1, p1⟩ := absorb_single_block_spec R _ dom hb hR
  unfold x2.SpongeX2.absorb_final
  rw [index_make _ _ 0#usize (by simp), bind_ok]
  rw [show ([a, b][(0#usize : Usize).val]'(by simp)) = a from rfl, e0, bind_ok,
    index_make _ _ 1#usize (by simp), bind_ok,
    show ([a, b][(1#usize : Usize).val]'(by simp)) = b from rfl, e1, bind_ok]
  exact ⟨_, rfl, p0, p1⟩

/-- `SpongeX2::squeeze_blocks` permutes both lanes and writes block `r` of each lane's stream. -/
theorem x2_squeeze_blocks_spec (R : Usize) (hR : R.val ≤ 200) (dom : UInt8) (Ma Mb : List UInt8)
    (r : Nat) (s : x2.SpongeX2 R) (ha : Pending R.val dom Ma r s.a)
    (hb : Pending R.val dom Mb r s.b) (oa ob : Array U8 R) :
    ∃ s' oa' ob', x2.SpongeX2.squeeze_blocks s oa ob = ok (s', oa', ob') ∧
      Pending R.val dom Ma (r + 1) s'.a ∧ Pending R.val dom Mb (r + 1) s'.b ∧
      (∀ i, i < R.val → b8 (oa'.val[i]!) = stream R.val dom Ma (R.val * r + i)) ∧
      (∀ i, i < R.val → b8 (ob'.val[i]!) = stream R.val dom Mb (R.val * r + i)) := by
  unfold x2.SpongeX2.squeeze_blocks
  rw [← keccak_f1600_x2_permute, Spec.keccak_f1600_x2_spec]
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, lift_eq, Array.to_slice_mut,
    Std.uncurry_apply_pair]
  rw [read_bytes_block R hR _ oa, bind_ok]
  rw [read_bytes_block R hR _ ob, bind_ok]
  exact ⟨_, _, _, rfl, pending_next _ _ _ _ _ ha, pending_next _ _ _ _ _ hb,
    fun i hi => read_pending R hR dom Ma r s.a ha oa i hi,
    fun i hi => read_pending R hR dom Mb r s.b hb ob i hi⟩

/-! ## Four states -/

/-- The four inputs of `SpongeX4::absorb_final`, as model bytes, by index. -/
def in4 (a b c d : Slice U8) : Nat → List UInt8
  | 0 => a.val.map b8
  | 1 => b.val.map b8
  | 2 => c.val.map b8
  | _ => d.val.map b8

/-- `SpongeX4::absorb_final` over four inputs shorter than the rate: four lanes before their first
block, lane `l` over input `l`. -/
theorem x4_absorb_final_spec (R : Usize) (a b c d : Slice U8) (dom : sponge.Domain)
    (hR : R.val ≤ 200) (ha : a.val.length < R.val) (hb : b.val.length < R.val)
    (hc : c.val.length < R.val) (hd : d.val.length < R.val) :
    ∃ s, x4.SpongeX4.absorb_final R (Array.make 4#usize [a, b, c, d]) dom = ok s ∧
      ∀ l, l < 4 → Pending R.val (b8 dom) (in4 a b c d l) 0 (s.states.val[l]!) := by
  obtain ⟨a0, e0, p0⟩ := absorb_single_block_spec R _ dom ha hR
  obtain ⟨a1, e1, p1⟩ := absorb_single_block_spec R _ dom hb hR
  obtain ⟨a2, e2, p2⟩ := absorb_single_block_spec R _ dom hc hR
  obtain ⟨a3, e3, p3⟩ := absorb_single_block_spec R _ dom hd hR
  unfold x4.SpongeX4.absorb_final
  rw [index_make _ _ 0#usize (by simp), bind_ok,
    show ([a, b, c, d][(0#usize : Usize).val]'(by simp)) = a from rfl, e0, bind_ok,
    index_make _ _ 1#usize (by simp), bind_ok,
    show ([a, b, c, d][(1#usize : Usize).val]'(by simp)) = b from rfl, e1, bind_ok,
    index_make _ _ 2#usize (by simp), bind_ok,
    show ([a, b, c, d][(2#usize : Usize).val]'(by simp)) = c from rfl, e2, bind_ok,
    index_make _ _ 3#usize (by simp), bind_ok,
    show ([a, b, c, d][(3#usize : Usize).val]'(by simp)) = d from rfl, e3, bind_ok]
  refine ⟨_, rfl, fun l hl => ?_⟩
  simp only [Array.make_val]
  match l, hl with
  | 0, _ => exact p0
  | 1, _ => exact p1
  | 2, _ => exact p2
  | 3, _ => exact p3

/-- `SpongeX2::absorb_final` returns no sponge when an input is `RATE` bytes or longer: it panics. -/
theorem x2_absorb_final_refuses (R : Usize) (a b : Slice U8) (dom : sponge.Domain)
    (h : R.val ≤ a.val.length ∨ R.val ≤ b.val.length) (s : x2.SpongeX2 R) :
    x2.SpongeX2.absorb_final R (Array.make 2#usize [a, b]) dom ≠ ok s := by
  unfold x2.SpongeX2.absorb_final
  rw [index_make (n := 2#usize) [a, b] (by simp) 0#usize (by simp), bind_ok,
    show ([a, b][(0#usize : Usize).val]'(by simp)) = a from rfl,
    index_make (n := 2#usize) [a, b] (by simp) 1#usize (by simp),
    show ([a, b][(1#usize : Usize).val]'(by simp)) = b from rfl]
  simp only [bind_ok]
  rcases h with h | h
  · rw [absorb_single_block_refuses R a dom h]
    simp
  · rw [absorb_single_block_refuses R b dom h]
    cases x2.absorb_single_block R a dom <;> simp

/-- `SpongeX4::absorb_final` returns no sponge when an input is `RATE` bytes or longer: it panics. -/
theorem x4_absorb_final_refuses (R : Usize) (a b c d : Slice U8) (dom : sponge.Domain)
    (h : R.val ≤ a.val.length ∨ R.val ≤ b.val.length ∨ R.val ≤ c.val.length ∨
      R.val ≤ d.val.length) (s : x4.SpongeX4 R) :
    x4.SpongeX4.absorb_final R (Array.make 4#usize [a, b, c, d]) dom ≠ ok s := by
  unfold x4.SpongeX4.absorb_final
  rw [index_make (n := 4#usize) [a, b, c, d] (by simp) 0#usize (by simp), bind_ok,
    show ([a, b, c, d][(0#usize : Usize).val]'(by simp)) = a from rfl,
    index_make (n := 4#usize) [a, b, c, d] (by simp) 1#usize (by simp),
    show ([a, b, c, d][(1#usize : Usize).val]'(by simp)) = b from rfl,
    index_make (n := 4#usize) [a, b, c, d] (by simp) 2#usize (by simp),
    show ([a, b, c, d][(2#usize : Usize).val]'(by simp)) = c from rfl,
    index_make (n := 4#usize) [a, b, c, d] (by simp) 3#usize (by simp),
    show ([a, b, c, d][(3#usize : Usize).val]'(by simp)) = d from rfl]
  simp only [bind_ok]
  rcases h with h | h | h | h
  · rw [absorb_single_block_refuses R a dom h]
    simp
  · rw [absorb_single_block_refuses R b dom h]
    cases x2.absorb_single_block R a dom <;> simp
  · rw [absorb_single_block_refuses R c dom h]
    cases x2.absorb_single_block R a dom <;> cases x2.absorb_single_block R b dom <;> simp
  · rw [absorb_single_block_refuses R d dom h]
    cases x2.absorb_single_block R a dom <;> cases x2.absorb_single_block R b dom <;>
      cases x2.absorb_single_block R c dom <;> simp

theorem x4_loop_step {R : Usize} (a : Neon.States) (out : Array (Array U8 R) 4#usize) (i : Usize) :
    x4.SpongeX4.squeeze_blocks_loop a out i =
      (x4.SpongeX4.squeeze_blocks_loop.body a out i >>= fun c =>
        match c with
        | ControlFlow.cont (out', i') => x4.SpongeX4.squeeze_blocks_loop a out' i'
        | ControlFlow.done x => ok x) := by
  unfold x4.SpongeX4.squeeze_blocks_loop
  rw [loop]
  congr 1
  funext c
  rcases c with ⟨out', i'⟩ | x <;> rfl

theorem arr4_get_set {α : Type} [Inhabited α] (a : Array α 4#usize) (k : Usize) (x : α)
    (i : Nat) (hk : k.val < 4) (hi : i < 4) :
    (a.set k x).val[i]! = if i = k.val then x else a.val[i]! := by
  have hl : a.val.length = 4 := a.property
  rw [Array.set_val_eq]
  split
  · rename_i e; subst e; exact List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩
  · rename_i e; exact List.set_getElem!_ne _ _ _ _ (by omega)

theorem x4_read_loop {R : Usize} (hR : R.val ≤ 200) (a : Neon.States) (m : Nat) :
    ∀ (out : Array (Array U8 R) 4#usize) (i : Usize), i.val ≤ 4 → 4 - i.val = m →
      (∀ l, l < i.val → ∀ j, j < R.val → (out.val[l]!).val[j]! = byteU (a.val[l]!) j) →
      ∃ o, x4.SpongeX4.squeeze_blocks_loop a out i = ok o ∧
        ∀ l, l < 4 → ∀ j, j < R.val → (o.val[l]!).val[j]! = byteU (a.val[l]!) j := by
  induction m with
  | zero =>
    intro out i hi hm h
    have h4 : i.val = 4 := by omega
    have hc : ¬ (i < 4#usize) := by rw [ult, h4]; decide
    rw [x4_loop_step]
    unfold x4.SpongeX4.squeeze_blocks_loop.body
    simp only [hc, ite_false, bind_tc_ok]
    exact ⟨out, rfl, fun l hl => h l (by omega)⟩
  | succ m ih =>
    intro out i hi hm h
    have hlt : i.val < 4 := by omega
    have hal : a.val.length = 4 := a.property
    have hol : out.val.length = 4 := out.property
    have hc : i < 4#usize := by rw [ult]; exact hlt
    rw [x4_loop_step]
    unfold x4.SpongeX4.squeeze_blocks_loop.body
    simp only [hc, ite_true]
    have hlt' : i.val < (4#usize : Usize).val := hlt
    simp only [index_ok _ _ hlt', Array.index_mut_usize, bind_ok, bind_tc_ok, lift_eq,
      Array.to_slice_mut, Std.uncurry_apply_pair]
    rw [read_bytes_block R hR _ _, bind_ok, uadd _ _ (by rw [v1]; have := w_big; omega), bind_ok]
    simp only [bind_tc_ok]
    apply ih _ _ (by rw [core_val, v1]; omega) (by rw [core_val, v1]; omega)
    intro l hl j hj
    rw [core_val, v1] at hl
    have hol' : (out.val[i.val]!).val.length = R.val := (out.val[i.val]!).property
    have hs : (Array.to_slice (out.val[i.val]!)).val.length = R.val := by
      simp only [Array.to_slice, Slice.from_val]; exact hol'
    rw [arr4_get_set _ _ _ _ hlt (by omega)]
    by_cases e : l = i.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e), Array.from_slice_val _ _ (by rw [rdS_len, hs]),
        rdS_get _ _ _ _ (by rw [hs]; exact hj), Nat.zero_add, e]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]
      exact h l (by omega) j hj

/-- `SpongeX4::squeeze_blocks` permutes the four lanes and writes block `r` of each lane's
stream. -/
theorem x4_squeeze_blocks_spec (R : Usize) (hR : R.val ≤ 200) (dom : UInt8)
    (Ms : Nat → List UInt8) (r : Nat) (s : x4.SpongeX4 R)
    (hs : ∀ l, l < 4 → Pending R.val dom (Ms l) r (s.states.val[l]!))
    (out : Array (Array U8 R) 4#usize) :
    ∃ s' out', x4.SpongeX4.squeeze_blocks s out = ok (s', out') ∧
      (∀ l, l < 4 → Pending R.val dom (Ms l) (r + 1) (s'.states.val[l]!)) ∧
      ∀ l, l < 4 → ∀ i, i < R.val →
        b8 ((out'.val[l]!).val[i]!) = stream R.val dom (Ms l) (R.val * r + i) := by
  unfold x4.SpongeX4.squeeze_blocks
  rw [← keccak_f1600_x4_permute, keccak_f1600_x4_eq, bind_ok]
  simp only [keccak_kmac.wipe.wipe_x4_frames, bind_ok]
  obtain ⟨o, eo, ho⟩ := x4_read_loop hR (perm4 s.states) 4 out 0#usize (by have := v0; omega)
    (by have := v0; omega) (fun l hl => by have := v0; omega)
  rw [eo, bind_ok]
  refine ⟨_, _, rfl, fun l hl => ?_, fun l hl i hi => ?_⟩
  · show Pending R.val dom (Ms l) (r + 1) ((perm4 s.states).val[l]!)
    rw [perm4_get _ _ hl]
    exact pending_next _ _ _ _ _ (hs l hl)
  · rw [ho l hl i hi, perm4_get _ _ hl, byteU_spec _ _ (by omega), perm, toL_ofL, hs l hl, stream,
      sqByte_block _ _ _ _ hi]

/-! ## Dropping wipes every lane -/

/-- The zero state `wipe` leaves. -/
def zeroS : Array U64 25#usize := Array.repeat 25#usize 0#u64

theorem x2_drop_spec {R : Usize} (s : x2.SpongeX2 R) :
    x2.SpongeX2.Insts.CoreOpsDropDrop.drop s =
      ok { a := zeroS, b := zeroS } := by
  simp only [x2.SpongeX2.Insts.CoreOpsDropDrop.drop, wipe.wipe, bind_ok, zeroS]

theorem x4_drop_step {R : Usize} (s : x4.SpongeX4 R) (i : Usize) :
    x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop s i =
      (x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop.body s i >>= fun c =>
        match c with
        | ControlFlow.cont (s', i') => x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop s' i'
        | ControlFlow.done x => ok x) := by
  unfold x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop
  rw [loop]
  congr 1
  funext c
  rcases c with ⟨s', i'⟩ | x <;> rfl

theorem x4_drop_loop {R : Usize} (m : Nat) :
    ∀ (s : x4.SpongeX4 R) (i : Usize), i.val ≤ 4 → 4 - i.val = m →
      (∀ l, l < i.val → s.states.val[l]! = zeroS) →
      ∃ s', x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop s i = ok s' ∧
        ∀ l, l < 4 → s'.states.val[l]! = zeroS := by
  induction m with
  | zero =>
    intro s i hi hm h
    have hc : ¬ (i < 4#usize) := by
      have h4 : (4#usize : Usize).val = 4 := rfl
      rw [ult]; omega
    rw [x4_drop_step]
    unfold x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop.body
    simp only [hc, ite_false, bind_tc_ok]
    exact ⟨s, rfl, fun l hl => h l (by omega)⟩
  | succ m ih =>
    intro s i hi hm h
    have hlt : i.val < 4 := by omega
    have hc : i < 4#usize := by rw [ult]; exact hlt
    rw [x4_drop_step]
    unfold x4.SpongeX4.Insts.CoreOpsDropDrop.drop_loop.body
    simp only [hc, ite_true]
    have hlt' : i.val < (4#usize : Usize).val := hlt
    simp only [index_ok _ _ hlt', Array.index_mut_usize, bind_ok, bind_tc_ok, wipe.wipe,
      Std.uncurry_apply_pair]
    rw [uadd _ _ (by rw [v1]; have := w_big; omega), bind_ok]
    simp only [bind_tc_ok]
    apply ih _ _ (by rw [core_val, v1]; omega) (by rw [core_val, v1]; omega)
    intro l hl
    rw [core_val, v1] at hl
    show (s.states.set i _).val[l]! = _
    rw [arr4_get_set _ _ _ _ hlt (by omega)]
    by_cases e : l = i.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]
      exact h l (by omega)

/-- Dropping a `SpongeX4` zeroes its four states. -/
theorem x4_drop_spec {R : Usize} (s : x4.SpongeX4 R) :
    ∃ s', x4.SpongeX4.Insts.CoreOpsDropDrop.drop s = ok s' ∧
      ∀ l, l < 4 → s'.states.val[l]! = zeroS :=
  x4_drop_loop 4 s 0#usize (by have := v0; omega) (by have := v0; omega) (fun l hl => by have := v0; omega)

/-! ## The single-state reader, a block at a time -/

/-- `new`, `absorb` and `finalize` of the single-state sponge over `data`: a reader at block 0 of
the stream that the lanes over `data` follow. -/
theorem single_start (R : Usize) (hR : 0 < R.val) (hR2 : R.val < 200) (hR8 : R.val % 8 = 0)
    (dom : sponge.Domain) (data : Slice U8) :
    ∃ q, (do
      let a ← sponge.Absorbing.new R
      let a1 ← sponge.Absorbing.absorb a data
      sponge.Absorbing.finalize a1 dom) = ok q ∧
      Squeezed q (padded R.val (b8 dom) (data.val.map b8)) (R.val * 0) := by
  obtain ⟨s, hs, ha⟩ := new_spec R hR (rate_valid R hR hR2 hR8)
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s [] data (by omega) ha
  obtain ⟨q, hq, hsq⟩ := finalize_api s1 _ dom (by omega) ha1
  rw [List.nil_append] at hsq
  rw [hs, bind_ok, hs1, bind_ok, hq]
  exact ⟨q, rfl, by rw [Nat.mul_zero]; exact hsq⟩

theorem slice_len_to_slice {R : Usize} (out : Array U8 R) : Slice.len (Array.to_slice out) = R := by
  have hl : out.val.length = R.val := out.property
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val]
  simp only [Array.to_slice, Slice.length, Slice.from_val]
  exact hl

/-- `Squeezing::squeeze_block` on a reader that has given `r` whole blocks of the stream of `A`
writes block `r`. -/
theorem squeeze_block_spec {R : Usize} (hR : 0 < R.val) (hR2 : R.val ≤ 200)
    (q : sponge.Squeezing R) (A : Lanes) (r : Nat) (h : Squeezed q A (R.val * r))
    (out : Array U8 R) :
    ∃ q' out', sponge.Squeezing.squeeze_block q out = ok (q', out') ∧
      Squeezed q' A (R.val * (r + 1)) ∧
      ∀ i, i < R.val → b8 (out'.val[i]!) = sqByte R.val A 0 (R.val * r + i) := by
  obtain ⟨hiR, q1, hq1, ha1⟩ := h
  have hl : out.val.length = R.val := out.property
  have hs : (Array.to_slice out).val.length = R.val := by
    simp only [Array.to_slice, Slice.from_val]; exact hl
  -- A whole number of blocks leaves the reader at the start or the end of a block.
  have hpos : (q.core.pos.val = 0 ∧ q1 = r) ∨ (q.core.pos.val = R.val ∧ q1 + 1 = r) := by
    by_cases hp : q.core.pos.val = R.val
    · right
      refine ⟨hp, Nat.eq_of_mul_eq_mul_right hR ?_⟩
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r]
      omega
    · left
      have hlt : q.core.pos.val < R.val := by omega
      have e := congrArg (· % R.val) hq1
      simp only [Nat.zero_add, Nat.mul_mod_right, Nat.mul_comm q1 R.val, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt] at e
      refine ⟨e, Nat.eq_of_mul_eq_mul_right hR ?_⟩
      rw [Nat.mul_comm r]
      omega
  have hA : ∃ a, (if q.core.pos = R then permutation.permute q.core.lanes
      else ok q.core.lanes) = ok a ∧ toL a = iterP r A := by
    rcases hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [ueq, hp]; omega))]
      exact ⟨_, rfl, by rw [ha1, hq]⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [ueq, hp])), Spec.permute_spec]
      exact ⟨_, rfl, by rw [toL_ofL, ha1, ← hq, iterP_succ]⟩
  have hm : ((q.core.pos = 0#usize) || (q.core.pos = R)) = true := by
    rcases hpos with ⟨hp, _⟩ | ⟨hp, _⟩
    · simp only [ueq, hp, v0, decide_true, Bool.true_or]
    · simp only [ueq, hp, decide_true, Bool.or_true]
  obtain ⟨a, ea, ta⟩ := hA
  unfold sponge.Squeezing.squeeze_block sponge.SpongeCore.squeeze_block
  simp only [bind_ok, lift_eq, Array.to_slice_mut, Std.uncurry_apply_pair]
  rw [slice_len_to_slice, massert_ok _ hm, bind_ok, ea, bind_ok, read_bytes_block R hR2 _ out, bind_ok]
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, Std.uncurry_apply_pair, ite_self]
  refine ⟨_, _, rfl, ⟨Nat.le_refl _, r, ?_, ta⟩, fun i hi => ?_⟩
  · show r * R.val + R.val = 0 + R.val * (r + 1)
    rw [Nat.mul_comm r, Nat.mul_succ]
    omega
  · rw [Array.from_slice_val _ _ (by rw [rdS_len, hs]), rdS_get _ _ _ _ (by rw [hs]; exact hi),
      Nat.zero_add, byteU_spec _ _ (by omega), ta, sqByte_block _ _ _ _ hi]

theorem arrU8_ext {R : Usize} (x y : Array U8 R) (h : ∀ i, i < R.val → b8 (x.val[i]!) = b8 (y.val[i]!)) :
    x = y := by
  rw [Array.eq_iff]
  have hx : x.val.length = R.val := x.property
  have hy : y.val.length = R.val := y.property
  apply List.ext_getElem (by rw [hx, hy])
  intro j h1 h2
  have e := congrArg ofb8 (h j (by omega))
  rwa [ofb8_b8, ofb8_b8, getElem!_pos x.val j h1, getElem!_pos y.val j h2] at e

/-- A `SpongeX2` lane and a single-state reader over the same input, both at block `r`, write the
same block and both move to block `r + 1`. -/
theorem lane_eq_single {R : Usize} (hR : 0 < R.val) (hR2 : R.val ≤ 200) (dom : UInt8)
    (M : List UInt8) (r : Nat) (q : sponge.Squeezing R) (h : Squeezed q (padded R.val dom M) (R.val * r))
    (out o : Array U8 R) (ho : ∀ i, i < R.val → b8 (o.val[i]!) = stream R.val dom M (R.val * r + i)) :
    ∃ q', sponge.Squeezing.squeeze_block q out = ok (q', o) ∧
      Squeezed q' (padded R.val dom M) (R.val * (r + 1)) := by
  obtain ⟨q', out', e, hq', hb⟩ := squeeze_block_spec hR hR2 q _ r h out
  refine ⟨q', ?_, hq'⟩
  rw [e, arrU8_ext out' o fun i hi => by rw [hb i hi, ho i hi]; rfl]

/-- `SpongeX2::squeeze_blocks` is two independent single-state readers: from block `r` of two
readers over the same inputs, each lane writes what `Squeezing::squeeze_block` writes, and all four
move to block `r + 1`. -/
theorem x2_eq_single (R : Usize) (hR : 0 < R.val) (hR2 : R.val ≤ 200) (dom : UInt8)
    (Ma Mb : List UInt8) (r : Nat) (s : x2.SpongeX2 R) (ha : Pending R.val dom Ma r s.a)
    (hb : Pending R.val dom Mb r s.b) (qa qb : sponge.Squeezing R)
    (hqa : Squeezed qa (padded R.val dom Ma) (R.val * r))
    (hqb : Squeezed qb (padded R.val dom Mb) (R.val * r)) (oa ob : Array U8 R) :
    ∃ s' qa' qb' oa' ob', x2.SpongeX2.squeeze_blocks s oa ob = ok (s', oa', ob') ∧
      sponge.Squeezing.squeeze_block qa oa = ok (qa', oa') ∧
      sponge.Squeezing.squeeze_block qb ob = ok (qb', ob') ∧
      Pending R.val dom Ma (r + 1) s'.a ∧ Pending R.val dom Mb (r + 1) s'.b ∧
      Squeezed qa' (padded R.val dom Ma) (R.val * (r + 1)) ∧
      Squeezed qb' (padded R.val dom Mb) (R.val * (r + 1)) := by
  obtain ⟨s', oa', ob', e, pa, pb, ba, bb⟩ := x2_squeeze_blocks_spec R hR2 dom Ma Mb r s ha hb oa ob
  obtain ⟨qa', ea, sa⟩ := lane_eq_single hR hR2 dom Ma r qa hqa oa oa' ba
  obtain ⟨qb', eb, sb⟩ := lane_eq_single hR hR2 dom Mb r qb hqb ob ob' bb
  exact ⟨s', qa', qb', oa', ob', e, ea, eb, pa, pb, sa, sb⟩

/-- `SpongeX4::squeeze_blocks` is four independent single-state readers: from block `r` of four
readers over the same inputs, lane `l` writes what `Squeezing::squeeze_block` writes for reader
`l`, and all move to block `r + 1`. -/
theorem x4_eq_single (R : Usize) (hR : 0 < R.val) (hR2 : R.val ≤ 200) (dom : UInt8)
    (Ms : Nat → List UInt8) (r : Nat) (s : x4.SpongeX4 R)
    (hs : ∀ l, l < 4 → Pending R.val dom (Ms l) r (s.states.val[l]!))
    (qs : Nat → sponge.Squeezing R)
    (hq : ∀ l, l < 4 → Squeezed (qs l) (padded R.val dom (Ms l)) (R.val * r))
    (out : Array (Array U8 R) 4#usize) :
    ∃ s' out', x4.SpongeX4.squeeze_blocks s out = ok (s', out') ∧
      (∀ l, l < 4 → Pending R.val dom (Ms l) (r + 1) (s'.states.val[l]!)) ∧
      ∀ l, l < 4 → ∃ q', sponge.Squeezing.squeeze_block (qs l) (out.val[l]!) = ok (q', out'.val[l]!) ∧
        Squeezed q' (padded R.val dom (Ms l)) (R.val * (r + 1)) := by
  obtain ⟨s', out', e, ps, bs⟩ := x4_squeeze_blocks_spec R hR2 dom Ms r s hs out
  exact ⟨s', out', e, ps, fun l hl =>
    lane_eq_single hR hR2 dom (Ms l) r (qs l) (hq l hl) _ _ (bs l hl)⟩

/-! ## As SHAKE output -/

/-- A block that is block `r` of the rate-168 SHAKE stream over `B` is bytes `168·r` to
`168·r + 167` of SHAKE128 of `B`. -/
theorem block_shake128 (B : ByteArray) (r : Nat) (out : Array U8 168#usize)
    (h : ∀ i, i < 168 → b8 (out.val[i]!) = stream 168 (b8 sponge.Domain.SHAKE) B.data.toList (168 * r + i)) :
    out.val.map b8 = (Keccak.Spec.Bytes.shake128 B (168 * r + 168)).data.toList.drop (168 * r) := by
  rw [shake128_hash, ← b8_shake]
  exact block_hash 168#usize (by decide) _ _ r out h

/-- A block that is block `r` of the rate-136 SHAKE stream over `B` is bytes `136·r` to
`136·r + 135` of SHAKE256 of `B`. -/
theorem block_shake256 (B : ByteArray) (r : Nat) (out : Array U8 136#usize)
    (h : ∀ i, i < 136 → b8 (out.val[i]!) = stream 136 (b8 sponge.Domain.SHAKE) B.data.toList (136 * r + i)) :
    out.val.map b8 = (Keccak.Spec.Bytes.shake256 B (136 * r + 136)).data.toList.drop (136 * r) := by
  rw [shake256_hash, ← b8_shake]
  exact block_hash 136#usize (by decide) _ _ r out h

/-- `SpongeX2<168>` with SHAKE's domain: block `r` of each lane is block `r` of SHAKE128 of its
input. -/
theorem x2_shake128_blocks (Ba Bb : ByteArray) (r : Nat) (s : x2.SpongeX2 168#usize)
    (ha : Pending 168 (b8 sponge.Domain.SHAKE) Ba.data.toList r s.a)
    (hb : Pending 168 (b8 sponge.Domain.SHAKE) Bb.data.toList r s.b) (oa ob : Array U8 168#usize) :
    ∃ s' oa' ob', x2.SpongeX2.squeeze_blocks s oa ob = ok (s', oa', ob') ∧
      Pending 168 (b8 sponge.Domain.SHAKE) Ba.data.toList (r + 1) s'.a ∧
      Pending 168 (b8 sponge.Domain.SHAKE) Bb.data.toList (r + 1) s'.b ∧
      oa'.val.map b8 = (Keccak.Spec.Bytes.shake128 Ba (168 * r + 168)).data.toList.drop (168 * r) ∧
      ob'.val.map b8 = (Keccak.Spec.Bytes.shake128 Bb (168 * r + 168)).data.toList.drop (168 * r) := by
  obtain ⟨s', oa', ob', e, pa, pb, ba, bb⟩ :=
    x2_squeeze_blocks_spec 168#usize (by decide) _ _ _ r s ha hb oa ob
  exact ⟨s', oa', ob', e, pa, pb, block_shake128 Ba r oa' ba, block_shake128 Bb r ob' bb⟩

/-- `SpongeX2<136>` with SHAKE's domain: block `r` of each lane is block `r` of SHAKE256 of its
input. -/
theorem x2_shake256_blocks (Ba Bb : ByteArray) (r : Nat) (s : x2.SpongeX2 136#usize)
    (ha : Pending 136 (b8 sponge.Domain.SHAKE) Ba.data.toList r s.a)
    (hb : Pending 136 (b8 sponge.Domain.SHAKE) Bb.data.toList r s.b) (oa ob : Array U8 136#usize) :
    ∃ s' oa' ob', x2.SpongeX2.squeeze_blocks s oa ob = ok (s', oa', ob') ∧
      Pending 136 (b8 sponge.Domain.SHAKE) Ba.data.toList (r + 1) s'.a ∧
      Pending 136 (b8 sponge.Domain.SHAKE) Bb.data.toList (r + 1) s'.b ∧
      oa'.val.map b8 = (Keccak.Spec.Bytes.shake256 Ba (136 * r + 136)).data.toList.drop (136 * r) ∧
      ob'.val.map b8 = (Keccak.Spec.Bytes.shake256 Bb (136 * r + 136)).data.toList.drop (136 * r) := by
  obtain ⟨s', oa', ob', e, pa, pb, ba, bb⟩ :=
    x2_squeeze_blocks_spec 136#usize (by decide) _ _ _ r s ha hb oa ob
  exact ⟨s', oa', ob', e, pa, pb, block_shake256 Ba r oa' ba, block_shake256 Bb r ob' bb⟩

/-- `SpongeX4<168>` with SHAKE's domain: block `r` of lane `l` is block `r` of SHAKE128 of input
`l`. -/
theorem x4_shake128_blocks (Bs : Nat → ByteArray) (r : Nat) (s : x4.SpongeX4 168#usize)
    (hs : ∀ l, l < 4 → Pending 168 (b8 sponge.Domain.SHAKE) (Bs l).data.toList r (s.states.val[l]!))
    (out : Array (Array U8 168#usize) 4#usize) :
    ∃ s' out', x4.SpongeX4.squeeze_blocks s out = ok (s', out') ∧
      (∀ l, l < 4 →
        Pending 168 (b8 sponge.Domain.SHAKE) (Bs l).data.toList (r + 1) (s'.states.val[l]!)) ∧
      ∀ l, l < 4 → (out'.val[l]!).val.map b8 =
        (Keccak.Spec.Bytes.shake128 (Bs l) (168 * r + 168)).data.toList.drop (168 * r) := by
  obtain ⟨s', out', e, ps, bs⟩ :=
    x4_squeeze_blocks_spec 168#usize (by decide) _ (fun l => (Bs l).data.toList) r s hs out
  exact ⟨s', out', e, ps, fun l hl => block_shake128 (Bs l) r _ (bs l hl)⟩

/-- `SpongeX4<136>` with SHAKE's domain: block `r` of lane `l` is block `r` of SHAKE256 of input
`l`. -/
theorem x4_shake256_blocks (Bs : Nat → ByteArray) (r : Nat) (s : x4.SpongeX4 136#usize)
    (hs : ∀ l, l < 4 → Pending 136 (b8 sponge.Domain.SHAKE) (Bs l).data.toList r (s.states.val[l]!))
    (out : Array (Array U8 136#usize) 4#usize) :
    ∃ s' out', x4.SpongeX4.squeeze_blocks s out = ok (s', out') ∧
      (∀ l, l < 4 →
        Pending 136 (b8 sponge.Domain.SHAKE) (Bs l).data.toList (r + 1) (s'.states.val[l]!)) ∧
      ∀ l, l < 4 → (out'.val[l]!).val.map b8 =
        (Keccak.Spec.Bytes.shake256 (Bs l) (136 * r + 136)).data.toList.drop (136 * r) := by
  obtain ⟨s', out', e, ps, bs⟩ :=
    x4_squeeze_blocks_spec 136#usize (by decide) _ (fun l => (Bs l).data.toList) r s hs out
  exact ⟨s', out', e, ps, fun l hl => block_shake256 (Bs l) r _ (bs l hl)⟩

end keccak_kmac.Multi
