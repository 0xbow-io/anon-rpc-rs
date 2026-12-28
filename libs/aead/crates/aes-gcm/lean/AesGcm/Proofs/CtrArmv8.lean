import AesGcm.Proofs.CtrSpec
import AesGcm.Proofs.CtrXor
import AesGcm.Proofs.Armv8CtrRun
import AesGcm.Proofs.Armv8Key

/-!
# `Ctr` through the AES instructions against SP 800-38A counter mode

On aarch64 with `aes` the engine is `Armv8`: the expanded key, the rest of the last keystream
block and how much of it is spent. `apply_armv8` (`src/ctr.rs`) first spends the rest of that
block, then XORs whole blocks through `encrypt_one`, `ctr_xor`, `encrypt4` or `gctr`, and keeps the
keystream block of a partial last block. The 32-bit counters of `ctr_xor` and `gctr` agree with
the full 128-bit counter on each run, because `armv8_whole` and `apply_armv8` cut runs where the
low 32 bits wrap.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrArmv8

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop
  AesGcm.Bitsliced AesGcm.AesKey AesGcm.Armv8 AesGcm.CtrMode AesGcm.CtrXor

/-! ## The keystream in the forms the code computes -/

/-- The keystream of `CIPHER()` under the schedule `W` with `nr` rounds, from `T1`. -/
abbrev ksOf (nr : Nat) (W : _root_.Array Aes.Word) (T1 : Block) : Nat → UInt8 :=
  Ctr.keystream (fun B => Aes.cipher B nr W) T1

theorem blk_idx (B B' : Block) (i i' : Nat) (hB : B = B') (hi : i = i') (h : i < 16)
    (h' : i' < 16) : B[i]'h = B'[i']'h' := by
  subst hB; subst hi; rfl

theorem ks_block (ciph : Block → Block) (T1 : Block) (q k : Nat) (hk : k < 16) :
    Ctr.keystream ciph T1 (16 * q + k) = (ciph (Ctr.counter T1 q))[k]'hk := by
  unfold Ctr.keystream
  exact blk_idx _ _ _ _ (by rw [show (16 * q + k) / 16 = q by omega]) (by omega) _ _

/-- A block the code holds is keystream block `q`. -/
theorem ks_pad (ciph : Block → Block) (T1 : Block) (q : Nat) (a : Array Std.U8 16#usize)
    (h : sv a = ciph (Ctr.counter T1 q)) (k : Nat) (hk : k < 16) :
    toU8 (a.val[k]!) = Ctr.keystream ciph T1 (16 * q + k) := by
  rw [ks_block _ _ _ _ hk, ← h, sv_getElem _ _ hk, getElem!_pos a.val k (by simp; omega)]
  rfl

/-- The GCM kernels' keystream octet, inside a run where the low 32 bits of the counter do not
wrap, is the counter-mode keystream's. -/
theorem ksByte_eq (ciph : Block → Block) (T1 : Block) (q c j : Nat)
    (hc : c = (int T1 + q) % 2 ^ 128) (hj : c % 2 ^ 32 + j / 16 < 2 ^ 32) :
    ksByte ciph c j = Ctr.keystream ciph T1 (16 * q + j) := by
  unfold ksByte
  rw [keystream_eq]
  have hlt : c < 2 ^ 128 := by rw [hc]; exact Nat.mod_lt _ (by norm_num)
  exact blk_idx _ _ _ _ (by
    rw [incN_run c (j / 16) hlt hj, hc, Nat.mod_add_mod,
      show (16 * q + j) / 16 = q + j / 16 by omega, Nat.add_assoc]) (by omega) _ _

theorem toU8_xor (a b x : Std.U8) (h : x.bv = a.bv ^^^ b.bv) : toU8 x = toU8 a ^^^ toU8 b := by
  show (⟨x.bv⟩ : UInt8) = ⟨a.bv⟩ ^^^ ⟨b.bv⟩
  rw [h]; rfl

theorem XorOf.xorAt {ks : Nat → UInt8} {o : Nat} {d0 d k : List Std.U8} (hx : XorOf d0 d k)
    (hk : ∀ j < d0.length, toU8 k[j]! = ks (o + j)) : XorAt ks o d0 d := by
  obtain ⟨hl, hx⟩ := hx
  refine ⟨hl, fun j hj => ?_⟩
  rw [toU8_xor _ _ _ (hx j (by omega)), hk j (by omega)]

theorem CtrDone.xorAt {ciph : Block → Block} {c : Nat} {b0 b : Slice Std.U8} {ks : Nat → UInt8}
    {o : Nat} (hd : CtrDone ciph c b0 b b0.length) (hk : ∀ j < b0.length, ksByte ciph c j = ks (o + j)) :
    XorAt ks o b0.val b.val := by
  obtain ⟨hl, hx, _⟩ := hd
  refine ⟨hl, fun j hj => ?_⟩
  have hj' : j < b0.length := by simp only [Slice.length] at hl ⊢; omega
  rw [hx j hj', hk j hj']

theorem wadd_val (a b : Std.U128) :
    (core.num.U128.wrapping_add a b).val = (a.val + b.val) % 2 ^ 128 := by
  simp [core.num.U128.wrapping_add, U128.size_def, U128.numBits]

@[step] theorem u8_try_from_step (i : Std.Usize) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i ⦃ r =>
      i.val < 256 → ∃ x : Std.U8, r = .Ok x ∧ x.val = i.val ⦄ := by
  unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  split
  · simp only [WP.spec_ok]
    intro _
    exact ⟨_, rfl, by simp [UScalar.cast_val_eq]; scalar_tac⟩
  · simp only [WP.spec_ok]
    intro h
    exfalso
    rename_i hn
    exact hn (by scalar_tac)

@[simp] theorem to_slice_val {T : Type} {N : Std.Usize} (a : Array T N) :
    (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

@[simp] theorem to_slice_length {T : Type} {N : Std.Usize} (a : Array T N) :
    (Array.to_slice a).length = N.val := by
  simp [Slice.length]

theorem block_bytes : ctr.BLOCK_BYTES = 16#usize := by unfold ctr.BLOCK_BYTES; rfl

/-! ## `armv8_one` and `armv8_tail` -/

/-- `armv8_one` XORs one block with keystream block `q`. -/
theorem armv8_one_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (q : Nat) (counter : Std.U128)
    (hc : counter.val = (int T1 + q) % 2 ^ 128) (block : Slice Std.U8) (hl : block.length = 16) :
    ctr.armv8_one keys rounds counter block ⦃ r =>
      XorAt (ksOf rounds.val W T1) (16 * q) block.val r.val ⦄ := by
  unfold ctr.armv8_one
  have hb : Slice.len block = ctr.BLOCK_BYTES := by
    rw [block_bytes]; apply UScalar.eq_of_val_eq; simp [hl]
  simp only [massert, hb, ↓reduceIte, bind_ok, lift]
  step with encrypt_one_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter)
    as ⟨pad, hpad⟩
  have hpad' : sv pad = (fun B => Aes.cipher B rounds.val W) (Ctr.counter T1 q) := by
    rw [hpad, counter_eq, ← hc]
    exact congrArg (fun B => Aes.cipher B rounds.val W) (blk_to_be_bytes counter)
  step with xor_spec block (Array.to_slice pad) (by simp [hl]) as ⟨r, hr⟩
  step*
  exact XorOf.xorAt hr (fun j hj => by
    have hj16 : j < 16 := by simp only [Slice.length] at hl; omega
    simp only [to_slice_val]
    exact ks_pad _ T1 q pad hpad' j hj16)

/-- `armv8_tail` XORs a partial block with keystream block `q` and keeps that block. -/
theorem armv8_tail_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (q : Nat) (pad : Array Std.U8 16#usize)
    (counter : Std.U128) (hc : counter.val = (int T1 + q) % 2 ^ 128) (tail : Slice Std.U8)
    (h0 : 0 < tail.length) (h16 : tail.length < 16) :
    ctr.armv8_tail keys rounds pad 0#u8 counter tail ⦃ pad1 used1 counter1 tail1 =>
      XorAt (ksOf rounds.val W T1) (16 * q) tail.val tail1.val ∧ used1.val = tail.length ∧
      counter1.val = (counter.val + 1) % 2 ^ 128 ∧
      ∀ k < 16, toU8 (pad1.val[k]!) = ksOf rounds.val W T1 (16 * q + k) ⦄ := by
  unfold ctr.armv8_tail
  have hz : Slice.len tail ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; rw [Slice.len_val] at this
    exact absurd this (by show tail.length ≠ 0; omega)
  have hlt : Slice.len tail < ctr.BLOCK_BYTES := by
    rw [block_bytes]; show (Slice.len tail).val < 16; rw [Slice.len_val]; exact h16
  simp only [massert, hz, hlt, ↓reduceIte, bind_ok, lift, not_false_eq_true]
  step with encrypt_one_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter)
    as ⟨pad1, hpad⟩
  have hpad' : sv pad1 = (fun B => Aes.cipher B rounds.val W) (Ctr.counter T1 q) := by
    rw [hpad, counter_eq, ← hc]
    exact congrArg (fun B => Aes.cipher B rounds.val W) (blk_to_be_bytes counter)
  step
  step with xor_spec tail (Array.to_slice pad1) (by have e : (Array.to_slice pad1).length = 16 := to_slice_length pad1; omega)
    as ⟨r, hr⟩
  step with u8_try_from_step (Slice.len r) as ⟨nx, hnx⟩
  obtain ⟨x, rfl, hx⟩ := hnx (by
    have := hr.1; simp only [Slice.len_val, Slice.length] at this h16 ⊢; omega)
  simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok,
    core.result.Result.unwrap_or_default, WP.spec_ok]
  refine ⟨XorOf.xorAt hr (fun j hj => by
      simp only [to_slice_val]
      exact ks_pad _ T1 q pad1 hpad' j (by simp only [Slice.length] at h16; omega)),
    by rw [hx]; have := hr.1; simp only [Slice.len_val, Slice.length] at this ⊢; omega, wadd_val _ _, fun k hk => ks_pad _ T1 q pad1 hpad' k hk⟩

/-! ## `xor_buffered` -/

/-- The kept keystream block: octets `used` to 15 are keystream octets `o - o % 16 + k`. -/
def PadAt (ks : Nat → UInt8) (pad : Array Std.U8 16#usize) (used : Std.U8) (o : Nat) : Prop :=
  used.val ≠ 0 → ∀ k, used.val ≤ k → k < 16 → toU8 (pad.val[k]!) = ks (o - o % 16 + k)

/-- What `xor_buffered` leaves: it spent the kept keystream block on the first `h` octets. -/
def XbPost (ks : Nat → UInt8) (o : Nat) (pad : Array Std.U8 16#usize) (used : Std.U8)
    (data rest : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8) (used1 : Std.U8) : Prop :=
  ∃ h, h ≤ data.length ∧ rest.val = data.val.drop h ∧ used1.val = (o + h) % 16 ∧
    (used1.val ≠ 0 → h = data.length) ∧ (used.val = 0 → h = 0) ∧ used.val + h ≤ 16 ∧
    PadAt ks pad used1 (o + h) ∧
    ∃ head, XorAt ks o (data.val.take h) head ∧
      ∀ r1 : Slice Std.U8, r1.length = rest.length → (back r1).val = head ++ r1.val

/-- `xor_buffered` spends the kept keystream block on the first `h` octets. -/
theorem xor_buffered_spec (ks : Nat → UInt8) (o : Nat) (pad : Array Std.U8 16#usize)
    (used : Std.U8) (hu : used.val = o % 16) (hp : PadAt ks pad used o) (data : Slice Std.U8) :
    ctr.xor_buffered pad used data ⦃ rest back used1 =>
      XbPost ks o pad used data rest back used1 ⦄ := by
  unfold ctr.xor_buffered XbPost
  simp only [lift, bind_ok]
  have hpv : (core.convert.num.FromUsizeU8.from used).val = used.val :=
    core.convert.num.FromUsizeU8.from_val_eq used
  have hp16 : core.convert.num.FromUsizeU8.from used < ctr.BLOCK_BYTES := by
    rw [block_bytes]; show _ < (16#usize).val; rw [hpv, hu]; exact Nat.mod_lt _ (by decide)
  simp only [massert, hp16, ↓reduceIte, bind_ok]
  split
  · rename_i h0
    have hz : used.val = 0 := by rw [← hpv, h0]; rfl
    simp only [WP.spec_ok]
    refine ⟨0, by omega, by simp, by omega, by omega, fun _ => rfl, by omega,
      by simpa using hp, [], by simp [XorAt], fun r1 _ => rfl⟩
  · rename_i h0
    have hnz : used.val ≠ 0 := by
      intro h; apply h0; apply UScalar.eq_of_val_eq; rw [hpv, h]; rfl
    rw [block_bytes]
    step as ⟨i, hi⟩
    have hiv : i.val = 16 - used.val := by rw [hi, hpv]
    step as ⟨hd, rest, back, hlen1, hlen2, hhead, hrest, hback⟩
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    have hle : core.convert.num.FromUsizeU8.from used ≤ (Array.to_slice pad).length := by
      show _ ≤ _; rw [hpv]; simp; omega
    simp only [hle, ↓reduceIte, bind_ok, core.option.Option.unwrap_or_default]
    have hmin : (core.cmp.impls.OrdUsize.min i (Slice.len data)).val =
        min (16 - used.val) data.length := by
      simp [hiv]
    step with xor_spec hd ((Array.to_slice pad).drop (core.convert.num.FromUsizeU8.from used))
      (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop,
            to_slice_val] at hlen1 ⊢
          rw [hlen1, hmin, hpv]; simp) as ⟨head1, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with u8_try_from_step i3 as ⟨nx, hnx⟩
    obtain ⟨x, rfl, hx3⟩ := hnx (by rw [hi3]; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    clear hnx
    simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok, core.result.Result.unwrap_or_default]
    have hpd : hd.val = data.val.take (min (16 - used.val) data.length) := by rw [hhead, hmin]
    have hrd : rest.val = data.val.drop (min (16 - used.val) data.length) := by rw [hrest, hmin]
    have hxv : x.val = (o + min (16 - used.val) data.length) % 16 := by
      rw [hx3, hi3, hi2, hpv, hmin]
      show (used.val + min (16 - used.val) data.length) % 16 = _
      omega
    have hhl : hd.val.length = min (16 - used.val) data.length := by
      rw [hpd, List.length_take]; simp only [Slice.length]; omega
    have hxa : XorAt ks o (data.val.take (min (16 - used.val) data.length)) head1.val := by
      rw [← hpd]
      refine XorOf.xorAt hx (fun j hj => ?_)
      simp only [Slice.getElem!_val_drop, to_slice_val, hpv]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD,
        hp hnz (used.val + j) (by omega) (by omega)]
      congr 1
      omega
    have hbk : ∀ r1 : Slice Std.U8, r1.length = rest.length →
        (back (head1, r1)).val = head1.val ++ r1.val := fun r1 hr1 =>
      (hback head1 r1 (by show head1.val.length = _; rw [hx.1]; exact hlen1) (by rw [hr1, hlen2])).1
    split
    · rename_i hx0
      have hx0' : x.val = 0 := by rw [hx0]; rfl
      simp only [WP.spec_ok]
      refine ⟨min (16 - used.val) data.length, by omega, hrd, hxv, fun h => absurd hx0' h,
        fun h => absurd h hnz, by omega, fun h => absurd hx0' h, head1.val, hxa, hbk⟩
    · rename_i hx0
      have hx0' : x.val ≠ 0 := fun h => hx0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have hlt : min (16 - used.val) data.length = data.length := by omega
      step as ⟨b1, hb1⟩
      have hre : rest.length = 0 := by rw [hlen2, hmin, hlt]; omega
      simp only [hb1, hre, ↓reduceIte, bind_ok, WP.spec_ok]
      refine ⟨min (16 - used.val) data.length, by omega, hrd, hxv, fun _ => hlt,
        fun h => absurd h hnz, by omega, fun _ k hk1 hk2 => ?_, head1.val, hxa, hbk⟩
      rw [hp hnz k (by rw [hxv] at hk1; omega) hk2]
      congr 1
      omega

/-! ## `armv8_four` -/

@[step] theorem four_bytes_spec : ctr.FOUR_BYTES ⦃ r => r.val = 64 ⦄ := by
  unfold ctr.FOUR_BYTES; rw [block_bytes]; step*

theorem counter_add (T1 : Block) (q k : Nat) (counter : Std.U128)
    (hc : counter.val = (int T1 + q) % 2 ^ 128) :
    (counter.val + k) % 2 ^ 128 = (int T1 + (q + k)) % 2 ^ 128 := by
  rw [hc, Nat.mod_add_mod, Nat.add_assoc]

theorem sv_be (y : Std.U128) : sv (core.num.U128.to_be_bytes y) = ofInt y.val :=
  blk_to_be_bytes y

theorem flat_len16 (a : Array (Array Std.U8 16#usize) 4#usize) :
    (a.val.flatMap (fun b => b.val)).length = 64 := by
  rw [flat_length]; simp

/-- `armv8_four` XORs one to four blocks, the last maybe partial, with keystream blocks `q` on, and
keeps the block of a partial last one. -/
theorem armv8_four_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (q : Nat) (pad : Array Std.U8 16#usize)
    (counter : Std.U128) (hc : counter.val = (int T1 + q) % 2 ^ 128) (rest : Slice Std.U8)
    (h0 : 0 < rest.length) (h64 : rest.length ≤ 64) :
    ctr.armv8_four keys rounds pad 0#u8 counter rest ⦃ pad1 used1 counter1 rest1 =>
      XorAt (ksOf rounds.val W T1) (16 * q) rest.val rest1.val ∧
      used1.val = rest.length % 16 ∧
      counter1.val = (counter.val + (rest.length + 15) / 16) % 2 ^ 128 ∧
      PadAt (ksOf rounds.val W T1) pad1 used1 (16 * q + rest.length) ⦄ := by
  unfold ctr.armv8_four
  have hz : Slice.len rest ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; rw [Slice.len_val] at this
    exact absurd this (by show rest.length ≠ 0; omega)
  simp only [massert, hz, ↓reduceIte, bind_ok, not_false_eq_true]
  step as ⟨f4, hf4⟩
  have h64' : Slice.len rest ≤ f4 := by
    show (Slice.len rest).val ≤ f4.val; rw [Slice.len_val, hf4]; exact h64
  simp only [h64', ↓reduceIte, bind_ok, block_bytes]
  have hcall : ∀ i : Std.Usize, i.val < (4#usize).val →
      ctr.armv8_four.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut counter i
        ⦃ v g => sv v = Ctr.counter T1 (q + i.val) ∧ g = counter ⦄ := by
    intro i hi
    unfold ctr.armv8_four.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair, and_true]
    rw [sv_be, wadd_val, counter_eq, UScalar.cast_val_eq]
    have hi4 : i.val < 4 := hi
    congr 1
    rw [← counter_add T1 q i.val counter hc]
    congr 2
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  step with core.array.from_fn.spec_stateless_getElem! 4#usize
    ctr.armv8_four.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816 counter
    (fun j v => sv v = Ctr.counter T1 (q + j)) hcall as ⟨blocks, hbl⟩
  step with encrypt4_spec keys W rounds hcpu hnr hk blocks as ⟨b1, hb1⟩
  have hblk : ∀ k < 4, sv (b1.val[k]!) =
      (fun B => Aes.cipher B rounds.val W) (Ctr.counter T1 (q + k)) := by
    intro k hk4
    have := hb1 k hk4
    simp only [Bitsliced.blocksOf] at this
    rw [this, ← Array.getElem!_Nat_eq, hbl k hk4]
  simp only [lift, bind_ok, core.slice.SliceArray.as_flattened, to_slice_val]
  have hfl : (b1.val.flatMap (fun b => b.val)).length ≤ Usize.max := by
    rw [flat_len16]; scalar_tac
  simp only [hfl, ↓reduceDIte, bind_ok]
  step with xor_spec rest (Slice.from (b1.val.flatMap (fun b => b.val)) hfl)
    (by simp only [Slice.length, Slice.from_val, flat_len16] at h64 ⊢; omega) as ⟨r, hr⟩
  have hrl : r.length = rest.length := by
    have := hr.1; simp only [Slice.length] at this ⊢; exact this
  have hxa : XorAt (ksOf rounds.val W T1) (16 * q) rest.val r.val := by
    refine XorOf.xorAt hr (fun j hj => ?_)
    have hj64 : j < 64 := by simp only [Slice.length] at h64; omega
    have e : j = j / 16 * 16 + j % 16 := (Nat.div_add_mod' j 16).symm
    have hf := flat_getElem! (N := 16#usize) b1.val (j / 16) (j % 16) (by simp; omega)
      (Nat.mod_lt _ (by decide))
    rw [show (16#usize).val = 16 from rfl] at hf
    simp only [Slice.from_val]
    rw [e, hf, ks_pad (fun B => Aes.cipher B rounds.val W) T1 (q + j / 16) _ (hblk (j / 16) (by omega)) (j % 16)
      (Nat.mod_lt _ (by decide))]
    congr 1
    omega
  simp only [core.num.Usize.div_ceil]
  step with UScalar.div_ceil.spec (Slice.len r) 16#usize (by decide)
    as ⟨taken, htk⟩
  have htv : taken.val = (rest.length + 15) / 16 := by
    rw [htk, Slice.len_val, hrl]; simp [Nat.ceilDiv_eq_add_pred_div]
  step as ⟨tl, htl⟩
  have htlv : tl.val = rest.length % 16 := by
    rw [htl, Slice.len_val, hrl]
  split
  · rename_i hne
    have hne' : tl.val ≠ 0 := by
      intro h; apply absurd hne; simp only [bne_iff_ne, ne_eq, not_not]
      exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = (rest.length + 15) / 16 - 1 := by rw [hi4, htv]
    have hi4l : i4.val < 4 := by rw [hi4v]; omega
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
    have hget : (Array.to_slice b1)[i4]? = some (b1.val[i4.val]!) := by
      have hl : i4.val < b1.val.length := by simp; omega
      simp [Array.to_slice, getElem!_pos b1.val i4.val hl]
    rw [hget]
    simp only [bind_ok]
    step with u8_try_from_step tl as ⟨nx, hnx⟩
    obtain ⟨x, rfl, hx⟩ := hnx (by rw [htlv]; omega)
    clear hnx
    simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok, core.result.Result.unwrap_or_default]
    step*
    have hcv : (UScalar.cast UScalarTy.U128 taken).val = taken.val := by
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; rw [htv]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hxa, by rw [hx, htlv], by rw [wadd_val, hcv, htv], fun _ k hk1 hk2 => ?_⟩
    rw [ks_pad (fun B => Aes.cipher B rounds.val W) T1 (q + i4.val) _ (hblk i4.val hi4l) k hk2]
    congr 1
    rw [hx, htlv] at hk1
    rw [hi4v]
    simp only [Slice.length] at hk1 h0 h64 htlv hne' ⊢
    omega
  · rename_i hne
    have he : tl.val = 0 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hne; rw [hne]; rfl
    step*
    have hcv : (UScalar.cast UScalarTy.U128 taken).val = taken.val := by
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; rw [htv]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hxa, by rw [← htlv, he]; rfl, by rw [wadd_val, hcv, htv], fun h => absurd rfl h⟩

/-! ## `armv8_whole` -/

@[step] theorem low_word_spec : ctr.LOW_WORD_BLOCKS ⦃ r => r.val = 2 ^ 32 ⦄ := by
  unfold ctr.LOW_WORD_BLOCKS; step*

@[step] theorem usize_try_from_step (i : Std.U128) :
    Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from i ⦃ r =>
      ∀ u : Std.Usize, i.val ≤ u.val → ∃ x : Std.Usize, r = .Ok x ∧ x.val = i.val ⦄ := by
  unfold Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
  split
  · simp only [WP.spec_ok]
    intro u h
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := u.hBounds
    simp only [UScalarTy.numBits] at this ⊢
    omega
  · simp only [WP.spec_ok]
    intro u h
    exfalso
    rename_i hn
    apply hn
    scalar_tac

@[step] theorem saturating_mul_step (a b : Std.Usize) :
    core.num.Usize.saturating_mul a b ⦃ r =>
      ∀ u : Std.Usize, a.val * b.val ≤ u.val → r.val = a.val * b.val ⦄ := by
  simp only [core.num.Usize.saturating_mul, WP.spec_ok]
  intro u h
  have hb := u.hBounds
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
  have hp : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits] at hb ⊢
  rw [Nat.min_eq_left (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- `whole` is the original buffer from octet `d` on, `d` octets are done, and `back` puts the
done octets in front of what it is given. -/
def WholeInv (ks : Nat → UInt8) (T1 : Block) (q0 : Nat) (w0 : Slice Std.U8)
    (x : (Slice Std.U8 → Slice Std.U8) × Std.U128 × Slice Std.U8) : Prop :=
  ∃ d, d % 16 = 0 ∧ d ≤ w0.length ∧ x.2.2.val = w0.val.drop d ∧
    x.2.1.val = (int T1 + (q0 + d / 16)) % 2 ^ 128 ∧
    ∃ head, XorAt ks (16 * q0) (w0.val.take d) head ∧
      ∀ r1 : Slice Std.U8, r1.length = x.2.2.length → (x.1 r1).val = head ++ r1.val

theorem whole_body_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (q0 : Nat) (w0 : Slice Std.U8)
    (hw0 : w0.length % 16 = 0) (back : Slice Std.U8 → Slice Std.U8) (counter : Std.U128)
    (whole : Slice Std.U8) (hinv : WholeInv (ksOf rounds.val W T1) T1 q0 w0 (back, counter, whole)) :
    ctr.armv8_whole_loop.body keys rounds back counter whole ⦃ r =>
      match r with
      | .done y => y.1.val = (int T1 + (q0 + w0.length / 16)) % 2 ^ 128 ∧
          XorAt (ksOf rounds.val W T1) (16 * q0) w0.val y.2.val
      | .cont x' => WholeInv (ksOf rounds.val W T1) T1 q0 w0 x' ∧
          x'.2.2.length < whole.length ⦄ := by
  obtain ⟨d, hd16, hdl, hwv, hcv, head, hxa, hback⟩ := hinv
  simp only at hwv hcv hback
  have hwl : whole.length = w0.length - d := by
    simp only [Slice.length]; rw [hwv, List.length_drop]
  unfold ctr.armv8_whole_loop.body
  step as ⟨e, he⟩
  split
  · rename_i hemp
    have h0 : whole.length = 0 := by simpa [hemp] using he
    have hdw : d = w0.length := by omega
    simp only [WP.spec_ok]
    refine ⟨by rw [hcv, hdw], ?_⟩
    rw [hback whole rfl]
    have hwn : whole.val = [] := by
      simp only [Slice.length] at h0; exact List.eq_nil_of_length_eq_zero h0
    rw [hwn, List.append_nil]
    have := hxa
    rwa [hdw, List.take_of_length_le (by simp [Slice.length])] at this
  · rename_i hemp
    have hpos : 0 < whole.length := by
      have : ¬ whole.length = 0 := by simpa [hemp] using he
      omega
    have hw16 : whole.length % 16 = 0 := by rw [hwl]; omega
    have hlt128 : counter.val < 2 ^ 128 := by have := counter.hBounds; simpa using this
    simp only [block_bytes]
    step as ⟨lw, hlw⟩
    step as ⟨low, hlow⟩
    step as ⟨i2, hi2⟩
    step as ⟨blocks, hbl⟩
    step as ⟨i3, hi3⟩
    step as ⟨run, hrun⟩
    have hi2v : i2.val = whole.length / 16 := by rw [hi2]; simp
    have hblv : blocks.val = whole.length / 16 := by
      rw [hbl, UScalar.cast_val_eq, hi2v]; simp only [UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      have : whole.length ≤ Usize.max := whole.property
      have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
        rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
      have : System.Platform.numBits ≤ 64 := by cases System.Platform.numBits_eq <;> simp [*]
      have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
      omega
    have hlowv : low.val = counter.val % 2 ^ 32 := by rw [hlow, hlw]
    have hi3v : i3.val = 2 ^ 32 - counter.val % 2 ^ 32 := by rw [hi3, hlw, hlowv]
    have hrunv : run.val = min (whole.length / 16) (2 ^ 32 - counter.val % 2 ^ 32) := by
      rw [hrun]; simp [hblv, hi3v]
    have hrun1 : 1 ≤ run.val := by rw [hrunv]; omega
    have hrb : counter.val % 2 ^ 32 + run.val ≤ 2 ^ 32 := by rw [hrunv]; omega
    step with usize_try_from_step run as ⟨rr, hrr⟩
    obtain ⟨u, rfl, hu⟩ := hrr i2 (by rw [hi2v, hrunv]; omega)
    clear hrr
    simp only [core.result.Result.unwrap_or, lift, bind_ok]
    step with saturating_mul_step u 16#usize as ⟨rl, hrl⟩
    have hrlv : rl.val = 16 * run.val := by
      rw [hrl (Slice.len whole) (by
        rw [hu, Slice.len_val]; simp only [UScalar.val] at hrunv ⊢; omega), hu]
      exact Nat.mul_comm _ _
    have hminv : (core.cmp.impls.OrdUsize.min rl (Slice.len whole)).val = 16 * run.val := by
      simp only [core.cmp.impls.OrdUsize.min_val, hrlv, Slice.len_val, hrunv]; omega
    step as ⟨now, later, back2, hn1, hn2, hnow, hlater, hb2⟩
    rw [hminv] at hn1 hn2 hnow hlater hb2
    have qq := q0 + d / 16
    have hfin : ∀ now1 : Slice Std.U8,
        XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) now.val now1.val →
        WholeInv (ksOf rounds.val W T1) T1 q0 w0
          (fun s => back (back2 (now1, s)), core.num.U128.wrapping_add counter run, later) ∧
          later.length < whole.length := by
      intro now1 hx
      refine ⟨⟨d + 16 * run.val, by omega, by rw [hwl] at hn2; omega, ?_, ?_, ?_⟩, by omega⟩
      · simp only; rw [hlater, hwv, List.drop_drop]
      · simp only; rw [wadd_val, hcv, Nat.mod_add_mod]; congr 1; omega
      · refine ⟨head ++ now1.val, ?_, fun r1 hr1 => ?_⟩
        · rw [List.take_add, ← hwv, ← hnow]
          refine XorAt.append hxa (XorAt.offset ?_ hx)
          rw [List.length_take]; simp only [Slice.length] at hdl; rw [Nat.min_eq_left hdl]; omega
        · simp only at hr1 ⊢
          have hn1l : now1.length = 16 * run.val := by
            have := hx.1; simp only [Slice.length] at this hn1 ⊢; omega
          rw [hback _ (by rw [(hb2 now1 r1 hn1l (by rw [hr1, hn2])).2]),
            (hb2 now1 r1 hn1l (by rw [hr1, hn2])).1, List.append_assoc]
    step as ⟨f4, hf4⟩
    step as ⟨i9, hi9⟩
    have hi9v : i9.val = 128 := by rw [hi9, hf4]
    split
    · rename_i h128
      have hr9 : 9 ≤ run.val := by
        have : (Slice.len now).val > i9.val := h128
        rw [Slice.len_val, hn1, hi9v] at this; omega
      apply WP.spec_bind (Pₘ := fun now1 : Slice Std.U8 =>
        XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) now.val now1.val)
      swap
      · intro now1 hx
        simp only [WP.spec_ok]
        exact hfin now1 hx
      step as ⟨first, others, back1, hf1, hf2, hfirst, hothers, hb1⟩
      step with gctr_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter) others
        as ⟨pad, others1, hp1, hpd⟩
      step with xor_spec first (Array.to_slice pad) (by rw [hf1, to_slice_length]; rfl)
        as ⟨first1, hx1⟩
      step*
      have hcounter : Ctr.counter T1 (q0 + d / 16) = ofInt counter.val := by
        rw [counter_eq, ← hcv]
      have hxf : XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) first.val first1.val :=
        XorOf.xorAt hx1 (fun j hj => by
          simp only [to_slice_val]
          rw [ks_pad (fun B => Aes.cipher B rounds.val W) T1 (q0 + d / 16) pad (by
            show blk pad = _
            rw [hp1, blk_to_be_bytes, hcounter]) j (by
              simp only [Slice.length] at hf1; omega)])
      have hinc : incN (int (blk (core.num.U128.to_be_bytes counter))) 1 =
          (int T1 + (q0 + d / 16 + 1)) % 2 ^ 128 := by
        rw [blk_to_be_bytes, int_ofInt _ hlt128, incN_run _ _ hlt128 (by omega), hcv,
          Nat.mod_add_mod, Nat.add_assoc]
      have hincl : incN (int (blk (core.num.U128.to_be_bytes counter))) 1 % 2 ^ 32 =
          counter.val % 2 ^ 32 + 1 := by
        rw [blk_to_be_bytes, int_ofInt _ hlt128]; unfold incN; omega
      have hxo : XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16) + first.val.length)
          others.val others1.val := by
        refine CtrDone.xorAt hpd (fun j hj => ?_)
        rw [ksByte_eq _ T1 (q0 + d / 16 + 1) _ j hinc (by
          rw [hincl]; rw [hf2, hn1, hrunv] at hj; omega)]
        congr 1
        simp only [Slice.length] at hf1
        rw [hf1]; simp; ring
      have hnowv : now.val = first.val ++ others.val := by
        rw [hfirst, hothers, List.take_append_drop]
      rw [(hb1 first1 others1 (by have := hx1.1; simp only [Slice.length] at this hf1 ⊢; omega)
        (by have := hpd.1; rw [this, hf2])).1, hnowv]
      exact XorAt.append hxf hxo

    · rename_i h128
      have hr8 : run.val ≤ 8 := by
        have : ¬ (Slice.len now).val > i9.val := h128
        rw [Slice.len_val, hn1, hi9v] at this; omega
      split
      · rename_i h16
        have hr1 : run.val = 1 := by
          have := congrArg UScalar.val h16; rw [Slice.len_val, hn1] at this; simp at this; omega
        step with armv8_one_spec hcpu keys rounds hnr W hk T1 (q0 + d / 16) counter hcv now
          (by rw [hn1, hr1]) as ⟨now1, hx⟩
        exact hfin now1 hx
      · rename_i h16
        have hr2 : 2 ≤ run.val := by
          have : (Slice.len now).val ≠ 16 := fun h => h16 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          rw [Slice.len_val, hn1] at this; omega
        split
        · rename_i h64
          have hr4 : run.val ≤ 4 := by
            have : (Slice.len now).val ≤ f4.val := h64
            rw [Slice.len_val, hn1, hf4] at this; omega
          step with ctr_xor_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter) now
            (by rw [hn1]; omega) (by rw [hn1]; omega) (by rw [hn1]; omega) as ⟨now1, hd⟩
          refine hfin now1 (CtrDone.xorAt hd (fun j hj => ?_))
          rw [blk_to_be_bytes, int_ofInt _ hlt128]
          exact ksByte_eq _ T1 _ _ j hcv (by rw [hn1] at hj; rw [hrunv] at hj; omega)
        · rename_i h64
          have hr5 : 5 ≤ run.val := by
            have : ¬ (Slice.len now).val ≤ f4.val := h64
            rw [Slice.len_val, hn1, hf4] at this; omega
          apply WP.spec_bind (Pₘ := fun now1 : Slice Std.U8 =>
            XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) now.val now1.val)
          swap
          · intro now1 hx
            simp only [WP.spec_ok]
            exact hfin now1 hx
          step as ⟨four, others, back1, hf1, hf2, hfour, hothers, hb1⟩
          rw [hf4] at hf1 hf2 hfour hothers hb1
          step with ctr_xor_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter) four
            (by rw [hf1]) (by rw [hf1]; omega) (by rw [hf1]) as ⟨four1, hd4⟩
          have hx4 : XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) four.val four1.val := by
            refine CtrDone.xorAt hd4 (fun j hj => ?_)
            rw [blk_to_be_bytes, int_ofInt _ hlt128]
            exact ksByte_eq _ T1 _ _ j hcv (by rw [hf1] at hj; omega)
          have hnv : (core.num.U128.wrapping_add counter 4#u128).val =
              (int T1 + (q0 + d / 16 + 4)) % 2 ^ 128 := by
            rw [wadd_val]; exact counter_add T1 (q0 + d / 16) 4 counter hcv
          have hnlt : (core.num.U128.wrapping_add counter 4#u128).val < 2 ^ 128 := by
            rw [wadd_val]; exact Nat.mod_lt _ (by norm_num)
          have hnlow : (core.num.U128.wrapping_add counter 4#u128).val % 2 ^ 32 =
              counter.val % 2 ^ 32 + 4 := by
            rw [wadd_val, show (4#u128).val = 4 from rfl,
              Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 128)]
            omega
          have hol : others.length = 16 * run.val - 64 := by rw [hf2, hn1]
          have hcat : ∀ others1 : Slice Std.U8,
              XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16 + 4)) others.val others1.val →
              XorAt (ksOf rounds.val W T1) (16 * (q0 + d / 16)) now.val
                (back1 (four1, others1)).val := by
            intro others1 hxo
            have hnowv : now.val = four.val ++ others.val := by
              rw [hfour, hothers, List.take_append_drop]
            rw [(hb1 four1 others1 (by have := hx4.1; simp only [Slice.length] at this hf1 ⊢; omega)
              (by have := hxo.1; simp only [Slice.length] at this hf2 ⊢; omega)).1, hnowv]
            refine XorAt.append hx4 (XorAt.offset ?_ hxo)
            simp only [Slice.length] at hf1; rw [hf1]; ring
          split
          · rename_i ho16
            have hol16 : others.length = 16 := by
              have := congrArg UScalar.val ho16; rw [Slice.len_val] at this; simpa using this
            step with armv8_one_spec hcpu keys rounds hnr W hk T1 (q0 + d / 16 + 4)
              (core.num.U128.wrapping_add counter 4#u128) hnv others hol16 as ⟨others1, hxo⟩
            exact hcat others1 hxo
          · rename_i ho16
            have hol16 : others.length ≠ 16 := fun h =>
              ho16 (UScalar.eq_of_val_eq (by rw [Slice.len_val, h]; rfl))
            step with ctr_xor_spec hcpu keys rounds hnr W hk
              (core.num.U128.to_be_bytes (core.num.U128.wrapping_add counter 4#u128)) others
              (by rw [hol]; omega) (by rw [hol] at hol16 ⊢; omega) (by rw [hol]; omega)
              as ⟨others1, hdo⟩
            refine hcat others1 (CtrDone.xorAt hdo (fun j hj => ?_))
            rw [blk_to_be_bytes, int_ofInt _ hnlt]
            exact ksByte_eq _ T1 _ _ j hnv (by
              rw [hnlow]; rw [hol] at hj; omega)

/-- `armv8_whole` XORs whole blocks with keystream blocks `q0` on, in runs that leave the low 32
bits of the counter unwrapped. -/
theorem armv8_whole_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (q0 : Nat) (counter : Std.U128)
    (hc : counter.val = (int T1 + q0) % 2 ^ 128) (whole : Slice Std.U8)
    (h16 : whole.length % 16 = 0) :
    ctr.armv8_whole keys rounds counter whole ⦃ r =>
      r.1.val = (int T1 + (q0 + whole.length / 16)) % 2 ^ 128 ∧
      XorAt (ksOf rounds.val W T1) (16 * q0) whole.val r.2.val ⦄ := by
  unfold ctr.armv8_whole
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Slice.len_val, block_bytes,
    show (16#usize).val = 16 from rfl, h16, beq_self_eq_true, bind_ok, massert, ↓reduceIte]
  unfold ctr.armv8_whole_loop
  apply loop.spec_decr_nat
    (fun (x : (Slice Std.U8 → Slice Std.U8) × Std.U128 × Slice Std.U8) => x.2.2.length)
    (WholeInv (ksOf rounds.val W T1) T1 q0 whole)
  · rintro ⟨back, c, w⟩ hinv
    apply WP.spec_mono (whole_body_spec hcpu keys rounds hnr W hk T1 q0 whole h16 back c w hinv)
    intro r hr
    cases r <;> exact hr
  · exact ⟨0, rfl, by omega, by simp, by simp [hc], [], by simp [XorAt], fun r1 _ => rfl⟩

/-! ## `apply_armv8` -/

/-- After `apply_armv8` on `data` from keystream octet `o`: the spent part, the kept block and
the counter are those of octet `o + data.length`, and the result is `data` XOR the keystream from
octet `o`. -/
def ApplyPost (ks : Nat → UInt8) (T1 : Block) (o : Nat) (data : Slice Std.U8)
    (pad1 : Array Std.U8 16#usize) (used1 : Std.U8) (counter1 : Std.U128) (data1 : Slice Std.U8) :
    Prop :=
  used1.val = (o + data.length) % 16 ∧ PadAt ks pad1 used1 (o + data.length) ∧
    counter1.val = (int T1 + (o + data.length + 15) / 16) % 2 ^ 128 ∧
    XorAt ks o data.val data1.val

/-- `xor_buffered` spent the kept block on `h` octets and left `rest`. -/
def BufDone (ks : Nat → UInt8) (T1 : Block) (o : Nat) (data : Slice Std.U8)
    (pad : Array Std.U8 16#usize) (counter : Std.U128) (rest : Slice Std.U8)
    (xb : Slice Std.U8 → Slice Std.U8) (u1 : Std.U8) (h : Nat) (head : List Std.U8) : Prop :=
  h ≤ data.length ∧ rest.val = data.val.drop h ∧ u1.val = (o + h) % 16 ∧
    (u1.val ≠ 0 → h = data.length) ∧ PadAt ks pad u1 (o + h) ∧
    XorAt ks o (data.val.take h) head ∧
    (∀ r1 : Slice Std.U8, r1.length = rest.length → (xb r1).val = head ++ r1.val) ∧
    counter.val = (int T1 + (o + h + 15) / 16) % 2 ^ 128

theorem XorAt.nil_any {ks : Nat → UInt8} {o o' : Nat} {d0 d : List Std.U8} (h0 : d0.length = 0)
    (hx : XorAt ks o d0 d) : XorAt ks o' d0 d :=
  ⟨hx.1, fun j hj => absurd hj (by rw [hx.1, h0]; omega)⟩

theorem finish_xor {ks : Nat → UInt8} {o h : Nat} {data rest rest1 : Slice Std.U8}
    {head : List Std.U8} {xb : Slice Std.U8 → Slice Std.U8}
    (hxa : XorAt ks o (data.val.take h) head)
    (hbk : ∀ r1 : Slice Std.U8, r1.length = rest.length → (xb r1).val = head ++ r1.val)
    (hrv : rest.val = data.val.drop h) (hh : h ≤ data.length)
    (hx : XorAt ks (o + h) rest.val rest1.val) : XorAt ks o data.val (xb rest1).val := by
  rw [hbk rest1 (by have := hx.1; simp only [Slice.length] at this ⊢; exact this)]
  rw [← List.take_append_drop h data.val, ← hrv]
  refine XorAt.append hxa (XorAt.offset ?_ hx)
  rw [List.length_take]; simp only [Slice.length] at hh; omega

theorem general_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (o : Nat) (data : Slice Std.U8)
    (pad : Array Std.U8 16#usize) (counter : Std.U128) (rest : Slice Std.U8)
    (xb : Slice Std.U8 → Slice Std.U8) (u1 : Std.U8) (h : Nat) (head : List Std.U8)
    (hb : BufDone (ksOf rounds.val W T1) T1 o data pad counter rest xb u1 h head) :
    (do
      let tail_len ← Slice.len rest % 16#usize
      let i8 ← Slice.len rest - tail_len
      let ((whole, tail), split_at_mut_back) ← core.slice.Slice.split_at_mut rest i8
      let (counter1, whole1) ← ctr.armv8_whole keys rounds counter whole
      let b3 ← core.slice.Slice.is_empty tail
      if b3 = true then ok (pad, u1, counter1, xb (split_at_mut_back (whole1, tail)))
      else do
        let (pad1, used2, counter2, tail1) ← ctr.armv8_tail keys rounds pad u1 counter1 tail
        ok (pad1, used2, counter2, xb (split_at_mut_back (whole1, tail1)))) ⦃ pad1 used1 counter1 data1 =>
      ApplyPost (ksOf rounds.val W T1) T1 o data pad1 used1 counter1 data1 ⦄ := by
  obtain ⟨hh, hrv, hu1, hu1n, hpad1, hxa, hbk, hc'⟩ := hb
  have hrl : rest.length = data.length - h := by
    simp only [Slice.length]; rw [hrv, List.length_drop]
  have hor : (o + h) % 16 = 0 ∨ rest.length = 0 := by
    by_cases hz : u1.val = 0
    · left; omega
    · right; have := hu1n hz; omega
  step as ⟨gtl, hgtl⟩
  have hgtlv : gtl.val = rest.length % 16 := by rw [hgtl, Slice.len_val]
  step as ⟨gi8, hgi8⟩
  have hgi8v : gi8.val = rest.length - rest.length % 16 := by rw [hgi8, Slice.len_val, hgtlv]
  step as ⟨whole, tail, sab, hw1, hw2, hwv, htv, hsab⟩
  rw [hgi8v] at hw1 hw2 hwv htv hsab
  step with armv8_whole_spec hcpu keys rounds hnr W hk T1 ((o + h + 15) / 16) counter hc' whole
    (by rw [hw1]; omega) as ⟨c1, whole1, hc1, hxw⟩
  have hxw' : XorAt (ksOf rounds.val W T1) (o + h) whole.val whole1.val := by
    rcases hor with hz | hz
    · exact XorAt.offset (by omega) hxw
    · exact XorAt.nil_any (by simp only [Slice.length] at hw1 hz ⊢; omega) hxw
  step as ⟨gb, hgb⟩
  have hrw : rest.val = whole.val ++ tail.val := by rw [hwv, htv, List.take_append_drop]
  have hw1l : whole1.length = whole.length := by
    have := hxw.1; simp only [Slice.length] at this ⊢; exact this
  split
  · rename_i hgbt
    have htl0 : tail.length = 0 := by simpa [hgbt] using hgb
    have htn : tail.val = [] := by
      simp only [Slice.length] at htl0; exact List.eq_nil_of_length_eq_zero htl0
    have hsv := (hsab whole1 tail (by rw [hw1l, hw1]) (by rw [hw2])).1
    simp only [WP.spec_ok]
    refine ⟨by rw [hu1]; omega, fun hne k hk1 hk2 => ?_, ?_, finish_xor hxa hbk hrv hh ?_⟩
    · have := hu1n hne
      rw [show o + data.length = o + h by omega]
      exact hpad1 hne k hk1 hk2
    · rw [hc1]; congr 2; omega
    · rw [hsv, hrw, htn, List.append_nil, List.append_nil]; exact hxw'
  · rename_i hgbt
    have htlp : 0 < tail.length := by
      have : ¬ tail.length = 0 := by simpa [hgbt] using hgb
      omega
    have hu1z : u1.val = 0 := by omega
    obtain rfl : u1 = 0#u8 := UScalar.eq_of_val_eq (by rw [hu1z]; rfl)
    have hwl16 : whole.length % 16 = 0 := by rw [hw1]; omega
    have hq : (o + h + 15) / 16 * 16 = o + h := by omega
    step with armv8_tail_spec hcpu keys rounds hnr W hk T1 ((o + h + 15) / 16 + whole.length / 16)
      pad c1 (by rw [hc1, Nat.add_assoc]) tail htlp (by omega)
      as ⟨pad2, used2, c2, tail1, hxt, hu2, hc2, hpad2⟩
    have ht1l : tail1.length = tail.length := by
      have := hxt.1; simp only [Slice.length] at this ⊢; exact this
    have hsv := (hsab whole1 tail1 (by rw [hw1l, hw1]) (by rw [ht1l, hw2])).1
    refine ⟨by rw [hu2]; omega, fun _ k hk1 hk2 => ?_, ?_, finish_xor hxa hbk hrv hh ?_⟩
    · rw [hpad2 k hk2]
      congr 1
      rw [hu2] at hk1
      omega
    · rw [hc2, hc1, Nat.mod_add_mod, Nat.add_assoc]; congr 2; omega
    · rw [hsv, hrw]
      refine XorAt.append hxw' (XorAt.offset ?_ hxt)
      simp only [Slice.length] at hw1 ⊢
      omega

theorem mult16 (n : Std.Usize) :
    core.num.Usize.is_multiple_of n 16#usize = ok (n.val % 16 == 0) := by
  simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]

@[step] theorem mult16_spec (n : Std.Usize) :
    core.num.Usize.is_multiple_of n 16#usize ⦃ b => b = (n.val % 16 == 0) ⦄ := by
  rw [mult16]; simp

/-- The paths after the kernels that need no wrap check: the four-block kernel for a short
partial input, the general path otherwise. -/
def shortPath (keys : Array (Array Std.U8 16#usize) 15#usize) (rounds : Std.Usize)
    (pad : Array Std.U8 16#usize) (counter : Std.U128) (rest : Slice Std.U8)
    (xb : Slice Std.U8 → Slice Std.U8) (u1 : Std.U8) (i2 : Std.Usize) :
    Result ((Array Std.U8 16#usize) × Std.U8 × Std.U128 × (Slice Std.U8)) :=
  do
    let short ← if Slice.len rest > 16#usize then ok (decide (Slice.len rest < i2)) else ok false
    if short = true then do
        let b2 ← core.num.Usize.is_multiple_of (Slice.len rest) 16#usize
        if b2 = true then do
                let tail_len ← Slice.len rest % 16#usize
                let i8 ← Slice.len rest - tail_len
                let ((whole, tail), split_at_mut_back) ← core.slice.Slice.split_at_mut rest i8
                let (counter1, whole1) ← ctr.armv8_whole keys rounds counter whole
                let b3 ← core.slice.Slice.is_empty tail
                if b3 = true then ok (pad, u1, counter1, xb (split_at_mut_back (whole1, tail)))
                else do
                  let (pad1, used2, counter2, tail1) ← ctr.armv8_tail keys rounds pad u1 counter1 tail
                  ok (pad1, used2, counter2, xb (split_at_mut_back (whole1, tail1)))
        else do
          let (pad1, used2, counter1, rest1) ← ctr.armv8_four keys rounds pad u1 counter rest
          ok (pad1, used2, counter1, xb rest1)
    else do
        let tail_len ← Slice.len rest % 16#usize
        let i8 ← Slice.len rest - tail_len
        let ((whole, tail), split_at_mut_back) ← core.slice.Slice.split_at_mut rest i8
        let (counter1, whole1) ← ctr.armv8_whole keys rounds counter whole
        let b3 ← core.slice.Slice.is_empty tail
        if b3 = true then ok (pad, u1, counter1, xb (split_at_mut_back (whole1, tail)))
        else do
          let (pad1, used2, counter2, tail1) ← ctr.armv8_tail keys rounds pad u1 counter1 tail
          ok (pad1, used2, counter2, xb (split_at_mut_back (whole1, tail1)))

/-- The code's short-input choice: the four-block kernel or the general path. -/
theorem short_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (o : Nat) (data : Slice Std.U8)
    (pad : Array Std.U8 16#usize) (counter : Std.U128) (rest : Slice Std.U8)
    (xb : Slice Std.U8 → Slice Std.U8) (u1 : Std.U8) (h : Nat) (head : List Std.U8)
    (hb : BufDone (ksOf rounds.val W T1) T1 o data pad counter rest xb u1 h head) (i2 : Std.Usize) (hi2 : i2.val = 64) :
    shortPath keys rounds pad counter rest xb u1 i2 ⦃ pad1 used1 counter1 data1 =>
      ApplyPost (ksOf rounds.val W T1) T1 o data pad1 used1 counter1 data1 ⦄ := by
  unfold shortPath
  have hg := general_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb
  obtain ⟨hh, hrv, hu1, hu1n, hpad1, hxa, hbk, hc'⟩ := hb
  have hrl : rest.length = data.length - h := by
    simp only [Slice.length]; rw [hrv, List.length_drop]
  rw [mult16]
  by_cases hgt : 16 < rest.length
  · have hgt' : Slice.len rest > 16#usize := by
      show (16#usize).val < (Slice.len rest).val; rw [Slice.len_val]; exact hgt
    simp only [hgt', ↓reduceIte, bind_ok]
    by_cases hsh : rest.length < 64
    · have hsh' : decide (Slice.len rest < i2) = true := by
        simp only [decide_eq_true_eq]; show (Slice.len rest).val < i2.val
        rw [Slice.len_val, hi2]; exact hsh
      simp only [hsh', ↓reduceIte, bind_ok]
      by_cases hm : (Slice.len rest).val % 16 = 0
      · simp only [hm, beq_self_eq_true, ↓reduceIte]
        exact hg
      · have hm' : ((Slice.len rest).val % 16 == 0) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte]
        have hu1z : u1.val = 0 := by
          by_contra hne; have := hu1n hne; omega
        obtain rfl : u1 = 0#u8 := UScalar.eq_of_val_eq (by rw [hu1z]; rfl)
        have hoh : (o + h) % 16 = 0 := by omega
        step with armv8_four_spec hcpu keys rounds hnr W hk T1 ((o + h) / 16) pad counter
          (by rw [hc']; congr 2; omega) rest (by omega) (by omega)
          as ⟨pad2, used2, c2, rest1, hx4, hu2, hc2, hpad2⟩
        refine ⟨by rw [hu2]; omega, ?_, ?_, finish_xor hxa hbk hrv hh (XorAt.offset (by omega) hx4)⟩
        · rw [show o + data.length = 16 * ((o + h) / 16) + rest.length by omega]; exact hpad2
        · rw [hc2, hc', Nat.mod_add_mod, Nat.add_assoc]; congr 2; omega
    · have hsh' : decide (Slice.len rest < i2) = false := by
        simp only [decide_eq_false_iff_not]; show ¬ (Slice.len rest).val < i2.val
        rw [Slice.len_val, hi2]; exact hsh
      simp only [hsh', Bool.false_eq_true, ↓reduceIte]
      exact hg
  · have hgt' : ¬ Slice.len rest > 16#usize := by
      show ¬ (16#usize).val < (Slice.len rest).val; rw [Slice.len_val]; exact hgt
    simp only [hgt', ↓reduceIte, bind_ok, Bool.false_eq_true]
    exact hg

theorem pad_index (o h L D k : Nat) (hoh : (o + h) % 16 = 0) (hD : D = h + L) :
    16 * ((o + h) / 16) + (16 * (L / 16) + k) = o + D - (o + D) % 16 + k := by
  subst hD; omega

/-- The path for more than one block: `ctr_run` on the whole input when the counter's low 32 bits
don't wrap inside it, `shortPath` otherwise. -/
theorem run_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (o : Nat) (data : Slice Std.U8)
    (pad : Array Std.U8 16#usize) (counter : Std.U128) (rest : Slice Std.U8)
    (xb : Slice Std.U8 → Slice Std.U8) (u1 : Std.U8) (h : Nat) (head : List Std.U8)
    (hb : BufDone (ksOf rounds.val W T1) T1 o data pad counter rest xb u1 h head) (i2 : Std.Usize)
    (hi2 : i2.val = 64) (L : Result Std.U128) (hL : L ⦃ r => r.val = 2 ^ 32 ⦄) :
    (do
      let i5 ← core.num.Usize.div_ceil (Slice.len rest) 16#usize
      let blocks ← lift (UScalar.cast .U128 i5)
      if Slice.len rest > 16#usize then do
        let i7 ← L
        let i8 ← counter % i7
        let i9 ← i8 + blocks
        if i9 <= i7 then do
          let a ← lift (core.num.U128.to_be_bytes counter)
          let (next, rest1) ← aes.armv8.ctr_run keys rounds a rest
          let tail_len ← Slice.len rest1 % 16#usize
          let (pad1, used2) ←
            if tail_len != 0#usize then do
              let left ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from tail_len
              let b2 ← core.result.Result.is_ok left
              massert b2
              let used3 ← core.result.Result.unwrap_or_default core.default.DefaultU8 left
              ok (next, used3)
            else ok (pad, u1)
          let _ ← Array.Insts.Ct_wipeWipeWipe.wipe
            (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) next
          let counter1 ← lift (core.num.U128.wrapping_add counter blocks)
          ok (pad1, used2, counter1, xb rest1)
        else shortPath keys rounds pad counter rest xb u1 i2
      else shortPath keys rounds pad counter rest xb u1 i2) ⦃ pad1 used1 counter1 data1 =>
      ApplyPost (ksOf rounds.val W T1) T1 o data pad1 used1 counter1 data1 ⦄ := by
  have hs := short_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb i2 hi2
  obtain ⟨hh, hrv, hu1, hu1n, hpad1, hxa, hbk, hc'⟩ := hb
  have hrl : rest.length = data.length - h := by
    simp only [Slice.length]; rw [hrv, List.length_drop]
  have hlt128 : counter.val < 2 ^ 128 := by have := counter.hBounds; simpa using this
  simp only [core.num.Usize.div_ceil]
  step with UScalar.div_ceil.spec (Slice.len rest) 16#usize (by decide) as ⟨i5, hi5⟩
  have hi5v : i5.val = (rest.length + 15) / 16 := by
    rw [hi5, Slice.len_val]; simp [Nat.ceilDiv_eq_add_pred_div]
  step as ⟨blocks, hbl⟩
  have hi5b : i5.val < 2 ^ 64 := by
    have hb5 := i5.hBounds
    rw [UScalarTy.Usize_numBits_eq] at hb5
    have hp : System.Platform.numBits ≤ 64 := by
      rcases System.Platform.numBits_eq with e | e <;> omega
    exact Nat.lt_of_lt_of_le hb5 (Nat.pow_le_pow_right (by norm_num) hp)
  have hblv : blocks.val = (rest.length + 15) / 16 := by
    rw [hbl, UScalar.cast_val_eq, ← hi5v]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits]
    omega
  split
  · rename_i hgt
    have hgt' : 16 < rest.length := by
      have : (16#usize).val < (Slice.len rest).val := hgt
      rw [Slice.len_val] at this; exact this
    have hu1z : u1.val = 0 := by
      by_contra hne; have := hu1n hne; omega
    have hoh : (o + h) % 16 = 0 := by omega
    step with hL as ⟨lw, hlw⟩
    step as ⟨low, hlow⟩
    have hlowb : low.val < 2 ^ 32 := by rw [hlow, hlw]; exact Nat.mod_lt _ (by norm_num)
    have hblb : blocks.val < 2 ^ 64 := by omega
    step as ⟨i9, hi9⟩
    split
    · rename_i hfit
      have hfit' : counter.val % 2 ^ 32 + (rest.length + 15) / 16 ≤ 2 ^ 32 := by
        have h' : i9.val ≤ lw.val := hfit
        rw [hi9, hlow, hlw, hblv] at h'; exact h'
      have hcq : counter.val = (int T1 + (o + h) / 16) % 2 ^ 128 := by rw [hc']; congr 2; omega
      have hcb : int (blk (core.num.U128.to_be_bytes counter)) = counter.val := by
        rw [blk_to_be_bytes, int_ofInt _ hlt128]
      simp only [lift, bind_ok]
      step with ctr_run_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter) rest
        as ⟨next, rest1, hd, hnext⟩
      rw [hcb] at hd hnext
      have hr1l : rest1.length = rest.length := hd.1
      have hx : XorAt (ksOf rounds.val W T1) (o + h) rest.val rest1.val := by
        refine CtrDone.xorAt hd (fun j hj => ?_)
        rw [ksByte_eq _ T1 ((o + h) / 16) _ j hcq (by omega)]
        congr 1
        omega
      have hcnt : (core.num.U128.wrapping_add counter blocks).val =
          (int T1 + (o + data.length + 15) / 16) % 2 ^ 128 := by
        rw [wadd_val, hblv, hc', Nat.mod_add_mod, Nat.add_assoc]; congr 2; omega
      step as ⟨tl, htl⟩
      have htlv : tl.val = rest.length % 16 := by rw [htl, Slice.len_val, hr1l]
      split
      · rename_i hne
        have hne' : tl.val ≠ 0 := by
          intro h0; apply absurd hne; simp only [bne_iff_ne, ne_eq, not_not]
          exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
        step with u8_try_from_step tl as ⟨nx, hnx⟩
        have htl256 : tl.val < 256 := by
          rw [htlv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
        obtain ⟨x, rfl, hxv⟩ := hnx htl256
        clear hnx
        simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok, massert,
          core.result.Result.unwrap_or_default]
        step*
        refine ⟨by rw [hxv, htlv]; omega, fun _ k hk1 hk2 => ?_, hcnt,
          finish_xor hxa hbk hrv hh hx⟩
        have hm16 : rest.length % 16 ≠ 0 := by omega
        have hp := hnext hm16
        have e0 : toU8 (next.val[k]!) = (sv next)[k]'hk2 := by
          rw [sv_getElem _ _ hk2, getElem!_pos next.val k (by simp; omega)]; rfl
        have e1 : ksByte (fun B => Aes.cipher B rounds.val W) counter.val
            (16 * (rest.length / 16) + k) = (sv next)[k]'hk2 := by
          unfold ksByte
          exact blk_idx _ _ _ _ (by rw [hp, show (16 * (rest.length / 16) + k) / 16 =
            rest.length / 16 by omega]) (by omega) _ _
        rw [e0, ← e1, ksByte_eq _ T1 ((o + h) / 16) _ _ hcq (by omega)]
        congr 1
        exact pad_index o h rest.length data.length k hoh (by omega)
      · rename_i hne
        have he : tl.val = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hne; rw [hne]; rfl
        step*
        refine ⟨by rw [hu1]; omega, fun hne0 => absurd hu1z hne0, hcnt,
          finish_xor hxa hbk hrv hh hx⟩
    · exact hs
  · exact hs

/-- `apply_armv8` takes the stream from keystream octet `o` to octet `o + data.length`. -/
theorem apply_armv8_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (T1 : Block) (o : Nat) (pad : Array Std.U8 16#usize)
    (used : Std.U8) (counter : Std.U128) (hu : used.val = o % 16)
    (hp : PadAt (ksOf rounds.val W T1) pad used o)
    (hc : counter.val = (int T1 + (o + 15) / 16) % 2 ^ 128) (data : Slice Std.U8) :
    ctr.apply_armv8 keys rounds pad used counter data ⦃ pad1 used1 counter1 data1 =>
      ApplyPost (ksOf rounds.val W T1) T1 o data pad1 used1 counter1 data1 ⦄ := by
  unfold ctr.apply_armv8
  simp only [block_bytes]
  step with xor_buffered_spec (ksOf rounds.val W T1) o pad used hu hp data as ⟨rest, xb, u1, hxb⟩
  obtain ⟨h, hh, hrv, hu1, hu1n, hu0, hu16, hpad1, head, hxa, hbk⟩ := hxb
  have hrl : rest.length = data.length - h := by
    simp only [Slice.length]; rw [hrv, List.length_drop]
  have hc' : counter.val = (int T1 + (o + h + 15) / 16) % 2 ^ 128 := by
    rw [hc]; congr 2
    by_cases hz : used.val = 0
    · rw [hu0 hz]
    · omega
  have hlt128 : counter.val < 2 ^ 128 := by have := counter.hBounds; simpa using this
  have hb : BufDone (ksOf rounds.val W T1) T1 o data pad counter rest xb u1 h head :=
    ⟨hh, hrv, hu1, hu1n, hpad1, hxa, hbk, hc'⟩
  by_cases h16 : Slice.len rest = 16#usize
  · rw [if_pos h16]
    have hr16 : rest.length = 16 := by
      have := congrArg UScalar.val h16; rw [Slice.len_val] at this; exact this
    have hu1z : u1.val = 0 := by
      by_contra hne; have := hu1n hne; omega
    step with armv8_one_spec hcpu keys rounds hnr W hk T1 ((o + h) / 16) counter
      (by rw [hc']; congr 2; omega) rest hr16 as ⟨rest1, hx⟩
    step as ⟨c1, hc1⟩
    have hq : (o + h + 15) / 16 + 1 = (o + data.length + 15) / 16 := by omega
    refine ⟨by rw [hu1]; omega, fun hne => absurd hu1z hne, ?_, finish_xor hxa hbk hrv hh ?_⟩
    · rw [hc1, wadd_val, hc', Nat.mod_add_mod, Nat.add_assoc]
      rw [← hq]; rfl
    · exact XorAt.offset (by omega) hx
  · rw [if_neg h16]
    have hr16 : rest.length ≠ 16 := by
      intro h'; apply h16; apply UScalar.eq_of_val_eq; rw [Slice.len_val, h']; rfl
    step as ⟨f4, hf4⟩
    by_cases hle : Slice.len rest ≤ f4
    · rw [if_pos hle]
      have hle64 : rest.length ≤ 64 := by
        have h' : (Slice.len rest).val ≤ f4.val := hle
        rw [Slice.len_val, hf4] at h'; exact h'
      step as ⟨bm, hbm⟩
      by_cases hbmt : bm = true
      · rw [if_pos hbmt]
        have hm : rest.length % 16 = 0 := by
          rw [hbmt, Slice.len_val] at hbm; simpa using hbm.symm
        step as ⟨be, hbe⟩
        by_cases hbet : be = true
        · rw [if_pos hbet]
          exact run_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb f4 hf4
            _ low_word_spec
        · rw [if_neg hbet]
          have hne' : 0 < rest.length := by
            have : ¬ rest.length = 0 := by simpa [hbet] using hbe
            omega
          have hu1z : u1.val = 0 := by
            by_contra hne; have := hu1n hne; omega
          step as ⟨i5, hi5⟩
          step as ⟨blocks, hbl⟩
          step as ⟨lw, hlw⟩
          step as ⟨low, hlow⟩
          step as ⟨i8, hi8⟩
          have hblv : blocks.val = rest.length / 16 := by
            rw [hbl, UScalar.cast_val_eq, hi5, Slice.len_val]
            apply Nat.mod_eq_of_lt
            simp only [UScalarTy.numBits]
            omega
          by_cases hfit : i8 ≤ lw
          · rw [if_pos hfit]
            have hfit' : counter.val % 2 ^ 32 + rest.length / 16 ≤ 2 ^ 32 := by
              have h' : i8.val ≤ lw.val := hfit
              rw [hi8, hlow, hlw, hblv] at h'; exact h'
            simp only [lift, bind_ok]
            step with ctr_xor_spec hcpu keys rounds hnr W hk (core.num.U128.to_be_bytes counter) rest
              (by omega) (by omega) (by omega) as ⟨rest1, hd⟩
            refine ⟨by rw [hu1]; omega, fun hne => absurd hu1z hne, ?_,
              finish_xor hxa hbk hrv hh ?_⟩
            · rw [wadd_val, hblv, hc', Nat.mod_add_mod, Nat.add_assoc]; congr 2; omega
            · refine CtrDone.xorAt hd (fun j hj => ?_)
              rw [blk_to_be_bytes, int_ofInt _ hlt128,
                ksByte_eq _ T1 ((o + h) / 16) _ j (by rw [hc']; congr 2; omega) (by omega)]
              congr 1
              omega
          · rw [if_neg hfit]
            have hr := run_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb
              f4 hf4 (ok lw) (by simp [hlw])
            simp only [bind_ok] at hr
            exact hr
      · rw [if_neg hbmt]
        exact run_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb f4 hf4
            _ low_word_spec
    · rw [if_neg hle]
      exact run_spec hcpu keys rounds hnr W hk T1 o data pad counter rest xb u1 h head hb f4 hf4
            _ low_word_spec

end AesGcm.CtrArmv8
