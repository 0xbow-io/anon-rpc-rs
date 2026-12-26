import AesGcm.Proofs.CtrHost
import AesGcm.Proofs.X86Aes

/-!
# `Ctr` on x86_64 against SP 800-38A counter mode

On x86_64 the engine is `AesNi` or `Portable`, and both hold a `Batch`: four keystream blocks and
how much of them is spent. `Batch::apply` (`src/ctr.rs`) spends the rest of the batch, XORs whole
64-octet chunks with four fresh keystream blocks each, and keeps the batch of a partial last
chunk. `next_blocks` steps the full 128-bit counter.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrX86

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.Bitsliced AesGcm.AesKey
  AesGcm.Armv8 AesGcm.CtrMode AesGcm.CtrXor AesGcm.CtrArmv8

/-! ## `next_blocks` -/

/-- `next_blocks`' loop after `it.i` blocks: the counter has stepped `it.i` times and the blocks
written so far are the counter blocks from `c0`. -/
def NbInv (c0 : Nat) (a : Slice (Std.Array Std.U8 16#usize))
    (x : core.slice.iter.IterMut (Std.Array Std.U8 16#usize) ×
      (core.slice.iter.IterMut (Std.Array Std.U8 16#usize) →
        core.slice.iter.IterMut (Std.Array Std.U8 16#usize)) × Std.U128) : Prop :=
  x.1.slice = a ∧ x.1.i ≤ a.length ∧ x.2.2.val = (c0 + x.1.i) % 2 ^ 128 ∧
    ∀ it' : core.slice.iter.IterMut (Std.Array Std.U8 16#usize), it'.slice.length = a.length →
      (x.2.1 it').slice.length = a.length ∧
      (∀ j < x.1.i, blk ((x.2.1 it').slice.val[j]!) = ofInt ((c0 + j) % 2 ^ 128)) ∧
      (∀ j, x.1.i ≤ j → j < a.length → (x.2.1 it').slice.val[j]! = it'.slice.val[j]!)

theorem next_blocks_loop_spec (c0 : Nat) (a : Slice (Std.Array Std.U8 16#usize))
    (x : core.slice.iter.IterMut (Std.Array Std.U8 16#usize) ×
      (core.slice.iter.IterMut (Std.Array Std.U8 16#usize) →
        core.slice.iter.IterMut (Std.Array Std.U8 16#usize)) × Std.U128)
    (hinv : NbInv c0 a x) :
    x86.ctr.next_blocks_loop x.1 x.2.1 x.2.2 ⦃ c1 res =>
      c1.val = (c0 + a.length) % 2 ^ 128 ∧ res.slice.length = a.length ∧
      ∀ j < a.length, blk (res.slice.val[j]!) = ofInt ((c0 + j) % 2 ^ 128) ⦄ := by
  unfold x86.ctr.next_blocks_loop
  apply loop.spec_decr_nat (fun x => a.length - x.1.i) (NbInv c0 a) _ _ _ ?_ hinv
  rintro ⟨it, back, c⟩ ⟨hs, hi, hc, hb⟩
  dsimp only at hs hi hc hb
  unfold x86.ctr.next_blocks_loop.body
  apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
  rintro ⟨o, it1, nb⟩ ⟨hsl, hnone, ho⟩
  simp only [uncurry]
  cases o
  · obtain ⟨h1, h2, -⟩ := hb it1 (by rw [hsl, hs])
    simp only [WP.spec_ok, hnone]
    rw [hs] at ho
    have hie : it.i = a.length := by omega
    refine ⟨by rw [hc, hie], h1, fun j hj => h2 j (by omega)⟩
  · obtain ⟨hlt, -, hi1, hback⟩ := ho
    subst hs
    simp only [lift, bind_ok, WP.spec_ok, hback]
    unfold NbInv
    dsimp only
    refine ⟨⟨hsl, by omega, ?_, fun it' hl => ?_⟩, by omega⟩
    · rw [wadd_val, hc, hi1, Nat.mod_add_mod, ← Nat.add_assoc]; rfl
    · obtain ⟨h1, h2, h3⟩ := hb ⟨it'.slice.setAtNat it.i (core.num.U128.to_be_bytes c), it'.i⟩
        (by simp [hl])
      refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
      · by_cases hji : j = it.i
        · subst hji
          rw [h3 _ (le_refl _) hlt, Slice.getElem!_Nat_setAtNat_eq _ _ _ (by rw [hl]; exact hlt),
            blk_to_be_bytes, hc]
        · exact h2 j (by omega)
      · rw [h3 j (by omega) hj', Slice.getElem!_Nat_setAtNat_ne _ _ _ _ (by omega)]

/-- `next_blocks` returns the four counter blocks from `counter` and steps it four times. -/
theorem next_blocks_spec (counter : Std.U128) :
    x86.ctr.next_blocks counter ⦃ blocks c1 =>
      (∀ m < 4, blk (blocks.val[m]!) = ofInt ((counter.val + m) % 2 ^ 128)) ∧
      c1.val = (counter.val + 4) % 2 ^ 128 ⦄ := by
  unfold x86.ctr.next_blocks
  step as ⟨it, ib, hit1, hit2, hib⟩
  have hl : it.slice.length = 4 := by simp only [Slice.length]; rw [hit1]; simp
  have hinv0 : NbInv counter.val it.slice (it, fun im => im, counter) := by
    refine ⟨rfl, ?_, ?_, fun it' h => ⟨h, fun j hj => ?_, fun j _ _ => rfl⟩⟩
    · show it.i ≤ _; omega
    · show counter.val = (counter.val + it.i) % 2 ^ 128
      rw [hit2, Nat.add_zero, Nat.mod_eq_of_lt (by have := counter.hBounds; simpa using this)]
    · exfalso; have : it.i = 0 := hit2; simp only at hj; omega
  step with next_blocks_loop_spec counter.val it.slice (it, fun im => im, counter) hinv0
    as ⟨c1, res, hc1, hres1, hres2⟩
  rw [hl] at hc1 hres1 hres2
  refine ⟨fun m hm => ?_, hc1⟩
  rw [hib res hres1]
  exact hres2 m hm

/-! ## The ciphers `Batch` runs -/

/-- `inst.encrypt4 cipher` runs `ciph` on each of four blocks. -/
def Enc4 {T0 : Type} (inst : x86.ctr.Encrypt4 T0) (cipher : T0) (ciph : Block → Block) : Prop :=
  ∀ blocks, inst.encrypt4 cipher blocks ⦃ r => ∀ k < 4, Bitsliced.blocksOf r k = ciph (Bitsliced.blocksOf blocks k) ⦄

theorem aesni_enc4 (hcpu : x86.cpuHasAesNi = true) {R : Std.Usize}
    (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize) (nr : Nat) (W : _root_.Array Aes.Word)
    (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1) (hk : KeysOk keys W nr) :
    Enc4 (x86.ctr.AesNi.Insts.Aes_gcmCtrEncrypt4 R) keys (fun B => Aes.cipher B nr W) := by
  intro blocks
  show x86.ctr.AesNi.Insts.Aes_gcmCtrEncrypt4.encrypt4 keys blocks ⦃ _ ⦄
  unfold x86.ctr.AesNi.Insts.Aes_gcmCtrEncrypt4.encrypt4
  step as ⟨rounds, hr⟩
  have hrv : rounds.val = nr := by omega
  simp only [x86.aes.x86.encrypt4, x86.aes.x86.available, hcpu, bind_ok, massert, ↓reduceIte]
  have := X86.encrypt4_aesni_spec keys W rounds (by omega) (by rw [hrv]; exact hk) blocks
  rw [hrv] at this
  exact this

theorem iter_next_some {T : Type} [Inhabited T] (it : core.slice.iter.Iter T)
    (h : it.i < it.slice.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some (it.slice.val[it.i]!), { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  simp only [show it.i < (Slice.len it.slice).val by simpa using h, ↓reduceDIte]
  simp [getElem!_pos, show it.i < it.slice.val.length from h]
  rfl

theorem iter_next_none {T : Type} (it : core.slice.iter.Iter T) (h : it.slice.length ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  simp only [show ¬ it.i < (Slice.len it.slice).val by simp; omega, ↓reduceDIte]

/-- Round key `i` of `W` sliced in all four block positions, for rounds 0 to `nr`. -/
def SlicedOk {R : Std.Usize} (s : Std.Array (Std.Array Std.U64 8#usize) R) (W : _root_.Array Aes.Word)
    (nr : Nat) : Prop :=
  ∀ i ≤ nr, Holds (s.val[i]!) (fun _ => roundKey W i)

theorem sliced_loop_spec {R : Std.Usize} (s : Std.Array (Std.Array Std.U64 8#usize) R)
    (W : _root_.Array Aes.Word) (nr : Nat) (hR : R.val = nr + 1) (hk : SlicedOk s W nr)
    (B : Nat → Aes.State) (it0 : core.slice.iter.Iter (Std.Array Std.U64 8#usize))
    (q : Std.Array Std.U64 8#usize) (hs : it0.slice.val = s.val.take nr) (h1 : 1 ≤ it0.i)
    (h2 : it0.i ≤ nr) (hq : Holds q (fun k => before W (B k) it0.i)) :
    x86.ctr.encrypt_sliced_loop it0 q ⦃ r => Holds r (fun k => before W (B k) nr) ⦄ := by
  unfold x86.ctr.encrypt_sliced_loop
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter (Std.Array Std.U64 8#usize) × Std.Array Std.U64 8#usize) =>
      nr - x.1.i)
    (fun x => x.1.slice.val = s.val.take nr ∧ 1 ≤ x.1.i ∧ x.1.i ≤ nr ∧
      Holds x.2 (fun k => before W (B k) x.1.i))
  · rintro ⟨it, t⟩ ⟨hs, hj1, hj2, ht⟩
    unfold x86.ctr.encrypt_sliced_loop.body
    dsimp only at hs hj1 hj2 ht ⊢
    have hlen : it.slice.length = nr := by
      simp only [Slice.length]; rw [hs, List.length_take]; have := s.property; omega
    by_cases hlt : it.i < nr
    · rw [iter_next_some it (by omega)]
      simp only [bind_ok]
      have hkey : it.slice.val[it.i]! = s.val[it.i]! := by
        rw [hs, List.getElem!_eq_getElem?_getD, List.getElem?_take]
        simp only [hlt, ↓reduceIte]
        rw [← List.getElem!_eq_getElem?_getD]
      step with sub_bytes_spec t _ ht as ⟨q1, hq1⟩
      step with shift_rows_holds q1 _ hq1 as ⟨q2, hq2⟩
      step with mix_columns_holds q2 _ hq2 as ⟨q3, hq3⟩
      rw [hkey]
      step with add_round_key_holds q3 _ _ _ hq3 (hk it.i (by omega)) as ⟨q4, hq4⟩
      refine ⟨hs, by omega, by omega, ?_, by omega⟩
      have := holds_ark q4 _ W it.i hq4
      intro k hk4 i hi b hb
      rw [this k hk4 i hi b hb]
      dsimp only
      rw [before_succ W _ _ hj1]
      rfl
    · rw [iter_next_none it (by omega)]
      have : it.i = nr := by omega
      rw [this] at ht
      step*
  · exact ⟨hs, h1, h2, hq⟩

/-- `encrypt_sliced` runs `CIPHER()` with `nr` rounds on each of four blocks, given round keys `0`
to `nr` sliced. -/
theorem encrypt_sliced_spec {R : Std.Usize} (s : Std.Array (Std.Array Std.U64 8#usize) R)
    (W : _root_.Array Aes.Word) (nr : Nat) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1)
    (hk : SlicedOk s W nr) (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.ctr.encrypt_sliced s blocks ⦃ r =>
      ∀ k < 4, Bitsliced.blocksOf r k = Aes.cipher (Bitsliced.blocksOf blocks k) nr W ⦄ := by
  unfold x86.ctr.encrypt_sliced
  have hl : s.val.length = nr + 1 := by have := s.property; omega
  simp only [lift, bind_ok, core.slice.Slice.iter]
  rw [iter_next_some ⟨Std.Array.to_slice s, 0⟩ (by simp [hl])]
  simp only [bind_ok, to_slice_val]
  step with pack_spec blocks as ⟨q, hq⟩
  step with add_round_key_holds q _ _ _ hq (hk 0 (by omega)) as ⟨q1, hq1⟩
  step with core.slice.iter.IteratorSliceIter.next_back.spec
    ⟨Std.Array.to_slice s, 0 + 1⟩ (by simp [hl]; omega) as ⟨last, keys2, hlast, hks, hki⟩
  have hq1' : Holds q1 (fun k => before W (Bitsliced.blocksOf blocks k) keys2.i) := by
    rw [hki]
    show Holds q1 (fun k => (List.range' 1 0).foldl (middle W) (Aes.addRoundKey (Bitsliced.blocksOf blocks k) W 0))
    simpa only [List.range'_zero, List.foldl_nil, addRoundKey_eq] using hq1
  step with sliced_loop_spec s W nr hR hk (Bitsliced.blocksOf blocks) keys2 q1
    (by rw [hks]; simp [hl]) (by rw [hki]) (by rw [hki]; omega) hq1' as ⟨q2, hq2⟩
  step with sub_bytes_spec q2 _ hq2 as ⟨q3, hq3⟩
  step with shift_rows_holds q3 _ hq3 as ⟨q4, hq4⟩
  have hl' : last = some (s.val[nr]!) := by
    rw [hlast]; simp [List.getLast?_eq_getElem?, hl, getElem!_pos]
  rw [hl']
  simp only
  step with add_round_key_holds q4 _ _ _ hq4 (hk nr le_rfl) as ⟨q5, hq5⟩
  step with unpack_spec q5 _ (holds_ark q5 _ W nr hq5) as ⟨out, hout⟩
  step*
  intro k hk4
  rw [hout k hk4, cipher_eq]

theorem portable_enc4 {R : Std.Usize} (s : Std.Array (Std.Array Std.U64 8#usize) R)
    (nr : Nat) (W : _root_.Array Aes.Word) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1)
    (hk : SlicedOk s W nr) :
    Enc4 (x86.ArrayArrayU648ROUND_KEYS.Insts.Aes_gcmCtrEncrypt4 R) s
      (fun B => Aes.cipher B nr W) := by
  intro blocks
  show x86.ArrayArrayU648ROUND_KEYS.Insts.Aes_gcmCtrEncrypt4.encrypt4 s blocks ⦃ _ ⦄
  unfold x86.ArrayArrayU648ROUND_KEYS.Insts.Aes_gcmCtrEncrypt4.encrypt4
  exact encrypt_sliced_spec s W nr hnr hR hk blocks

/-! ## `xor_cached` -/

theorem spent : x86.ctr.Batch.SPENT = 64#u8 := by unfold x86.ctr.Batch.SPENT; rfl

/-- The batch's unspent octets `used` to 63 are keystream octets from `o`. -/
def CacheAt (ks : Nat → UInt8) (b : x86.ctr.Batch) (o : Nat) : Prop :=
  b.used.val ≤ 64 ∧ ∀ k, b.used.val ≤ k → k < 64 → toU8 (b.keystream.val[k]!) = ks (o + (k - b.used.val))

/-- What `xor_cached` leaves: it spent the batch on the first `h` octets. -/
def XcPost (ks : Nat → UInt8) (o : Nat) (b : x86.ctr.Batch) (data rest : Slice Std.U8)
    (back : Slice Std.U8 → Slice Std.U8) (b1 : x86.ctr.Batch) : Prop :=
  ∃ h, h ≤ data.length ∧ rest.val = data.val.drop h ∧ b1.keystream = b.keystream ∧
    b1.used.val = b.used.val + h ∧ b.used.val + h ≤ 64 ∧ (b1.used.val < 64 → h = data.length) ∧
    ∃ head, XorAt ks o (data.val.take h) head ∧
      ∀ r1 : Slice Std.U8, r1.length = rest.length → (back r1).val = head ++ r1.val

/-- `xor_cached` spends the batch's unspent octets on the first octets of `data`. -/
theorem xor_cached_spec (ks : Nat → UInt8) (o : Nat) (b : x86.ctr.Batch) (hb : CacheAt ks b o)
    (data : Slice Std.U8) :
    x86.ctr.Batch.xor_cached b data ⦃ rest back b1 => XcPost ks o b data rest back b1 ⦄ := by
  obtain ⟨hu, hp⟩ := hb
  unfold x86.ctr.Batch.xor_cached XcPost
  simp only [lift, bind_ok]
  have hpv : (core.convert.num.FromUsizeU8.from b.used).val = b.used.val :=
    core.convert.num.FromUsizeU8.from_val_eq b.used
  have hle : b.used ≤ x86.ctr.Batch.SPENT := by
    rw [spent]; show b.used.val ≤ (64#u8).val; simpa using hu
  simp only [massert, hle, ↓reduceIte, bind_ok]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have hle' : core.convert.num.FromUsizeU8.from b.used ≤ (Array.to_slice b.keystream).length := by
    show _ ≤ _; rw [hpv]; simp; omega
  simp only [hle', ↓reduceIte, bind_ok, core.option.Option.unwrap_or_default]
  have hcl : (Slice.len ((Array.to_slice b.keystream).drop
      (core.convert.num.FromUsizeU8.from b.used))).val = 64 - b.used.val := by
    simp [hpv]
  have hmin : (core.cmp.impls.OrdUsize.min (Slice.len ((Array.to_slice b.keystream).drop
      (core.convert.num.FromUsizeU8.from b.used))) (Slice.len data)).val =
      min (64 - b.used.val) data.length := by
    simp [hcl]
  step as ⟨hd, rest, back, hlen1, hlen2, hhead, hrest, hback⟩
  step with xor_spec hd ((Array.to_slice b.keystream).drop (core.convert.num.FromUsizeU8.from b.used))
    (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop,
          to_slice_val] at hlen1 ⊢
        rw [hlen1, hmin, hpv]; simp) as ⟨head1, hx⟩
  step with u8_try_from_step _ as ⟨nx, hnx⟩
  obtain ⟨x, rfl, hx3⟩ := hnx (by rw [hmin]; omega)
  clear hnx
  simp only [core.result.Result.is_ok, ↓reduceIte, bind_ok, core.result.Result.unwrap_or_default]
  step as ⟨i4, hi4⟩
  have hpd : hd.val = data.val.take (min (64 - b.used.val) data.length) := by rw [hhead, hmin]
  have hrd : rest.val = data.val.drop (min (64 - b.used.val) data.length) := by rw [hrest, hmin]
  have hxa : XorAt ks o (data.val.take (min (64 - b.used.val) data.length)) head1.val := by
    rw [← hpd]
    refine XorOf.xorAt hx (fun j hj => ?_)
    have hj' : j < min (64 - b.used.val) data.length := by
      simp only [Slice.length] at hlen1; rw [hlen1, hmin] at hj; exact hj
    simp only [Slice.getElem!_val_drop, to_slice_val, hpv]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD,
      hp (b.used.val + j) (by omega) (by omega)]
    congr 1
    omega
  have hbk : ∀ r1 : Slice Std.U8, r1.length = rest.length →
      (back (head1, r1)).val = head1.val ++ r1.val := fun r1 hr1 =>
    (hback head1 r1 (by show head1.val.length = _; rw [hx.1]; exact hlen1) (by rw [hr1, hlen2])).1
  refine ⟨min (64 - b.used.val) data.length, by omega, hrd, by rw [hi4, hx3, hmin], by omega, ?_,
    head1.val, hxa, hbk⟩
  intro hlt
  rw [hi4, hx3, hmin] at hlt
  omega

/-! ## Whole chunks -/

/-- Four keystream blocks from block `q`, laid out flat, are keystream octets `16q` to `16q + 63`. -/
theorem ks_flat (ciph : Block → Block) (T1 : Block) (q : Nat)
    (blocks1 : Std.Array (Std.Array Std.U8 16#usize) 4#usize)
    (hb : ∀ m < 4, Bitsliced.blocksOf blocks1 m = ciph (Ctr.counter T1 (q + m))) (j : Nat) (hj : j < 64) :
    toU8 ((blocks1.val.flatMap (fun a => a.val))[j]!) = Ctr.keystream ciph T1 (16 * q + j) := by
  have e : j = j / 16 * (16#usize).val + j % 16 := by simp; omega
  rw [e, flat_getElem! _ _ _ (by simp; omega) (by simp; omega)]
  rw [ks_pad ciph T1 (q + j / 16) (blocks1.val[j / 16]!) (hb (j / 16) (by omega)) (j % 16)
    (by omega)]
  congr 1
  simp
  omega

/-- The four blocks `next_blocks` and the cipher give from counter `T1 + q`. -/
theorem fresh_blocks (ciph : Block → Block) (T1 : Block) (q : Nat) (c : Std.U128)
    (hc : c.val = (int T1 + q) % 2 ^ 128)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize)
    (blocks1 : Std.Array (Std.Array Std.U8 16#usize) 4#usize)
    (hbl : ∀ m < 4, Bitsliced.blocksOf blocks m = ofInt ((c.val + m) % 2 ^ 128))
    (hb1 : ∀ k < 4, Bitsliced.blocksOf blocks1 k = ciph (Bitsliced.blocksOf blocks k)) :
    ∀ m < 4, Bitsliced.blocksOf blocks1 m = ciph (Ctr.counter T1 (q + m)) := by
  intro m hm
  rw [hb1 m hm, counter_eq, hbl m hm, hc, Nat.mod_add_mod, Nat.add_assoc]

theorem flattened_spec {T : Type} {N : Std.Usize} (s : Slice (Std.Array T N))
    (h : s.length * N.val ≤ Std.Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (fun a => a.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  have hh : s.val.length * N.val ≤ Std.Usize.max := h
  simp [hh]

/-- `Batch::apply`'s loop after `it.i` chunks: the counter has stepped four times per chunk and
the chunks written so far are XOR the keystream. -/
def ApInv (ks : Nat → UInt8) (T1 : Block) (q0 : Nat) (a : Slice (Std.Array Std.U8 64#usize))
    (x : core.slice.iter.IterMut (Std.Array Std.U8 64#usize) ×
      (core.slice.iter.IterMut (Std.Array Std.U8 64#usize) →
        core.slice.iter.IterMut (Std.Array Std.U8 64#usize)) × Std.U128) : Prop :=
  x.1.slice = a ∧ x.1.i ≤ a.length ∧ x.2.2.val = (int T1 + (q0 + 4 * x.1.i)) % 2 ^ 128 ∧
    ∀ it' : core.slice.iter.IterMut (Std.Array Std.U8 64#usize), it'.slice.length = a.length →
      (x.2.1 it').slice.length = a.length ∧
      (∀ j < x.1.i, XorAt ks (16 * q0 + 64 * j) (a.val[j]!).val ((x.2.1 it').slice.val[j]!).val) ∧
      (∀ j, x.1.i ≤ j → j < a.length → (x.2.1 it').slice.val[j]! = it'.slice.val[j]!)

theorem apply_loop_spec {T0 : Type} (inst : x86.ctr.Encrypt4 T0) (cipher : T0)
    (ciph : Block → Block) (hE : Enc4 inst cipher ciph) (T1 : Block) (q0 : Nat)
    (a : Slice (Std.Array Std.U8 64#usize))
    (x : core.slice.iter.IterMut (Std.Array Std.U8 64#usize) ×
      (core.slice.iter.IterMut (Std.Array Std.U8 64#usize) →
        core.slice.iter.IterMut (Std.Array Std.U8 64#usize)) × Std.U128)
    (hinv : ApInv (Ctr.keystream ciph T1) T1 q0 a x) :
    x86.ctr.Batch.apply_loop inst x.1 x.2.1 x.2.2 cipher ⦃ r =>
      r.1.val = (int T1 + (q0 + 4 * a.length)) % 2 ^ 128 ∧ r.2.1.slice = a ∧
      ∀ it' : core.slice.iter.IterMut (Std.Array Std.U8 64#usize), it'.slice.length = a.length →
        (r.2.2 it').slice.length = a.length ∧
        ∀ j < a.length, XorAt (Ctr.keystream ciph T1) (16 * q0 + 64 * j) (a.val[j]!).val
          ((r.2.2 it').slice.val[j]!).val ⦄ := by
  unfold x86.ctr.Batch.apply_loop
  apply loop.spec_decr_nat (fun x => a.length - x.1.i) (ApInv (Ctr.keystream ciph T1) T1 q0 a)
    _ _ _ ?_ hinv
  rintro ⟨it, back, c⟩ ⟨hs, hi, hc, hb⟩
  dsimp only at hs hi hc hb
  unfold x86.ctr.Batch.apply_loop.body
  apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
  rintro ⟨o, it1, nb⟩ ⟨hsl, hnone, ho⟩
  simp only [uncurry]
  cases o
  · rw [hs] at ho
    have hie : it.i = a.length := by omega
    simp only [WP.spec_ok, hnone]
    refine ⟨by rw [hc, hie], by rw [hsl, hs], fun it' hl => ?_⟩
    obtain ⟨h1, h2, -⟩ := hb it' hl
    exact ⟨h1, fun j hj => h2 j (by omega)⟩
  · rename_i chunk
    obtain ⟨hlt, hch, hi1, hback⟩ := ho
    subst hs
    step with next_blocks_spec c as ⟨blocks, c1, hbl, hc1⟩
    step with hE blocks as ⟨blocks1, hb1⟩
    have hfresh := fresh_blocks ciph T1 (q0 + 4 * it.i) c hc blocks blocks1 (fun m hm => hbl m hm) hb1
    simp only [lift, bind_ok, Array.to_slice_mut]
    step with flattened_spec (Std.Array.to_slice blocks1) (by simp; scalar_tac) as ⟨s2, hs2⟩
    step with xor_spec (Std.Array.to_slice chunk) s2
      (by simp only [Slice.length] at *; rw [hs2, flat_length]; simp) as ⟨s3, hx⟩
    step*
    simp only [to_slice_val] at hx
    have hxc : XorAt (Ctr.keystream ciph T1) (16 * q0 + 64 * it.i) chunk.val s3.val := by
      refine XorOf.xorAt hx (fun j hj => ?_)
      rw [hs2, to_slice_val]
      rw [ks_flat ciph T1 (q0 + 4 * it.i) blocks1 hfresh j (by scalar_tac)]
      congr 1
      ring
    have hs3 : s3.val.length = 64 := by
      rw [hx.1]; scalar_tac
    unfold ApInv
    dsimp only
    refine ⟨⟨hsl, by omega, ?_, fun it' hl => ?_⟩, by omega⟩
    · rw [hc1, hc, hi1, Nat.mod_add_mod]; congr 1
    · rw [hback]
      obtain ⟨h1, h2, h3⟩ := hb ⟨it'.slice.setAtNat it.i (Std.Array.from_slice chunk s3), it'.i⟩
        (by simp [hl])
      refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
      · by_cases hji : j = it.i
        · subst hji
          rw [h3 _ (le_refl _) hlt, Slice.getElem!_Nat_setAtNat_eq _ _ _ (by rw [hl]; exact hlt),
            Std.Array.from_slice_val _ _ (by rw [hs3]; rfl), ← hch]
          exact hxc
        · exact h2 j (by omega)
      · rw [h3 j (by omega) hj', Slice.getElem!_Nat_setAtNat_ne _ _ _ _ (by omega)]

/-! ## `Batch::apply` -/

@[step] theorem batch_bytes_spec : x86.ctr.BATCH_BYTES ⦃ r => r.val = 64 ⦄ := by
  unfold x86.ctr.BATCH_BYTES x86.ctr.BLOCK_BYTES; step*

theorem copy_spec (s src : Slice Std.U8) (h : s.length = src.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s src ⦃ r => r = src ⦄ := by
  unfold core.slice.Slice.copy_from_slice
  have : Slice.len s = Slice.len src := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, Slice.len_val]; exact h
  simp [this]

theorem chunks64_spec (whole : Slice Std.U8) :
    core.slice.Slice.as_chunks_mut 64#usize whole ⦃ p back =>
      p.1 = chunksOf 64#usize whole ∧ p.2 = chunksRest 64#usize whole ∧ back = unchunk whole ⦄ := by
  unfold core.slice.Slice.as_chunks_mut
  simp

theorem unchunk_val (whole : Slice Std.U8) (h : whole.length % 64 = 0)
    (b : Slice (Std.Array Std.U8 64#usize)) (hb : b.length = (chunksOf 64#usize whole).length) :
    (unchunk whole (b, chunksRest 64#usize whole)).val = b.val.flatMap (fun a => a.val) := by
  have hl : (chunksOf 64#usize whole).length = whole.length / 64 := by
    simp only [Slice.length]; rw [chunksOf_val_length]; simp
  have hr : (chunksRest 64#usize whole).val = [] := by
    simp only [chunksRest, Slice.from_val]
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_drop, Slice.length] at h ⊢
    simp; omega
  have hle : (b.val.flatMap (fun a => a.val) ++ (chunksRest 64#usize whole).val).length ≤
      Std.Usize.max := by
    rw [hr, List.append_nil, flat_length]
    simp only [Slice.length] at hb hl
    rw [hb, hl]
    have := whole.property
    simp; omega
  rw [hr, List.append_nil, flat_length] at hle
  have hle2 : b.val.length * 64 ≤ Std.Usize.max := by simpa using hle
  simp [unchunk, hr, hle2]

/-- Chunks that are each XOR the keystream from their own offsets, laid out flat. -/
theorem xorAt_chunks (ks : Nat → UInt8) (o0 : Nat) (whole : Slice Std.U8)
    (h : whole.length % 64 = 0) (b : List (Std.Array Std.U8 64#usize))
    (hb : b.length = whole.length / 64)
    (hx : ∀ j < whole.length / 64, XorAt ks (o0 + 64 * j)
      ((chunksOf 64#usize whole).val[j]!).val (b[j]!).val) :
    XorAt ks o0 whole.val (b.flatMap (fun a => a.val)) := by
  refine ⟨by rw [flat_length, hb]; simp only [Slice.length] at h ⊢; simp; omega, fun j hj => ?_⟩
  rw [flat_length, hb] at hj
  simp at hj
  have hq : j / 64 < whole.length / 64 := by
    simp only [Slice.length] at h ⊢; omega
  have e : j = j / 64 * (64#usize).val + j % 64 := by simp; omega
  have hxj := (hx (j / 64) hq).2 (j % 64) (by rw [(hx (j / 64) hq).1]; simp; omega)
  rw [e, flat_getElem! _ _ _ (by rw [hb]; exact hq) (by simp; omega), hxj,
    ← chunksOf_getElem! 64#usize whole (j / 64) (j % 64) (by simpa using hq) (by simp; omega)]
  congr 1
  have h64 : (64#usize).val = 64 := rfl
  rw [h64, Nat.mul_comm 64 (j / 64), Nat.add_assoc]

/-- The batch at keystream octet `o`: its unspent octets are keystream, a fresh batch would start
at a multiple of 64 octets, and the counter is the block after the batch. -/
def BatchAt (ks : Nat → UInt8) (T1 : Block) (b : x86.ctr.Batch) (c : Std.U128) (o : Nat) : Prop :=
  CacheAt ks b o ∧ (o + 64 - b.used.val) % 64 = 0 ∧
    c.val = (int T1 + (o + 64 - b.used.val) / 16) % 2 ^ 128

theorem into_iter_spec (s : Slice (Std.Array Std.U8 64#usize)) :
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter s ⦃ it back =>
      it = { slice := s } ∧ ∀ it', back it' = it'.slice ⦄ := by
  unfold MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  simp

/-- `Batch::apply(counter, data, cipher)` from keystream octet `o` returns `data` XOR keystream
octets `o` to `o + data.length` and moves the batch and counter to octet `o + data.length`. -/
theorem batch_apply_spec {T0 : Type} (inst : x86.ctr.Encrypt4 T0) (cipher : T0)
    (ciph : Block → Block) (hE : Enc4 inst cipher ciph) (T1 : Block) (o : Nat)
    (b : x86.ctr.Batch) (c : Std.U128) (hb : BatchAt (Ctr.keystream ciph T1) T1 b c o)
    (data : Slice Std.U8) :
    x86.ctr.Batch.apply inst b c data cipher ⦃ b1 c1 d1 =>
      BatchAt (Ctr.keystream ciph T1) T1 b1 c1 (o + data.length) ∧
      XorAt (Ctr.keystream ciph T1) o data.val d1.val ⦄ := by
  obtain ⟨hcache, halign, hc⟩ := hb
  have hu64 := hcache.1
  unfold x86.ctr.Batch.apply
  step with xor_cached_spec (Ctr.keystream ciph T1) o b hcache data as ⟨data1, xcb, self1, hxc⟩
  obtain ⟨h, hh, hrv, hks1, hu1, huh, hu1lt, head, hxa, hbk⟩ := hxc
  have hrl : data1.length = data.length - h := by
    simp only [Slice.length]; rw [hrv, List.length_drop]
  have hfull : 0 < data1.length → self1.used.val = 64 := by
    intro hp; by_contra hne; have := hu1lt (by omega); omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨wl, hwl⟩
  have hwlv : wl.val = data1.length - data1.length % 64 := by
    rw [hwl, hi3, hi2, Slice.len_val]
  step as ⟨whole, tail, sab, hw1, hw2, hwv, htv, hsab⟩
  rw [hwlv] at hw1 hw2 hwv htv hsab
  have hw64 : whole.length % 64 = 0 := by rw [hw1]; omega
  step with chunks64_spec whole as ⟨s, s1, acb, hs, hs1, hacb⟩
  step with into_iter_spec s as ⟨it, iib, hit, hiib⟩
  subst hit
  have hq0 : (o + 64 - b.used.val) % 16 = 0 := by omega
  have hinv0 : ApInv (Ctr.keystream ciph T1) T1 ((o + 64 - b.used.val) / 16) s
      ({ slice := s }, fun im => im, c) := by
    refine ⟨rfl, by show 0 ≤ _; omega, by show c.val = _; rw [hc]; rfl,
      fun it' h => ⟨h, fun j hj => absurd hj (by show ¬ j < 0; omega), fun j _ _ => rfl⟩⟩
  step with apply_loop_spec inst cipher ciph hE T1 ((o + 64 - b.used.val) / 16) s _ hinv0
    as ⟨c1, im, back, hc1, him, hback⟩
  have hsl : s.length = whole.length / 64 := by
    rw [hs]; simp only [Slice.length]; rw [chunksOf_val_length]; simp [Slice.length]
  obtain ⟨hbl1, hbx⟩ := hback im (by rw [him])
  have hwhole1 : (acb (iib (back im), s1)).val = (back im).slice.val.flatMap (fun a => a.val) := by
    rw [hacb, hiib, hs1]
    exact unchunk_val whole hw64 _ (by rw [hbl1, hs])
  have hxw : XorAt (Ctr.keystream ciph T1) (o + h) whole.val (acb (iib (back im), s1)).val := by
    rw [hwhole1]
    by_cases hz : whole.length = 0
    · refine XorAt.nil_any (by simpa [Slice.length] using hz) (o := 16 * ((o + 64 - b.used.val) / 16)) ?_
      exact xorAt_chunks _ _ whole hw64 _ (by simp only [Slice.length] at hbl1 hsl ⊢; omega)
        (fun j hj => by rw [← hs]; exact hbx j (by omega))
    · have hp : 0 < data1.length := by omega
      have h64 := hfull hp
      have ho16 : 16 * ((o + 64 - b.used.val) / 16) = o + h := by omega
      rw [← ho16]
      exact xorAt_chunks _ _ whole hw64 _ (by simp only [Slice.length] at hbl1 hsl ⊢; omega)
        (fun j hj => by rw [← hs]; exact hbx j (by omega))
  have hw1l : (acb (iib (back im), s1)).length = whole.length := by
    have := hxw.1; simp only [Slice.length] at this ⊢; exact this
  step as ⟨bt, hbt⟩
  split
  · rename_i hbtt
    have htl0 : tail.length = 0 := by simpa [hbtt] using hbt
    have htn : tail.val = [] := by
      simp only [Slice.length] at htl0; exact List.eq_nil_of_length_eq_zero htl0
    have hsv := (hsab (acb (iib (back im), s1)) tail (by rw [hw1l, hw1]) (by rw [hw2])).1
    have hrw : data1.val = whole.val := by
      rw [← List.take_append_drop (data1.length - data1.length % 64) data1.val, ← hwv, ← htv, htn,
        List.append_nil]
    simp only [WP.spec_ok]
    refine ⟨⟨⟨by omega, fun k hk1 hk2 => ?_⟩, ?_, ?_⟩, finish_xor hxa hbk hrv hh ?_⟩
    · have hp : data1.length = 0 := by
        by_contra hne; have := hfull (by omega); omega
      rw [hks1, hcache.2 k (by omega) hk2]
      congr 1
      omega
    · omega
    · rw [hc1]
      congr 2
      omega
    · rw [hsv, htn, List.append_nil, hrw]; exact hxw
  · rename_i hbtt
    have htlp : 0 < tail.length := by
      have : ¬ tail.length = 0 := by simpa [hbtt] using hbt
      omega
    have hp : 0 < data1.length := by omega
    have h64 := hfull hp
    have ho16 : 16 * ((o + 64 - b.used.val) / 16) = o + h := by omega
    step with next_blocks_spec c1 as ⟨blocks, c2, hbl, hc2⟩
    step with hE blocks as ⟨blocks1, hb1⟩
    have hfresh := fresh_blocks ciph T1 ((o + 64 - b.used.val) / 16 + 4 * s.length) c1 hc1
      blocks blocks1 (fun m hm => hbl m hm) hb1
    simp only [lift, bind_ok, Array.to_slice_mut]
    step with flattened_spec (Std.Array.to_slice blocks1) (by simp; scalar_tac) as ⟨s4, hs4⟩
    step with copy_spec (Std.Array.to_slice self1.keystream) s4
      (by simp only [Slice.length] at *; rw [hs4, flat_length]; simp) as ⟨s5, hs5⟩
    step
    have hs4l : s4.val.length = 64 := by rw [hs4, flat_length]; simp
    have hc2' : CacheAt (Ctr.keystream ciph T1)
        { keystream := Std.Array.from_slice self1.keystream s4, used := 0#u8 }
        (16 * ((o + 64 - b.used.val) / 16 + 4 * s.length)) := by
      refine ⟨by simp, fun k _ hk => ?_⟩
      show toU8 ((Std.Array.from_slice self1.keystream s4).val[k]!) = _
      rw [Std.Array.from_slice_val self1.keystream s4 (by rw [hs4l]; rfl), hs4, to_slice_val,
        ks_flat ciph T1 _ blocks1 hfresh k hk]
      congr 1
    subst hs5
    step with xor_cached_spec (Ctr.keystream ciph T1) _ _ hc2' tail as ⟨rest, xcb1, self2, hxc2⟩
    obtain ⟨h2, hh2, hrv2, hks2, hu2, huh2, hu2lt, head2, hxa2, hbk2⟩ := hxc2
    have htl64 : tail.length < 64 := by rw [hw2]; omega
    have hh2e : h2 = tail.length := hu2lt (by simp at hu2; omega)
    have hrl0 : rest.length = 0 := by
      simp only [Slice.length]; rw [hrv2, List.length_drop]; simp only [Slice.length] at hh2e; omega
    have hlen0 : Slice.len rest = 0#usize := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, hrl0]; rfl
    simp only [hlen0, massert, ↓reduceIte, bind_ok, WP.spec_ok]
    have hrn : rest.val = [] := by
      simp only [Slice.length] at hrl0; exact List.eq_nil_of_length_eq_zero hrl0
    have ht1 : (xcb1 rest).val = head2 := by rw [hbk2 rest rfl, hrn, List.append_nil]
    have hxt : XorAt (Ctr.keystream ciph T1) (16 * ((o + 64 - b.used.val) / 16 + 4 * s.length))
        tail.val (xcb1 rest).val := by
      rw [ht1]
      have : tail.val.take h2 = tail.val := by
        rw [hh2e]; exact List.take_length
      rw [this] at hxa2; exact hxa2
    have ht1l : (xcb1 rest).length = tail.length := by
      have := hxt.1; simp only [Slice.length] at this ⊢; exact this
    have hsv := (hsab (acb (iib (back im), s1)) (xcb1 rest) (by rw [hw1l, hw1])
      (by rw [ht1l, hw2])).1
    have hrw : data1.val = whole.val ++ tail.val := by rw [hwv, htv, List.take_append_drop]
    have hu2v : self2.used.val = tail.length := by
      have : (0#u8).val = 0 := rfl
      rw [hu2, this, hh2e, Nat.zero_add]
    have hpos : 16 * ((o + 64 - b.used.val) / 16 + 4 * s.length) + tail.length =
        o + data.length := by
      have e1 : whole.length + tail.length = data1.length := by rw [hw1, hw2]; omega
      have e2 : 16 * (4 * s.length) = whole.length := by rw [hsl]; omega
      rw [Nat.mul_add, ho16, e2, Nat.add_assoc, e1, hrl]
      omega
    refine ⟨⟨⟨by omega, fun k hk1 hk2 => ?_⟩, ?_, ?_⟩, finish_xor hxa hbk hrv hh ?_⟩
    · rw [hks2]
      simp only at hk1 ⊢
      rw [hc2'.2 k (by simp) hk2]
      congr 1
      have : (0#u8).val = 0 := rfl
      rw [this]
      omega
    · omega
    · rw [hc2, hc1, Nat.mod_add_mod]
      congr 1
      omega
    · rw [hsv, hrw]
      refine XorAt.append hxw (XorAt.offset ?_ hxt)
      simp only [Slice.length] at hw1 hsl ⊢
      omega

/-! ## `Ctr` on x86_64 -/

/-- `c` is counter mode under `ciph` from the initial counter block `T1`, with the first `o`
keystream octets spent: `ciph` is AES under a schedule the engine holds (AES-NI only on a CPU that
has it), the batch holds the unspent keystream, and the counter is the block after the batch. -/
def CtrState {R : Std.Usize} (c : x86.ctr.Ctr R) (ciph : Block → Block) (T1 : Block) (o : Nat) :
    Prop :=
  ∃ nr W, ciph = (fun B => Aes.cipher B nr W) ∧ (nr = 10 ∨ nr = 14) ∧ R.val = nr + 1 ∧
    ((∃ keys b, c.engine = .AesNi keys b ∧ x86.cpuHasAesNi = true ∧ KeysOk keys W nr ∧
        BatchAt (Ctr.keystream ciph T1) T1 b c.counter o) ∨
      (∃ s b, c.engine = .Portable s b ∧ SlicedOk s W nr ∧
        BatchAt (Ctr.keystream ciph T1) T1 b c.counter o))

/-- `apply(data)` from keystream octet `o` returns `data` XOR keystream octets `o` to
`o + data.length` and moves to octet `o + data.length`, on either engine. -/
theorem apply_spec {R : Std.Usize} (c : x86.ctr.Ctr R) (ciph : Block → Block) (T1 : Block)
    (o : Nat) (hs : CtrState c ciph T1 o) (data : Slice Std.U8) :
    x86.ctr.Ctr.apply c data ⦃ r =>
      CtrState r.1 ciph T1 (o + data.length) ∧ XorAt (Ctr.keystream ciph T1) o data.val r.2.val ⦄ := by
  obtain ⟨nr, W, rfl, hnr, hR, hc⟩ := hs
  unfold x86.ctr.Ctr.apply
  rcases hc with ⟨keys, b, he, hcpu, hk, hb⟩ | ⟨sl, b, he, hk, hb⟩
  · rw [he]
    simp only
    step with batch_apply_spec _ keys _ (aesni_enc4 hcpu keys nr W hnr hR hk) T1 o b c.counter hb
      data as ⟨b1, c1, d1, hb1, hx⟩
    exact ⟨⟨nr, W, rfl, hnr, hR, Or.inl ⟨keys, b1, rfl, hcpu, hk, hb1⟩⟩, hx⟩
  · rw [he]
    simp only
    step with batch_apply_spec _ sl _ (portable_enc4 sl nr W hnr hR hk) T1 o b c.counter hb
      data as ⟨b1, c1, d1, hb1, hx⟩
    exact ⟨⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b1, rfl, hk, hb1⟩⟩, hx⟩

@[step] theorem wipe_u64s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U64 M) N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U64 M, ∃ r, (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => X86.array_wipe_eq _ (fun _ => 0#u64) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := X86.array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

theorem portable_loop_spec {R : Std.Usize} (all : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) R) (i : Std.Usize) (hR : R.val ≤ 15)
    (hi : i.val ≤ R.val) (hs : ∀ j < i.val, sliced.val[j]! = all.val[j]!) :
    x86.ctr.Engine.portable_loop all sliced i ⦃ r => ∀ j < R.val, r.val[j]! = all.val[j]! ⦄ := by
  unfold x86.ctr.Engine.portable_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U64 8#usize) R × Std.Usize) => R.val - x.2.val)
    (fun x => x.2.val ≤ R.val ∧ ∀ j < x.2.val, x.1.val[j]! = all.val[j]!)
  · rintro ⟨sl, k⟩ ⟨hk, hsl⟩
    unfold x86.ctr.Engine.portable_loop.body
    dsimp only at hk hsl ⊢
    split
    · rename_i hlt
      simp only [lift, bind_ok]
      have hlt2 : k < Slice.len (Std.Array.to_slice all) := by scalar_tac
      simp only [hlt2, ↓reduceIte]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      by_cases hjk : j = k.val
      · subst hjk
        have hkr : k.val < R.val := by scalar_tac
        have hka : k.val < all.val.length := by have := all.property; scalar_tac
        simp [ha1, ha, hkr, List.getElem?_eq_getElem hka]
      · have : j < k.val := by scalar_tac
        have h := hsl j this
        simp [ha1, hjk]
        simpa using h
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact hsl j (by scalar_tac)
  · exact ⟨hi, hs⟩

theorem key_len_spec (R : Std.Usize) (key : Slice Std.U8) (nk nr : Nat)
    (hp : Params key.length nk nr) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1) :
    x86.ctr.Engine.key_len_is_valid R key ⦃ b => b = true ⦄ := by
  unfold x86.ctr.Engine.key_len_is_valid
  have e1 : x86.ctr.AES128_ROUND_KEYS = 11#usize := by unfold x86.ctr.AES128_ROUND_KEYS; rfl
  have e2 : x86.ctr.AES256_ROUND_KEYS = 15#usize := by unfold x86.ctr.AES256_ROUND_KEYS; rfl
  have hl : (Slice.len key).val = key.length := by simp
  rw [e1, e2]
  simp only [Params] at hp
  rcases hnr with rfl | rfl
  · have h11 : R = 11#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
    have h16 : Slice.len key = 16#usize := by
      have : key.length = 16 := by omega
      apply UScalar.eq_of_val_eq; rw [hl, this]; rfl
    simp [h11, h16]
  · have h15 : R = 15#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
    have h32 : Slice.len key = 32#usize := by
      have : key.length = 32 := by omega
      apply UScalar.eq_of_val_eq; rw [hl, this]; rfl
    have hne : ¬ (15#usize = 11#usize) := by
      intro h; have := congrArg UScalar.val h; simp at this
    simp [h15, h32, hne]

/-- The engine `Engine::detect` builds for a key of `Nk` words: AES-NI round keys on a CPU that
has the instructions, else the sliced round keys, either way with a spent batch. -/
def EngineOk {R : Std.Usize} (e : x86.ctr.Engine R) (W : _root_.Array Aes.Word) (nr : Nat) :
    Prop :=
  (∃ keys b, e = .AesNi keys b ∧ x86.cpuHasAesNi = true ∧ KeysOk keys W nr ∧ b.used.val = 64) ∨
    (∃ s b, e = .Portable s b ∧ SlicedOk s W nr ∧ b.used.val = 64)

theorem empty_spec : x86.ctr.Batch.empty ⦃ b => b.used.val = 64 ⦄ := by
  unfold x86.ctr.Batch.empty
  simp [spent]

theorem detect_spec (R : Std.Usize) (key : Slice Std.U8) (nk nr : Nat)
    (hp : Params key.length nk nr) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1) :
    x86.ctr.Engine.detect R key ⦃ e =>
      EngineOk e (Aes.keyExpansion nk nr (keyBytes key)) nr ⦄ := by
  unfold x86.ctr.Engine.detect
  step with X86.aes_detect_spec as ⟨bk, hbk⟩
  cases bk with
  | Portable =>
    simp only
    unfold x86.ctr.Engine.portable
    step with key_len_spec R key nk nr hp hnr hR as ⟨v, hv⟩
    subst hv
    simp only [massert, ↓reduceIte, bind_ok]
    step as ⟨i, hi⟩
    step with sliced_schedule_spec key nk nr hp i (by omega) as ⟨all, hall⟩
    step with portable_loop_spec (R := R) all _ 0#usize (by omega) (by simp) (by simp) as ⟨sl, hsl⟩
    step*
    step with empty_spec as ⟨b, hb⟩
    exact Or.inr ⟨sl, b, rfl, fun i hi => by rw [hsl i (by omega)]; exact hall i hi, hb⟩
  | AesNi =>
    simp only
    unfold x86.ctr.Engine.aes_ni
    step with key_len_spec R key nk nr hp hnr hR as ⟨v, hv⟩
    subst hv
    simp only [massert, ↓reduceIte, bind_ok]
    have hlen : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
      simp only [Params] at hp; omega
    step with key_expansion_spec key hlen as ⟨w, nk', nr', hp', hw⟩
    obtain ⟨rfl, rfl⟩ := params_unique _ _ _ _ _ hp hp'
    have h14 : nr ≤ 14 := by omega
    step with round_keys_spec w as ⟨keys, hk⟩
    step*
    step with empty_spec as ⟨b, hb⟩
    exact Or.inl ⟨keys, b, rfl, hbk rfl, fun i hi => sv_roundKey w keys _ nr h14 hw hk i hi, hb⟩

theorem keyed_spec {R : Std.Usize} (e : x86.ctr.Engine R) (iv : Std.Array Std.U8 16#usize)
    (W : _root_.Array Aes.Word) (nr : Nat) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1)
    (he : EngineOk e W nr) :
    x86.ctr.Ctr.keyed e iv ⦃ c =>
      CtrState c (fun B => Aes.cipher B nr W) (blk iv) 0 ⦄ := by
  unfold x86.ctr.Ctr.keyed
  have e1 : x86.ctr.AES128_ROUND_KEYS = 11#usize := by unfold x86.ctr.AES128_ROUND_KEYS; rfl
  have e2 : x86.ctr.AES256_ROUND_KEYS = 15#usize := by unfold x86.ctr.AES256_ROUND_KEYS; rfl
  have hok : ((R = 11#usize) || (R = 15#usize)) = true := by
    rcases hnr with rfl | rfl
    · have : R = 11#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
      simp [this]
    · have : R = 15#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
      simp [this]
  simp only [e1, e2, hok, massert, ↓reduceIte, bind_ok, lift]
  have hc : (core.num.U128.from_be_bytes iv).val = (int (blk iv) + (0 + 64 - 64) / 16) % 2 ^ 128 := by
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  have hb0 : ∀ b : x86.ctr.Batch, b.used.val = 64 →
      BatchAt (Ctr.keystream (fun B => Aes.cipher B nr W) (blk iv)) (blk iv) b
        (core.num.U128.from_be_bytes iv) 0 := by
    intro b hb
    refine ⟨⟨by omega, fun k hk1 hk2 => absurd hk2 (by omega)⟩, by rw [hb], by rw [hb]; exact hc⟩
  simp only [WP.spec_ok]
  rcases he with ⟨keys, b, rfl, hcpu, hk, hb⟩ | ⟨sl, b, rfl, hk, hb⟩
  · exact ⟨nr, W, rfl, hnr, hR, Or.inl ⟨keys, b, rfl, hcpu, hk, hb0 b hb⟩⟩
  · exact ⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b, rfl, hk, hb0 b hb⟩⟩

/-- `Aes128Ctr::new(K, IV)` is counter mode under AES-128 with key `K` from the initial counter
block `IV`, with no keystream spent, on either engine. -/
theorem new128_spec (key iv : Std.Array Std.U8 16#usize) :
    x86.ctr.Ctr11.new key iv ⦃ c =>
      CtrState c (aesCiph Aes.aes128 (CtrHost.key128 key)) (blk iv) 0 ⦄ := by
  unfold x86.ctr.Ctr11.new
  have hp : Params (Std.Array.to_slice key).length 4 10 := by simp [Params]
  simp only [lift, bind_ok]
  step with detect_spec 11#usize (Std.Array.to_slice key) 4 10 hp (Or.inl rfl) rfl as ⟨e, he⟩
  rw [CtrHost.aesCiph_eq128, ← CtrHost.keyBytes128]
  exact keyed_spec e iv _ 10 (Or.inl rfl) rfl he

/-- `Aes256Ctr::new(K, IV)` is counter mode under AES-256 with key `K` from the initial counter
block `IV`, with no keystream spent, on either engine. -/
theorem new256_spec (key : Std.Array Std.U8 32#usize) (iv : Std.Array Std.U8 16#usize) :
    x86.ctr.Ctr15.new key iv ⦃ c =>
      CtrState c (aesCiph Aes.aes256 (CtrHost.key256 key)) (blk iv) 0 ⦄ := by
  unfold x86.ctr.Ctr15.new
  have hp : Params (Std.Array.to_slice key).length 8 14 := by simp [Params]
  simp only [lift, bind_ok]
  step with detect_spec 15#usize (Std.Array.to_slice key) 8 14 hp (Or.inr rfl) rfl as ⟨e, he⟩
  rw [CtrHost.aesCiph_eq256, ← CtrHost.keyBytes256]
  exact keyed_spec e iv _ 14 (Or.inr rfl) rfl he

/-- `restart(iv)` from any state is counter mode under the same cipher from the initial counter
block `iv`, with no keystream spent, on either engine. -/
theorem restart_spec {R : Std.Usize} (c : x86.ctr.Ctr R) (ciph : Block → Block) (T1 : Block)
    (o : Nat) (hs : CtrState c ciph T1 o) (iv : Std.Array Std.U8 16#usize) :
    x86.ctr.Ctr.restart c iv ⦃ c1 => CtrState c1 ciph (blk iv) 0 ⦄ := by
  have hc : (core.num.U128.from_be_bytes iv).val =
      (int (blk iv) + (0 + 64 - 64) / 16) % 2 ^ 128 := by
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  have hb0 : ∀ b : x86.ctr.Batch, b.used.val = 64 →
      BatchAt (Ctr.keystream ciph (blk iv)) (blk iv) b (core.num.U128.from_be_bytes iv) 0 := by
    intro b hb
    refine ⟨⟨by omega, fun k hk1 hk2 => absurd hk2 (by omega)⟩, by rw [hb], by rw [hb]; exact hc⟩
  have hsp : ∀ b : x86.ctr.Batch, x86.ctr.Batch.spend b ⦃ b1 => b1.used.val = 64 ⦄ := by
    intro b
    unfold x86.ctr.Batch.spend
    step*
    rw [spent]; rfl
  unfold x86.ctr.Ctr.restart
  obtain ⟨nr, W, rfl, hnr, hR, ⟨keys, b, he, hcpu, hk, _⟩ | ⟨sl, b, he, hk, _⟩⟩ := hs
  · rw [he]
    simp only [lift, bind_ok]
    step with hsp b as ⟨b1, hb1⟩
    exact ⟨nr, W, rfl, hnr, hR, Or.inl ⟨keys, b1, rfl, hcpu, hk, hb0 b1 hb1⟩⟩
  · rw [he]
    simp only [lift, bind_ok]
    step with hsp b as ⟨b1, hb1⟩
    exact ⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b1, rfl, hk, hb0 b1 hb1⟩⟩

end AesGcm.CtrX86
