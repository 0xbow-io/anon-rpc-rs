import Sha2Hmac.Proofs.Mask

/-!
# HMAC over any lawful hash

`hmac` takes the hash as a `HashFunction` trait instance. `Lawful` lists what the proofs use of
an instance: its streaming hasher computes the specification hash `Hs` of what it absorbs, and its
sealed keyed-state methods compress one block and finish one digest-long second block. The
theorems here hold for every lawful instance; `Inst256` and `Inst512` show the six SHA-2 instances
are lawful.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.HmacP

theorem bytes_append (a b : List UInt8) :
    Model.bytes (a ++ b) = Model.bytes a ++ Model.bytes b := by
  apply ByteArray.ext; simp [Model.bytes]

theorem bytes_inj {a b : List UInt8} (h : Model.bytes a = Model.bytes b) : a = b := by
  have := congrArg (fun x : ByteArray => x.data.toList) h
  simpa [Model.bytes] using this

theorem bytes_size (l : List UInt8) : (Model.bytes l).size = l.length := by
  simp [Model.bytes, ← ByteArray.size_data]

/-- `K_0` of FIPS 198-1 Table 1 on byte lists. -/
def key0 (Hs : Sha2.Spec.HashFunction) (K : List UInt8) : List UInt8 :=
  if K.length > Hs.B then hl Hs K ++ List.replicate (Hs.B - Hs.L) 0
  else K ++ List.replicate (Hs.B - K.length) 0

/-- HMAC on byte lists. -/
def hmacL (Hs : Sha2.Spec.HashFunction) (K text : List UInt8) : List UInt8 :=
  hl Hs ((key0 Hs K).map (· ^^^ 0x5c) ++ hl Hs ((key0 Hs K).map (· ^^^ 0x36) ++ text))

theorem zipWith_replicate (l : List UInt8) (x : UInt8) :
    List.zipWith (· ^^^ ·) l (List.replicate l.length x) = l.map (· ^^^ x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem xor_bytes (l : List UInt8) (x : UInt8) (n : Nat) (h : l.length = n) :
    xorBytes (Model.bytes l) (repeatByte x n) = Model.bytes (l.map (· ^^^ x)) := by
  subst h
  apply ByteArray.ext
  simp only [xorBytes, repeatByte, Model.bytes]
  rw [← Array.toList_inj]
  simp [Array.toList_zipWith, zipWith_replicate]

theorem key0_len (Hs : Sha2.Spec.HashFunction) (hL : Hs.L ≤ Hs.B)
    (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (K : List UInt8) :
    (key0 Hs K).length = Hs.B := by
  unfold key0
  split
  · simp [hl, hHL]; omega
  · simp; omega

theorem zeroBytes_eq (n : Nat) : zeroBytes n = Model.bytes (List.replicate n 0) := by
  apply ByteArray.ext; simp [zeroBytes, Model.bytes]

theorem hmacKey_eq (Hs : Sha2.Spec.HashFunction) (K : List UInt8) :
    hmacKey Hs (Model.bytes K) = Model.bytes (key0 Hs K) := by
  unfold hmacKey key0
  rw [bytes_size]
  by_cases h1 : K.length = Hs.B
  · simp [h1]
  · by_cases h2 : K.length > Hs.B
    · simp only [h1, h2, ite_false, ite_true, bytes_append, bytes_hl, zeroBytes_eq]
    · simp only [h1, h2, ite_false, bytes_append, zeroBytes_eq]

theorem hmac_eq (Hs : Sha2.Spec.HashFunction) (hL : Hs.L ≤ Hs.B)
    (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (K text : List UInt8) :
    hmac Hs (Model.bytes K) (Model.bytes text) = Model.bytes (hmacL Hs K text) := by
  simp only [hmac, hmacKey_eq, hmacL]
  rw [xor_bytes _ _ _ (key0_len Hs hL hHL K), xor_bytes _ _ _ (key0_len Hs hL hHL K),
    ← bytes_append, ← bytes_hl, ← bytes_append, ← bytes_hl]

theorem w8_ipad : w8 hmac.IPAD = 0x36 := by unfold hmac.IPAD; rfl

theorem w8_opad : w8 hmac.OPAD = 0x5c := by unfold hmac.OPAD; rfl

theorem xor_step (l : List Std.U8) (f : Std.U8 → Std.U8) (i : Nat) (h : i < l.length) :
    ((l.take i).map f ++ l.drop i).set i (f l[i]) = (l.take (i + 1)).map f ++ l.drop (i + 1) := by
  have hl : ((l.take i).map f).length = i := by simp; omega
  rw [List.drop_eq_getElem_cons h, List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.set_cons_zero, List.take_succ_eq_append_getElem h, List.map_append, List.append_assoc]
  rfl

theorem xor_byte_spec (bytes : Slice Std.U8) (byte : Std.U8) :
    hmac.xor_byte bytes byte ⦃ s => s.val = bytes.val.map (· ^^^ byte) ⦄ := by
  unfold hmac.xor_byte hmac.xor_byte_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => bytes.length - x.2.val)
    (fun x => x.2.val ≤ bytes.length ∧
      x.1.val = (bytes.val.take x.2.val).map (· ^^^ byte) ++ bytes.val.drop x.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hs⟩
    simp only at hi hs ⊢
    have hsl : sl.length = bytes.length := by rw [Slice.length, hs]; simp; omega
    unfold hmac.xor_byte_loop.body
    dsimp only
    split
    · have hi' : i.val < bytes.length := by scalar_tac
      step*
      have hi3 : i3 = i2 ^^^ byte := (U8.eq_equiv_bv_eq _ _).mpr i3_post1
      have hget : i2 = bytes.val[i.val] := by
        rw [i2_post]; simp only [hs]
        rw [List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left hi]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [s_post, Slice.set_val_eq, i4_post, hs, hi3, hget]
      exact xor_step bytes.val (· ^^^ byte) i.val hi'
    · have : i.val = bytes.length := by scalar_tac
      rw [WP.spec_ok]
      simp [hs, this]
  · simp

/-- `n` steps of PBKDF2's inner loop from `(U, T)`: each takes `U` to `f U` and `T` to `T ⊕ f U`. -/
def iterL (f : List UInt8 → List UInt8) : Nat → List UInt8 × List UInt8 → List UInt8 × List UInt8
  | 0, p => p
  | n + 1, p => (f (iterL f n p).1, List.zipWith (· ^^^ ·) (iterL f n p).2 (f (iterL f n p).1))

/-- What the HMAC, HKDF and PBKDF2 proofs use of a hash instance. `Abs m h`: `h` has absorbed `m`.
`KS b st`: `st` is the state after the one block `b`. `dv`: a digest's bytes. -/
structure Lawful {H D S : Type} (inst : hash.HashFunction H D S) (Hs : Sha2.Spec.HashFunction)
    (Abs : List Std.U8 → H → Prop) (KS : List Std.U8 → S → Prop) (dv : D → List Std.U8) :
    Prop where
  hB : Hs.B ≤ 128
  hLB : Hs.L ≤ Hs.B
  hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L
  block_len : inst.BLOCK_LEN ⦃ b => b.val = Hs.B ⦄
  output_len : inst.OUTPUT_LEN ⦃ o => o.val = Hs.L ⦄
  new : inst.new ⦃ h => Abs [] h ⦄
  update : ∀ m h (d : Slice Std.U8), Abs m h → m.length + d.length < 2 ^ 64 →
    inst.update h d ⦃ h' => Abs (m ++ d.val) h' ⦄
  finalize : ∀ m h, Abs m h → m.length < 2 ^ 64 →
    inst.finalize h ⦃ d => (dv d).map w8 = hl Hs (m.map w8) ⦄
  update_unwiped : ∀ m h (d : Slice Std.U8), Abs m h → m.length + d.length < 2 ^ 64 →
    inst.update_unwiped h d ⦃ h' => Abs (m ++ d.val) h' ⦄
  finalize_unwiped : ∀ m h, Abs m h → m.length < 2 ^ 64 →
    inst.finalize_unwiped h ⦃ d _ => (dv d).map w8 = hl Hs (m.map w8) ⦄
  zero : inst.zero_digest ⦃ d => (dv d).length = Hs.L ⦄
  as_ref : ∀ d, inst.coreconvertAsRefSelf_DigestSliceU8Inst.as_ref d ⦃ s => s.val = dv d ⦄
  as_mut : ∀ d, inst.coreconvertAsMutSelf_DigestSliceU8Inst.as_mut d ⦃ s back =>
    s.val = dv d ∧ ∀ s' : Slice Std.U8, s'.length = (dv d).length → dv (back s') = s'.val ⦄
  first : ∀ blk : Slice Std.U8, blk.length = Hs.B →
    inst.sealedSealedInst.first_block blk ⦃ st => KS blk.val st ⦄
  after : ∀ b st, KS b st → inst.sealedSealedInst.after_first_block st ⦃ h => Abs b h ⦄
  finish : ∀ b st (tail out : Slice Std.U8), KS b st → tail.length = Hs.L → out.length = Hs.L →
    inst.sealedSealedInst.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = hl Hs ((b ++ tail.val).map w8) ⦄
  ks_len : ∀ b st, KS b st → b.length = Hs.B
  hL0 : 0 < Hs.L
  hL64 : Hs.L ≤ 64
  clone : ∀ m h, Abs m h → inst.corecloneCloneInst.clone h ⦃ h' => Abs m h' ⦄
  state_clone : ∀ b st, KS b st →
    inst.sealedSealedInst.coremarkerCopyInst.cloneInst.clone st ⦃ st' => KS b st' ⦄
  in_pairs : inst.sealedSealedInst.keys_in_pairs ⦃ _ => True ⦄
  first_pair : ∀ a b : Slice Std.U8, a.length = Hs.B → b.length = Hs.B →
    inst.sealedSealedInst.first_block_pair a b ⦃ x y => KS a.val x ∧ KS b.val y ⦄
  counter_pairs : inst.sealedSealedInst.counter_pairs_available ⦃ _ => True ⦄
  xor_pairs : ∀ m h (d : Slice Std.U8), Abs m h → m.length < 2 ^ 63 →
    d.length ≤ 2 ^ 32 * Hs.L → inst.sealedSealedInst.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * Hs.L ∧ Mgf1P.Masked Hs (m.map w8) d.val d'.val c d.length ⦄
  chain : ∀ ki ko h st (u t : Slice Std.U8) (count : Std.U32), Abs ki h → KS ko st →
    ki.length = Hs.B → u.length = Hs.L → t.length = Hs.L →
    inst.sealedSealedInst.hmac_chain h st u t count ⦃ b u' t' =>
      u'.length = Hs.L ∧ t'.length = Hs.L ∧
      (b = true → (u'.val.map w8, t'.val.map w8) =
        iterL (fun U => hl Hs (ko.map w8 ++ hl Hs (ki.map w8 ++ U))) count.val
          (u.val.map w8, t.val.map w8)) ∧
      (b = false → u' = u ∧ t' = t) ⦄
  finish_tail : ∀ m h b st (out : Slice Std.U8), Abs m h → KS b st → m.length < 2 ^ 64 →
    out.length = Hs.L → inst.sealedSealedInst.finish_tail h st out ⦃ r o =>
      o.length = out.length ∧ (r = true → o.val.map w8 = hl Hs (b.map w8 ++ hl Hs (m.map w8))) ⦄

theorem w8_injective : Function.Injective w8 := by
  intro a b h
  have := congrArg UInt8.toNat h
  rw [w8_toNat, w8_toNat] at this
  scalar_tac

section
variable {H D S : Type} {inst : hash.HashFunction H D S} {Hs : Sha2.Spec.HashFunction}
  {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop} {dv : D → List Std.U8}

/-- `mac` holds the inner hasher after `(K_0 ⊕ ipad) ‖ m` and the outer state after
`K_0 ⊕ opad`. -/
def HAbs (Hs : Sha2.Spec.HashFunction) (Abs : List Std.U8 → H → Prop) (KS : List Std.U8 → S → Prop)
    (K m : List Std.U8) (mac : hmac.Hmac H D S) : Prop :=
  ∃ ki ko : List Std.U8, ki.map w8 = (key0 Hs (K.map w8)).map (· ^^^ 0x36) ∧
    ko.map w8 = (key0 Hs (K.map w8)).map (· ^^^ 0x5c) ∧
    Abs (ki ++ m) mac.inner ∧ KS ko mac.outer

theorem pad_key (C : List Std.U8) (B : Nat) (hC : C.length ≤ B) (hB : B ≤ 128) :
    (((Array.repeat 128#usize 0#u8).val.setSlice! 0 C).map w8).take B =
      C.map w8 ++ List.replicate (B - C.length) 0 := by
  have h := C256.setSlice_append ([] : List Std.U8) (Array.repeat 128#usize 0#u8).val C
    (by simp [Array.repeat_val]; omega)
  simp only [List.nil_append, List.length_nil] at h
  rw [h, Array.repeat_val]
  simp only [List.map_append, List.drop_replicate, List.map_replicate, C256.w8_0, List.take_append,
    List.length_map, List.take_replicate]
  rw [List.take_of_length_le (by simp; omega)]
  congr 2
  simp; omega

theorem key_block_spec (law : Lawful inst Hs Abs KS dv) (key : Slice Std.U8) (b : Std.Usize)
    (hb : b.val = Hs.B) :
    (if key.len > b then do
      let hasher ← inst.new
      let hasher1 ← inst.update_unwiped hasher key
      let (digest, _) ← inst.finalize_unwiped hasher1
      let i2 ← inst.OUTPUT_LEN
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 128#usize 0#u8)
          { «end» := i2 }
      let s1 ← inst.coreconvertAsRefSelf_DigestSliceU8Inst.as_ref digest
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let (s3, _) ← inst.coreconvertAsMutSelf_DigestSliceU8Inst.as_mut digest
      let _ ← wipe.wipe_bytes s3
      ok (index_mut_back s2)
    else do
      let i2 := key.len
      let i3 ← inst.OUTPUT_LEN
      if i2 = i3 then
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 128#usize 0#u8)
            { «end» := i3 }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s key
        ok (index_mut_back s1)
      else
        let i4 := key.len
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 128#usize 0#u8)
            { «end» := i4 }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s key
        ok (index_mut_back s1)) ⦃ k =>
      (k.val.map w8).take Hs.B = key0 Hs (key.val.map w8) ⦄ := by
  have hB := law.hB
  have hLB := law.hLB
  have hnew := law.new
  have hupd := law.update_unwiped
  have hfin := law.finalize_unwiped
  have hout := law.output_len
  have href := law.as_ref
  have hmut := law.as_mut
  split
  case isTrue hk =>
    step with hnew as ⟨h0, hh0⟩
    step with hupd [] h0 key hh0 (by simpa using C256.slice_lt key) as ⟨h1, hh1⟩
    step with hfin _ h1 hh1 (by simpa using C256.slice_lt key) as ⟨d, _, hd⟩
    have hdl : (dv d).length = Hs.L := by
      rw [← List.length_map (f := w8), hd, hl_len Hs law.hHL]
    step with hout as ⟨o, ho⟩
    step*
    have hk' : key.length > Hs.B := by scalar_tac
    rw [s_post2, s2_post, s1_post, pad_key _ _ (by omega) hB, hd, hdl, key0, List.nil_append]
    simp [hk']
  case isFalse hk =>
    have hk' : ¬ key.length > Hs.B := by scalar_tac
    have hkl : key.val.length = key.length := rfl
    step with hout as ⟨o, ho⟩
    split
    · step*
      rw [s_post2, s1_post, pad_key _ _ (by omega) hB, key0]
      simp [hk']
    · step*
      rw [s_post2, s1_post, pad_key _ _ (by omega) hB, key0]
      simp [hk']

theorem xor_twice (l : List UInt8) :
    (l.map (· ^^^ 0x36)).map (· ^^^ ((0x36 : UInt8) ^^^ 0x5c)) = l.map (· ^^^ 0x5c) := by
  rw [List.map_map]
  congr 1
  funext x
  show x ^^^ 0x36 ^^^ (0x36 ^^^ 0x5c) = x ^^^ 0x5c
  rw [UInt8.xor_assoc, show (0x36 : UInt8) ^^^ (0x36 ^^^ 0x5c) = 0x5c by decide]

theorem map_xor (l : List Std.U8) (x : Std.U8) :
    (l.map (· ^^^ x)).map w8 = (l.map w8).map (· ^^^ w8 x) := by
  simp [List.map_map, Function.comp_def, w8_xor]

/-- Both pads compressed at once leave the states that one after the other would. -/
theorem keyed_pair_spec (law : Lawful inst Hs Abs KS dv) (k : Slice Std.U8) (hk : k.length = Hs.B) :
    hmac.keyed_pair inst k ⦃ mac => ∃ ko, ko = k.val.map (· ^^^ (hmac.IPAD ^^^ hmac.OPAD)) ∧
      Abs k.val mac.inner ∧ KS ko mac.outer ⦄ := by
  have hB := law.hB
  have hlb := law.block_len
  have hpair := law.first_pair
  have hafter := law.after
  unfold hmac.keyed_pair
  simp only [lift, bind_ok]
  step with hlb as ⟨b, hb⟩
  step as ⟨o1, ho1, hback⟩
  step as ⟨o2, ho2⟩
  step with xor_byte_spec o2 (hmac.IPAD ^^^ hmac.OPAD) as ⟨o3, ho3⟩
  step with hpair k o3 hk (by simp only [Slice.length, ho3, ho2, List.length_map]; exact hk)
    as ⟨x, y, hx, hy⟩
  step
  step with hafter _ x hx as ⟨t, ht⟩
  rw [ho3, ho2] at hy
  exact ⟨ht, hy⟩

theorem new_unwiped_spec (law : Lawful inst Hs Abs KS dv) (key : Slice Std.U8) :
    hmac.Hmac.new_unwiped inst key ⦃ mac => HAbs Hs Abs KS key.val [] mac ⦄ := by
  have hB := law.hB
  have hlb := law.block_len
  have hfirst := law.first
  have hafter := law.after
  have hM : hash.MAX_BLOCK_LEN.val = 128 := by simp [hash.MAX_BLOCK_LEN, sha512.SHA512_BLOCK_LEN]
  have hk0 := key0_len Hs law.hLB law.hHL (key.val.map w8)
  unfold hmac.Hmac.new_unwiped
  step with hlb as ⟨b, hb⟩
  step
  apply WP.spec_bind (key_block_spec law key b hb)
  intro k hk
  step*
  have hk2 : k02.val.map w8 = key0 Hs (key.val.map w8) := by
    rw [k02_post, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, hb, hk]
  have hk2l : k02.length = Hs.B := by rw [← hb]; exact k02_post1
  step with xor_byte_spec k02 hmac.IPAD as ⟨k3, hk3⟩
  have hk3l : k3.length = Hs.B := by simp only [Slice.length, hk3, List.length_map]; exact hk2l
  have hi2' : w8 (hmac.IPAD ^^^ hmac.OPAD) = (0x36 : UInt8) ^^^ 0x5c := by
    rw [w8_xor, w8_ipad, w8_opad]
  have hki : k3.val.map w8 = (key0 Hs (key.val.map w8)).map (· ^^^ 0x36) := by
    rw [hk3, map_xor, w8_ipad, hk2]
  have hko (k4 : List Std.U8) (h4 : k4 = k3.val.map (· ^^^ (hmac.IPAD ^^^ hmac.OPAD))) :
      k4.map w8 = (key0 Hs (key.val.map w8)).map (· ^^^ 0x5c) := by
    rw [h4, map_xor, hki, hi2', xor_twice]
  have hin := law.in_pairs
  step with hin as ⟨p, _⟩
  simp only [lift, bind_ok]
  cases p
  · simp only [Bool.false_eq_true, ite_false]
    step with hfirst k3 hk3l as ⟨t, ht⟩
    step with hafter _ t ht as ⟨inner, hinner⟩
    step with xor_byte_spec k3 (hmac.IPAD ^^^ hmac.OPAD) as ⟨k4, hk4⟩
    step with hfirst k4 (by simp only [Slice.length, hk4, List.length_map]; exact hk3l)
      as ⟨t1, ht1⟩
    step
    exact ⟨k3.val, k4.val, hki, hko _ hk4, by simpa using hinner, ht1⟩
  · simp only [ite_true]
    apply WP.spec_bind (keyed_pair_spec law k3 hk3l)
    rintro mac ⟨ko, hk4, hinner, hout⟩
    step
    exact ⟨k3.val, ko, hki, hko _ hk4, by simpa using hinner, hout⟩

theorem new_spec (law : Lawful inst Hs Abs KS dv) (key : Slice Std.U8) :
    hmac.Hmac.new inst key ⦃ mac => HAbs Hs Abs KS key.val [] mac ⦄ := by
  simp only [hmac.Hmac.new, wipe.wipe_frames, bind_ok, Std.bind_pure]
  exact new_unwiped_spec law key

theorem update_unwiped_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8)
    (mac : hmac.Hmac H D S) (data : Slice Std.U8) (h : HAbs Hs Abs KS K m mac)
    (hb : m.length + data.length < 2 ^ 63) :
    hmac.Hmac.update_unwiped inst mac data ⦃ mac' => HAbs Hs Abs KS K (m ++ data.val) mac' ⦄ := by
  obtain ⟨ki, ko, hki, hko, hin, hout⟩ := h
  have hkl : ki.length = Hs.B := by
    rw [← List.length_map (f := w8), hki, List.length_map, key0_len Hs law.hLB law.hHL]
  have hB := law.hB
  have hdl : data.val.length = data.length := rfl
  unfold hmac.Hmac.update_unwiped
  apply WP.spec_bind (law.update_unwiped _ _ data hin (by simp; omega))
  intro h' hh'
  rw [WP.spec_ok]
  exact ⟨ki, ko, hki, hko, by simpa [List.append_assoc] using hh', hout⟩

theorem update_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8) (mac : hmac.Hmac H D S)
    (data : Slice Std.U8) (h : HAbs Hs Abs KS K m mac) (hb : m.length + data.length < 2 ^ 63) :
    hmac.Hmac.update inst mac data ⦃ mac' => HAbs Hs Abs KS K (m ++ data.val) mac' ⦄ := by
  simp only [hmac.Hmac.update, wipe.wipe_frames, bind_ok, Std.bind_pure]
  exact update_unwiped_spec law K m mac data h hb

theorem tag_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8) (mac : hmac.Hmac H D S)
    (h : HAbs Hs Abs KS K m mac) (hb : m.length < 2 ^ 63) :
    hmac.Hmac.tag inst mac ⦃ tag _ => (dv tag).map w8 = hmacL Hs (K.map w8) (m.map w8) ⦄ := by
  obtain ⟨ki, ko, hki, hko, hin, hout⟩ := h
  have hkl : ki.length = Hs.B := by
    rw [← List.length_map (f := w8), hki, List.length_map, key0_len Hs law.hLB law.hHL]
  have hB := law.hB
  have hfin := law.finalize_unwiped
  have hzero := law.zero
  have href := law.as_ref
  have hmut := law.as_mut
  have hfinish := law.finish
  have htail := law.finish_tail
  unfold hmac.Hmac.tag
  step with hzero as ⟨tag, htl⟩
  step with hmut tag as ⟨s0, back0, hs0, hback0⟩
  step with htail _ _ ko mac.outer s0 hin hout (by simp; omega) (by rw [Slice.length, hs0, htl])
    as ⟨r, s1, hs1l, hs1⟩
  have e1 := hback0 s1 (by rw [hs1l, Slice.length, hs0])
  have hl1 : (dv (back0 s1)).length = Hs.L := by
    rw [e1]
    exact hs1l.trans (by rw [Slice.length, hs0, htl])
  split
  · rename_i hr
    step with hmut (back0 s1) as ⟨s2, back2, _, _⟩
    step
    rw [e1, hs1 hr, hko, List.map_append, hki, hmacL]
  · step with hfin _ _ hin (by simp; omega) as ⟨ih, t2, hih⟩
    have hihl : (dv ih).length = Hs.L := by
      rw [← List.length_map (f := w8), hih, hl_len Hs law.hHL]
    step with href ih as ⟨s, hs⟩
    step with hmut (back0 s1) as ⟨s2, back, hs2, hback⟩
    step with hfinish ko mac.outer s s2 hout (by rw [Slice.length, hs, hihl])
      (by rw [Slice.length, hs2, hl1]) as ⟨s3, hs3⟩
    have hs3l : s3.length = (dv (back0 s1)).length := by
      rw [hl1, Slice.length, ← List.length_map (f := w8), hs3, hl_len Hs law.hHL]
    step with hmut ih as ⟨s4, back4, _, _⟩
    step
    rw [hback s3 hs3l, hs3, List.map_append, hs, hih, hko, List.map_append, hki, hmacL]

/-- `chain` runs `count` steps of PBKDF2's inner loop on `(u, t)` with the HMAC `mac` keys, when
it returns `true`, and leaves both digests alone when it returns `false`. -/
theorem chain_spec (law : Lawful inst Hs Abs KS dv) (K : List Std.U8) (mac : hmac.Hmac H D S)
    (h : HAbs Hs Abs KS K [] mac) (u t : D) (count : Std.U32) (hu : (dv u).length = Hs.L)
    (ht : (dv t).length = Hs.L) :
    hmac.Hmac.chain inst mac u t count ⦃ b u' t' =>
      (dv u').length = Hs.L ∧ (dv t').length = Hs.L ∧
      (b = true → ((dv u').map w8, (dv t').map w8) =
        iterL (hmacL Hs (K.map w8)) count.val ((dv u).map w8, (dv t).map w8)) ∧
      (b = false → dv u' = dv u ∧ dv t' = dv t) ⦄ := by
  obtain ⟨ki, ko, hki, hko, hin, hout⟩ := h
  have hkl : ki.length = Hs.B := by
    rw [← List.length_map (f := w8), hki, List.length_map, key0_len Hs law.hLB law.hHL]
  have hmut := law.as_mut
  have hchain := law.chain
  unfold hmac.Hmac.chain
  step with hmut u as ⟨s, back, hs, hback⟩
  step with hmut t as ⟨s1, back1, hs1, hback1⟩
  step with hchain ki ko mac.inner mac.outer s s1 count (by simpa using hin) hout hkl
    (by rw [Slice.length, hs, hu]) (by rw [Slice.length, hs1, ht])
    as ⟨b, s2, s3, h2l, h3l, htrue, hfalse⟩
  have e2 := hback s2 (by rw [h2l, hu])
  have e3 := hback1 s3 (by rw [h3l, ht])
  refine ⟨by rw [e2]; exact h2l, by rw [e3]; exact h3l, fun hb => ?_, fun hb => ?_⟩
  · rw [e2, e3, htrue hb, hs, hs1]
    congr 1
    funext U
    rw [hmacL, hki, hko]
  · obtain ⟨r2, r3⟩ := hfalse hb
    rw [e2, e3, r2, r3, hs, hs1]
    exact ⟨rfl, rfl⟩

theorem finalize_unwiped_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8)
    (mac : hmac.Hmac H D S) (h : HAbs Hs Abs KS K m mac) (hb : m.length < 2 ^ 63) :
    hmac.Hmac.finalize_unwiped inst mac
      ⦃ tag => (dv tag).map w8 = hmacL Hs (K.map w8) (m.map w8) ⦄ := by
  unfold hmac.Hmac.finalize_unwiped
  apply WP.spec_bind (tag_spec law K m mac h hb)
  rintro ⟨tag, _⟩ ht
  exact (WP.spec_ok _).mpr ht

theorem finalize_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8) (mac : hmac.Hmac H D S)
    (h : HAbs Hs Abs KS K m mac) (hb : m.length < 2 ^ 63) :
    hmac.Hmac.finalize inst mac ⦃ tag => (dv tag).map w8 = hmacL Hs (K.map w8) (m.map w8) ⦄ := by
  simp only [hmac.Hmac.finalize, wipe.wipe_frames, bind_ok, Std.bind_pure]
  exact finalize_unwiped_spec law K m mac h hb

/-- `verify_truncated` accepts exactly the leftmost bytes of the tag: at least one, and at most
the hash's output. -/
theorem verify_truncated_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8)
    (mac : hmac.Hmac H D S) (tag : Slice Std.U8) (h : HAbs Hs Abs KS K m mac)
    (hb : m.length < 2 ^ 63) :
    hmac.Hmac.verify_truncated inst mac tag ⦃ r =>
      r = if 0 < tag.length ∧ tag.length ≤ Hs.L ∧
          tag.val.map w8 = (hmacL Hs (K.map w8) (m.map w8)).take tag.length
        then .Ok () else .Err () ⦄ := by
  have hout := law.output_len
  have href := law.as_ref
  have hl : tag.len.val = tag.length := by scalar_tac
  unfold hmac.Hmac.verify_truncated
  simp only [core.slice.Slice.is_empty, lift, bind_ok]
  split
  · rename_i he
    have : tag.length = 0 := by simpa using he
    simp [WP.spec_ok, this]
  · rename_i he
    have h0 : 0 < tag.length := by
      rcases Nat.eq_zero_or_pos tag.length with h | h
      · exact absurd (by simpa using h) he
      · exact h
    step with hout as ⟨n, hn⟩
    split
    · rename_i hgt
      have : ¬ tag.length ≤ Hs.L := by scalar_tac
      simp [WP.spec_ok, this]
    · rename_i hle
      have hle' : tag.length ≤ Hs.L := by scalar_tac
      step with finalize_spec law K m mac h hb as ⟨x, hx⟩
      step with href x as ⟨s, hs⟩
      have hsl : s.val.length = Hs.L := by
        rw [hs, ← List.length_map (f := w8), hx, hmacL, hl_len Hs law.hHL]
      step as ⟨s1, hs1, hs1l⟩
      have hs1v : s1.val = (dv x).take tag.length := by simpa [List.slice, hs] using hs1
      have hs1l' : s1.length = tag.length := by
        rw [Slice.length, hs1v, List.length_take, ← hs, hsl]; omega
      simp only [hmac.bytes_equal, hs1l', ite_true, bind_ok]
      have hiff : (s1.val = tag.val) ↔
          tag.val.map w8 = (hmacL Hs (K.map w8) (m.map w8)).take tag.length := by
        rw [← hx, ← List.map_take, ← hs1v]
        exact ⟨fun h => by rw [h], fun h => (List.map_injective_iff.mpr w8_injective h).symm⟩
      by_cases heq : s1.val = tag.val
      · simp [heq, WP.spec_ok, h0, hle', hiff.mp heq]
      · have hne := mt hiff.mpr heq
        simp [heq, WP.spec_ok, hne]

/-- `verify` accepts exactly the whole tag. -/
theorem verify_spec (law : Lawful inst Hs Abs KS dv) (K m : List Std.U8)
    (mac : hmac.Hmac H D S) (tag : Slice Std.U8) (h : HAbs Hs Abs KS K m mac)
    (hb : m.length < 2 ^ 63) :
    hmac.Hmac.verify inst mac tag ⦃ r =>
      r = if tag.val.map w8 = hmacL Hs (K.map w8) (m.map w8) then .Ok () else .Err () ⦄ := by
  have hout := law.output_len
  have hL : (hmacL Hs (K.map w8) (m.map w8)).length = Hs.L := by rw [hmacL, hl_len Hs law.hHL]
  have hl : tag.len.val = tag.length := by scalar_tac
  unfold hmac.Hmac.verify
  simp only [lift, bind_ok]
  step with hout as ⟨n, hn⟩
  by_cases hne : tag.len = n
  · have htl : tag.length = Hs.L := by rw [← hl, hne, hn]
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ite_false]
    apply WP.spec_mono (verify_truncated_spec law K m mac tag h hb)
    intro r hr
    rw [hr, htl, List.take_of_length_le (by omega)]
    simp [law.hL0]
  · have htl : tag.val.map w8 ≠ hmacL Hs (K.map w8) (m.map w8) := by
      intro h
      apply hne
      have := congrArg List.length h
      rw [List.length_map, hL] at this
      scalar_tac
    simp [hne, htl, WP.spec_ok]

theorem hmac_spec (law : Lawful inst Hs Abs KS dv) (key data : Slice Std.U8)
    (hd : data.length < 2 ^ 63) :
    hmac.hmac inst key data ⦃ tag =>
      Model.bytes ((dv tag).map w8) =
        Sha2.Spec.hmac Hs (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
  simp only [hmac.hmac, wipe.wipe_mac_frames, bind_ok, Std.bind_pure]
  unfold hmac.mac
  apply WP.spec_bind (new_unwiped_spec law key)
  intro mac hm
  apply WP.spec_bind (update_unwiped_spec law _ [] mac data hm (by simpa using hd))
  intro mac' hm'
  apply WP.spec_bind (tag_spec law _ _ mac' hm' (by simpa using hd))
  rintro ⟨tag, _⟩ ht
  simp only [WP.uncurry', Std.uncurry_apply_pair, WP.spec_ok] at ht ⊢
  rw [ht, hmac_eq Hs law.hLB law.hHL]
  simp

end
end Sha2Hmac.HmacP
