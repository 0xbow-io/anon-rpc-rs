import Sha2Hmac.Proofs.Mask
import Sha2Hmac.Proofs.Pair256

/-!
# MGF1's paired counter loop over SHA-256

`compress_pair` compresses one block into each of two states, through the paired instructions or
one after the other. `Engine::xor_counter_pairs` builds the padded last blocks of
`seed ‖ I2OSP(counter, 4)` once, writes each counter into them and compresses two counters at a
time. `counter_pairs_spec` shows it XORs RFC 8017's `T` into the buffer, as the loop over one
digest at a time does.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

open Mgf1P

/-- `compress` folded over the blocks of `l` from the hash value of `st`. -/
def foldOf (st : Array Std.U32 8#usize) (l : List Std.U8) : Sha256.HashValue :=
  (Model.blocks32 (l.map w8)).foldl Sha256.compress (hv st)

theorem foldOf_one (st : Array Std.U32 8#usize) (l : List Std.U8) (h : l.length = 64) :
    foldOf st l = Sha256.compress (hv st) (blockOf l) := by
  rw [foldOf, blocks32_one _ (by simpa using h)]
  rfl

theorem compress_pair_spec (sa : Array Std.U32 8#usize) (ba : Slice Std.U8)
    (sb : Array Std.U32 8#usize) (bb : Slice Std.U8) (ha : ba.length = 64) (hb : bb.length = 64) :
    sha256.compress_pair sa ba sb bb ⦃ x y =>
      hv x = foldOf sa ba.val ∧ hv y = foldOf sb bb.val ⦄ := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have h1 : ba.len = sha256.SHA256_BLOCK_LEN := by scalar_tac
  have h2 : bb.len = sha256.SHA256_BLOCK_LEN := by scalar_tac
  unfold sha256.compress_pair
  simp only [h1, h2, massert, ite_true, hw.aarch64.sha256_available, bind_ok, bind_wipe_frames_pair]
  cases hc : cpuHasSha256
  · simp only [Bool.false_eq_true, ite_false]
    step with compress_spec sa ba (by omega) as ⟨x, hx⟩
    step with compress_spec sb bb (by omega) as ⟨y, hy⟩
    exact ⟨hx, hy⟩
  · simp only [ite_true]
    apply WP.spec_mono (Hw256.sha256_compress_pair_spec sa ba sb bb ha hb hc)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hx.trans (foldOf_one sa _ ha).symm, hy.trans (foldOf_one sb _ hb).symm⟩

theorem xor_loop0_spec {N : Std.Usize} (digest whole : Array Std.U8 N) :
    sha256.xor_digest_loop0 digest whole 0#usize ⦃ r =>
      ∀ j < N.val, r.val[j]! = whole.val[j]! ^^^ digest.val[j]! ⦄ := by
  unfold sha256.xor_digest_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U8 N × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ ∀ j, x.1.val[j]! =
      if j < x.2.val then whole.val[j]! ^^^ digest.val[j]! else whole.val[j]!)
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    simp only at hi hw ⊢
    unfold sha256.xor_digest_loop0.body
    split
    · have hi' : i.val < N.val := by scalar_tac
      have hwl : w.val.length = N.val := w.property
      have hdl : digest.val.length = N.val := digest.property
      simp only [lift, bind_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, fun j => ?_, by omega⟩
      rw [ha, Array.set_val_eq, get_set _ _ _ _ (by omega), hw j, hi4]
      by_cases hj : j = i.val
      · subst hj
        have := hw i.val
        simp only [Nat.lt_irrefl, ↓reduceIte] at this
        simp only [↓reduceIte, Nat.lt_succ_self, hx, hy]
        rw [← this, get!_eq _ _ (by omega), get!_eq _ _ (by omega)]
      · simp only [hj, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      intro j hj
      rw [hw j, this]
      simp [hj]
  · exact ⟨by simp, fun j => by simp⟩

theorem xor_loop1_spec {N : Std.Usize} (digest : Array Std.U8 N) (take : Std.Usize)
    (out : Slice Std.U8) (ht : take.val ≤ N.val) (hl : out.length = take.val) :
    sha256.xor_digest_loop1 digest take out 0#usize ⦃ r => r.length = take.val ∧
      ∀ j < take.val, r.val[j]! = out.val[j]! ^^^ digest.val[j]! ⦄ := by
  unfold sha256.xor_digest_loop1
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => take.val - x.2.val)
    (fun x => x.2.val ≤ take.val ∧ x.1.length = take.val ∧ ∀ j, x.1.val[j]! =
      if j < x.2.val then out.val[j]! ^^^ digest.val[j]! else out.val[j]!)
  · rintro ⟨w, i⟩ ⟨hi, hwl, hw⟩
    simp only at hi hw hwl ⊢
    unfold sha256.xor_digest_loop1.body
    split
    · have hi' : i.val < take.val := by scalar_tac
      have hwl' : w.val.length = take.val := hwl
      have hdl : digest.val.length = N.val := digest.property
      simp only [lift, bind_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, by rw [ha]; simpa [Slice.length] using hwl', fun j => ?_, by omega⟩
      rw [ha, Slice.set_val_eq, get_set _ _ _ _ (by omega), hw j, hi4]
      by_cases hj : j = i.val
      · subst hj
        have := hw i.val
        simp only [Nat.lt_irrefl, ↓reduceIte] at this
        simp only [↓reduceIte, Nat.lt_succ_self, hx, hy]
        rw [← this, get!_eq _ _ (by omega), get!_eq _ _ (by omega)]
      · simp only [hj, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
    · have : i.val = take.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hwl, fun j hj => ?_⟩
      rw [hw j, this]
      simp [hj]
  · exact ⟨by simp, hl, fun j => by simp⟩

/-- `data` with `o` written from `a`, byte by byte. -/
theorem get_splice (l o : List Std.U8) (a j : Nat) (h : a + o.length ≤ l.length) :
    (l.setSlice! a o)[j]! = if a ≤ j ∧ j < a + o.length then o[j - a]! else l[j]! := by
  split_ifs with hj
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases h1 : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ h1
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)

/-- `xor_digest` XORs the state's digest into `data` from `offset`, to the end of either. -/
theorem xor_digest_spec (N : Std.Usize) (data : Slice Std.U8) (offset : Std.Usize)
    (st : Array Std.U32 8#usize) (hN : N.val ≤ 32) (ho : offset.val ≤ data.length) :
    sha256.xor_digest N data offset st ⦃ off' d' =>
      off'.val = offset.val + min N.val (data.length - offset.val) ∧ d'.length = data.length ∧
      ∀ j, (d'.val.map w8)[j]! = if offset.val ≤ j ∧ j < off'.val then
        (data.val.map w8)[j]! ^^^ ((Model.digest32 (hv st)).take N.val)[j - offset.val]!
      else (data.val.map w8)[j]! ⦄ := by
  unfold sha256.xor_digest
  step with digest_bytes_spec N st hN as ⟨dig, hdig⟩
  have hlen : data.len.val = data.length := by scalar_tac
  have hdv : data.val.length = data.length := rfl
  step as ⟨i1, hi1⟩
  step with min_spec N i1 as ⟨take, htake⟩
  step as ⟨i2, hi2⟩
  step as ⟨out, back, hout, houtl, hback⟩
  have houtl' : out.length = take.val := by omega
  have hdl : dig.val.length = N.val := dig.property
  have hol : out.len.val = out.length := by scalar_tac
  -- both branches splice the XORed bytes back
  have fin (o : Slice Std.U8) (hol : o.length = take.val)
      (hoj : ∀ j < take.val, o.val[j]! = out.val[j]! ^^^ dig.val[j]!) (off' : Std.Usize)
      (hoff : off'.val = offset.val + take.val) :
      off'.val = offset.val + min N.val (data.length - offset.val) ∧
        (back o).length = data.length ∧
      ∀ j, ((back o).val.map w8)[j]! = if offset.val ≤ j ∧ j < off'.val then
        (data.val.map w8)[j]! ^^^ ((Model.digest32 (hv st)).take N.val)[j - offset.val]!
      else (data.val.map w8)[j]! := by
    have hov : o.val.length = take.val := hol
    have hbv : (back o).val = data.val.setSlice! offset.val o.val := by
      rw [hback]; exact Slice.setSlice!_val _ _ _
    refine ⟨by omega, by simp [Slice.length, hbv], fun j => ?_⟩
    rw [map_get, hbv, get_splice _ _ _ _ (by omega), hov, ← hdig, map_get, map_get, hoff]
    split_ifs with hj
    · rw [hoj _ (by omega), hout, HmacP.w8_xor, List.getElem!_slice _ _ _ _ (by omega),
        show offset.val + (j - offset.val) = j by omega]
    · rfl
  simp only [core.array.TryFromMutArraySlice.try_from]
  split
  · rename_i hN'
    have hN'' : N.val = take.val := by rw [← hN', hol, houtl']
    simp only [bind_ok]
    step with xor_loop0_spec dig _ as ⟨w1, hw1⟩
    step
    step
    step as ⟨i3, hi3⟩
    have hw1l : w1.val.length = N.val := w1.property
    have hwl : w1.length = out.length := by simp only [Array.length]; omega
    simp only [hwl, ↓reduceIte]
    exact fin _ (by simp [Slice.length]; omega) (fun j hj => by
      simpa using hw1 j (by omega)) i3 hi3
  · simp only [bind_ok]
    step with xor_loop1_spec dig take out (by omega) houtl' as ⟨o2, ho2, ho2j⟩
    step
    step
    step as ⟨i3, hi3⟩
    exact fin o2 ho2 ho2j i3 hi3

/-- The last one or two blocks of a message whose buffered bytes are `T`, whose next four are `X`
and whose rest, `R`, is fixed. -/
def Tmpl (T R : List UInt8) (a : Array Std.U8 128#usize) : Prop :=
  ∃ X : List UInt8, X.length = 4 ∧ a.val.map w8 = T ++ (X ++ R)

/-- The padding of `seed ‖ counter` written over zeros. -/
theorem template_build (T B : List UInt8) (z last : Nat) (hlast : T.length + 5 + z + 8 = last)
    (hl : last ≤ 128) (hB : B.length = 8) :
    (((List.replicate 128 (0 : UInt8)).setSlice! 0 T).set (T.length + 4) 0x80).setSlice!
      (last - 8) B = T ++ (List.replicate 4 0 ++
        ((0x80 :: (List.replicate z 0 ++ B)) ++ List.replicate (128 - last) 0)) := by
  have h1 := setSlice_append [] (List.replicate 128 (0 : UInt8)) T (by
    rw [List.length_replicate]; omega)
  simp only [List.nil_append, List.length_nil, List.drop_replicate] at h1
  rw [h1, show 128 - T.length = 4 + (z + (8 + (128 - last)) + 1) by omega, List.replicate_add,
    ← List.append_assoc]
  have h2 := set_mid (T ++ List.replicate 4 (0 : UInt8)) (z + (8 + (128 - last))) 0 0x80
  simp only [List.length_append, List.length_replicate] at h2
  rw [h2, List.replicate_add]
  have h3 := setSlice_append (T ++ List.replicate 4 (0 : UInt8) ++ 0x80 :: List.replicate z 0)
    (List.replicate (8 + (128 - last)) 0) B (by simp; omega)
  have h4 : (T ++ List.replicate 4 (0 : UInt8) ++ 0x80 :: List.replicate z 0).length =
      last - 8 := by simp; omega
  rw [h4, List.drop_replicate, hB, Nat.add_sub_cancel_left] at h3
  simpa using h3

/-- The last blocks of `(p ++ r) ‖ C` finish its hash from the state after its whole blocks. -/
theorem counter_hash (S0 : Sha256.HashValue) (p r : List Std.U8) (C : List UInt8)
    (hp : p.length % 64 = 0) (hC : C.length = 4) :
    (Model.blocks32 ((tailOf r).map w8 ++ (C ++ Model.pad256 (p.length + r.length + 4)))).foldl
      Sha256.compress ((Model.blocks32 (r.map w8)).foldl Sha256.compress
        ((Model.blocks32 (p.map w8)).foldl Sha256.compress S0)) =
      Model.hash256 S0 ((p ++ r).map w8 ++ C) := by
  rw [Model.hash256, List.map_append, ← List.foldl_append, ← List.foldl_append, ← blocks_tail']
  simp only [List.append_assoc, List.length_append, List.length_map, hC, ← Nat.add_assoc]
  rw [← List.append_assoc (List.map w8 p), List.append_assoc (List.map w8 p),
    blocks32_append (p.map w8) _ (by simpa using hp)]

/-- Writing a counter into the template. -/
theorem tmpl_put (T R : List UInt8) (a : Array Std.U8 128#usize) (h : Tmpl T R a)
    (o : Slice Std.U8) (a' : Array Std.U8 128#usize) (hol : o.val.length = 4)
    (ha : a'.val = a.val.setSlice! T.length o.val) :
    a'.val.map w8 = T ++ (o.val.map w8 ++ R) := by
  obtain ⟨X, hX, hav⟩ := h
  rw [ha, List.map_setSlice!, hav, setSlice_append _ _ _ (by simp [hol, hX])]
  simp [hol, ← hX]

section
variable (Hs : Sha2.Spec.HashFunction) (S0 : Sha256.HashValue) (N : Std.Usize)
  (hN : N.val ≤ 32) (hL : Hs.L = N.val) (hN0 : 0 < N.val)
  (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
  (hD : ∀ l, HmacP.hl Hs l = (Model.digest32 (Model.hash256 S0 l)).take N.val)

include hN hL hN0 hHL hD in
set_option maxHeartbeats 1000000 in
theorem pairs_loop_spec (state : Array Std.U32 8#usize) (seed : List Std.U8) (T P : List UInt8)
    (hT : T.length < 64) («at» «end» count last : Std.Usize) (hat : «at».val = T.length)
    (hend : «end».val = T.length + 4) (hcount : count.val = 1 ∨ count.val = 2)
    (hlast : last.val = 64 * count.val) (hP : T.length + 4 + P.length = last.val)
    (hH : ∀ C : List UInt8, C.length = 4 →
      (Model.blocks32 (T ++ (C ++ P))).foldl Sha256.compress (hv state) =
        Model.hash256 S0 (seed.map w8 ++ C))
    (data : Slice Std.U8) (hLo : data.length ≤ 2 ^ 32 * N.val) (a b : Array Std.U8 128#usize)
    (ha : Tmpl T (P ++ List.replicate (128 - last.val) 0) a)
    (hb : Tmpl T (P ++ List.replicate (128 - last.val) 0) b) :
    sha256.Engine.xor_counter_pairs_loop N state data «at» «end» count last a b 0#u64 0#usize ⦃ d _ _ =>
      ∃ c, data.length ≤ c * Hs.L ∧ Masked Hs (seed.map w8) data.val d.val c data.length ⦄ := by
  have hB : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hlm : last.val ≤ 128 := by omega
  have hBm : sha256.SHA256_BLOCK_LEN.val ≤ 128 := by omega
  -- the digest of the blocks of a filled template
  have dig (st : Array Std.U32 8#usize) (L : List Std.U8) (C : List UInt8) (hC : C.length = 4)
      (hL : L.map w8 = T ++ (C ++ P)) (hst : hv st = foldOf state L) :
      (Model.digest32 (hv st)).take N.val = HmacP.hl Hs (seed.map w8 ++ C) := by
    rw [hD, hst, foldOf, hL, hH C hC]
  have cut (L : List Std.U8) (C : List UInt8) (hC : C.length = 4) (h : L.map w8 =
      T ++ (C ++ (P ++ List.replicate (128 - last.val) 0))) :
      (L.take last.val).map w8 = T ++ (C ++ P) := by
    rw [List.map_take, h, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      List.take_left' (by simp; omega), List.append_assoc]
  unfold sha256.Engine.xor_counter_pairs_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Array Std.U8 128#usize ×
      Array Std.U8 128#usize × Std.U64 × Std.Usize) => data.length - x.2.2.2.2.val)
    (fun x => ∃ c, x.2.2.2.1.val = c ∧ x.2.2.2.2.val = min (c * N.val) data.length ∧
      x.1.length = data.length ∧ Tmpl T (P ++ List.replicate (128 - last.val) 0) x.2.1 ∧
      Tmpl T (P ++ List.replicate (128 - last.val) 0) x.2.2.1 ∧
      Masked Hs (seed.map w8) data.val x.1.val c x.2.2.2.2.val)
  · rintro ⟨d, a, b, cnt, off⟩ ⟨c, hc, hoff, hdl, ha, hb, hm⟩
    simp only at hc hoff hdl ha hb hm ⊢
    unfold sha256.Engine.xor_counter_pairs_loop.body
    have hdlen : d.len.val = d.length := by scalar_tac
    dsimp only
    split
    case isFalse hge =>
      have : off.val = data.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨c, by rw [hL]; omega, by rw [← this]; exact hm⟩
    case isTrue hlt =>
      have hlt' : off.val < d.length := by scalar_tac
      have hoffc : off.val = c * N.val := by omega
      have hc32 : c < 2 ^ 32 := Nat.lt_of_mul_lt_mul_right (a := N.val) (by omega)
      clear hoff
      step with max_blocks_spec as ⟨i1, hi1⟩
      step
      step as ⟨c32, hc32v⟩
      have hc32val : c32.val = c := by rw [hc32v]; scalar_tac
      step as ⟨s, back, hs, hsl, hback⟩
      step as ⟨be, hbe1⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      have hs2v : s2.val.map w8 = Model.beBytes 4 c := by
        rw [hs2, hs1, Array.val_to_slice, hbe1, ← hc32val]
        exact be_bytes_w8 c32 4 rfl
      have hs2l : s2.val.length = 4 := by
        rw [← List.length_map (f := w8), hs2v, beBytes_len]
      have ha3 := tmpl_put T _ a ha s2 (back s2) hs2l (by rw [hback, hat])
      rw [hs2v] at ha3
      have hbe (k : Nat) : (Model.beBytes 4 k).length = 4 := beBytes_len 4 k
      step as ⟨i3, hi3⟩
      split
      case isTrue hle =>
        step as ⟨s3, hs3, hs3l⟩
        step with compress_spec state s3 (by omega) as ⟨st1, hst1⟩
        step with xor_digest_spec N d off st1 hN (by omega) as ⟨o1, d1, ho1, hd1l, hd1⟩
        step
        refine ⟨c + 1, by rw [hL, Nat.succ_mul]; scalar_tac, ?_⟩
        have hs3v : s3.val = (back s2).val.take last.val := by simpa [List.slice] using hs3
        have := masked_step Hs hHL _ data.val d.val d1.val c off.val o1.val _ hm (by rw [hL, hoffc])
          (dig st1 _ _ (hbe c) (by rw [hs3v]; exact cut _ _ (hbe c) ha3) hst1) hd1l hd1 (by omega)
        rw [show data.length = o1.val by scalar_tac]
        exact this
      case isFalse hgt =>
        have hgt' : c * N.val + N.val < data.length := by scalar_tac
        have hc1 : c + 1 < 2 ^ 32 := Nat.lt_of_mul_lt_mul_right (a := N.val) (by
          rw [Nat.succ_mul]; omega)
        step as ⟨t, backb, ht, htl, hbackb⟩
        step as ⟨c1, hc1v⟩
        step as ⟨be2, hbe2⟩
        step as ⟨s4, hs4⟩
        step as ⟨s5, hs5⟩
        have hs5v : s5.val.map w8 = Model.beBytes 4 (c + 1) := by
          rw [hs5, hs4, Array.val_to_slice, hbe2, show c + 1 = c1.val by omega]
          exact be_bytes_w8 c1 4 rfl
        have hs5l : s5.val.length = 4 := by
          rw [← List.length_map (f := w8), hs5v, beBytes_len]
        have hb1 := tmpl_put T _ b hb s5 (backb s5) hs5l (by rw [hbackb, hat])
        rw [hs5v] at hb1
        step as ⟨s6, hs6, hs6l⟩
        · simp [hB]
        step as ⟨s7, hs7, hs7l⟩
        · simp [hB]
        step with compress_pair_spec state s6 state s7 (by omega) (by omega) as ⟨x, y, hx, hy⟩
        have hs6v : s6.val = (back s2).val.take 64 := by simpa [List.slice, hB] using hs6
        have hs7v : s7.val = (backb s5).val.take 64 := by simpa [List.slice, hB] using hs7
        have key : (if count = 2#usize then do
              let s8 ← core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (back s2)
                { start := sha256.SHA256_BLOCK_LEN }
              let s9 ← core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (backb s5)
                { start := sha256.SHA256_BLOCK_LEN }
              sha256.compress_pair x s8 y s9
            else ok (x, y)) ⦃ u v => hv u = foldOf state ((back s2).val.take last.val) ∧
              hv v = foldOf state ((backb s5).val.take last.val) ⦄ := by
          split
          · rename_i h2
            have hl2 : last.val = 128 := by rw [hlast, h2]; simp
            have both (l : List Std.U8) (hl : l.length = 128) (z : Array Std.U32 8#usize)
                (hz : hv z = foldOf state (l.take 64)) : foldOf z (l.drop 64) =
                foldOf state (l.take last.val) := by
              rw [foldOf, hz, foldOf, foldOf, ← List.foldl_append,
                ← blocks32_append _ _ (by simp [hl]), ← List.map_append, List.take_append_drop,
                hl2, List.take_of_length_le (by omega)]
            have hl3 : (back s2).val.length = 128 := (back s2).property
            have hl4 : (backb s5).val.length = 128 := (backb s5).property
            step as ⟨s8, hs8, hs8l⟩
            · simp [hB]
            step as ⟨s9, hs9, hs9l⟩
            · simp [hB]
            have hs8v : s8.val = (back s2).val.drop 64 := by simpa [hB] using hs8
            have hs9v : s9.val = (backb s5).val.drop 64 := by simpa [hB] using hs9
            apply WP.spec_mono (compress_pair_spec x s8 y s9
              (by rw [Slice.length, hs8v]; simp [hl3]) (by rw [Slice.length, hs9v]; simp [hl4]))
            rintro ⟨u, v⟩ ⟨hu, hv'⟩
            refine ⟨hu.trans ?_, hv'.trans ?_⟩
            · rw [hs8v]; exact both _ hl3 x (by rw [hx, hs6v])
            · rw [hs9v]; exact both _ hl4 y (by rw [hy, hs7v])
          · rename_i h2
            have hl1 : last.val = 64 := by
              rcases hcount with h | h
              · omega
              · exact absurd (by scalar_tac) h2
            rw [WP.spec_ok]
            exact ⟨by rw [hl1, ← hs6v]; exact hx, by rw [hl1, ← hs7v]; exact hy⟩
        apply WP.spec_bind key
        rintro ⟨u, v⟩ ⟨hu, hv'⟩
        step with xor_digest_spec N d off u hN (by omega) as ⟨o1, d1, ho1, hd1l, hd1⟩
        have ho1' : o1.val = (c + 1) * N.val := by rw [ho1, Nat.succ_mul]; omega
        have hm1 := masked_step Hs hHL _ data.val d.val d1.val c off.val o1.val _ hm
          (by rw [hL, hoffc]) (dig u _ _ (hbe c) (cut _ _ (hbe c) ha3) hu) hd1l hd1 (by omega)
        rw [Nat.succ_mul] at ho1'
        step with xor_digest_spec N d1 o1 v hN (by omega) as ⟨o2, d2, ho2, hd2l, hd2⟩
        have hm2 := masked_step Hs hHL _ data.val d1.val d2.val (c + 1) o1.val o2.val _ hm1
          (by rw [hL, ho1', Nat.succ_mul]) (dig v _ _ (hbe (c + 1)) (cut _ _ (hbe (c + 1)) hb1) hv')
          hd2l hd2 (by omega)
        step
        step
        step as ⟨cnt1, hcnt1⟩
        refine ⟨?_, by omega, ⟨_, hbe c, ha3⟩, ⟨_, hbe (c + 1), hb1⟩, ?_, by omega⟩
        · rw [hcnt1, hc, show c + 2 = c + 1 + 1 by omega, Nat.succ_mul, Nat.succ_mul]
          omega
        · rw [hcnt1, hc]
          exact hm2
  · exact ⟨0, rfl, by simp, rfl, ha, hb, masked_zero _ _ _⟩

include hN hL hN0 hHL hD in
set_option maxHeartbeats 1000000 in
/-- From an engine that has absorbed `p ++ r`, its first `p` before it was made, the paired loop
XORs the first `data.length` bytes of MGF1's `T` into `data`. -/
theorem counter_pairs_spec (p r : List Std.U8) (hp : p.length % 64 = 0) (e : sha256.Engine)
    (he : EInv ((Model.blocks32 (p.map w8)).foldl Sha256.compress S0) (p.length / 64) r e)
    (hm : (p ++ r).length < 2 ^ 63) (data : Slice Std.U8) (hLo : data.length ≤ 2 ^ 32 * Hs.L) :
    sha256.Engine.xor_counter_pairs N e data ⦃ d => ∃ c, data.length ≤ c * Hs.L ∧
      Masked Hs ((p ++ r).map w8) data.val d.val c data.length ⦄ := by
  obtain ⟨hst, hbuf, hblk, hbv⟩ := he
  rw [List.length_append] at hm
  have hB : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  have hC : sha256.COUNTER_LEN.val = 4 := by simp [sha256.COUNTER_LEN]
  have hr : r.length % 64 < 64 := Nat.mod_lt _ (by omega)
  have hTl : ((tailOf r).map w8).length = r.length % 64 := by simp [tail_len]
  unfold sha256.Engine.xor_counter_pairs
  step as ⟨«end», hend⟩
  step as ⟨i, hi⟩
  have key : (if «end» < i then ok 1#usize else ok 2#usize) ⦃ count =>
      count.val = if r.length % 64 + 4 < 56 then 1 else 2 ⦄ := by
    split
    · rw [WP.spec_ok, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac))]; rfl
    · rw [WP.spec_ok, ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]; rfl
  apply WP.spec_bind key
  intro count hcount
  have hc12 : count.val = 1 ∨ count.val = 2 := by rw [hcount]; split <;> simp
  step as ⟨last, hlast⟩
  · rcases hc12 with h | h <;> rw [h, hB] <;> scalar_tac
  have hlr : 64 ≤ last.val ∧ last.val ≤ 128 := by
    rcases hc12 with h | h <;> rw [hlast, h, hB] <;> omega
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = 64 := by rw [hi1, usize_cast_u64, hB]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3' : i3.val = «end».val := by rw [hi3, usize_cast_u64]
  step as ⟨i4, hi4⟩
  step as ⟨bits, hbits⟩
  have hi4' : i4.val = p.length + r.length + 4 := by
    rw [hi4, hi2, hi1', hi3', hend, hblk, hbuf, hC]; omega
  have hbits' : bits.val = 8 * (p.length + r.length + 4) % 2 ^ 64 := by
    rw [hbits, core.num.U64.wrapping_mul_val_eq, hi4', UScalar.size_def, Nat.mul_comm]
    rfl
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2⟩
  have hs2v : s2.val = tailOf r := by
    rw [hs2, hs1]
    simp only [Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, hbv, hbuf]
    rw [List.take_left' (by rw [tail_len])]
  step as ⟨a2, ha2⟩
  step as ⟨i5, hi5⟩
  step as ⟨s3, back1, hs3, hs3l, hback1⟩
  step as ⟨be, hbe⟩
  step as ⟨s4, hs4⟩
  have h3 : s3.length = 8 := by rw [hs3l, hi5, hF]; omega
  have h4 : s4.length = 8 := by rw [hs4]; simp
  step as ⟨s5, hs5⟩
  have hs5v : s5.val.map w8 = Model.beBytes 8 (8 * (p.length + r.length + 4)) := by
    rw [hs5, hs4, Array.val_to_slice, hbe, be_bytes_w8 bits 8 rfl, hbits', beBytes8_mod]
  have hat : e.buffered.val = ((tailOf r).map w8).length := by rw [hTl, hbuf]
  have hz : Model.padZeros256 (p.length + r.length + 4) = last.val - 9 - «end».val := by
    unfold Model.padZeros256
    rw [hcount] at hlast
    split at hlast <;> omega
  have hlz : r.length % 64 + 5 + (last.val - 9 - «end».val) + 8 = last.val := by
    rw [hcount] at hlast
    split at hlast <;> omega
  have hT : Tmpl ((tailOf r).map w8) (Model.pad256 (p.length + r.length + 4) ++
      List.replicate (128 - last.val) 0) (back1 s5) := by
    refine ⟨List.replicate 4 0, by simp, ?_⟩
    rw [hback1, List.map_setSlice!, hs5v, ha2, Array.set_val_eq, hback, List.map_set,
      List.map_setSlice!, hs2v, Array.repeat_val, List.map_replicate, w8_0, w8_128, hend, hat, hC,
      hi5, hF]
    refine (template_build _ _ (last.val - 9 - «end».val) last.val (by rw [hTl]; exact hlz)
      (by omega) (beBytes_len 8 _)).trans ?_
    rw [Model.pad256, hz]
  step with pairs_loop_spec Hs S0 N hN hL hN0 hHL hD e.state (p ++ r) ((tailOf r).map w8)
    (Model.pad256 (p.length + r.length + 4)) (by rw [hTl]; exact hr) e.buffered «end» count last hat
    (by rw [hend, hat, hC]) hc12 (by rw [hlast, hB, Nat.mul_comm])
    (by rw [hTl, Model.pad256, hz]; simp [beBytes_len]; omega)
    (fun C h => by rw [hst]; exact counter_hash S0 p r C hp h) data (by rw [← hL]; exact hLo)
    (back1 s5) (back1 s5) hT hT as ⟨d, a5, b5, c, hc, hm⟩
  step
  step
  step
  step
  exact ⟨c, hc, hm⟩

end

end Sha2Hmac.C256
