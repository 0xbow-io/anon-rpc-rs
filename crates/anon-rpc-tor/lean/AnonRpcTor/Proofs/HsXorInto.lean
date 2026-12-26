/-
`onion::crypt::xor_into` (`src/onion/crypt.rs`), which adds a run of octets into the running
SHA3-256 state from octet `offset` on: the octets up to a lane boundary one at a time
(`xor_byte`), then whole lanes (`xor_words`), then the rest one at a time. `xor_into_spec` proves
it equal to adding the octets one at a time (`HsSponge.xorList`) while they stay within the
136-octet block.
-/
import AnonRpcTor.Proofs.HsLayerSponge
import KeccakKmac.Proofs.Sponge
import AnonRpcTor.Proofs.Tor1Loops

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsXor

open Keccak.SpongeBytes Keccak.Lanes keccak_kmac.Spec keccak_kmac.Sponge AnonRpcTor.Proofs.HsSponge
open AnonRpcTor.Proofs.Tor1Stack (list_set_opt_some)

/-! Octets into the state, on the model -/

theorem xorList_append (A : Lanes) (p : Nat) (a b : List UInt8) :
    xorList A p (a ++ b) = xorList (xorList A p a) (p + a.length) b := by
  induction a generalizing A p with
  | nil => simp [xorList]
  | cons v vs ih =>
    simp only [List.cons_append, xorList, ih, List.length_cons]
    congr 1; omega

theorem xorList_eq_xorG (A : Lanes) (p : Nat) (l : List UInt8) :
    xorList A p l = xorG A p l.length (fun k => l.getD k 0) := by
  induction l generalizing A p with
  | nil => simp [xorList, xorG_zero]
  | cons v vs ih =>
    simp only [xorList, ih, List.length_cons]
    rw [xorByte_xorG, Nat.add_comm vs.length 1, ← xorG_xorG]
    rw [xorG_congr _ _ 1 (h := fun k => (v :: vs).getD k 0) (fun k hk => by
      rw [show k = 0 by omega]; rfl)]
    congr 1
    funext k
    simp [Nat.add_comm 1 k]

/-- Lanes `k .. k + nw - 1` of `L1` with the words `W 0 .. W (nw - 1)` xored in, the words holding
the octets `g`, are the octets `g` added from octet `8 k`. -/
theorem words_toL (L1 L2 : Std.Array Std.U64 25#usize) (k nw : Nat)
    (W : Nat → Std.U64) (g : Nat → UInt8)
    (h2 : ∀ j < 25, L2.val[j]! = if k ≤ j ∧ j < k + nw then L1.val[j]! ^^^ W (j - k) else L1.val[j]!)
    (hW : ∀ m < nw, ∀ z < 64, (W m).bv.getLsbD z = (g (8 * m + z / 8)).toNat.testBit (z % 8)) :
    toL L2 = xorG (toL L1) (8 * k) (8 * nw) g := by
  apply lanes_ext
  intro t ht
  rw [stBit_toL _ ht, h2 _ (by omega), xorG, stBit_xorBits _ _ ht, stBit_toL _ ht]
  by_cases hin : k ≤ t / 64 ∧ t / 64 < k + nw
  · rw [if_pos hin]
    show (L1.val[t / 64]!.bv ^^^ (W (t / 64 - k)).bv).getLsbD (t % 64) = _
    rw [BitVec.getLsbD_xor, hW _ (by omega) _ (Nat.mod_lt _ (by decide))]
    have hc : 8 * (8 * k) ≤ t ∧ t < 8 * (8 * k + 8 * nw) := by omega
    rw [decide_eq_true hc, Bool.true_and]
    have e1 : 8 * (t / 64 - k) + t % 64 / 8 = (t - 8 * (8 * k)) / 8 := by omega
    have e2 : t % 64 % 8 = (t - 8 * (8 * k)) % 8 := by omega
    rw [e1, e2]
  · rw [if_neg hin]
    have hc : ¬ (8 * (8 * k) ≤ t ∧ t < 8 * (8 * k + 8 * nw)) := by omega
    rw [decide_eq_false hc, Bool.false_and, Bool.xor_false]

/-! The extracted steps -/

theorem spec_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem uadd (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := spec_ok (Usize.add_spec h)

theorem lane_len : onion.crypt.LANE_LEN = 8#usize := by unfold onion.crypt.LANE_LEN; rfl

theorem xor_byte_eq (s : Std.Array Std.U64 25#usize) (pos : Std.Usize) (b : Std.U8) (hp : pos.val < 200) :
    onion.crypt.xor_byte s pos b = _root_.keccak_kmac.sponge.xor_byte s pos b := by
  have hm : pos.val % 8 ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hm8 : 8 * (pos.val % 8) ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
    rw [_root_.keccak_kmac.usize_val]; show pos.val / 8 < 25; omega
  unfold onion.crypt.xor_byte _root_.keccak_kmac.sponge.xor_byte
  simp only [_root_.keccak_kmac.lift_eq, bind_ok, lane_len, usize_rem pos 8#usize (by decide) hm, _root_.keccak_kmac.usize_val,
    _root_.keccak_kmac.usize_mul 8 (pos.val % 8) hm8,
    shl_ok _ (UScalar.ofNat (ty := .Usize) (8 * (pos.val % 8)) hm8) (by rw [_root_.keccak_kmac.usize_val]; omega),
    usize_div pos 8#usize (by decide) hd, _root_.keccak_kmac.index_ok _ _ hk,
    _root_.keccak_kmac.update_ok _ _ _ hk, Std.Array.to_slice_mut, core.slice.Slice.get_mut]
  have hk' : pos.val / 8 < s.val.length := by simp; omega
  simp [Std.Array.to_slice, List.getElem?_eq_getElem hk', getElem!_pos s.val (pos.val / 8) hk']
  apply Std.Array.ext
  simp [Std.Array.from_slice, Slice.set_opt, Std.Array.set, list_set_opt_some]

theorem xor_byte_ofL (s : Std.Array Std.U64 25#usize) (pos : Std.Usize) (b : Std.U8) (hp : pos.val < 200) :
    onion.crypt.xor_byte s pos b = ok (ofL (xorByte (toL s) pos.val (b8 b))) := by
  rw [xor_byte_eq s pos b hp, xor_byte_spec s pos b hp]

/-- What a byte loop leaves to do: the octets of `sl` from the iterator's index, at `a`. -/
def ByteInv (L0 : Lanes) (p0 : Nat) (sl : Slice Std.U8)
    (it : core.slice.iter.Iter Std.U8) (lanes : Std.Array Std.U64 25#usize) (a : Std.Usize) : Prop :=
  it.slice = sl ∧ it.i ≤ sl.length ∧ a.val + (sl.length - it.i) ≤ 200 ∧
    xorList (toL lanes) a.val ((sl.val.drop it.i).map b8) = xorList L0 p0 (sl.val.map b8) ∧
    a.val + (sl.length - it.i) = p0 + sl.length

theorem byte_step (L0 : Lanes) (p0 : Nat) (sl : Slice Std.U8)
    (it : core.slice.iter.Iter Std.U8) (lanes : Std.Array Std.U64 25#usize) (a : Std.Usize)
    (h : ByteInv L0 p0 sl it lanes a) (hi : it.i < sl.length) :
    ∃ lanes' a', onion.crypt.xor_byte lanes a (sl.val[it.i]'(by scalar_tac)) = ok lanes' ∧
      a + 1#usize = ok a' ∧ ByteInv L0 p0 sl { it with i := it.i + 1 } lanes' a' := by
  obtain ⟨hs, hle, hb, hx, hp⟩ := h
  have ha : a.val < 200 := by omega
  obtain ⟨a', ha', hav⟩ := uadd a 1#usize (by simp; scalar_tac)
  have h1 : (1#usize : Std.Usize).val = 1 := by simp
  rw [h1] at hav
  have hl : sl.length = sl.val.length := rfl
  refine ⟨_, a', xor_byte_ofL _ _ _ ha, ha', hs, by simp; omega, by simp; omega, ?_, by simp; omega⟩
  rw [← hx, List.drop_eq_getElem_cons (i := it.i) (by scalar_tac)]
  simp only [List.map_cons, xorList, toL_ofL, hav]

theorem byte_done (L0 : Lanes) (p0 : Nat) (sl : Slice Std.U8)
    (it : core.slice.iter.Iter Std.U8) (lanes : Std.Array Std.U64 25#usize) (a : Std.Usize)
    (h : ByteInv L0 p0 sl it lanes a) (hi : ¬ it.i < sl.length) :
    lanes = ofL (xorList L0 p0 (sl.val.map b8)) ∧ a.val = p0 + sl.length := by
  obtain ⟨hs, hle, hb, hx, hp⟩ := h
  have he : it.i = sl.val.length := by
    have : sl.length = sl.val.length := rfl
    omega
  rw [he, List.drop_length] at hx
  simp only [List.map_nil, xorList] at hx
  refine ⟨by rw [← hx, ofL_toL], ?_⟩
  have : sl.length = sl.val.length := rfl
  omega

theorem next_some (sl : Slice Std.U8) (it : core.slice.iter.Iter Std.U8) (hs : it.slice = sl)
    (hi : it.i < sl.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some (sl.val[it.i]'(by scalar_tac)), { it with i := it.i + 1 }) := by
  subst hs
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos (by simpa using hi)]
  rfl

theorem next_none (sl : Slice Std.U8) (it : core.slice.iter.Iter Std.U8) (hs : it.slice = sl)
    (hi : ¬ it.i < sl.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  subst hs
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_neg (by simpa using hi)]

/-- The head loop: the octets of `sl` added from `p0`, and the position after them. -/
theorem loop0_spec (L0 : Lanes) (p0 : Nat) (sl : Slice Std.U8)
    (it : core.slice.iter.Iter Std.U8) (lanes : Std.Array Std.U64 25#usize) (a : Std.Usize)
    (h : ByteInv L0 p0 sl it lanes a) :
    onion.crypt.xor_into_loop0 it lanes a ⦃ r =>
      r.1 = ofL (xorList L0 p0 (sl.val.map b8)) ∧ r.2.val = p0 + sl.length ⦄ := by
  unfold onion.crypt.xor_into_loop0
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter Std.U8 × Std.Array Std.U64 25#usize × Std.Usize) =>
      sl.length - x.1.i)
    (fun x => ByteInv L0 p0 sl x.1 x.2.1 x.2.2)
  · rintro ⟨it, l, a⟩ hI
    simp only at hI ⊢
    by_cases hi : it.i < sl.length
    · obtain ⟨l', a', hl', ha', hI'⟩ := byte_step L0 p0 sl it l a hI hi
      have e : onion.crypt.xor_into_loop0.body it l a =
          ok (.cont ({ it with i := it.i + 1 }, l', a')) := by
        unfold onion.crypt.xor_into_loop0.body
        rw [next_some sl it hI.1 hi]
        simp [hl', ha']
      rw [e, WP.spec_ok]
      exact ⟨hI', by have : sl.length = sl.val.length := rfl; simp; omega⟩
    · have e : onion.crypt.xor_into_loop0.body it l a = ok (.done (l, a)) := by
        unfold onion.crypt.xor_into_loop0.body
        rw [next_none sl it hI.1 hi]
        simp
      rw [e, WP.spec_ok]
      exact byte_done L0 p0 sl it l a hI hi
  · exact h

/-- The tail loop, as the head loop but for the position it drops. -/
theorem loop1_spec (L0 : Lanes) (p0 : Nat) (sl : Slice Std.U8)
    (it : core.slice.iter.Iter Std.U8) (lanes : Std.Array Std.U64 25#usize) (a : Std.Usize)
    (h : ByteInv L0 p0 sl it lanes a) :
    onion.crypt.xor_into_loop1 it lanes a ⦃ r => r = ofL (xorList L0 p0 (sl.val.map b8)) ⦄ := by
  unfold onion.crypt.xor_into_loop1
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter Std.U8 × Std.Array Std.U64 25#usize × Std.Usize) =>
      sl.length - x.1.i)
    (fun x => ByteInv L0 p0 sl x.1 x.2.1 x.2.2)
  · rintro ⟨it, l, a⟩ hI
    simp only at hI ⊢
    by_cases hi : it.i < sl.length
    · obtain ⟨l', a', hl', ha', hI'⟩ := byte_step L0 p0 sl it l a hI hi
      have e : onion.crypt.xor_into_loop1.body it l a =
          ok (.cont ({ it with i := it.i + 1 }, l', a')) := by
        unfold onion.crypt.xor_into_loop1.body
        rw [next_some sl it hI.1 hi]
        simp [hl', ha']
      rw [e, WP.spec_ok]
      exact ⟨hI', by have : sl.length = sl.val.length := rfl; simp; omega⟩
    · have e : onion.crypt.xor_into_loop1.body it l a = ok (.done l) := by
        unfold onion.crypt.xor_into_loop1.body
        rw [next_none sl it hI.1 hi]
        simp
      rw [e, WP.spec_ok]
      exact (byte_done L0 p0 sl it l a hI hi).1
  · exact h

/-! Whole lanes -/

/-- Lane `j` after the first `n` words are xored in. -/
def wordsAfter (t : Slice Std.U64) (words : Slice (Std.Array Std.U8 8#usize)) (n j : Nat) : Std.U64 :=
  if j < n then t.val[j]! ^^^ core.num.U64.from_le_bytes words.val[j]! else t.val[j]!

def WordsInv (t : Slice Std.U64) (words : Slice (Std.Array Std.U8 8#usize))
    (x : Std.Usize × Slice Std.U64) : Prop :=
  x.2.length = t.length ∧ x.1.val ≤ t.length ∧ x.1.val ≤ words.length ∧
    ∀ j < t.length, x.2.val[j]! = wordsAfter t words x.1.val j

theorem words_body_cont (t : Slice Std.U64) (words : Slice (Std.Array Std.U8 8#usize))
    (index : Std.Usize) (t' : Slice Std.U64) (h : WordsInv t words (index, t'))
    (h1 : index.val < t.length) (h2 : index.val < words.length) :
    ∃ x, onion.crypt.xor_words_loop.body words index t' = ok (.cont x) ∧ WordsInv t words x ∧
      x.1.val = index.val + 1 := by
  obtain ⟨hl, hi1, hi2, hj⟩ := h
  obtain ⟨i', hi', hiv⟩ := uadd index 1#usize (by simp; scalar_tac)
  have h1' : (1#usize : Std.Usize).val = 1 := by simp
  rw [h1'] at hiv
  unfold onion.crypt.xor_words_loop.body
  simp only at hl hi1 hi2 hj
  have hlt : index.val < t'.val.length := by
    have : t'.length = t'.val.length := rfl
    have : t.length = t.val.length := rfl
    omega
  have hwl : index.val < words.val.length := h2
  simp only [core.slice.Slice.get_mut, core.slice.Slice.get,
    core.slice.index.Usize.get_mut, core.slice.index.Usize.get, bind_ok,
    lift, hi']
  have e1 : t'[index]? = some (t'.val[index.val]'hlt) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
  have e2 : words[index]? = some (words.val[index.val]'hwl) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hwl]
  rw [e1, e2]
  dsimp only
  refine ⟨(i', _), rfl, ⟨?_, ?_, ?_, ?_⟩, hiv⟩
  · simp [Slice.set_opt, Slice.length] at *
    exact hl
  · simp only; omega
  · simp only; omega
  · intro j hj'
    simp only [Slice.set_opt, list_set_opt_some, Slice.from_val]
    have hjl : j < t'.val.length := by
      have : t'.length = t'.val.length := rfl
      have : t.length = t.val.length := rfl
      omega
    rw [getElem!_pos _ j (by simp; exact hjl), List.getElem_set]
    by_cases e : index.val = j
    · subst e
      rw [if_pos rfl]
      have h0 := hj index.val h1
      unfold wordsAfter at h0 ⊢
      rw [if_neg (Nat.lt_irrefl _), getElem!_pos t'.val index.val hlt] at h0
      rw [if_pos (by omega), ← h0, getElem!_pos words.val index.val hwl]
    · have h0 := hj j hj'
      rw [getElem!_pos t'.val j hjl] at h0
      rw [if_neg e, h0]
      unfold wordsAfter
      rw [hiv]
      by_cases hjx : j < index.val
      · rw [if_pos hjx, if_pos (by omega)]
      · rw [if_neg hjx, if_neg (by omega)]

theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    unfold List.set_opt
    split
    · simp
    · rw [ih]

theorem words_body_done (t : Slice Std.U64) (words : Slice (Std.Array Std.U8 8#usize))
    (index : Std.Usize) (t' : Slice Std.U64) (h : WordsInv t words (index, t'))
    (hn : ¬ (index.val < t.length ∧ index.val < words.length)) :
    onion.crypt.xor_words_loop.body words index t' = ok (.done t') := by
  obtain ⟨hl, hi1, hi2, hj⟩ := h
  simp only at hl hi1 hi2 hj
  unfold onion.crypt.xor_words_loop.body
  simp only [core.slice.Slice.get_mut, core.slice.Slice.get, core.slice.index.Usize.get_mut,
    core.slice.index.Usize.get, bind_ok]
  by_cases h1 : index.val < t.length
  · have hlt : index.val < t'.val.length := by
      have : t'.length = t'.val.length := rfl
      have : t.length = t.val.length := rfl
      omega
    have hwl : ¬ index.val < words.val.length := fun h => hn ⟨h1, h⟩
    have e1 : t'[index]? = some (t'.val[index.val]'hlt) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
    have e2 : words[index]? = none := by
      simp [Slice.getElem?_Usize_eq]; omega
    simp only [e1, e2]
    apply congrArg ok; apply congrArg ControlFlow.done
    apply Slice.ext_getElem (by simp [Slice.set_opt])
    intro i _ _
    simp [Slice.set_opt, list_set_opt_some]
  · have hlt : ¬ index.val < t'.val.length := by
      have : t'.length = t'.val.length := rfl
      have : t.length = t.val.length := rfl
      omega
    have e1 : t'[index]? = none := by
      simp [Slice.getElem?_Usize_eq]; omega
    simp only [e1]
    apply congrArg ok; apply congrArg ControlFlow.done
    apply Slice.ext_getElem (by simp [Slice.set_opt])
    intro i _ _
    simp [Slice.set_opt, set_opt_none]

/-- `xor_words`: the first `min` of the two lengths of lanes, each xored with its word. -/
theorem xor_words_spec (t : Slice Std.U64) (words : Slice (Std.Array Std.U8 8#usize)) :
    onion.crypt.xor_words t words ⦃ r => r.length = t.length ∧
      ∀ j < t.length, r.val[j]! = wordsAfter t words (min t.length words.length) j ⦄ := by
  unfold onion.crypt.xor_words onion.crypt.xor_words_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize × Slice Std.U64) => t.length - x.1.val)
    (WordsInv t words)
  · rintro ⟨index, t'⟩ hI
    show onion.crypt.xor_words_loop.body words index t' ⦃ _ ⦄
    by_cases hc : index.val < t.length ∧ index.val < words.length
    · obtain ⟨x, hx, hI', hxv⟩ := words_body_cont t words index t' hI hc.1 hc.2
      rw [hx, WP.spec_ok]
      exact ⟨hI', by simp only [hxv]; omega⟩
    · rw [words_body_done t words index t' hI hc, WP.spec_ok]
      obtain ⟨hl, hi1, hi2, hj⟩ := hI
      simp only at hl hi1 hi2 hj
      have hm : index.val = min t.length words.length := by omega
      exact ⟨hl, fun j hj' => by rw [← hm]; exact hj j hj'⟩
  · refine ⟨rfl, by simp, by simp, fun j _ => ?_⟩
    simp [wordsAfter]

/-! `xor_into` -/

theorem as_chunks8 (rest : Slice Std.U8) :
    ∃ (words : Slice (Std.Array Std.U8 8#usize)) (tail : Slice Std.U8),
      core.slice.Slice.as_chunks 8#usize rest = ok (words, tail) ∧
      words.length = rest.length / 8 ∧
      (∀ m < words.length, ∀ q < 8, (words.val[m]!).val[q]! = rest.val[8 * m + q]!) ∧
      tail.val = rest.val.drop (8 * (rest.length / 8)) := by
  unfold core.slice.Slice.as_chunks
  rw [if_neg (by simp)]
  refine ⟨_, _, rfl, by simp, ?_, by simp⟩
  intro m hm q hq
  simp at hm
  simp [hm, chunkOf, hq, List.getElem?_drop]

set_option maxHeartbeats 1000000 in
theorem xor_into_wp (lanes : Std.Array Std.U64 25#usize) (offset : Std.Usize)
    (bytes : Slice Std.U8) (h : offset.val + bytes.length ≤ 136) :
    onion.crypt.xor_into lanes offset bytes ⦃ r =>
      r = ofL (xorList (toL lanes) offset.val (bytes.val.map b8)) ⦄ := by
  unfold onion.crypt.xor_into
  simp only [lane_len]
  step*
  have hlead : lead.val = min ((8 - offset.val % 8) % 8) bytes.length := by
    rw [lead_post]; simp [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have hI0 : ByteInv (toL lanes) offset.val head iter lanes offset := by
    refine ⟨head_post, by omega, by omega, by simp [iter_post], by omega⟩
  step with loop0_spec (toL lanes) offset.val head iter lanes offset hI0
  obtain ⟨words, tail, hc, hwl, hwv, htv⟩ := as_chunks8 rest
  simp only [hc, bind_ok, lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  step*
  have hat : «at».val ≤ 136 := by omega
  have h25 : lanes1.to_slice.len.val = 25 := by simp [Std.Array.to_slice]
  have h25' : lanes1.to_slice.length = 25 := by simp [Std.Array.to_slice]
  rw [if_pos ⟨by scalar_tac, by omega⟩]
  simp only [bind_ok]
  step with xor_words_spec
  -- The slice of lanes `xor_words` got, its length, and the lanes it gives back.
  have hv1 : lanes1.to_slice.val = lanes1.val := by simp [Std.Array.to_slice]
  have hl1 : lanes1.val.length = 25 := by simp
  have hk : i4.val ≤ 17 := by omega
  have htl : (Slice.from (List.slice ↑i4 ↑lanes1.to_slice.len ↑lanes1.to_slice)
      (by simp [List.slice_length]; scalar_tac) : Slice Std.U64).length = 25 - i4.val := by
    simp only [Slice.length, Slice.from_val, List.slice_length, h25, hv1, hl1]; omega
  rw [htl] at r_post r_post1
  have hrl : r.length = ↑lanes1.to_slice.len - ↑i4 := by rw [r_post, h25]
  rw [dif_pos hrl]
  generalize hL2 : lanes1.from_slice _ = L2
  have hL2v : L2.val = lanes1.val.setSlice! i4.val r.val := by
    rw [← hL2, Std.Array.from_slice_val _ _ (by simp [hv1])]
    simp [hv1]
  have hrest : rest.length = bytes.length - lead.val := head_post1
  have hnw : 8 * words.length ≤ rest.length := by rw [hwl]; omega
  have hk8 : 8 * i4.val ≤ «at».val := by omega
  have hknw : i4.val + words.length ≤ 17 := by omega
  have hmin : min (25 - i4.val) words.length = words.length := by omega
  have hL2j : ∀ j < 25, L2.val[j]! = if i4.val ≤ j ∧ j < i4.val + words.length then
      lanes1.val[j]! ^^^ core.num.U64.from_le_bytes words.val[j - i4.val]! else lanes1.val[j]! := by
    intro j hj
    rw [hL2v]
    by_cases hj1 : j < i4.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ hj1, if_neg (by omega)]
    · have hrl' : r.val.length = 25 - i4.val := r_post
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        r_post1 _ (by omega), hmin]
      unfold wordsAfter
      have ht : ∀ q, q < 25 - i4.val → ((Slice.from (List.slice ↑i4 ↑lanes1.to_slice.len ↑lanes1.to_slice)
          (by simp [List.slice_length]; scalar_tac) : Slice Std.U64).val[q]!) = lanes1.val[i4.val + q]! := by
        intro q hq
        simp only [Slice.from_val, h25, hv1]
        exact List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩
      rw [ht _ (by omega), show i4.val + (j - i4.val) = j by omega]
      by_cases hj2 : j - i4.val < words.length
      · rw [if_pos hj2, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg hj2, if_neg (by omega)]
  have hW : ∀ m < words.length, ∀ z < 64,
      (core.num.U64.from_le_bytes words.val[m]!).bv.getLsbD z =
        (b8 rest.val[8 * m + z / 8]!).toNat.testBit (z % 8) := by
    intro m hm z hz
    rw [from_le_bytes_bit _ z hz, hwv m hm (z / 8) (by omega), testBit_b8]
  have hT := words_toL lanes1 L2 i4.val words.length _ (fun i => b8 rest.val[i]!) hL2j hW
  have hT' : toL L2 = xorList (toL lanes1) «at».val ((rest.val.take (8 * words.length)).map b8) := by
    rw [hT]
    rcases Nat.eq_zero_or_pos words.length with h0 | h0
    · rw [h0]; simp [xorG_zero, xorList]
    · have hm8 : «at».val = 8 * i4.val := by
        have : lead.val < bytes.length := by omega
        have : lead.val = (8 - offset.val % 8) % 8 := by omega
        omega
      rw [xorList_eq_xorG, hm8]
      have hlen : ((rest.val.take (8 * words.length)).map b8).length = 8 * words.length := by
        simp; omega
      rw [hlen]
      apply xorG_congr
      intro q hq
      simp [hq]
      rw [List.getElem?_eq_getElem (by have : rest.length = rest.val.length := rfl; omega)]
      rfl
  step*
  have hat1 : at1.val = «at».val + 8 * words.length := by rw [at1_post, i6_post]; simp
  have hrw : rest.length / 8 = words.length := hwl.symm
  have htl : tail.length = rest.length - 8 * words.length := by
    show tail.val.length = _
    rw [htv, List.length_drop, hrw]
  apply WP.spec_mono (loop1_spec (toL L2) at1.val tail iter1 L2 at1
    ⟨tail_post, by omega, by omega, by simp [iter1_post], by omega⟩)
  intro r' hr'
  rw [hr']
  apply congrArg ofL
  have hb : bytes.val = head.val ++ (rest.val.take (8 * words.length) ++ tail.val) := by
    rw [htv, hrw, List.take_append_drop, head_post2, head_post3, List.take_append_drop]
  have hl1' : toL lanes1 = xorList (toL lanes) offset.val (head.val.map b8) := by
    rw [lanes1_post, toL_ofL]
  rw [hb, List.map_append, List.map_append, xorList_append, xorList_append, ← hl1', hT']
  have e1 : offset.val + (head.val.map b8).length = «at».val := by
    simp; have : head.length = head.val.length := rfl; omega
  have e2 : «at».val + ((rest.val.take (8 * words.length)).map b8).length = at1.val := by
    have : rest.length = rest.val.length := rfl
    have : words.length = words.val.length := rfl
    simp only [List.length_map, List.length_take]
    omega
  rw [e1, e2]

/-- `xor_into` adds the octets into the state from octet `offset` on, one at a time, while they
stay within the 136-octet block. -/
theorem xor_into_spec (lanes : Std.Array Std.U64 25#usize) (offset : Std.Usize)
    (bytes : Slice Std.U8) (h : offset.val + bytes.length ≤ 136) :
    onion.crypt.xor_into lanes offset bytes =
      ok (ofL (xorList (toL lanes) offset.val (bytes.val.map b8))) := by
  obtain ⟨v, hv, hp⟩ := spec_ok (xor_into_wp lanes offset bytes h)
  rw [hv, hp]

/-- Seven octets from octet 3 of the zero state: five up to the lane boundary one at a time,
then two in the next lane. -/
example : onion.crypt.xor_into (Std.Array.repeat 25#usize 0#u64) 3#usize
    (Slice.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8] (by simp; scalar_tac)) =
      ok (ofL (xorList (toL (Std.Array.repeat 25#usize 0#u64)) 3
        ([1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8].map b8))) :=
  xor_into_spec _ _ _ (by simp)

end AnonRpcTor.Proofs.HsXor
