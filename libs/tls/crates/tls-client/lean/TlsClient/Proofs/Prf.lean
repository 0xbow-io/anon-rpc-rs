import TlsClient.Proofs.Schedule
import Tls.Spec.Tls12

/-!
# The TLS 1.2 PRF on the provider's hash (RFC 5246 section 5)

`prf::prf` builds HMAC from the provider's transcript hash, keying the inner and outer states once,
and iterates RFC 5246's `P_hash` over it. `prf_spec` shows that it writes
`Tls.Spec.Tls12.prf`, for every provider whose hash keeps `HashLaw` and whose `Clone` keeps the
state (`CloneLaw`).
-/

open Aeneas Aeneas.Std Result
open tls_client Sha2.Spec

namespace TlsClient.PrfP

open SuiteP HkdfP ScheduleP

/-- What `prf` needs of the hash besides `HashLaw`: a clone has absorbed what the original has. -/
def CloneLaw {P H K E M : Type} (inst : provider.Provider P H K E M)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) : Prop :=
  ∀ alg m h, Abs alg m h → inst.TranscriptHashInst.corecloneCloneInst.clone h ⦃ h' => Abs alg m h' ⦄

/-! ## Copying a prefix -/

theorem copy_prefix_spec {T : Type} (ci : core.marker.Copy T) (dst src : Slice T) :
    codec.copy_prefix ci dst src ⦃ n dst' => n.val = min src.length dst.length ∧
      dst'.val = src.val.take n.val ++ dst.val.drop n.val ⦄ := by
  unfold codec.copy_prefix
  have hn : (if Slice.len src < Slice.len dst then ok (Slice.len src) else ok (Slice.len dst))
      ⦃ n => n.val = min src.length dst.length ⦄ := by
    split
    case isTrue h =>
      have h : src.length < dst.length := by simpa [Slice.len_val] using h
      simp only [WP.spec_ok, Slice.len_val]; omega
    case isFalse h =>
      have h : ¬ src.length < dst.length := by simpa [Slice.len_val] using h
      simp only [WP.spec_ok, Slice.len_val]; omega
  step with hn as ⟨n, hnv⟩
  step as ⟨t1, s, bk, h1, h2, h3, h4, h5⟩
  step as ⟨f1, f2, hf1, hf2, hf3, hf4⟩
  step as ⟨t2, ht2⟩
  obtain ⟨hb1, -⟩ := h5 t2 s (by rw [ht2, hf1]) h2
  refine ⟨hnv, ?_⟩
  rw [hb1, ht2, hf3, h4]

/-! ## The block length -/

theorem block_len_spec (alg : suite.HashAlg) :
    prf.block_len alg ⦃ b => b.val = (specHash alg).B ⦄ := by
  cases alg <;> simp [prf.block_len, specHash, HashFunction.sha256, HashFunction.sha384]

theorem specHash_B (alg : suite.HashAlg) :
    ((specHash alg).B = 64 ∨ (specHash alg).B = 128) ∧ (specHash alg).L ≤ (specHash alg).B := by
  cases alg <;> decide


/-! ## Keying a pad -/

theorem set_opt_some {T : Type} (l : List T) (i : Nat) (v : T) : l.set_opt i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => simp
  | cons x tl ih =>
    cases i with
    | zero => simp
    | succ i => rw [List.set_opt_cons_nzero' _ _ _ _ (by omega), List.set_cons_succ, Nat.add_sub_cancel, ih]

theorem get_mut_usize_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ o back =>
      o = some (s.val[i.val]'h) ∧ ∀ v, (back (some v)).val = s.val.set i.val v ⦄ := by
  simp only [core.slice.Slice.get_mut, 
    core.slice.index.Usize.get_mut, WP.spec_ok]
  refine ⟨?_, fun v => ?_⟩
  · rw [Slice.getElem?_Usize_eq]; exact List.getElem?_eq_getElem h
  · rw [Slice.set_opt_val_eq, set_opt_some]

theorem get_usize_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ o =>
      o = some (s.val[i.val]'h) ⦄ := by
  simp only [core.slice.Slice.get, 
    core.slice.index.Usize.get, WP.spec_ok]
  rw [Slice.getElem?_Usize_eq]; exact List.getElem?_eq_getElem h

theorem keyed_loop_get (padded pad : Array Std.U8 128#usize) (x : Std.U8) :
    prf.keyed_loop padded pad x 0#usize ⦃ pad' => ∀ k, k < 128 →
      pad'.val[k]! = padded.val[k]! ^^^ x ⦄ := by
  have hpl : padded.val.length = 128 := by simp
  unfold prf.keyed_loop
  apply loop.spec_decr_nat
    (fun y : Array Std.U8 128#usize × Std.Usize => 128 - y.2.val)
    (fun y => y.2.val ≤ 128 ∧ ∀ k, k < 128 →
      y.1.val[k]! = if k < y.2.val then padded.val[k]! ^^^ x else pad.val[k]!)
  · rintro ⟨q, i⟩ ⟨hi, hq⟩
    simp only at hi hq ⊢
    unfold prf.keyed_loop.body
    have hql : q.val.length = 128 := by simp
    split
    case isTrue hlt =>
      have hlt' : i.val < 128 := by simpa [prf.MAX_HASH_BLOCK] using hlt
      step as ⟨s, back, hs, hback⟩
      step with get_mut_usize_spec s i (by simp [Slice.length, hs]; omega) as ⟨o, bk, ho, hbk⟩
      simp only [lift, bind_ok]
      step with get_usize_spec padded.to_slice i (by simp; omega) as ⟨o1, ho1⟩
      rw [ho, ho1]
      simp only [bind_ok]
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [hback, Array.from_slice_val _ _ (by rw [hbk]; simp [hs]), hbk, hs]
      simp only [Array.val_to_slice]
      by_cases hki : k = i.val
      · subst hki
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, ite_of_pos (by omega),
          getElem!_pos padded.val _ (by omega)]
      · rw [getElem!_set_ne' _ _ _ _ (Ne.symm hki), hq k hk]
        by_cases hk : k < i.val
        · rw [ite_of_pos hk, ite_of_pos (by omega)]
        · rw [ite_of_neg hk, ite_of_neg (by omega)]
    case isFalse hge =>
      have : i.val = 128 := by
        have : ¬ i.val < 128 := by simpa [prf.MAX_HASH_BLOCK] using hge
        omega
      simp only [WP.spec_ok]
      intro k hk
      rw [hq k hk, ite_of_pos (by omega)]
  · exact ⟨by simp, fun k hk => by rw [ite_of_neg (by simp)]⟩

theorem keyed_loop_spec (padded pad : Array Std.U8 128#usize) (x : Std.U8) :
    prf.keyed_loop padded pad x 0#usize ⦃ pad' => pad'.val = padded.val.map (· ^^^ x) ⦄ := by
  apply WP.spec_mono (keyed_loop_get padded pad x)
  intro pad' h
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < 128 := by simpa using h1
  rw [← getElem!_pos pad'.val k h1, h k hk, List.getElem_map,
    ← getElem!_pos padded.val k (by simpa using h2)]


theorem get_range_to_spec {T : Type} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n } ⦃ o =>
      ∃ t : Slice T, o = some t ∧ t.val = s.val.take n.val ∧ t.length = n.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [ite_of_pos (by simpa using h), WP.spec_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [List.slice]
  · simp [Slice.length, List.slice]; omega

/-- Exclusive-or with one byte, on the bytes of a list. -/
theorem bs_xor (l : List Std.U8) (x : Std.U8) :
    bs (l.map (· ^^^ x)) = xorBytes (bs l) (repeatByte (w8 x) l.length) := by
  apply ByteArray.ext
  simp only [bs, xorBytes, repeatByte]
  apply Array.ext
  · simp
  · intro k h1 h2
    simp only [List.size_toArray, List.length_map] at h1
    simp [Array.getElem_zipWith]
    rfl

theorem bs_replicate (n : Nat) : bs (List.replicate n 0#u8) = zeroBytes n := by
  apply ByteArray.ext
  simp [bs, zeroBytes, List.map_replicate]
  right; rfl

/-! ## `P_hash` on byte lists -/

/-- `A(i)` of RFC 5246 section 5. -/
def aL (Hs : HashFunction) (K seed : List UInt8) : Nat → List UInt8
  | 0 => seed
  | i + 1 => hm Hs K (aL Hs K seed i)

/-- `HMAC_hash(secret, A(1) + seed) + … + HMAC_hash(secret, A(n) + seed)`. -/
def cL (Hs : HashFunction) (K seed : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => cL Hs K seed i ++ hm Hs K (aL Hs K seed (i + 1) ++ seed)

theorem go_eq (Hs : HashFunction) (K seed : List UInt8) (n k : Nat) :
    Tls.Spec.Tls12.pHash.go Hs (B K) (B seed) n (B (aL Hs K seed k)) (B (cL Hs K seed k)) =
      B (cL Hs K seed (k + n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Tls.Spec.Tls12.pHash.go]
    have h1 : hmac Hs (B K) (B (aL Hs K seed k)) = B (aL Hs K seed (k + 1)) := by
      rw [aL, hm, B_toList]
    have h2 : B (cL Hs K seed k) ++ hmac Hs (B K) (B (aL Hs K seed (k + 1)) ++ B seed) =
        B (cL Hs K seed (k + 1)) := by
      rw [cL, B_append, hm, B_append, B_toList]
    rw [h1, h2, ih, Nat.add_assoc, Nat.add_comm 1 n]

theorem pHash_eq (Hs : HashFunction) (K seed : List UInt8) (len : Nat) :
    Tls.Spec.Tls12.pHash Hs (B K) (B seed) len =
      B ((cL Hs K seed ((len + Hs.L - 1) / Hs.L)).take len) := by
  unfold Tls.Spec.Tls12.pHash
  have := go_eq Hs K seed ((len + Hs.L - 1) / Hs.L) 0
  simp only [aL, cL, Nat.zero_add] at this
  rw [show ByteArray.empty = B [] from rfl, this]
  apply ByteArray.ext
  simp [B, ByteArray.extract, ByteArray.copySlice]

theorem hm_len (Hs : HashFunction) (alg : suite.HashAlg) (hs : Hs = specHash alg)
    (o : List Std.U8) (K m : List UInt8) (ho : o.length = 48)
    (h : (o.take Hs.L).map w8 = hm Hs K m) : (hm Hs K m).length = Hs.L := by
  have := (specHash_L alg).1
  rw [← h]; simp [ho, hs]; omega

section Rust
variable {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- `keyed`: a fresh hash that has absorbed the first block-length octets of the padded key
exclusive-ored with `xor`. -/
theorem keyed_spec (law : HashLaw inst p Abs) (alg : suite.HashAlg)
    (padded pad : Array Std.U8 128#usize) (x : Std.U8) :
    prf.keyed inst p alg padded pad x ⦃ st _pad' =>
      Abs alg ((padded.val.take (specHash alg).B).map (· ^^^ x)) st ⦄ := by
  have hB := (specHash_B alg).1
  unfold prf.keyed
  step with keyed_loop_spec padded pad x as ⟨pad1, hp1⟩
  step with law.new alg as ⟨st, hst⟩
  simp only [lift, bind_ok]
  step with block_len_spec alg as ⟨i, hi⟩
  step as ⟨head, tail, hh1, hh2, hh3, hh4⟩
  · simp; omega
  step with law.update alg [] st head hst (by have := slice_lt head; simpa using this) as ⟨st1, hst1⟩
  rw [hh3, Array.val_to_slice, hp1, hi, List.nil_append, ← List.map_take] at hst1
  exact hst1

/-- The keyed states of RFC 2104's HMAC under `key`: the inner hash has absorbed `K_0 ⊕ ipad` and
the outer `K_0 ⊕ opad`. -/
def Keyed (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alg : suite.HashAlg) (key : List Std.U8)
    (hm : prf.Hmac H) : Prop :=
  ∃ ki ko, Abs alg ki hm.inner ∧ Abs alg ko hm.outer ∧ ki.length = (specHash alg).B ∧
    ko.length = (specHash alg).B ∧
    bs ki = xorBytes (hmacKey (specHash alg) (bs key)) (repeatByte 0x36 (specHash alg).B) ∧
    bs ko = xorBytes (hmacKey (specHash alg) (bs key)) (repeatByte 0x5c (specHash alg).B)

/-- The padded key: `K_0` in its first block-length octets. -/
theorem padded_key (alg : suite.HashAlg) (key : List Std.U8) (padded : List Std.U8)
    (hlen : padded.length = 128)
    (hlong : (specHash alg).B < key.length → ∃ d : List Std.U8,
      bs d = (specHash alg).hash (bs key) ∧ d.length = (specHash alg).L ∧
      padded = d ++ List.replicate (128 - (specHash alg).L) 0#u8)
    (hshort : key.length ≤ (specHash alg).B → padded = key ++ List.replicate (128 - key.length) 0#u8) :
    bs (padded.take (specHash alg).B) = hmacKey (specHash alg) (bs key) ∧
      (padded.take (specHash alg).B).length = (specHash alg).B := by
  obtain ⟨hB, hLB⟩ := specHash_B alg
  have hB128 : (specHash alg).B ≤ 128 := by omega
  refine ⟨?_, by simp; omega⟩
  unfold hmacKey
  simp only [bs_size]
  by_cases hl : (specHash alg).B < key.length
  · obtain ⟨d, hd, hdl, hp⟩ := hlong hl
    rw [ite_of_neg (by omega), ite_of_pos hl, hp, List.take_append, List.take_of_length_le (by omega),
      List.take_replicate, bs_append, hd, hdl, bs_replicate]
    congr 2; omega
  · rw [hshort (by omega), List.take_append, List.take_of_length_le (by omega), List.take_replicate,
      bs_append, bs_replicate]
    by_cases he : key.length = (specHash alg).B
    · rw [ite_of_pos he, he, Nat.sub_self, Nat.min_eq_left (by omega)]
      apply ByteArray.ext; simp [zeroBytes]
    · rw [ite_of_neg he, ite_of_neg hl]
      congr 2; omega

theorem keyed_of (alg : suite.HashAlg) (key : List Std.U8) (padded : Array Std.U8 128#usize)
    (inner outer : H)
    (hk : bs (padded.val.take (specHash alg).B) = hmacKey (specHash alg) (bs key) ∧
      (padded.val.take (specHash alg).B).length = (specHash alg).B)
    (hin : Abs alg ((padded.val.take (specHash alg).B).map (· ^^^ 54#u8)) inner)
    (hout : Abs alg ((padded.val.take (specHash alg).B).map (· ^^^ 92#u8)) outer) :
    Keyed Abs alg key { inner, outer } := by
  have hB := (specHash_B alg).1
  refine ⟨_, _, hin, hout, by simp; omega, by simp; omega, ?_, ?_⟩
  · rw [bs_xor, hk.1, hk.2]; rfl
  · rw [bs_xor, hk.1, hk.2]; rfl

/-- `Hmac::new`: the inner and outer states keyed with `K_0` (RFC 2104 section 2, FIPS 198-1
Table 1 steps 1 to 4 and 7). -/
theorem new_spec (law : HashLaw inst p Abs) (alg : suite.HashAlg) (key : Slice Std.U8) :
    prf.Hmac.new inst.TranscriptHashInst inst p alg key ⦃ hm => Keyed Abs alg key.val hm ⦄ := by
  obtain ⟨hB, hLB⟩ := specHash_B alg
  have hL := specHash_L alg
  unfold prf.Hmac.new
  step with block_len_spec alg as ⟨block, hblock⟩
  split
  next hlong =>
    have hlong' : (specHash alg).B < key.length := by simpa [Slice.len_val, hblock] using hlong
    step with law.new alg as ⟨long, hl0⟩
    step with law.update alg [] long key hl0 (by simpa using slice_lt key) as ⟨long1, hl1⟩
    apply WP.spec_bind (law.current alg _ long1 (Array.repeat 48#usize 0#u8) hl1)
    rintro ⟨n, digest1⟩ ⟨hn, hd⟩
    simp only at hn hd
    step with Array.to_slice_mut_spec as ⟨sb, hs, hback⟩
    obtain ⟨s, back⟩ := sb
    simp only at hs hback ⊢
    simp only [lift, bind_ok]
    step with get_range_to_spec digest1.to_slice n (by simp; omega) as ⟨o, t, ho, ht, htl⟩
    subst ho
    simp only [core.option.Option.unwrap_or]
    step with copy_prefix_spec core.marker.CopyU8 s t as ⟨r, hm, hs4⟩
    obtain ⟨m, s4⟩ := r
    simp only at hm hs4 ⊢
    step as ⟨_w, _hw⟩
    step with keyed_spec law alg _ (Array.repeat 128#usize 0#u8) 54#u8 as ⟨inner, pad1, hin⟩
    step with keyed_spec law alg _ pad1 92#u8 as ⟨outer, pad2, hout⟩
    step as ⟨_w1, _hw1⟩
    step as ⟨_w2, _hw2⟩
    have hsl : s.val.length = 128 := by simp [hs]
    have htl' : t.val.length = (specHash alg).L := by rw [← hn]; exact htl
    have hm' : m.val = (specHash alg).L := by
      rw [hm]; simp only [Slice.length, hsl, htl']; omega
    have hkl : (specHash alg).B < key.val.length := hlong'
    refine keyed_of alg key.val _ inner outer (padded_key alg key.val _ (by simp) ?_ ?_) hin hout
    · intro _
      refine ⟨t.val, ?_, htl', ?_⟩
      · rw [ht, Array.val_to_slice, hn]; simpa using hd
      · rw [hback, Array.from_slice_val _ _ (by simp [hs4, hm', hsl, htl']; omega), hs4, hs, hm',
          List.take_of_length_le (by omega), Array.repeat_val, List.drop_replicate]
        rfl
    · intro h; omega
  next hshort =>
    have hshort' : key.val.length ≤ (specHash alg).B := by
      have : key.length ≤ (specHash alg).B := by simpa [Slice.len_val, hblock] using hshort
      simpa [Slice.length] using this
    simp only [Std.bind_assoc]
    step with Array.to_slice_mut_spec as ⟨sb, hs, hback⟩
    obtain ⟨s, back⟩ := sb
    simp only at hs hback ⊢
    step with copy_prefix_spec core.marker.CopyU8 s key as ⟨r, hm, hs1⟩
    obtain ⟨m, s1⟩ := r
    simp only at hm hs1 ⊢
    have hsl : s.val.length = 128 := by simp [hs]
    simp only [Slice.length, hsl] at hm
    step with keyed_spec law alg _ (Array.repeat 128#usize 0#u8) 54#u8 as ⟨inner, pad1, hin⟩
    step with keyed_spec law alg _ pad1 92#u8 as ⟨outer, pad2, hout⟩
    step as ⟨_w1, _hw1⟩
    step as ⟨_w2, _hw2⟩
    refine keyed_of alg key.val _ inner outer (padded_key alg key.val _ (by simp) ?_ ?_) hin hout
    · intro h; omega
    · intro _
      have hm2 : m.val = key.val.length := by rw [hm]; omega
      rw [hback, Array.from_slice_val _ _ (by simp [hs1, hs, hm2]; omega), hs1, hs, hm2,
        List.take_of_length_le (le_refl _), Array.repeat_val, List.drop_replicate]
      rfl

/-- `sign`: RFC 2104's HMAC under the key of `hm` of the two parts, in the first hash-length octets
of `out` (FIPS 198-1 Table 1 steps 5, 6, 8 and 9). -/
theorem sign_spec (law : HashLaw inst p Abs) (cl : CloneLaw inst Abs) (alg : suite.HashAlg)
    (key : List Std.U8) (hm : prf.Hmac H) (hk : Keyed Abs alg key hm)
    (parts : Array (Slice Std.U8) 2#usize) (a b : Slice Std.U8) (hparts : parts.val = [a, b])
    (hab : a.length + b.length ≤ 2 ^ 32) (out : Array Std.U8 48#usize) :
    prf.Hmac.sign inst.TranscriptHashInst hm parts out ⦃ out' =>
      bs (out'.val.take (specHash alg).L) =
        hmac (specHash alg) (bs key) (bs (a.val ++ b.val)) ⦄ := by
  obtain ⟨ki, ko, hi, ho, hkil, hkol, hki, hko⟩ := hk
  have hB := (specHash_B alg).1
  have hL := specHash_L alg
  have hal : a.val.length + b.val.length ≤ 2 ^ 32 := hab
  unfold prf.Hmac.sign
  step with cl alg ki hm.inner hi as ⟨inner, hin⟩
  step with Array.index_usize_spec parts 0#usize (by simp) as ⟨s, hs⟩
  have hsa : s = a := by rw [hs]; simp [hparts]
  subst hsa
  step with law.update alg ki inner s hin (by simp only [Slice.length]; omega) as ⟨inner1, h1⟩
  step with Array.index_usize_spec parts 1#usize (by simp) as ⟨s1, hs1⟩
  have hsb : s1 = b := by rw [hs1]; simp [hparts]
  subst hsb
  step with law.update alg _ inner1 s1 h1 (by simp only [Slice.length, List.length_append]; omega)
    as ⟨inner2, h2⟩
  apply WP.spec_bind (law.current alg _ inner2 (Array.repeat 48#usize 0#u8) h2)
  rintro ⟨n, digest1⟩ ⟨hn, hd⟩
  simp only at hn hd
  step with cl alg ko hm.outer ho as ⟨outer, hout⟩
  simp only [lift, bind_ok]
  step with get_range_to_spec digest1.to_slice n (by simp; omega) as ⟨o, t, ho', ht, htl⟩
  subst ho'
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  step with law.update alg ko outer t hout (by simp only [Slice.length] at htl ⊢; omega)
    as ⟨outer1, hout1⟩
  apply WP.spec_bind (law.current alg _ outer1 out hout1)
  rintro ⟨n2, out1⟩ ⟨_, hd2⟩
  simp only at hd2
  step as ⟨_w, _hw⟩
  rw [hd2, bs_append, ht, Array.val_to_slice, hn, hd, hko, bs_append, bs_append, hki, hmac,
    bs_append, ByteArray.append_assoc]

/-- `sign` on byte lists. -/
theorem sign_hm (alg : suite.HashAlg) (key m o : List Std.U8)
    (h : bs (o.take (specHash alg).L) = hmac (specHash alg) (bs key) (bs m)) :
    (o.take (specHash alg).L).map w8 = hm (specHash alg) (key.map w8) (m.map w8) := by
  rw [← B_data ((o.take (specHash alg).L).map w8), ← bs_eq_B, h, hm, bs_eq_B, bs_eq_B]


/-- The PRF loop from block one fills `out` with the first `out.length` octets of
`HMAC(secret, A(1) + seed) + HMAC(secret, A(2) + seed) + …`, given `A(1)` in `a`. -/
theorem prf_loop_spec (law : HashLaw inst p Abs) (cl : CloneLaw inst Abs) (alg : suite.HashAlg)
    (secret : Slice Std.U8) (hmac : prf.Hmac H) (hk : Keyed Abs alg secret.val hmac)
    (ls : Slice Std.U8) (hls : ls.length ≤ 86) (len : Std.Usize) (hlen : len.val = (specHash alg).L)
    (out : Slice Std.U8) (a block : Array Std.U8 48#usize)
    (ha : (a.val.take (specHash alg).L).map w8 =
      aL (specHash alg) (secret.val.map w8) (ls.val.map w8) 1) :
    prf.prf_loop inst out ls len hmac a block 0#usize ⦃ res =>
      res.1.length = out.length ∧
      res.1.val.map w8 = (cL (specHash alg) (secret.val.map w8) (ls.val.map w8)
        ((out.length + (specHash alg).L - 1) / (specHash alg).L)).take out.length ⦄ := by
  obtain ⟨hL48, hL0⟩ := specHash_L alg
  generalize hK : secret.val.map w8 = K at ha
  generalize hS : ls.val.map w8 = S at ha
  generalize hLdef : (specHash alg).L = L at hlen hL48 hL0 ha ⊢
  have hls' : ls.val.length ≤ 86 := hls
  unfold prf.prf_loop
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Array Std.U8 48#usize × Array Std.U8 48#usize × Std.Usize) =>
      out.length - x.2.2.2.val)
    (fun x => ∃ c, x.2.2.2.val = min (c * L) out.length ∧ x.1.length = out.length ∧
      (c = 0 ∨ (c - 1) * L < out.length) ∧
      (x.2.1.val.take L).map w8 = aL (specHash alg) K S (max c 1) ∧
      (x.1.val.take x.2.2.2.val).map w8 = (cL (specHash alg) K S c).take x.2.2.2.val ∧
      (cL (specHash alg) K S c).length = c * L)
  · rintro ⟨o, a0, b0, d⟩ ⟨c, hd, hol, hcl, hac, hpre, hcll⟩
    simp only at hd hol hcl hac hpre hcll ⊢
    unfold prf.prf_loop.body
    simp only [Slice.len]
    split
    case isTrue hlt =>
      simp only [Slice.length] at hol hd hcl ⊢
      have hlt' : d.val < out.val.length := by
        have : d.val < o.val.length := by simpa using hlt
        omega
      have hdc : d.val = c * L := by omega
      -- A(c + 1)
      have ha1 : (if d > 0#usize then do
            let next := Array.repeat 48#usize 0#u8
            let s ← lift (Array.to_slice a0)
            let (a_i, _) ← core.slice.Slice.split_at s len
            let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            prf.Hmac.sign inst.TranscriptHashInst hmac (Array.make 2#usize [ a_i, s1 ]) next
          else ok a0) ⦃ a1 => (a1.val.take L).map w8 = aL (specHash alg) K S (c + 1) ⦄ := by
        split
        case isTrue hpos =>
          have hpos' : 0 < d.val := by simpa using hpos
          have hc : 0 < c := by
            rcases Nat.eq_zero_or_pos c with h | h
            · rw [h] at hdc; omega
            · exact h
          simp only [lift, bind_ok]
          step with core.slice.Slice.split_at.spec a0.to_slice len (by simp; omega)
            as ⟨a_i, t_, ha1, ha2, ha3, ha4⟩
          apply WP.spec_mono (sign_spec law cl alg secret.val hmac hk _ a_i
            (Array.to_slice (Std.Array.empty Std.U8)) (by simp [Array.make]) (by
              simp only [Slice.length] at ha1 ⊢; simp [Array.to_slice, Std.Array.empty]; omega) _)
          intro a1 h
          have := sign_hm alg secret.val _ _ h
          rw [hLdef] at this
          have hai : List.map w8 (a_i.val ++ (Std.Array.empty Std.U8).to_slice.val) =
              aL (specHash alg) K S c := by
            rw [ha3, Array.val_to_slice, hlen, ← Nat.max_eq_left (show 1 ≤ c by omega), ← hac]
            simp [Array.to_slice, Std.Array.empty]
          rw [this, hK, hai]; rfl
        case isFalse hz =>
          have hz' : d.val = 0 := by simpa using hz
          have hc : c = 0 := by
            rcases Nat.eq_zero_or_pos c with h | h
            · exact h
            · exfalso; have : 0 < c * L := Nat.mul_pos h hL0; omega
          simp only [WP.spec_ok]
          rw [hac, hc]; rfl
      step with ha1 as ⟨a1, ha1v⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.split_at.spec a1.to_slice len (by simp; omega)
        as ⟨a_i, t_, hai1, hai2, hai3, hai4⟩
      have hsg := sign_spec law cl alg secret.val hmac hk (Array.make 2#usize [a_i, ls]) a_i ls
        (by simp [Array.make]) (by simp only [Slice.length] at hai1 hls' ⊢; omega) b0
      step with hsg as ⟨block1, hb1⟩
      have hT := sign_hm alg secret.val _ _ hb1
      rw [hLdef, hK, List.map_append, hai3, Array.val_to_slice, hlen, ha1v, hS] at hT
      have hTl : (hm (specHash alg) K (aL (specHash alg) K S (c + 1) ++ S)).length = L := by
        rw [← hT]; simp; omega
      have hol' : o.length = out.val.length := hol
      step as ⟨i2, hi2⟩
      generalize htk : core.cmp.impls.OrdUsize.min i2 len = tk
      have htk' : tk.val = min (out.val.length - d.val) L := by
        rw [← htk, core.cmp.impls.OrdUsize.min_val, hi2, hlen]; simp [hol']
      step with core.slice.Slice.split_at_mut.spec o d (by simp only [Slice.length]; omega)
        as ⟨s1, rest, bk, h1, h2, h3, h4, h5⟩
      step with core.slice.Slice.split_at_mut.spec rest tk (by simp only [Slice.length] at h2 ⊢; omega)
        as ⟨chunk, s2, bk1, g1, g2, g3, g4, g5⟩
      step with core.slice.Slice.split_at.spec block1.to_slice tk (by simp; omega)
        as ⟨fr, _t, f1, f2, f3, f4⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ chunk fr (by rw [g1, f1])
        as ⟨chunk1, hc1⟩
      step as ⟨d2, hd2⟩
      subst hc1
      obtain ⟨hb1v, hb1l⟩ := g5 chunk1 s2 f1 g2
      obtain ⟨hbv, hbl⟩ := h5 s1 (bk1 (chunk1, s2)) h1 (by rw [hb1l, h2])
      have hfr : chunk1.val = block1.val.take tk.val := by rw [f3, Array.val_to_slice]
      have hs1v : s1.val = o.val.take d.val := h3
      have hs1l : s1.val.length = d.val := by rw [hs1v]; simp; omega
      have hfrl : chunk1.val.length = tk.val := by rw [hfr]; simp; omega
      refine ⟨⟨c + 1, ?_, ?_, Or.inr (by rw [Nat.add_sub_cancel]; omega), ?_, ?_, ?_⟩, ?_⟩
      · rw [hd2, htk', hdc, Nat.succ_mul]; omega
      · have : (bk (s1, bk1 (chunk1, s2))).val.length = o.val.length := hbl
        rw [this]; exact hol
      · rw [Nat.max_eq_left (by omega)]; exact ha1v
      · have hcat : (bk (s1, bk1 (chunk1, s2))).val.take d2.val = s1.val ++ chunk1.val := by
          rw [hbv, hb1v, hd2, ← hs1l, ← hfrl, ← List.append_assoc, List.take_left' (by simp)]
        have htT : chunk1.val.map w8 = (hm (specHash alg) K (aL (specHash alg) K S (c + 1) ++ S)).take tk.val := by
          rw [hfr, ← hT, ← List.map_take, List.take_take, Nat.min_eq_left (by omega)]
        rw [hcat, List.map_append, hs1v, hpre, htT, cL, hd2, List.take_append,
          List.take_of_length_le (by omega : (cL (specHash alg) K S c).length ≤ d.val + tk.val),
          List.take_of_length_le (by omega : (cL (specHash alg) K S c).length ≤ d.val), hcll, ← hdc,
          Nat.add_sub_cancel_left]
      · rw [cL, List.length_append, hcll, hTl, Nat.succ_mul]
      · rw [hd2]; omega
    case isFalse hge =>
      simp only [WP.spec_ok]
      simp only [Slice.length] at hol hd hcl ⊢
      have hge' : o.val.length ≤ d.val := by
        have : ¬ d.val < o.val.length := by simpa using hge
        omega
      have hdo : d.val = out.val.length := by omega
      have hcover : out.val.length ≤ c * L := by omega
      have hN : (out.val.length + L - 1) / L = c := HkdfP.ceil_eq _ _ _ hL0 hcover hcl
      refine ⟨hol, ?_⟩
      rw [hN, ← hdo, ← hpre, List.take_of_length_le (by omega)]
  · exact ⟨0, by simp, rfl, Or.inl rfl, by simpa using ha, by simp [cL], by simp [cL]⟩


/-- `prf`: RFC 5246 section 5's `P_hash(secret, label + seed)` of `out.length` octets, for every
label, seed and output within the bounds the client uses. -/
theorem prf_spec (law : HashLaw inst p Abs) (cl : CloneLaw inst Abs) (alg : suite.HashAlg)
    (secret label seed out : Slice Std.U8) (hl : label.length ≤ 22) (hs : seed.length ≤ 64)
    (ho : out.length ≤ 88) :
    prf.prf inst p alg secret label seed out ⦃ r out' => r = .Ok () ∧ out'.length = out.length ∧
      bs out'.val = Tls.Spec.Tls12.pHash (specHash alg) (bs secret.val) (bs label.val ++ bs seed.val)
        out.length ⦄ := by
  obtain ⟨hL48, hL0⟩ := specHash_L alg
  have hl' : label.val.length ≤ 22 := hl
  have hs' : seed.val.length ≤ 64 := hs
  have ho' : out.val.length ≤ 88 := ho
  unfold prf.prf
  rw [ite_of_neg (by simp [prf.MAX_LABEL]; omega)]
  simp only [prf.MAX_SEED, prf.MAX_PRF_OUTPUT, prf.RANDOM_LEN]
  step as ⟨i2, hi2⟩
  rw [ite_of_neg (by simp [hi2]; omega)]
  step as ⟨i3, hi3⟩
  step as ⟨i3', hi3'⟩
  step as ⟨i4, hi4⟩
  rw [ite_of_neg (by simp [hi4, hi3, hi3']; omega)]
  step with Array.to_slice_mut_spec as ⟨s0, back, hs0, hback⟩
  have hs0l : s0.val.length = 86 := by simp [hs0]
  step with core.slice.Slice.split_at_mut.spec s0 label.len (by simp [Slice.length, hs0l]; omega)
    as ⟨lp, sp, bk, h1, h2, h3, h4, h5⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ lp label (by rw [h1]; simp) as ⟨lp1, hlp1⟩
  subst hlp1
  step with core.slice.Slice.split_at_mut.spec sp seed.len
    (by simp only [Slice.length, Slice.len_val] at h2 ⊢; omega)
    as ⟨sp1, s1, bk1, g1, g2, g3, g4, g5⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ sp1 seed (by rw [g1]; simp) as ⟨sp2, hsp2⟩
  subst hsp2
  obtain ⟨hb1v, hb1l⟩ := g5 sp2 s1 (by simp) g2
  obtain ⟨hbv, hbl⟩ := h5 lp1 (bk1 (sp2, s1)) (by simp) (by rw [hb1l, h2])
  have hls : (back (bk (lp1, bk1 (sp2, s1)))).to_slice.val = lp1.val ++ sp2.val ++ s1.val := by
    rw [Array.val_to_slice, hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hs0l]), hbv, hb1v,
      List.append_assoc]
  have hs1l : s1.val.length = 86 - lp1.val.length - sp2.val.length := by
    have : s1.length = _ := g2
    simp only [Slice.length, Slice.len_val] at this h2
    omega
  simp only [lift, bind_ok]
  step as ⟨i9, hi9⟩
  step with get_range_to_spec _ i9 (by simp only [Slice.length]; rw [hls]; simp [hi9])
    as ⟨o, t, hoeq, ht, htl⟩
  subst hoeq
  have htv : t.val = lp1.val ++ sp2.val := by
    rw [ht, hls, hi9, List.take_left' (by simp)]
  simp only [core.option.Option.ok_or_some, bind_ok]
  step as ⟨cf, hcf⟩
  rw [hcf]
  simp only
  step with len_spec alg as ⟨len, hlen⟩
  rw [ite_of_neg (by simp [suite.MAX_HASH_LEN, hlen]; omega)]
  step with new_spec law alg secret as ⟨hmac, hk⟩
  have htl' : t.val.length ≤ 86 := by rw [htv]; simp; omega
  step with sign_spec law cl alg secret.val hmac hk
    (Array.make 2#usize [t, (Std.Array.empty Std.U8).to_slice]) t (Std.Array.empty Std.U8).to_slice
    (by simp [Array.make]) (by simp only [Slice.length]; simp [Std.Array.empty]; omega) _
    as ⟨a1, ha1⟩
  have ha := sign_hm alg secret.val _ _ ha1
  simp only [core.num.Usize.div_ceil, prf.MAX_PRF_BLOCKS, prf.MAX_PRF_OUTPUT]
  step with UScalar.div_ceil.spec out.len len (by omega) as ⟨blocks, hblocks⟩
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  step as ⟨j3, hj3⟩
  · rw [hj1, hj2]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  step with UScalar.div_ceil.spec j3 32#usize (by simp) as ⟨i11, hi11⟩
  have hL : (specHash alg).L = 32 ∨ (specHash alg).L = 48 := by cases alg <;> decide
  have hbl : blocks.val ≤ 3 := by
    rw [hblocks, Nat.ceilDiv_eq_add_pred_div, Slice.len_val, hlen]
    rcases hL with h | h <;> rw [h] <;> omega
  have h3 : i11.val = 3 := by
    rw [hi11, Nat.ceilDiv_eq_add_pred_div, hj3]; simp [hj1, hj2]
  step
  have ha' : (a1.val.take (specHash alg).L).map w8 =
      aL (specHash alg) (secret.val.map w8) (t.val.map w8) 1 := by
    rw [ha]; simp [aL, Std.Array.empty, Array.to_slice]
  apply WP.spec_bind (prf_loop_spec law cl alg secret hmac hk t (by simp only [Slice.length]; omega)
    len hlen out a1 (Array.repeat 48#usize 0#u8) ha')
  rintro ⟨out1, a2, block1⟩ ⟨hol, hov⟩
  simp only at hol hov
  step as ⟨_w1, _hw1⟩
  step as ⟨_w2, _hw2⟩
  step as ⟨_w3, _hw3⟩
  refine ⟨hol, ?_⟩
  rw [bs_eq_B, hov, bs_eq_B, bs_eq_B, bs_eq_B, ← B_append, ← List.map_append, ← htv, pHash_eq]

end Rust

/-! ## The provider's PRF and the derivations built on it -/

/-- What the TLS 1.2 handshake needs of a provider's `prf`: RFC 5246's `P_hash(secret, label + seed)`
of `out.length` octets for every input within the client's bounds. -/
def PrfLaw {P H K E M : Type} (pinst : prf.PrfProvider P H K E M) (p : P) : Prop :=
  ∀ alg secret label seed out, label.length ≤ 22 → seed.length ≤ 64 → out.length ≤ 88 →
    pinst.prf p alg secret label seed out ⦃ r out' => r = .Ok () ∧ out'.length = out.length ∧
      bs out'.val = Tls.Spec.Tls12.pHash (specHash alg) (bs secret.val) (bs label.val ++ bs seed.val)
        out.length ⦄

/-- The trait's default `prf` keeps `PrfLaw` for every provider whose hash keeps `HashLaw` and
`CloneLaw`. -/
theorem default_law {P H K E M : Type} (pinst : prf.PrfProvider P H K E M) (p : P)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hdef : ∀ alg secret label seed out, pinst.prf p alg secret label seed out =
      prf.PrfProvider.prf.default pinst p alg secret label seed out)
    (law : HashLaw pinst.providerProviderInst p Abs)
    (cl : CloneLaw pinst.providerProviderInst Abs) : PrfLaw pinst p := by
  intro alg secret label seed out hl hs ho
  rw [hdef, prf.PrfProvider.prf.default]
  exact prf_spec law cl alg secret label seed out hl hs ho

theorem ems_bs : bs prf.EXTENDED_MASTER_SECRET.val = Tls.Spec.ascii "extended master secret" := by
  simp only [prf.EXTENDED_MASTER_SECRET, Array.to_slice, Array.make, Slice.from_val]; decide

theorem key_expansion_bs : bs prf.KEY_EXPANSION.val = Tls.Spec.ascii "key expansion" := by
  simp only [prf.KEY_EXPANSION, Array.to_slice, Array.make, Slice.from_val]; decide

theorem client_finished_bs : bs prf.CLIENT_FINISHED.val = Tls.Spec.ascii "client finished" := by
  simp only [prf.CLIENT_FINISHED, Array.to_slice, Array.make, Slice.from_val]; decide

theorem server_finished_bs : bs prf.SERVER_FINISHED.val = Tls.Spec.ascii "server finished" := by
  simp only [prf.SERVER_FINISHED, Array.to_slice, Array.make, Slice.from_val]; decide

section Derive
variable {P H K E M : Type} {pinst : prf.PrfProvider P H K E M} {p : P}

/-- `extended_master_secret`: RFC 7627 section 4's master secret from the session hash. -/
theorem extended_master_secret_spec (law : PrfLaw pinst p) (alg : suite.HashAlg)
    (pms sh : Slice Std.U8) (hsh : sh.length = (specHash alg).L) :
    prf.extended_master_secret pinst p alg pms sh ⦃ ms =>
      bs ms.val = Tls.Spec.Tls12.extendedMasterSecret (specHash alg) (bs pms.val) (bs sh.val) ⦄ := by
  have hL := (specHash_L alg).1
  unfold prf.extended_master_secret
  step with len_spec alg as ⟨i1, hi1⟩
  step
  step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  apply WP.spec_bind (law alg pms prf.EXTENDED_MASTER_SECRET sh s
    (by simp [prf.EXTENDED_MASTER_SECRET, Slice.length, Array.to_slice, Array.make])
    (by rw [hsh]; omega) (by simp [Slice.length, hs]))
  rintro ⟨r, s1⟩ ⟨hr, hl1, hv⟩
  subst hr
  simp only [core.result.Result.is_ok]
  step
  rw [hback, Array.from_slice_val _ _ (by simp [Slice.length] at hl1; simp [hl1, hs]), hv, ems_bs]
  simp [Slice.length, hs, Tls.Spec.Tls12.extendedMasterSecret, Tls.Spec.Tls12.prf,
    Tls.Spec.Tls12.masterSecretLength]

/-- `key_block`: RFC 5246 section 6.3's key block of `out.length` octets. -/
theorem key_block_spec (law : PrfLaw pinst p) (alg : suite.HashAlg)
    (master : Array Std.U8 48#usize) (sr cr : Array Std.U8 32#usize) (out : Slice Std.U8)
    (ho : out.length ≤ 88) :
    prf.key_block pinst p alg master sr cr out ⦃ r out' => r = .Ok () ∧ out'.length = out.length ∧
      bs out'.val = Tls.Spec.Tls12.keyBlock (specHash alg) (bs master.val) (bs sr.val) (bs cr.val)
        out.length ⦄ := by
  unfold prf.key_block
  step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 64 := by simp [hs]
  step with core.slice.Slice.split_at_mut.spec s prf.RANDOM_LEN
    (by simp [Slice.length, hsl, prf.RANDOM_LEN]) as ⟨s1, c, bk, h1, h2, h3, h4, h5⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s1 sr.to_slice
    (by rw [h1]; simp [prf.RANDOM_LEN]) as ⟨s3, hs3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ c cr.to_slice
    (by rw [h2]; simp [Slice.length, hsl, prf.RANDOM_LEN]) as ⟨c1, hc1⟩
  subst hs3 hc1
  obtain ⟨hbv, hbl⟩ := h5 sr.to_slice cr.to_slice (by simp [prf.RANDOM_LEN])
    (by simp [Slice.length, hsl, prf.RANDOM_LEN])
  have hseed : (back (bk (sr.to_slice, cr.to_slice))).to_slice.val = sr.val ++ cr.val := by
    rw [Array.val_to_slice, hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hsl]), hbv,
      Array.val_to_slice, Array.val_to_slice]
  apply WP.spec_mono (law alg master.to_slice prf.KEY_EXPANSION _ out
    (by simp [prf.KEY_EXPANSION, Slice.length, Array.to_slice, Array.make])
    (by simp only [Slice.length]; rw [hseed]; simp) ho)
  rintro ⟨r, out'⟩ ⟨hr, hl, hv⟩
  refine ⟨hr, hl, ?_⟩
  rw [hv, key_expansion_bs, hseed, bs_append, Array.val_to_slice]
  rfl

/-- `verify_data`: RFC 5246 section 7.4.9's twelve octets under a finished label. -/
theorem verify_data_spec (law : PrfLaw pinst p) (alg : suite.HashAlg)
    (master : Array Std.U8 48#usize) (label : Slice Std.U8) (lname : String)
    (hlabel : bs label.val = Tls.Spec.ascii lname) (hll : label.length ≤ 22)
    (hh : Slice Std.U8) (hhl : hh.length = (specHash alg).L) :
    prf.verify_data pinst p alg master label hh ⦃ vd =>
      bs vd.val = Tls.Spec.Tls12.verifyData (specHash alg) (bs master.val) lname (bs hh.val) ⦄ := by
  have hL := (specHash_L alg).1
  unfold prf.verify_data
  step with len_spec alg as ⟨i1, hi1⟩
  step
  rw [show lift master.to_slice = ok master.to_slice from rfl, bind_ok]
  step with Array.to_slice_mut_spec as ⟨s1, back, hs1, hback⟩
  apply WP.spec_bind (law alg master.to_slice label hh s1 hll (by rw [hhl]; omega)
    (by simp [Slice.length, hs1]))
  rintro ⟨r, s2⟩ ⟨hr, hl2, hv⟩
  subst hr
  simp only [core.result.Result.is_ok]
  step
  rw [hback, Array.from_slice_val _ _ (by simp [Slice.length] at hl2; simp [hl2, hs1]), hv, hlabel,
    Array.val_to_slice]
  simp [Slice.length, hs1, Tls.Spec.Tls12.verifyData, Tls.Spec.Tls12.prf,
    Tls.Spec.Tls12.verifyDataLength]

end Derive

end TlsClient.PrfP
